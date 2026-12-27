import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067577) (lf 122059079008326) (lf 57349)) (node (lf 86441664369572614550798358) (lf 126456924258348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 792711603165724686) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 6493974567954688507918) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 6198790635083801870468) (lf 3178785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12080971908) (lf 1117018065000661092) (lf 12080971908) (lf 12080971908)) (node (lf 9445602264933595480224) (lf 882808885621522483) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274537) (lf 792714903646765076) (lf 7047274537) (lf 7047274537))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 1026937272937513044) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679555) (lf 6493920521460625080328) (lf 1679555) (lf 1679555)) (node (lf 909417) (lf 8191246166121964421146) (lf 909417) (lf 909417))) (node (node (lf 102815008792731) (lf 878287699444989976) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 963857187447603230) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 5903651734897633214476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 8781541988576371720240) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 4630585349) (lf 141304224751841) (lf 1071978764487606352) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 963877534721294388) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 891811142442729492) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 8117414147233648443406) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 112159850864772) (lf 3391797) (lf 112159850864772) (lf 112159850864772)) (node (lf 1035923583082487942) (lf 756690508969213980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 1112510067393658948) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 891794095449096212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 7084252369413516525592) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 96766150443016) (lf 7449747535) (lf 7449747535)) (node (lf 13577380159482652917808) (lf 9445723842328297963546) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 33537051025421) (lf 878297595318222876) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 1144031961552699436) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 7231916387398939181068) (lf 16846151899) (lf 16846151899)) (node (lf 8255266875) (lf 8781695110963702595632) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8781695135152958406748) (lf 1543577607)) (node (lf 10625612834976808796184) (lf 900827140743299136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 98416626106394) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1071934784022380558) (lf 7047258181) (lf 7047258181))) (node (node (lf 88520417992845) (lf 3440961) (lf 88520417992845) (lf 88520417992845)) (node (lf 12416589993) (lf 963857191340261406) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 974928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 8781641052375011262484) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912512144) (lf 8264852999531353325596) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5839167571) (lf 9445624753240890982408) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 882793493264105504) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 878300893987373086) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751533025091634) (lf 806221308240166920) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053766869) (lf 9395896332) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 8781650081564498575420) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 106113677893777) (lf 1144024269602144328) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228420168508112928) (lf 16577200160) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608413863) (lf 7231817312605183361044) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 138548129792044) (lf 4094042157) (lf 4094042157)) (node (lf 128106595147973) (lf 1112519964743286878) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735147) (lf 8117360110635189665818) (lf 8523735147) (lf 8523735147))) (node (node (lf 101715094446217) (lf 107213659177000) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058197) (lf 9297942725255005323292) (lf 12685058197) (lf 12685058197)) (node (lf 134705007206597) (lf 8781695088973470040072) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 8781641058972081029152) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 963877533915988008) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 1112477078286237708) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034719) (lf 6936642382528994508814) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358887647) (lf 130855037943876) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 548883) (lf 8658067521) (lf 8191345269503022563398) (lf 548883)) (node (lf 122606352326811) (lf 878300895061114926) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 846754803257671694) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 8117288046444081840142) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7379454317793767399558) (lf 3457315) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15302295684) (lf 1135033563021803622) (lf 15302295684) (lf 15302295684)) (node (lf 581699) (lf 891816092325429308) (lf 581699) (lf 581699)) (node (lf 7047258185) (lf 8560081965106489327636) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657363) (lf 3162463) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745419407) (lf 1144031962760986710) (lf 11745419407) (lf 11745419407)) (node (lf 1794255) (lf 9445399573259522048008) (lf 1794255) (lf 1794255)) (node (lf 7449944145) (lf 990876586591518746) (lf 7449944145) (lf 7449944145))) (node (node (lf 981871590655615122) (lf 878300893584719896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 9298167906335885885470) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 693631313797922828) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 1044931877553176624) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 9463472261) (lf 1157564759124410592) (lf 122060555403356) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 12013699092) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 8117450176030667472910) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9961448981879698046982) (lf 3424567) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 57727649128457) (lf 900805697045331996) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1071964475467087940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 9932767252) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 1008889885857513496) (lf 3288703017) (lf 3288703017)) (node (lf 5302181903) (lf 8781442887394336833544) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 7231916398394055458848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477269) (lf 900827138327379996) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 8191147079233580695564) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8560172059089269456956) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 9445804950002544263272) (lf 2617368583)) (node (lf 88521357631641) (lf 1026927930309902400) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325179) (lf 10335739930) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 130851414065166) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 97317584773263) (lf 3195205) (lf 97317584773263) (lf 97317584773263)) (node (lf 15637881001) (lf 1144001176435408926) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453701) (lf 14765416540) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 8781695095570539806740) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 3539325) (lf 13745439023113) (lf 13745439023113)) (node (lf 417827) (lf 7379454319987958022172) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 1044909887320621064) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 108862389141536) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 1008913529518686238) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 891811141637423112) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 1152998479011381260) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 8117459212916736180292) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740205152082650513412) (lf 3277077) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 123705863905425) (lf 1117009268907638868) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744817) (lf 891809487940640816) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394310) (lf 8559982885914686996500) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 1135006071808557108) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839325892) (lf 1112519965414375528) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735119) (lf 7231970438291049119770) (lf 8523735119) (lf 8523735119))) (node (node (lf 828750302635278484) (lf 107214867136570) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 8486403079600620503068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 639588118269378572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 7231970450385677025328) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414157133615939724) (lf 1116999921246863400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 12013633548) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938719) (lf 8117234003248553295886) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099733975230) (lf 9445723865418042146884) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 70926620958785) (lf 14764703824) (lf 1597573)) (node (lf 122606352326799) (lf 954870335063883822) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021045) (lf 12013649934) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 7305703364793423233038) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 221195) (lf 3457321) (lf 221195) (lf 221195)) (node (lf 6912532515) (lf 1144052856904466556) (lf 6912532515) (lf 6912532515)) (node (lf 1859779) (lf 990895284127760444) (lf 1859779) (lf 1859779)) (node (lf 57731139051561) (lf 103364025614356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 1035953268285292644) (lf 16040452239) (lf 16040452239)) (node (lf 1925339) (lf 8559982879317617229832) (lf 1925339) (lf 1925339)) (node (lf 1056873) (lf 120956614574106) (lf 1056873) (lf 1056873))) (node (node (lf 1286173) (lf 954870333587488792) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 8486403086197690269736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 8559982881516640485388) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 127555160834096) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10000375941) (lf 1157564758855778496) (lf 127558247841886) (lf 10000375941)) (node (lf 53328528793629) (lf 900827140340645946) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 1112519959777230868) (lf 4228341807) (lf 4228341807)) (node (lf 140752589652128) (lf 891790796914212878) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 81605370723245044522893318) (lf 3391803) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 89464347826477860678582280) (lf 1116978479159509020) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217821735768226848834) (lf 108863664291910) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425576) (lf 1071938082557263892) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5838725143) (lf 3408249) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 7822284261949826400280) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 882780299124572168) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8560081971703559094304) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 1008913529384468508) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 9298276011418640646208) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 103363488743436) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8781541995173441486908) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1112516661644951578) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 9445723835731228196878) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 97317584773257) (lf 3162439) (lf 97317584773257) (lf 97317584773257)) (node (lf 128104984289417) (lf 1134999474738790440) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453641) (lf 15972884590) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389484645) (lf 720660608143589402) (lf 8389484645) (lf 8389484645))) (node (node (lf 10330428900450345598996) (lf 3473791) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 864776894657429532) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 122054918258696) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131061) (lf 1044923081460154400) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638229) (lf 1144021518340046878) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325083) (lf 990890333439754248) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344076) (lf 140746884644876) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1139548161054572732) (lf 13153992772) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 92919001325703) (lf 3473689) (lf 92919001325703) (lf 92919001325703)) (node (lf 8265006124671624773784) (lf 1117010368419266646) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728417) (lf 135801497845808) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870067985174806694) (lf 6936696429023057936404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (node (lf 61027123585039) (lf 1026922979286351930) (lf 61027123585039) (lf 61027123585039)) (node (lf 127556839325832) (lf 9445363544462503018504) (lf 127556839325832) (lf 127556839325832)) (node (lf 110621361574202983892762670) (lf 8781496940485470027802) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269787) (lf 117660831580246) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 9371909845535072895004) (lf 516119) (lf 516119)) (node (lf 9003002017000365523092) (lf 5682263784414951669772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 107763951239216) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 107214463729708) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311925) (lf 999897532962947084) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 9445399576558056931342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083965) (lf 9445777908613570691140) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 106662426886276) (lf 141304359002305) (lf 17180917840) (lf 106662426886276)) (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 1112485874916261908) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 8560081961807954444302) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 1206988891270258698) (lf 3440943) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 864774701003046936) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 107764152664132) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500509225) (lf 107762072190996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190661) (lf 3359079) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 1135043455203901560) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 720650712538939400) (lf 14832738445) (lf 14832738445)) (node (lf 1056817) (lf 140747824168986) (lf 1056817) (lf 1056817))) (node (node (lf 51129505521691) (lf 1135014318682636312) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 9150620980841263448104) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 720652911562194956) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8560280138883256778800) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 140753058660456) (lf 13221666949)) (node (lf 35736342732825) (lf 1035935129162006586) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 846775146571595802) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 9445624756539425865742) (lf 15772459235) (lf 15772459235))) (node (node (lf 927837190414786694) (lf 3326269) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15637749927) (lf 86871082631198) (lf 15637749927) (lf 15637749927)) (node (lf 127008023060679) (lf 16577511494) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 127553281785876) (lf 1925227) (lf 1925227))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912512144) (lf 6641539521041959993372) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14966972559) (lf 9445615746041636225032) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8117414157129253093408) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569869) (lf 1135014318951071772) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 9150611991234194735176) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 8117450174931155845132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389369917) (lf 127555966140476) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454623) (lf 1026930679290298440) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567457) (lf 1112492472791433248) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777123) (lf 9445804900524521013262) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 792721505079378060) (lf 3375433) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1917102) (lf 116557896908844) (lf 1917102) (lf 1917102)) (node (lf 57729259970569) (lf 1112511168515915868) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389435437) (lf 8781370839695903424538) (lf 8389435437) (lf 8389435437))) (node (node (lf 84122774184073) (lf 85771571191836) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363716797751741530132) (lf 1008892084880769052) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308438262509879316) (lf 8560280116893024223240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852433461) (lf 122056528871456) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719763613) (lf 878304193193394216) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 806225706555179020) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 9445777877827245113356) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 1071964470836330564) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001391241) (lf 3195163) (lf 92919001391241) (lf 92919001391241)) (node (lf 1306097771362959395) (lf 1117015865977405536) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 141300197630113) (lf 990888683031461936) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498697) (lf 8117288049742616723476) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 954873081829687368) (lf 12819243183) (lf 12819243183)) (node (lf 647179) (lf 639585919246123016) (lf 647179) (lf 647179)) (node (lf 1076488969238724782) (lf 8191237158922709663770) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590831888008332066826) (lf 136352529252472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 666609716033650700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 8781532981377116962864) (lf 2089207) (lf 2089207))) (node (node (lf 17044242358287) (lf 116561319460908) (lf 17044242358287) (lf 17044242358287)) (node (lf 33538661785629) (lf 1071955127001006092) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 693632413309550606) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 1044943972181082182) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 127556637229126) (lf 155653)) (node (lf 88521357615255) (lf 136352529055788) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 792711607729127438) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918370892693662) (lf 6936696425724523053070) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7379382255801213173892) (lf 3211553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15302295720) (lf 1135032463510175844) (lf 15302295720) (lf 15302295720)) (node (lf 9445602264933327044768) (lf 882808893070671932) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755017) (lf 96766955749396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015240155279) (lf 1135023663994601556) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794253) (lf 666607517010395144) (lf 1794253) (lf 1794253)) (node (lf 1056879) (lf 8781541976481743814682) (lf 1056879) (lf 1056879))) (node (node (lf 102815008776339) (lf 878288798956634136) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466519) (lf 1008893184392396830) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 6493947545257412608012) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943288) (lf 11811815472) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 141304224751809) (lf 1153043558988234832) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 1008913530995081268) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135012671898730652) (lf 81369229582356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025212065) (lf 8560136005003482988558) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112160656195725) (lf 3473717) (lf 112160656195725) (lf 112160656195725)) (node (lf 1384489) (lf 85771571003420) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 999906881429028932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 108861583835156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 7379400274593406222360) (lf 3288719401) (lf 3288719401)) (node (lf 5436465167) (lf 8117360100739585015816) (lf 5436465167) (lf 5436465167)) (node (lf 1007733) (lf 8781650062872800903194) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069837) (lf 878300893853155356) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825541145) (lf 1135030259721961516) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 7305703363693911605260) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 9445777897618454413360) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 9445777921807710224476) (lf 2617319431)) (node (lf 10625756950164884652056) (lf 954870336271843392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 135800021450778) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425541) (lf 1152999578523009038) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 97316511015053) (lf 3522881) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653513) (lf 1008893187614048286) (lf 11879653513) (lf 11879653513)) (node (lf 8486466154191170060422) (lf 2023504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 9445723839029763080212) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 105564995911824) (lf 9297870667660967264284) (lf 105564995911824) (lf 105564995911824)) (node (lf 14430150867) (lf 9127460872) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 900827138461597726) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 806225706286743560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 990868890010124300) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 8781695117560772362300) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 123705863938193) (lf 963886881576763476) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 1112510064977739808) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 693635711844433940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (node (lf 3288702989) (lf 837765197866680366) (lf 3288702989) (lf 3288702989)) (node (lf 110514274869385) (lf 1153057309192093790) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 8191147086930162090010) (lf 7449960495) (lf 7449960495))) (node (node (lf 101715631349897) (lf 13087408172) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443220149) (lf 7084360458003596869660) (lf 16443220149) (lf 16443220149)) (node (lf 121510330671253) (lf 9445777875628221857800) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 8781650066171335786528) (lf 16980549861) (lf 16980549861))) (node (node (lf 6936696433977169445004) (lf 1008913530189774888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 846775145632071692) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 7231790287708884205582) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 140750642741316) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 9445723866517553774662) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 878304193596047406) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 1112492471583473678) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 8560009904213916385294) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 7379454317793767399556) (lf 3522851) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1368103) (lf 1144040762276560998) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 12616958003) (lf 1614019) (lf 1614019)) (node (lf 7047258153) (lf 8781442893991406600212) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 1026943870007279712) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 6493947543058389352456) (lf 1925327) (lf 1925327)) (node (lf 7449944113) (lf 1044919782925271066) (lf 7449944113) (lf 7449944113))) (node (node (lf 981886983952629915) (lf 878304192119652376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 1035920280117411880) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 84671790792716) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 1071953475720052784) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000343173) (lf 1157564759124410560) (lf 127558113624156) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 990890334245060628) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095008) (lf 8560172033800502018062) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9961593097067773902854) (lf 3473719) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10920940896786848227366) (lf 954848892573876252) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8412670172895966150788) (lf 1112519962998456388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 990873288056635412) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362477613) (lf 7084360455804573614104) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 103363220307976) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 792721500716531744) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 954870333855924252) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 8412670162993851039802) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 8560081960708442816524) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816699) (lf 8781532987974186729532) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 4764852231) (lf 4764852231)) (node (lf 88521357631633) (lf 1035935129564659776) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819226783) (lf 990890334647713818) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 140747018862606) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417976457) (lf 3227973) (lf 88520417976457) (lf 88520417976457)) (node (lf 15637749897) (lf 837761899331797032) (lf 15637749897) (lf 15637749897)) (node (lf 57729259987013) (lf 16577708126) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 9445804903823055896596) (lf 876645) (lf 876645))) (node (node (lf 18143619751945) (lf 3359103) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 8486258964412544385052) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 1071931485487497224) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 8781541979780278698016) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572230797) (lf 1026927928028200990) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107355) (lf 98415418146824) (lf 12685107355) (lf 12685107355)) (node (lf 123709890928797) (lf 120955675049996) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 8191246189211708604484) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9740205152083657170950) (lf 3326229) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 123708011454617) (lf 1135023667417153620) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 891809491229130800) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 8781343814799604269076) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (node (lf 34637904994319) (lf 900822189719748666) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514207752328) (lf 1153057309863182440) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523735087) (lf 103364428267546) (lf 8523735087) (lf 8523735087))) (node (node (lf 828746454143238280) (lf 107215269789760) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 9298059818845317169180) (lf 516153) (lf 516153)) (node (lf 990909030104334484) (lf 8117206980551277395980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547829) (lf 103365904662576) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414157133615890572) (lf 1135014319756378152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 16577036300) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 8191020979543525720078) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881518900173848766) (lf 8560289157077627813956) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 14898937936) (lf 1204359)) (node (lf 122608365609119) (lf 1026927929101942830) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 16577052686) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 792711605111881742) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1155085) (lf 3506473) (lf 1155085) (lf 1155085)) (node (lf 6912598055) (lf 702645114417414168) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 1112510066856788028) (lf 1613893) (lf 1613893)) (node (lf 8121032777) (lf 8117414150532183326740) (lf 8121032777) (lf 8121032777))) (node (node (lf 86321931657349) (lf 3440993) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 1117018061578109028) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053962173398220994) (lf 8781343808202534502408) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 860241) (lf 122056126218266) (lf 860241) (lf 860241))) (node (node (lf 18143888236565) (lf 1008913529116033048) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 9150485872852442087464) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 6493974566855176880140) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 130853695766576) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1155205) (lf 1157563659344150720) (lf 130856782774366) (lf 1155205)) (node (lf 35736342749209) (lf 954870335869190202) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 1153002877057654804) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 108861181181966) (lf 6913040483) (lf 6913040483))) (node (node (lf 87420906365063) (lf 3440955) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940896786848227336) (lf 1134992877669023772) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 98530627489893313900199942) (lf 108859637760070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 1153002877057892372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893331) (lf 3424633) (lf 10268893331) (lf 10268893331)) (node (lf 97318524493969) (lf 9298113859841822457880) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 8781442900588476366880) (lf 2007219) (lf 2007219))) (node (node (lf 33537050976269) (lf 1026927927893983260) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 9372062987713613070400) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067549) (lf 12617121852) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954585) (lf 954873085252239432) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222010401) (lf 1071955127940530202) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 8781650056275731136526) (lf 1892455) (lf 1892455))) (node (node (lf 6493974569610265067656) (lf 3211591) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128105521160329) (lf 102264245534764) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 17180917811) (lf 57729259986953) (lf 57729259986953)) (node (lf 1024101) (lf 87971265249306) (lf 1024101) (lf 1024101))) (node (node (lf 10330428896601853558792) (lf 3506559) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 900805692213264412) (lf 1482805) (lf 1482805)) (node (lf 64327672045637) (lf 127552476479496) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 1071944679627030560) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682645) (lf 107213658357800) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845856923) (lf 1044933528968298504) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 8191345237617185357836) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609204125884) (lf 990899676335702084) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110511187370119) (lf 3490073) (lf 110511187370119) (lf 110511187370119)) (node (lf 8265006124671624773776) (lf 1135024766928781398) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 12013928496) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 7231844334202947633172) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11142112670088899641358) (lf 1116994971833925690) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 127556839309448) (lf 6493893499862860808200) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773452463) (lf 882790194729222170) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 123158389719136) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 9298167905236374257692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653250196) (lf 5903624713299868942348) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974951) (lf 8117450194722365145136) (lf 974951) (lf 974951))) (node (node (lf 18144022421519) (lf 107214866432044) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221912093) (lf 1112511163147206668) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862871) (lf 5903651735997144842254) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 13288210502) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1089541) (lf 141304358969569) (lf 1044956066809086032) (lf 1089541)) (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 846775146168942612) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450695248) (lf 8781442890692871716878) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 112710479126669) (lf 3457327) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419399) (lf 954846693550620696) (lf 11745419399) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 13154803780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 8117450179329202356244) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108257235077) (lf 3424615) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941189365801) (lf 1144052853481914492) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960037978252) (lf 87970057289736) (lf 120960037978252) (lf 120960037978252)) (node (lf 663601) (lf 8191345245313766752282) (lf 663601) (lf 663601))) (node (node (lf 15944730714125) (lf 878288799225069596) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 1008922871206674476) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 87970325725196) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 8781641067768174051376) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1613957) (lf 3326211) (lf 140753461313646) (lf 1613957)) (node (lf 53328528777241) (lf 1116999922454822970) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 1112492472388780058) (lf 8523341855) (lf 8523341855)) (node (lf 1053968771944571074) (lf 9530114062) (lf 1053968771944571074) (lf 1053968771944571074))) (node (node (lf 927837191354318991) (lf 3350935) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318121824393) (lf 783713206245113886) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007083520135) (lf 990900781685899334) (lf 127007083520135) (lf 127007083520135)) (node (lf 909419) (lf 130851816718356) (lf 909419) (lf 909419))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961000) (lf 6862900449926877265948) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040714383) (lf 891787498379329544) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 8191201133424225517600) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 1144021518205829148) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 9150620998433449492552) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 891789697402585100) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 130854501072956) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 88521223381137) (lf 1035937878545055816) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862469153) (lf 98417028759584) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608643271) (lf 5903651739295679725588) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 792721505079378056) (lf 3424585) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15704998062) (lf 123154966773804) (lf 15704998062) (lf 15704998062)) (node (lf 57729796874249) (lf 1044956071842349148) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639378441198141484) (lf 7305703371390492999706) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 88520954929289) (lf 107212853870620) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685090997) (lf 1134992876326191132) (lf 12685090997) (lf 12685090997)) (node (lf 121510330785989) (lf 8781641045777941495816) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 127554087092256) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386137229) (lf 878307491728326696) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026797) (lf 1112470481216372748) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 5682263785514463297550) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711701987074490430) (lf 120959433146436) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187435657) (lf 3277083) (lf 110511187435657) (lf 110511187435657)) (node (lf 15369412777) (lf 1135030264486920288) (lf 15369412777) (lf 15369412777)) (node (lf 7121298999747529801888) (lf 1112516663121346608) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273498665) (lf 8560009907512451268628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702671) (lf 1117002668415320136) (lf 11879702671) (lf 11879702671)) (node (lf 876635) (lf 78074452492296) (lf 876635) (lf 876635)) (node (lf 1144045712696787118) (lf 8781532969282489057306) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 85232590957989897477251082) (lf 138551552508028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 9372080982320913285148) (lf 1515671) (lf 1515671)) (node (lf 122609976631495) (lf 81373255860236) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 34636696870927) (lf 117660831105068) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 1153019920293822476) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 84671925010446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658083937) (lf 1071965570347958342) (lf 8658083937) (lf 8658083937)))))) (node (node (node (node (node (lf 155655) (lf 70926889590849) (lf 130855172161606) (lf 155655)) (node (lf 88521357615247) (lf 138551552344108) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714816837451367415836) (lf 1112485874513608718) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371950412022486253726) (lf 720654011073822734) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7379454313395251101828) (lf 3277089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15302197380) (lf 1144039662764933220) (lf 15302197380) (lf 15302197380)) (node (lf 9445602263833815416992) (lf 882808889044140092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500754985) (lf 8117360107336654782484) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 3293533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458762415) (lf 1008923973939626070) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925325) (lf 81372987424776) (lf 1925325) (lf 1925325)) (node (lf 909393) (lf 9445624763136495632410) (lf 909393) (lf 909393))) (node (node (lf 120409073901723) (lf 878294296514854936) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 1144001175226777630) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 6936669403027247153164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 990888681219424304) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630618117) (lf 141304224555201) (lf 1071984262045827152) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 1026927929504596020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135011022429913244) (lf 81371847065620) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345490593) (lf 8781496933888400261134) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112160656171140) (lf 3522869) (lf 112160656171140) (lf 112160656171140)) (node (lf 57727112241161) (lf 783712106733486108) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 1044942877702815812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 8781541973183208931348) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957885309074) (lf 3309935) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477615) (lf 7822122132363240767512) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 8191147077034557440008) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 8781695098869074690074) (lf 958547) (lf 958547))) (node (node (lf 51131384569883) (lf 878304192388087836) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 1144037459110920236) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 96766418878476) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 107764756545596) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 9445804943405474496604) (lf 4764803079)) (node (lf 10625756967207516225564) (lf 963877535526600768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 10335182874) (lf 12819325103) (lf 12819325103)) (node (lf 15638241507) (lf 120955809267726) (lf 15638241507) (lf 15638241507))) (node (node (lf 88520417992841) (lf 3547567) (lf 88520417992841) (lf 88520417992841)) (node (lf 15637815465) (lf 1116979578671136798) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 120958292295760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 8781650059574266019860) (lf 1958123) (lf 1958123))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 9371657643955939688476) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 990866690986868744) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8117450185926272122912) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 954870333990141982) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104750433446281242) (lf 846775145363636232) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103053766813) (lf 1044912086343876620) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 891820483728162884) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740061028098481635332) (lf 3195157) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 123708011454621) (lf 1008922877850550356) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744829) (lf 882803945067020336) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526567) (lf 84672327663636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (node (lf 4094009357) (lf 1135002773273673774) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 1071984266676387944) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735143) (lf 8560081968405024210970) (lf 8523735143) (lf 8523735143))) (node (node (lf 6789122479188201341064) (lf 107214061830190) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702859460757) (lf 7379535384781250838556) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 9445804897225986129928) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 8781695102167609573408) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117288054694580748428) (lf 1026927928699289640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 1112492471449255948) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 666610815545278478) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 8560280149878373056580) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1106053) (lf 8658034785) (lf 8781650087062056714310) (lf 1106053)) (node (lf 122606352326807) (lf 878307492130979886) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 1112496869630050318) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051105) (lf 8781370833098833657870) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 106507) (lf 3375401) (lf 106507) (lf 106507)) (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 12617441340) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 7231970434992514236436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108257235091) (lf 3277151) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226767) (lf 1135030261064368224) (lf 12819226767) (lf 12819226767)) (node (lf 1794243) (lf 693629114774667272) (lf 1794243) (lf 1794243)) (node (lf 8657952849) (lf 1071941381092147226) (lf 8657952849) (lf 8657952849))) (node (node (lf 981886983818403986) (lf 878307490654584856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 7822257249148155150376) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 8117261023746805940236) (lf 6241869907) (lf 6241869907)) (node (lf 141303956185273) (lf 120958090969136) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1122437) (lf 9482770506747171569856) (lf 130856648556636) (lf 1122437)) (node (lf 1318945) (lf 1144021519816441908) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1112516661242298388) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 8781532962685419290638) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9961593105863866925062) (lf 3522871) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10920940892388331929608) (lf 1008892088102420508) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630279) (lf 1153057307447263300) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 999880487445594132) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 4362477609) (lf 9150395792063801491480) (lf 4362477609) (lf 4362477609)) (node (lf 6375989263) (lf 8781496930589865377800) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 96767761055776) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 963877533110681628) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 8486457139288823463994) (lf 12416622745) (lf 12416622745)) (node (lf 53332555816989) (lf 8781442889593360089100) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 9445615774628938547260) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910173) (lf 1116999922857476160) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 1112510064575086618) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 8560280120191559106574) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3260741) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716705222793) (lf 1035920282936459304) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 16577790056) (lf 40136939708425) (lf 40136939708425)) (node (lf 1024107) (lf 6936696432321592819738) (lf 1024107) (lf 1024107))) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (node (lf 1482931) (lf 9150341751067296202780) (lf 1482931) (lf 1482931)) (node (lf 8043744303020015894674) (lf 1152996279988125704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 10738073632) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730843) (lf 1116999920575774750) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845873339) (lf 135798813491208) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218653) (lf 127552744914956) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975676) (lf 8781541999571487998020) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9740205152083657170948) (lf 3375385) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 123708011454609) (lf 1144030866671910996) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 96762392371248) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076843046387410583718) (lf 9445426601454356086804) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 954865385248292922) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 6493884492663606050824) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076833839) (lf 8117414153830718210074) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635278472) (lf 109964250185800) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466983) (lf 9298113862040845713436) (lf 466983) (lf 466983)) (node (lf 1098999269653364884) (lf 8781289767206029213708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 8560136023695180660784) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 990890333708189708) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664186958) (lf 8559955861018387841038) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9408965512754617893054) (lf 8781650085962545086532) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 15570108496) (lf 1597575)) (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 1112510063769780238) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 96766553096206) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1206980094170578948) (lf 3522857) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 711652313672171544) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 1112516663926652988) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032745) (lf 8781496937186935144468) (lf 8121032745) (lf 8121032745))) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 1135032460087623780) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738501) (lf 9445426594857286320136) (lf 14832738501) (lf 14832738501)) (node (lf 860209) (lf 127553684439066) (lf 860209) (lf 860209))) (node (node (lf 18143888236557) (lf 1026927927625547800) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 8486529186987256873000) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 6936696424625011425292) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315186360) (lf 140749300564016) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 140752387571806) (lf 13221601413)) (node (lf 53328528793625) (lf 963877535123947578) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 1153002877058211860) (lf 8523341883) (lf 8523341883)) (node (lf 6913024035) (lf 8191246159524894654478) (lf 6913024035) (lf 6913024035))) (node (node (lf 96217938927759) (lf 3522875) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653543) (lf 1144000076923781148) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 135802974240838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129196200) (lf 120956211920916) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 8412724187497681911832) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893165199) (lf 8117450172732132589576) (lf 13893165199) (lf 13893165199)) (node (lf 2056439) (lf 7231970441589584003104) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1035935127148740636) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 9372081002112122585152) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 8560136003903971360780) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067517) (lf 120958896275516) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 10134610055) (lf 10134610055)) (node (lf 106113677910161) (lf 963880284506996808) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221944865) (lf 1153006175592538138) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029942616135) (lf 8781695092272004923406) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 720655664502898824) (lf 3227975) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8560118009301034123400) (lf 105562780467244) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874309) (lf 17180917879) (lf 57729796874309) (lf 57729796874309)) (node (lf 827437) (lf 8117288053041151606810) (lf 827437) (lf 827437))) (node (node (lf 10330428900450345598984) (lf 3539327) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136882) (lf 954848888547016732) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995510293) (lf 130851011411976) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 1153009474127659040) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 878297596123529256) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 1071955126732570632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 8560280119092047478796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089087) (lf 999906875724660804) (lf 2089087) (lf 2089087)))) (node (node (node (lf 84122371432581) (lf 3522841) (lf 84122371432581) (lf 84122371432581)) (node (lf 8265006124671624741008) (lf 1144031966183538774) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695665) (lf 16577331248) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274597) (lf 720657309608706068) (lf 7047274597) (lf 7047274597))) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 11142328850567662002214) (lf 1135009370343440442) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745551) (lf 6936615357632695353352) (lf 745551) (lf 745551)) (node (lf 1144045712696983758) (lf 107762474844186) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 50029859676187) (lf 125357412974692) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 9371954881531346681884) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 6936642381429482881036) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8191237171017337569328) (lf 974935) (lf 974935))) (node (node (lf 34636831121423) (lf 107215269134380) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311917) (lf 1044933529236733964) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025162911) (lf 6493947546356924235790) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658083961) (lf 990900775847329862) (lf 8658083961) (lf 8658083961))))) (node (node (node (node (lf 872488965) (lf 141304358969537) (lf 1153042459476590672) (lf 872488965)) (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 864795044787683484) (lf 882803943187972116) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450695200) (lf 7231970431693979353102) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 85771571798148) (lf 3309873) (lf 85771571798148) (lf 85771571798148)) (node (lf 15503581351) (lf 1008889889079164952) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 16577495108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608659657) (lf 8781532965983954173972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 7231916385199915925512) (lf 5436465223) (lf 5436465223)) (node (lf 7047094321) (lf 8560280126788628873242) (lf 7047094321) (lf 7047094321))) (node (node (lf 33537051025429) (lf 878294296783290396) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 1135023662652096556) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 8117288045344570212364) (lf 14832853147) (lf 14832853147)) (node (lf 8523833435) (lf 8560289146082511536176) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8560289170271767347292) (lf 1105927)) (node (lf 53330676293661) (lf 1135014320964337722) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 882803943590625306) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 990869989521752078) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354310790) (lf 3375425) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128104984289447) (lf 810734804009386014) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 655411) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876643) (lf 140747421515796) (lf 876643) (lf 876643))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 97318457376912) (lf 7379409283991684235292) (lf 97318457376912) (lf 97318457376912)) (node (lf 6510223433) (lf 108860778528776) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 8560136014899087638560) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 878294296917508126) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 9150621013826612281444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 108861046964236) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768221) (lf 140750105870396) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13356032135) (lf 3260687) (lf 13356032135) (lf 13356032135)) (node (lf 106113677893785) (lf 1117002671837872200) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241712) (lf 135800424103968) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777095) (lf 6493947549655459119124) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 792721505079361672) (lf 3457353) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1917114) (lf 125353990062124) (lf 1917114) (lf 1917114)) (node (lf 12101532530700077023300) (lf 1112516666074136668) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 792718202181648410) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 86871082819614) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622741) (lf 1144000075715149852) (lf 12416622741) (lf 12416622741)) (node (lf 121510330785941) (lf 9445723832432693313544) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 130852622024736) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572181645) (lf 900827139132686376) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026781) (lf 806229005090111500) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 5903624714399380570126) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 122058944790596) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110512261177481) (lf 3326235) (lf 110512261177481) (lf 110512261177481)) (node (lf 15369314437) (lf 1144037463741677664) (lf 15369314437) (lf 15369314437)) (node (lf 9445602264933595545776) (lf 1071953475719815216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032807) (lf 8781370836397368541204) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801155093) (lf 3178845) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 1135017066924834888) (lf 16040468655) (lf 16040468655)) (node (lf 12175328519692063621130) (lf 8781289765007005958152) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712428351662) (lf 9445615755937240875034) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 85232590957988797898440714) (lf 139651064135806) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 7822176178857304195102) (lf 2023609) (lf 2023609)) (node (lf 122609976533143) (lf 8117234002149041668108) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 8117459201921619902512) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 123158389325868) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 806232303759261710) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 8781343811501069385742) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083905) (lf 1153030364848586822) (lf 8658083905) (lf 8658083905)))))) (node (node (node (node (node (lf 548871) (lf 8658067553) (lf 140750776959046) (lf 548871)) (node (lf 105014166282395) (lf 139651063988268) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 846754799298174990) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 87970459942926) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3326241) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125356406538372) (lf 1117019164512288870) (lf 125356406538372) (lf 125356406538372)) (node (lf 565315) (lf 1112496872717058108) (lf 565315) (lf 565315)) (node (lf 8121032805) (lf 8191147083631627206676) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840616371656237060) (lf 3342685) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221903) (lf 1026938372449140822) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695939) (lf 8781316786604770230280) (lf 1695939) (lf 1695939)) (node (lf 909361) (lf 10335420442) (lf 909361) (lf 909361))) (node (node (lf 837756402579759250) (lf 107212584615960) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 9150539910550412492830) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 7231817308207136849932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 999895880608383024) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630683653) (lf 141303956119745) (lf 1153049056546455632) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 1035935128759353396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671898681500) (lf 135799618797588) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 141302345474209) (lf 107761669537806) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1171471) (lf 3359031) (lf 1171471) (lf 1171471)) (node (lf 31339370061833) (lf 837755302262030364) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 1112516664463523908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 9445624759837960749076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 9371648634557661675544) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 8560081958509419560968) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 9445777885523826507802) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 878307490923020316) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 1117019159478976556) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 8117360102938608271372) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 8117450201319434911804) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 8781695136252470034526) (lf 1543626759)) (node (lf 10625756967207516209176) (lf 1008913531800387648) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 12013748250) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 127552879132686) (lf 15369789637) (lf 15369789637))) (node (node (lf 97316511015049) (lf 3178821) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524425) (lf 1134993977180651550) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 135805256138832) (lf 1646665) (lf 1646665)) (node (lf 1925347) (lf 9445732846229017837588) (lf 1925347) (lf 1925347))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 756690502258327580) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 999873890375827464) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 891800692518862880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 963877533244899358) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819341499) (lf 882803942382665736) (lf 12819341499) (lf 12819341499)) (node (lf 123709890928845) (lf 1071933684510752780) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304224522429) (lf 108864805060676) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205143286557491204) (lf 3227925) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106113677861009) (lf 1035944475614822484) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 1112496871911751728) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 8117261028144852451348) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 900818891184865332) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1071984262649856104) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 8781442897289941483546) (lf 7449927727) (lf 7449927727))) (node (node (lf 720660063086346376) (lf 107214464483380) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16443154581) (lf 7822284264148849655836) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 6493893502061884063756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 9445804910420125663264) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939732) (lf 1035935127954047016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 891811141905858572) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 81373390077966) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106302) (lf 8781641078763290329156) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 8658034753) (lf 8781695123058330501190) (lf 1204357)) (node (lf 105014166282383) (lf 900827139535339566) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665309) (lf 98415820800014) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 7231916388498450808846) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 122891) (lf 3424553) (lf 122891) (lf 122891)) (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 16577429564) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 7305757411287486660628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1144037460319125600) (lf 16040583343) (lf 16040583343)) (node (lf 1925315) (lf 84671522357256) (lf 1925315) (lf 1925315)) (node (lf 7449747505) (lf 1153006175592775706) (lf 7449747505) (lf 7449747505))) (node (node (lf 981886983952621714) (lf 900827138058944536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 8412616109902717845544) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 8191048000041778364428) (lf 8255152219) (lf 8255152219)) (node (lf 9445854497302812360888) (lf 122057602613296) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13221568645) (lf 1157564759124213952) (lf 140752253354076) (lf 13221568645)) (node (lf 18144022470681) (lf 878307492936286266) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1071955127537877012) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668512) (lf 9445615749340171108366) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 9961593105864873598986) (lf 3359035) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920940896786378440712) (lf 1026906486611935260) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 56630687899719) (lf 108857020432435) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 1044916484390387732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5838675991) (lf 3375481) (lf 5838675991) (lf 5838675991)) (node (lf 11215908654132681343016) (lf 9371756720948718764056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731087) (lf 7305793433487435923464) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8117360113933724549152) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 1008892084880957468) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 9150539925943575281722) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 7231970430594467725324) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 108864268189756) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 88521357598865) (lf 1135014321366990912) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 1112511164086730778) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 8781641049076476379150) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773261) (lf 3342661) (lf 97317584773261) (lf 97317584773261)) (node (lf 128105521225897) (lf 1116985076229275688) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874311) (lf 15972810803) (lf 57729796874311) (lf 57729796874311)) (node (lf 876589) (lf 7231844337501482516506) (lf 876589) (lf 876589))) (node (node (lf 31338296188937) (lf 3441023) (lf 31338296188937) (lf 31338296188937)) (node (lf 1532083) (lf 783712100156801052) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 120955406614536) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 990879885126402080) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223348365) (lf 1135014319085289502) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393243) (lf 12013600776) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 130851279847436) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606779068) (lf 9445624786226239815748) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 84122371432583) (lf 3408153) (lf 84122371432583) (lf 84122371432583)) (node (lf 8264866511433774596240) (lf 1008923977362178134) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197728433) (lf 96765009854512) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266164902) (lf 6493974571253223391252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (node (lf 61026049777679) (lf 1008908580776837178) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 630578719991365640) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 8560136011600552755226) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635262088) (lf 116561319952468) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516135) (lf 8265105201110486532124) (lf 516135) (lf 516135)) (node (lf 1098995421161226388) (lf 9445372553860781031436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991351) (lf 882802289357127728) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 107214061027372) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977629) (lf 1112510063635562508) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 8781316789903305113614) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2105473) (lf 8781695121958818873412) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597587) (lf 141304359002337) (lf 15972810832) (lf 1597587)) (node (lf 105014032031887) (lf 1135014320159031342) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 806229005626982420) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 8117360104038119899150) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1206988890263601156) (lf 3359023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 83572547747864) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910847266882) (lf 891820490371940420) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047028777) (lf 882786896194338836) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 1117019161089736806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 6493974564656153624584) (lf 13758931085) (lf 13758931085)) (node (lf 1056849) (lf 130852219371546) (lf 1056849) (lf 1056849))) (node (node (lf 33537319477275) (lf 1116999920173121560) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 9150611973642008690728) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 7231844329804901122060) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 8191345257408394657840) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1220741) (lf 3195139) (lf 130857453863016) (lf 1220741)) (node (lf 53330676293663) (lf 1008913531397734458) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 1153057304226037780) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 8781541969884674048014) (lf 15504023779) (lf 15504023779))) (node (node (lf 927828394321764486) (lf 3309885) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11342766217) (lf 756691608480841758) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768159698950) (lf 13289021510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020815994978472) (lf 122055723565076) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 711654505984540700) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 8781532959386884407304) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 103364830920736) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 8486529204579442917448) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 107761535320076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 122058407919676) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954577) (lf 1008916280780783688) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862567473) (lf 1153006175593095194) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 9445777878926756741134) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 792713258540826760) (lf 3342663) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1523886) (lf 109960827043884) (lf 1523886) (lf 1523886)) (node (lf 44535120437257) (lf 17181892736) (lf 44535120437257) (lf 44535120437257)) (node (lf 1024045) (lf 8560009910810986151962) (lf 1024045) (lf 1024045))) (node (node (lf 88520954929301) (lf 107212585435160) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 963856087935975452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 140746616209416) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 120957017227296) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 878300894658461736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 1112467182681440268) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 9445732841830971326476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634747966) (lf 1044942872669454404) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110511187370117) (lf 3162395) (lf 110511187370117) (lf 110511187370117)) (node (lf 8265006124671490523280) (lf 1026943873429831776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197695649) (lf 990888681219186736) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 87970862596116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 1144016569598197818) (lf 11879702695) (lf 11879702695)) (node (lf 876623) (lf 7231763262812585050120) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 8117450182627737239578) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85231410240267290920763402) (lf 126456924602470) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 9150620974244193681436) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 7231790286609372577804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 8560172052492199690288) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 109964249595948) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 1112516660705427468) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 6936669404126758780942) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 999907975236288582) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1409359877) (lf 141304358772929) (lf 1044957166320730192) (lf 1409359877)) (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671898730676) (lf 1112496870032703508) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976316379168) (lf 103363622961166) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 918820095555379332) (lf 3375413) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515783) (lf 711654512695427100) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 990899682174271556) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 9445615752638705991700) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136348821) (lf 3539303) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 6376005711) (lf 792708306576998408) (lf 6376005711) (lf 6376005711)) (node (lf 8657707057) (lf 8781641055673546145818) (lf 8657707057) (lf 8657707057))) (node (node (lf 51129237069845) (lf 107212853051420) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 1008923970718318636) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 8560009903114404757516) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 8781650074967428808752) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 9445732885811436437596) (lf 1006706695)) (node (lf 53330676293657) (lf 1144021520219095098) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 891811142845382682) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 1044913185855504398) (lf 6778806341) (lf 6778806341))) (node (node (lf 79724190736521) (lf 3408193) (lf 79724190736521) (lf 79724190736521)) (node (lf 128104447402121) (lf 837756401773658142) (lf 128104447402121) (lf 128104447402121)) (node (lf 7896134315035445444742) (lf 1466448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007723) (lf 8560280123490093989908) (lf 1007723) (lf 1007723))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 105564995960976) (lf 7895918118056491204636) (lf 105564995960976) (lf 105564995960976)) (node (lf 1513262256791076936) (lf 8781541966586139164680) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056371) (lf 8781496943784004911136) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638235) (lf 107212987269150) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 9445624755439914237964) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224768189) (lf 8560280145480326545468) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863938201) (lf 1135017070347386952) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288176160) (lf 12013797408) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407277777063) (lf 6936669407425293664276) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 15704998062) (lf 136349106503724) (lf 15704998062) (lf 15704998062)) (node (lf 12101532530700077023240) (lf 1071977669606621276) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960551) (lf 96767358402586) (lf 7449960551) (lf 7449960551))) (node (node (lf 101715631349909) (lf 107212988088350) (lf 101715631349909) (lf 101715631349909)) (node (lf 16443187381) (lf 7379481341585722294300) (lf 16443187381) (lf 16443187381)) (node (lf 117112149942421) (lf 8781650052977196253192) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 8560280130087163756576) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 954870334661230632) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 1112473779751305228) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 6493920524759159963662) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985951) (lf 127556503011396) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 110512261243017) (lf 3440927) (lf 110512261243017) (lf 110512261243017)) (node (lf 15369412741) (lf 1035953271707844708) (lf 15369412741) (lf 15369412741)) (node (lf 9445602264933595545760) (lf 1112519961656279088) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274569) (lf 7231916391796985692180) (lf 7047274569) (lf 7047274569))) (node (node (lf 46732801187861) (lf 3195229) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 1008922874427998292) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695949) (lf 9445372551661757775880) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 891797393983979546) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590957989897410068490) (lf 702645109250031640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 864777994169057310) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 8559955859918876213260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 8560181059691454447664) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 125357412614188) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570745373) (lf 1112477078420455438) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194654) (lf 9445426598155821203470) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 120959567364166) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p33096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fde8068ffb0a563fda806c5210a3e40328eac209231d474e00b8512a3a3051c09151cf877e0b728e6c5a3031545de3129176a3971f8437d51c9933609544d350c98a2a43228e3c033014947162488746a3870b9c8cf51c18b2e469a8dfc1c301d20482895c1bd2256027a8dec3b308f546ee1d8847ca257140c0c444f989f213d489551b982ba020a8dbc00f031946d628882dea367153c2dd51b180660a028d7c5a3031d215645d8854a35b0c448c94885924622128d5c93f11fd46a636286faa34f1b1428951a38b2e1f848d151a58b2e468e3108600a3430c448cfc6c505b146763b287cca33706c42dc51998916145c01a864d094d465e07487d2a32b013406280b6a3271b1416f519181d2463e2d18188a31b075c04f518b803a025a8c4c77d0ef218128c3c50309fe46163be87790bf5460e32e86f8a3030b1c043517f81920c1c05c5165842245928bec01d00d145ee1e5818aa2f3048c20a812690f7248c43d51778fc218023e2c02f010d1efe3df87c50e8d45d602984e3098145ce32e86f4a2e30bf416c516f88d611dc1c8516d86a200628b5d15520c945a681486171eb1459e32e84e10981459618880bca2c70c4405c489d921e22728b0c2110bf9457e47689070a7e13d42db511f804a447a8aec4c9200d456e01c85150ac612928acc08d0046069c04a5157810a020c1db8168a2ab082c1078390a2a70a3c8254921921e24828a8c03b0951180e1db816c8bff180c28485fea29f142c28885fca29b04f42c048a78ef2112445347e98ef21fa28a5c7990ee21fc437587d6a2930d3408a83ad06d1451e033885790ae24f442151458c46175a472c8e509f9450e46488e8a283009489fc097227b14fc89dc855117623b289cc44308f915ce3bb8572908f24b442347958eee1e52881c12902d1252e881894aa1131ddc84450e1a1c20d5a89bc3bb21110f0e1a38173078544d61a383c2a2670dec1bb8220a26322f4897c94d129544b62c981fd02f144ae0708178a253447404b512790b2232649f88c8a24b21dc425511fa23e02522b9c6ad0ae5448e0a091218a86160a88fc499223b215445d88cea2372354496885aa233242449e88e6a22f03f41ab48af929a22ba88ac1a31cc13dfe7c48f7f09923dda889c2990cd944460ca8e6aa21f089c1ab50dd8eee0ee486e510d8eee1aa43c750f38ede0e6c879510b823a174a884c76f0e9e41b43c388f1a20623c2841c2ab06e6420c44650af84020dcc857887e914b06dc6c6483f907e22921abc34506ad3b3e0cf8ecea20f43f40a95105869a105c1d4876706d1440e4a6892ea1f70e943b790fa912324a4448510181fe16c40b98e66a1ff2304499c935126543f641e8938a1f70ac43c390f9912224a449b50f7869a0ea41b450f5874a1dbc1a2875121e71e1c1aa8227914224c2111c223070e089a878c19f1b0143be121884d21db24fc4414e5f9cbe068c74948c3907e230a48ec443090523de47b8929123943ae3bb875d21c60de43c750e98eee1d841d7878ea1cf21b40a850e5a19e21b2437c8a110dd438e31b866ca1c322fc450c9451141229e3d587e8854b0e5c1a282a5210a0d62420c841114e0dca447c935111d24664a68918a1bf05441b9908310d943763ad878e924f24a44934e5b835e396a86dc73f072121c61d182b102aa22444948870a1b31e8c3a350d786020e4286ac4c9179121ce0d181951cf120f641e8872a1a70d3c3bc87ab0e8d0f061a383c0a1a324644a6888ca19f25344784b358f461f9a594cb290daa2cd2434c92310d143362a1856e8fa716740c447cf8fa61cb43e750cb8efa04e42a18580a14b1d943e844858eee42920b7c72d0e7a15b20b3c16f06f6059a240c48506ee1202864c1d30ac6174a863c209218b03a40c450c3806a027a860c7690ca142fe40f84430fd142f61db82d4a177073c85cc031013d42de1d9825102d911d623a8469072142d601980a0919724b446550b38a3200c40ee809ea1630ed43ca5063806a418a857c9351151130624684c08e6300d428b80a08ae70ee43ca456b8ad61cc42b950ad8e5a1cf42b4489b9252226a855c2990cdd42a61dc8792a14f04742b750a587761e4a851c29d0c6e19aa850c1410bf2113c2c0873d0fd1427e05b80b9010a020c0a0844b076e41a284ec1910bb1426e17e86f8a133121c3208021093520e604b884f1072232c24d5097875211fa84ac8512127248c481509182ba04821e4c3c9040e061a847c2ed210d42362d18512a1171ee436d4097811a025a844c75b0f21421e04780ac92570b4404248f38766120a394c5770e5223cc4a2892a91a324f4468508586e6227c841c94d114d42062669006a0ff0b0c042507d8296090a83dc04b015941e616580848227113c3d18112a0ef212c83ac93d10ad41ce0ad839090ef24f443b507190f224fc42c4915922e2452837c429068e0f6c1e0506d8a8215da089c7790bee205c3f441098212044c00c506b8a6e1bf2834c77b05320e42833c4490f560f52832c53b017909f613e8018a0c7145c2535061876609740b4505f8766099c0b6505d8ef21bcc82dc29d0ce1416633a868b1731415e14c866aa0ab0e541a283ed06a9414e09c8580a0a30b3c15e8390a09f016c262504d872a0f6422e504b8c66195a3c0c76f0f012cb61ca839f16592e9e3b78773174d) (ReplayFast.packedGroup 6 0x456a93cc6c5230714cc8c15277807e02aa93ac2e3231549ce18380ba82bf055c0af8390a4e314cc25f526f8c8a196632c863aa4830324183853b0175485e01f9086a2c714d402c9162a3f714d402c80bca3c703a409151a3872245de32f82a0a2cf0b2c043515384f20dca896c2ed20f5447e0fe893521e7001405550a78cba1302166c05911c50aee15d82cd0721427e29a8059016d41b601f884b20ea421a826c053091a496a825c2fb0179403600e92409fef013484f494d811a447a41cc0251071251624391fa92871d44879493f8a76485a49ec53722ed24d6048912c925b1dcc8a94873833621ca494c76d214d245e3b9904a8caf1dcc32b4499890e126224ec4870939125e24384968937121c24d45778eea15da487c77520d91e163b787848f131dbc3c447838ede1e0a3c3c76f0f0d15e63ba85788fb31dc43ec47db8ee21f6a3ebc7710fad12de24484b6878b0d1c1e2417f812205fa0bbc09102ed05f6048817c82f702440bd44b1891212c225ac489096905e60488178815f023c0574355868a0d521acc34506b102a604780a88163023c05840ab811e02aa259c48909652426214904c812b023404a4099811a0262477c8ef1fed23e629d91e291df147480648e38a66459a462c537234520de4628836916b231445a4895918a225243ac8c510e9222649a8888917724d4477483b917620ea45cc8bb117121f645d887c90d722ec435486191762182454c93f1151002e49f800a91c3245c47c4279925209e246ec92911b9237e4a28942916325144584897929a225a45bc90f116d235649688d4911724f44454835927a20d2455c93d121113f647184fc9153238427e488b91be13f21b9c8ab06e52226454837284f3222413c4837911609e2005c837001520ee41d800a906b20d4005507b8a52023c83d5151805e129a89bc777226d452e21c914aa2271dec889514d8a96453259ac779166944361dc910ca1d7122c8a850e38d3643aa85fc77b21c542c63bc90bea1431de485050ab8eee42c2854c7772151428e3bd90a2a1331dec855505b89b24262262c48d098912f624684bca09f12348274b2d87422cb23f6c7790fd91f9e3bc87e68a9b123c2a647938eee1e4a3c7c7770f1d129624584a48fd71de43f540f386a203ca3c8c7770f210da61a683688cdb1dec33650558ef6416a338c77b0ce119a63bd86688eaf1d5c82a50578ef6415a335c77b0cd519be3bd866e8987123426144bf891a12fa31dc4910c75128e24584a28957122c25544a9891612a2253c48b094d414e3be90528aff1df42bf45878efa161a2c0c77d0b0116163be8584a4c3122c93043138a760c4a8adc48b22b5418e2459062a4db032417d82050176248e28582d8921b248c486526b8722057c1ae8120a4d32324422526785021dac87b52658c7a498e1628284a4c300ec28a85610c9e12aa92fc5330a2540862cd9020a4bb18f4142525b805a006292cc4ff0a12174a17fc2ff072124964878924a4af190c3248746a4ab0bec16b82d90a161b241ea80baa2c314e42cb862322c1494e23c82d109ce0d04044808502c60be4921523d82ba48f2928c4732485493e01b8284815b012c0478489108a2164469806700d202ac05684b3025e10dc1469240a49b1ea416e524b811e211442c80670156051c0f6826ea487013c921524988ce0c141a05247819e14640eb80a2a48b00b41618284a477032c91d524380a20e4291ed23d024546360678519231949068be80670746420a91fc373115224d444c82f4a47b004c04050d1a1a20aaa91dc51903ae00a404f48499176212291cc1c10fa5022e16880898112003404552378d8a45c291ac7b90b7148ce022917ca4630b241c8431380ae0c4c05c522f87520ecc090522d842a0e42810c5990e8d3fde7fb85250a4e4082169c2d3072147fe91681ad23fd48b66cc81a11da122b61b988c5115921e649f8878a45748ac0d281b11da148ae7a781971e1148a61d8847aa44f1b1c16f50ed848e23fe87688fea44b1adc35a86370ce1488e3c58832a44318f4329921f89d61aca90ed21d1b2a36140cc8db2a43b48740ca81af1dd9487679c81a31d99486e422884d927e21327d6c48b0076129a7d3cfa70f663eb290cc6fb05be419e1a790669207240c49188cc9e370b9c8c94d8f9e36374c0d28d8e9e3706840dc8f1a861b0c341c852178fc60c5437d52118882484411443d5869e111c1ea4d819b0206b40cb81b11b19485618890649b0348540dc81a51b0148566ce81a11da9186630c85b8a4270d3c1ea521186f611ea907c7b50f7239422c1c77d0b0548363a391dd0922144a905c6c90e8d482622b8402923724d448d52078a861d1a902c78d0721480e3f091a8a40300c40e180e9025147fe0cb8d88a3fb47ac3a351fb804a190441c51f9a35623a28fbc219232147c61af874690cb14548f8406d927e2192035c06d000201aa8fac38708f547ce800852d1c6547c624591f10ba142de09a90b6a3e315842ad91dea2471df489151ef9226236e49a88da90cf24b443351ed9266244a47ac93511e947ae24886c70a2547a636491e4a3cf124400c51e58d8e1d1a8f1c311235145162cb9144a3c3013401480bf0109221e45d8886a3bf477428951218efa44828eec6c30d821d1a8edc455048947668b783910f1a20ca8ebc3a908f5)) (q (ReplayFast.packedGroup 6 0x14c85353fb899214fa9fcc48b0a2a144a9fbc51903ae174a9fac48709ae20e29f9c7a3102e1f2a9f8c7510f0d4fbe21e9212a7db099420a847ea7d71e643eb53e98e9e054487e8784a7cf106c8a453c98e9e1fe49e48784a7cb04b49f1c0fd02a14f860c083d4a7bf1e8c3f4538b811e07f42c9938b01554cee427884d11964cec24d53dd8b2e14dc28953db80761934931526d80020252835c7e120d549569369254a7b314442ce859b05b20b7417c9212a7af113c3f6491b923623d432b87270aed4cee022884511a6019c03484b507464cea9eac8470c65163e022858b0b1d228e44888a2a6cf4d9c86253d383824f462ce85d2a79f0b9c83d53cd8a22174a9e5c783279343fc22e53c78c424b2a98cc03103ba02922b3c01f2631157e2b3855ea78b168c9e1c1c321894f0601a864d058a12ac141811f01494efe9dd913b274d4ef62ba92caa77700749dcc1af01294e969d2853ea59714dc96553b7a582210a863c1bb218d4ed63bb86b08423084413953b388f20d0a9d8d2c111cd4ebe30b81ef0a464eac29f53ad90c223b29d5c8e720ea49da9d4c1ef01554e9e30b853ea74b2124476539f8a3a4e7a9d1c045250b007494253a191aa23aa9cfc045012a212c42788d1108e12d43409232a73b1644454539b81924904183915508e60b0419c53998046025a8c0c16123014e5e31085d6a72b14b40fb80aea6ef12349bb53938a6213029c8d07523a14e3e2d18228a71b033495a538b90c223929c4c0210a52133493b9127a24e126a9c3c4e123314e163d49212a70700640878288a7030a8c19e537f909201a29b0c50505b116862d09360a3a3012c29480aa8c67008424c91d100cd163e2c7858d004213342598067025e18ca8e8c54f23a118ce24c849b096612d42a986330e514df63f086f4a6f713c48ad53798bde15d425f53778a66477a7fbc53500a613047fb84bea6a700a49a9508f8a5e423a9bac5190396027a9b9c39b0f054dbe9b78102a6e3175c2e987650f4a1d1a9b7c00500cd4db607092f4a6d71eac22487e6a4d300fc013931924d24ba29b4c59d04524d9e223818ca5d3009c974536583ee18349985273818649ca968c045003e134c91692d126314d8e4308906a6c31b2428944f9807e13e29afc01f007e4c64422884310f241d427c535d83de49da9add32f015d4d6628b91c6a6af19341435355806a145c9a9c0cd01410b4e15f82d2a6a321348ac52b38b224bd4306887725654d3e295888a85ff02dc17f80b8a69b15343a3534b875a0da29a4c86b120d4d1e24a8a48861b07b41df817686130c24186421d843a087c1c842ff88960bfa9a2c54b0b054b5e30692d6a687071c074818ca68304a410a9320a67f21144269280a67b03ac2bd854ca5eb07c42c98178a50b069c97a9318a45b149c9424217842e48b299dc28f21a224b299bc083266e021a99cc59103de454c0bc533785a2036299ac16124854cce2a7894c915b053c45688fa9137226c17a5331a652090c997c88510b9478e0e391e2a65b00b4041808705860362995c05d07214ca6296932889f307bc27c80aaa65307dc0555327809614a40f78195264b02ac83b8094a647138c01c8563024604a409a9321875a05b298fc03f00cd4c76012864126374c2404a53198296019a98bc4b5223602aa846c6c52119429e29990a6a62b00a4065809ea23b447494a53138ec24be2988d30720f5022e068808aa59f00b4967530f8a5a07f4057530d81d20062985c1210eda048a8cac2110a7246528bfc53b22fd4c2688e849aa60f21644268096a60b03840cd8934a60712d417386530df14c0642a88e4a5ff14b490b52fd854601a2977c52d25dd4bee32d863aa5f30ebc3c85051a49e0da2095c4b5223641ea092c12b001e0492105c0c924820c1c189820f04164554828847306814bde10292a6a5e34bc404a52f5a4360252979c1b50aaa2532978c84f108e019a977c1fd01554bb683b907aa59b00bc96652eb85760202974c55509314b9e42c884d01314b961d58368a5c720cc41887a30fd94b8622487ab0fd94b7e31b866aa5bb02dc02a8390a5b7150c2c052ad8a5e4ab296cc87b09f920ee2438045099a20ec4678498a5af162c2db507382c641ca96ac85501294b4e2229212a5a3234442152cf85960202966c4e300a6020a955c93d0fc24aaa965c7e10bf54b26070819f02f14b1e3d683d4a58b0e44961c13b027e0062960d0750155454e43d885d015518fe31f91528da31b442dd52bf8cba12f295ec8c70b22222a846c53721194aee029801882fb0b7416c82e7077e421c838817ca57349a424d52b7828e040a95ac03301394ace47e85b6a563033c39852afa4860202861c51721854ab601f908ea557144437a427588f2034413a52a98d121a2c03452a783764312952c73d0b0522fe06882d1068122c645888be896f1bfc2ff86530aea12da951c2e705b14a862c8817a8abf157c3a34955916a255294fc03909554a7627d85b8a53706ec8f152998c8e193c3a352978b4624f294ac55509394a4e3f0882ea523056c15d526b806e49aa947c02f00a6138c042528990ee16449448178a51b22244a7528b90ee16440be92898012222a943c59101c205f2942c65509694a0e01682c3010149462339250a503007404a527f806e006293ec5150072158c255527b89c2) (ReplayFast.packedGroup 6 0x43400c4b3b8a1a00b4028801895f74a64575c03b09552b9ea318b930cfa2e42554c03f276e01a2332c34f069a52022e2c7c3244517060ec84228943058c7f984d71f8d058e26684d11fa1017e288914709421f0c02f926f2911017e25087c70f8648642e28163228e017ca24859b0b3a144428485c11676099c23b846b10324fbca2f86f50df6408433286370cc651d40af90bd09da0da45c78afb15522b9c575834507c6250a59dd44909421f1c59e9219217e17142cc859d04e6496ca3780d68b83512425087c70f862cf490c90bf0b8a17048a3916f16752cf62ce8597258e51b48c9831116792cee59d8272a2df45bc2504b3b8b321674284925b01ae0c4405e94710a064084a47829f0cc62cea92dc15d02b601bc079925aa4331674288850905fa48628b7c7c7288d42fe25085c528cd2cee59d90bea2d704c48844b3d826a08aa416c021257251a2250c05f09421bce23888328943512402f947d0b3a166c41688330a1209448d6846b0b2e521c86585c302c6451c2cc919305ce0c2c379945f28ea45bc0af904f0ade13ac3b486af1679058e02f9449291617040b183b31065058ea45948d09420034a48805f0b8251f42b185610b86058c8a394490b361674288816b07160e3c09a90210c761bcc8c9916b105a035c2388272a91b522c2b185c102c6017ca24883308ee52340b55491a91617042e1805f2892430c1338832a91f167428885092326419c37f548d8a1a04ce09b81330031522e8a385990b36140c01d84ab28be4a62a44d45f2041058ea2485990b3a140c0ae815b005e03cc0b184a500e6496aa43c05f2892175412e883282c716742cc944902ba056c079802f02c6451c02f85c1105214343bc87e328ff490c00c546989ae008403351478a220d3c16e4f6d804a025a5e9c523210d24fe2918157807e451c843407180e2135426d8bc680e32f4c26b8ca480bf51242cc859d0b2e14342848777077651fc03881d302ba055c3c990531eda175408d810d023a0064a34893f00be4afc854946b8d4e0a1a49fc511062224fc8c9834f072151a628885090cbe0c2c37c4f6d8eee14442848823102a23e437d86f506160bf418794850cba08ac7b6946b04e534be69794691a615216185830f0721520e0ec87c70ba952060ec84710f8e1082038d47f28920eec3bb85990a221e4c03881d908e21f1c41785d50ade196481090d3069a108232cc6430cb101c6a3f944907761e4c3bb859d0a221424038869b0dea419c16e407186d2144432c902106a20e0c038816aa8ff51241dd878b0ec21d74a40851128fd51d6185830f20e501c692d807128e952063e1875f0baa07649ec525b8a1a496a88fc87720ea14b488f547f85b20a24141830b005a0b52416d06727de20b2a3ec479106551ee26a8e46a8f30e9c07e93e8a8935124a22531b804a4c6aa3bc13d003151d60168286a89316742cd944903b2171483393ef105d5126a379448a8e7198c26254718a2214243bd87790dfd51be188851105b15126a24859d0b2e1434a37947328de51242ce85970a1a51b4a385473888e51c6961822aa8df1674a248511246e0b74963847104ee519ca3740a9807e02a2a37c02d01ad51b62259192a8d700ac01880d68163012c29480b0a8d313642698fc49a5f135426784db1a5d519e28191c6a897009c24c4b3983fa2ce25c7d44b171d4dce3a89372907f20fc4a45465915e2502a31c6950d022eea5ccc67f0d261a5c5cc5461804a44a424c545f8a221424a2ec77b0ef21bd2a2dc4cf09963f42a2cc03f00d1515e0d08098a8ab016c2604f7f806e048241cc48710713db6286838300be45b2740c4d11aa52cee59d8e8109a6350a740cff31677133c26d8d3c96732d0c59c83e516752cf62ce85971d025154a2b871b1c323dfc7ce8f6d1d1207f40ce8b3ca8af3ecc71f8eaf203e03840ce930ea8ab3b9438d8f0aa8a741d483d4e818b3a514c74087130e2a384aa29c7130e2a3b72740c59728aa514c38987151d0151563898fb2a8a703840ce930f0e261c547c3530fa61e24d683889348de71bcc414545189aa133c7e3544f997e1c6c63950bf898e42fc80a9003094613247ef544d997e32dc2648c9aa8971a4c34b8689172d5126138847104e2511e2ce859b27de511628882dc971f2e3c345869517712e3e5c98687171d4b0601f92c11095510e0f685fca88300a40658082a87f5084264943d91d22324974543b8b2216e2a1cc2dd05b211141858390a86f225c44645db809612d22eac5d50a06176a9afc19326bd50d601293b8a867424c2de543191fa16e2a17c04b09653fde01784e31fed4bae83992eaa85b4a1c08283e50b7550ae3dc85baa59316449645429920616ea45cc8b9120d509e43e8906a84b126448185b6a847007401f9217015645f40338437025a0c6c146900ca84313249d352eb81a24baaa0fc505283b0f2c16e541b804606d404a5419808a12caa0bc0250129218e24380250aaa06d404a884b109e214444588cb21261b4424e44f98296064c070810310c641d443b84f8a82b03a4a09c3cb031950463968790a1531ab4854540f8e9a1e02a06c4c9099a350aa05c29d0cd550263d190b18be642c2a03c12d046a05523d3c7a50f4e144aa02c24f016a08a2a01c4390fad500633b8916a7ff0034144420f862a083c05d53fd89ca))) (q (q (ReplayFast.packedGroup 6 0x4f0628b93c0a5e7112ca025295890e4bca41bc349106d09e61a482789287009c94a4345868a250a4aac44112a952be01694aea9df0304a77558b819e52ca2edc5290bb5541e21a9506a8e714cca3946598d8e1962a41c62729054fc61cd93f0841f14ec10752738a7649ca94bc209252d4a1e0cf9286925b19ec49641e18a320782a7ec41529f9521e01a9486a8df145ca3755898d8e18ea9f3c76727cd448609c9120a4df1b04937514d8efa4532886c75d2219561e068958588da0d0a828d05105052cc62ce8b30a45b132c9165583a286126aac0d3130d6155fe09a8228aafb081c8bd557b887e0c5aabcc2cb011155de2c585eea23344642f85575a82a0f2ca225567806e559aab9c76b0ca155c6015815d253555be246930caadb008c04a556b8c6e1a7c82b55698c46174a88ec025223a506aab3c3612a5a057c7bf5565890e2532ab1c34b068a052c0805197838e465a8a8c4e322a144de4109136aac30114a34543da87a4e9aaafc51d09a25252aaec59d039a17621e4c1bf07914a46aae808325220212aaec051009e41cc15d8088aab30824aac555b878e0be416b55598b4606fc0c451b9805646e2aabc15d250541fe016907eaaab0eec3c8492b805e139c495523d805648f2aa9c6cb1115554629884beaa9f062428480b6a49700fc925554d80ce10dc146812d2019552e0858018aa93147c304853eaa6f147ca9b5547807e4ca2aa2c58b0b714dfe1718944a38b123c8e242a989b20aa49bf905aa633146498c536d83264db28afc1c301d218ca435c61709ae00842aa814b0356457c424886b26dd477e8e1907a8b7f122c2ad85bf23bd4e061739380a1371b1484d55438912162c292888aaa831be437b844f0d861fa62fb87e8a18f168c863553f8b1616eaa9ec02f09c612929d5c52327564e9aa9dc8c7119e41d44249087064601a29e8c35303220402963c51927a106160c292c6aa734ba40a855378c2214faa17c4cd285d52de0fb852d0c1a162ca5b55358a464e9aa99c52d01554dfe9bf88cea69f162c9a75531899e48b2a8bc4d324594cc60fb933092ab0944a3146fd886a1e7c1e089550fad1bde37e850b0ded089ea8b822726e554be0748186aa5b1234a95c05d00313cee09c81689d9b3b340fe8f3aa43b1e6c3dd4d819b024872a94c5e52915549e3b6811d269554963a6868f2a470e943c15521874e2e4aa8fc3a50d2a1e22a8ec12f02a14f2e1ce86950ea2203c9e550a98ebe42a2a8dc74b0d2a1e0aa8cc75506ad545e3a88354aa2b208c1da9088a9131d44a4455138f321f62a88c52325834b04940550f917a543689787d6aa17237c49855098f8e175aa83c79f0fb14cfe00e803f267e01a2a80c7612a015416220847eaa070ebc1b45501875e1e4aa7fc529260553f63b6811f21ed53eea7d8ed303463d5aa7dc195035e3c42a7cc1a1035a3b4a73bd4f9032a066c73b54f99cca069c76954f7911e0aaa6c5c19f1b1553d6246848f289153ce4b98018a9e320548445139876a207489c54ef840a06f4895809f002613fc05b54ed8ebe1212109c7e504261802a5bd4b70bdd53ae1db8390a9d306bc04c54e7805a0d6c1638280a9cb00a406594b283c307848e354e383960292150c6610541504e2ce9412a9c31f243a3517b8b3a07348bd54df87220c241e382d6a9bb419c2ff54db83da02a2a0ac1c5282953661b080370501535e02c8018a9ab175c2e985130f921f042ae91c4a9a70d6c1648280a9a3070c85c50bf8a5a42fa8e0c48d238141f60d5907ca99f14d402c909f097e07b42ba85eea30300b48c054cd80a60212a65c3d105ad532628282dca3f347e42dc54c78a1e0062023c04703e602aaa62c76122914ede9db8066a98703a495385a50fa653069858569024552fe0068284a97b149ca4a54bb80a61302a5cc6370cd152de4888861015552d6426941a840703b41018188a967075404e54b180b2429aa57c2b70501425684a8098a95b0b0c0688342a95700bc25454a9875a04740b554a788761f6aa52c1f71551528e0fa927685b70f2c16d51d38b4e0f3c8e954978a52525a981c04b20ea234498190869247030c17d94a30142003449180b8a9470bec9b054a18b2206640bc549f836218342c59234a93b008426b8498a937009424c549989ce45429bcc58b115641d4306932903ee00f49bc549791a241d4025942f015615d4a215495808a12d2a49c2e3012d52460d792d58b724b54483548f8b4615ec078854ca91b449404a4fad89c23eb29f1c39927c5522e098890ea9130e6c3c2532b803a4e9202dc05b2655521e28b84a4a7a3072c9e8548180f20edc0b2547da23e212aa3ac26700f6059a8ddc337237551c60d0911ea8df00d425553a5807e148c92fd3a500cd44f602284cd00cd2d8e1558b2ba1f21e1a2acc5410ab12c865b18b2101f62caa5d4d13d01292cae07c8ba896432cac5904b31891a497a595cb2b01fe2cc2a36c195282d519e02c8535097d4afe29992bea8c70ecc23f54498272160aa23c38706ee05b29c9c33305ad474e8e9818ca4b7135c29f5223801a0a1a1acc22706b148660f78176a2df00dc1434b678a5250ba5b1cb2116c603f45b351478a4614fa85fc1fd24ed42f628a84a297271d3c3c24b918b921d943e547eb8bee113c3f54b3d8a320784052411b8b064e4c2c0410d8236) (ReplayFast.packedGroup 6 0x433424c8597228a231c27f907529b617f2b3bd237269a0b9416284791c7659dc94087051c4a1f1ca6c85c11bde0f2c0cd8dfcacef009442788cb09321c142a794831c494d369a684d71c7659d6b3a84932cde12823f1c5330cba429c35a945500ba1e341c883050fc61bdab3ac025012e212c83a8479058a3fee26b9672996707b4054c2e7015132be01f884f108e212c83a8caf19663fec29780ab242e04b421b82ef2019334629187050156485c667812d086e0a34668900cace7405c29792172ce30b9c19d533b804a4cea9a6d4610a9e520c41c863d0c4e11e42e282c5269a1adc3c688390c7a009404b884f108e27dcadc82832b7649fc1b4534d858a11e419d82c5107218f4141834d2b764ed4a30854f2906189c23c85c500c2124c27582f927b20bdc142803706d20dec3c691d90d621ef432d84b9269959be299865d213559b632986f0acd711e4b34c2c50685599e14d8018accb016425f46198f661862ae7cd5f20b6411a913c3612b9d482e16f92272415598e9fe9616acc30b2c1425633ac661602b2fc52b0bdd5976165802d09ca41340858086acb7065412155458c1a5512b2cc0e70251595e151965586a60a0aa15c5550b1650aa186d1fb061a0b5a8b1c0dd22c5594e0e985d4aca3133491940f781ee019a918d231050d592e3838715204952360ca948d2c95593e1a68126ac9b069c0ca8ead0432398ab25c19525e9592610c83d4ac8f1e244a587d6a677147499d56458c7a566ab21c1d90ba9590636482d8ac7f0814b16563d87520e42b1dc63d107141e60169078aa9f00cca5954efaa9e53bab1cc52b2b5d58de0758568ac6b473c943562da83a0f2c0df85110315509eb169427259158ce2a18122ac63073c95a562fa5d2240cb16554f801a003c0608205037a553ab16c5910aaa067c2db560f8b06181232acf991efa19547cd55618efa1de42ff42d385a641cc04448fb91f621d4a9c5165808a00840349419096a5584097960e8a7314e48b24b3590322cd2b15d52706d21d9c2ea5629891e151c00c5621887e11f2b0dd61b2c423e0ab13c6bb269d43b6306949f036243b2963c607258d58963b48568abf357e47545603ac06126ab11c14b1d5158868d095d6ac3f159c7545601890e23442c7888aa39f1ae48e745278d76149c4454729ac0201a22a9c5530aa21ca245cc8b9080d58762908f92ac371c6c8d09616ac331c147cd56178e0a3e4a868c02111d2232424d88eb108e239c4688045292a5584034814f925a0a3c0a790d0ac2b0b9c37b53bd8b124ef2a19d2e90aaa06aca1988ccac2712fc262865d09e5584633384c4ac1f243c47b892cac1b039ca6f560b838603a40228632ac1300ccaf853978b2e4e5ab03c65d098958168e385032785580e31e95feac030a8caffc033050903de07b8834abfb0244ad855fb8fa220aaafcd2e9202157960b095e4abef03b400c55f5a1f21e0aaf9c34d050d57c60ed809cabdf0d3439987430ca20a1a90ac04d242957b616382b7072157ae38d8da4abd307140c655e7826a0e42af2c35d1efd57060ac80e7028904ee09d95c0abc71c4c3828fa09f471c4c38b8fa2a2d318448b455d9805a0b1caec4e798a6a39e2aeec4932bb9538e2c894e2abc3135c6a955df899236f2aeec4a1281a34eaa71c1990b6d419628c94e2862b0c5410f9064a4630d4c08342b9857248c2aedc3cb05ad57661ae8280abaf1c1c80b45ef83e2164c2f755d58a32574e0e591c6a36f0f2c0e4941f288a46dc05252d783564b5aae8c0e90386048aae7c0e9038a3dfa96bc55525ad56be04895aea5bb168c96e55cd80660062ae5d3710a2557268a6904cab8f02fc01480a0ab8b13542649002ab8719443b58280ab83111c0c182249ff33fe426584d91a753fe67fc84cd1a91476e0e1952e91ff06c4306949f11fe476a598c51916614d0e2ce9342ab7f11641224ed5835a06cc73a40bb860602ec220833e9cb721cc72d81a7036a3b5272dc8731cb6399aadec27f003156ee0078284ab7300f497e94be96232c4433e8b1283d307ac96e81e89e730d840e88f38ab6f1234276896c9e7311b421342ff80ae0bfa73cc77b0efa01642624e719cf206e40da8e709cf33ce40d98e78859f11cc16783429cf73d7c0da8e7aab6b1dec26255b389d20212ac1d5832a6d56c628f95af8b26222aad6c2a300d556ae80a95a989b2350a080c14b0ace0014080522d808a48b21adc2c106b505ee2c981f102f5569e1a8834f031956968e28018ab471674a0a55a181d2071401b83610251567e16e92d305b156762868018ab3700dc1b08288ab3300441405597a91a05daacac53901790d6e1ad8282a5bb03a40c75155a2aa4b72ac9c62f0bad56463be81410721563e20f8181084d4ed63bd93b4aa0b0ea4a82558d8c7a49128a1c49b22865522ab1c13502d1546e1b08282a523034494854c38376530a9c5c52d27154f261d093c89077008441d533983324ce2986c03726194c8e991915aa5170244945528981224a229e5c32d2795529629694a4a8431474a10482d89ae20b29cfc01d273d4fa61d393e8a7cb0e649f252b383324aca955c5372555515e00f9562a85f14a4a1742278736089a109c62504255016400951a9d03133c74044f9803e13e25ccc2e528ad2b9e5cc8ae680bf189c02f5255819249529f6c3a927d9)) (q (ReplayFast.packedGroup 6 0x3344172966908de48dc3828e2499670b9c668893f0ce60c640128cb30e0a025c99d87171c7124fe66a8d4319aa0b9c71d893f2316212c83a92170a5e0bf480b493f8126083406a893f19aa0b94b34846f1f65335666a870505fa3552696c2e52cd211bc17e8d2c99ab0b9c17e870519a23922669c13502c933460128523224e41b404b4cb385ce32ca49fc93f1a860b14173820d004a055c71d8d472316212c83a92170a5e405c32e8cd12c4d055e16282e705fa38ec01281570c7a126c463907519a924fe6b282e705fa19cc18c802519661c1404b884b109e41d442387171cb2334c49f4cb3a24e32ca0abc20d004a0b947d9951b1c76405c29781572c4f588c7a64ea389923a8aafdc479117d57e639587350ef257ea19fc1b903423c22106c20d019257e492a846d067d33ee0dd8cfaabf30bec1064b63874a2d8aaf0c4c92009400680984c920015776a0684931a7b128469e4d51a026135c6a855858192561492a508188da0ce26abd0811aad400e80195dd099634f2aeecd53200713642669002ab5314b44455589919a21a408350278e021c0c81355818ed64d2aaabc2c501a200b4a66555380a6130aaa6c41105b952d632d9588a7b30b14a6c486390c6390295ed2bd25d14ede3848e24a493016c2be84c4a2df0ad417b8338a1af0344aab503b807e4eda812c1ed02ed084e91b8212a01b0b6416b8505082217626b2c7050e2e48dc6b24cd5a42e14bc80b4cd3807e45f4291921701560a3421b812d19a633548064cfb81d249aa106c20d246e33ec80c8705207533ee38b8cfa811705740454ffb86ba016a79cd2512959392e9358207232d356e92e849a9a8f462c90d931e99f71c0c80b4cd1907218f4ac0916e99671c5c7254bcd8e0a40da4a6d01509963fca20ec7770ef220c2106cd5b0419084e29794d91d7508366688bcd041a1074ad4821284e333ec13b4213841a2f34668841d0c82009424d88cf1092231c23c808d090e25342d4894505ca3ecc1388cb3246e084a659c0251a8d253620e8641004a126c467884908f225341728fb31966189c6a28d47a46e00fc97e95f8996711e4138c271246e1c046a542718c82009424d88cf1092231c83a803f00ce4c74034814703220a8c1388cb3067525364a2841dab56351c17284791f66253480d92951d5e0744acd83610c7a107498d83cb03463c2a4a6c479090e520c3e3854f1e7217044a68eaf0796066c7854d47ab56351a727d24921ad351e23c80251a92462c01f884b109e41d44238069054648dc812852f2ce2421a668d237179a33443808e4099f704d41394cd1841a38fc5e6cbcd0e26083491b8cd12bc21c4c23c967919cf1c146b04cd1841a2f3491b80250e260c64af08097109e211c42590750a461c146678d6119ce00fc90b80ab2a9a01a25e6c20d246e1c4c3f14bcb8e0a393a431c7e30c824fd47fd47e38e0a395225cd0110aaa3aa2109c6250c4e352c6a396271a89083623c94ad0972084c6688493219a2f345e587e3041a0b1423c82e50676218c7d9420d897233441098479058a189c2638cfb219a57745e68bcb0fc6352c29786bb0b8a0094249833b05ce0be417b8097041a214c425884f27b2248449290751196421c01e91d90f1a414431e869b0db6127426087b10a9e13fc2e851d990621ad43ea966c8fc7131c16287e32bb9218e17c82f70419084e23c94ad0425199671d84c91c65084e1628cd1011a084c17292370cca43346a28d4b2aa23ecc29788630b22162c6868d47041258b2866d2371a09084e25c84c7058a3344012808d090e48dc3328097109634145e68d451796352c35d852f11164d3c2c485911a8e343431290c70412340c88e863d0d6e1acc3c695dd0a6219842fe82130afa0e42682c7051aa919966688cfa89730b1466884790926341425c82e5295a0cec91b82f905ee08346968fb2841b189c2e281d90f8e520c33294d9106620bc211877725c247648668597228a08349dac4ff0bf934b63828d2c897312e46adc479295912e666894b51a0a48dc31384790b8a0b140128839012e518431e88530a9e4ed4492948327b20a1419d8283006e0b9c17c82f7069a0da41bd878d23b220c435b86b10f7a1f5432987ed0972352c35d852f0de112e604b884b20ea41ec2918705015e34fc0f68531097217f2682c2c519a211e46ad82e5295a353c94a8d2b29b23412aa8cfb329b2340a6add4b519a211e4a568d5aa99b1394a664d5ba46e350c012808d090e148c04b883928c21c148a0884b1ab616acaa954b5a46e38ec23c8cd1295a3fea9a6d073255d3fee3828cfc99a34d34668955109ae11e4162967505ca3ecc91b84d720223feca6c8859296a3aa2aa8ccd109ae38ea668d237058a4d3423c955119a20b94b3c8fb32bf359cc01288591192126cb2295f899a3554401f82c50ce611e418c80252316212c4279075108e019c0348cd12ce559de32587670505554671d94db8e0a39229a6c4790926189c2e2934d05ca536c26384d71f661f1ca4186650b8220cc41784490f561ddc3c684a100b63ce491b90cd2aa21fb2a6dd34d29b659dab3cc03f004a449c173833b054601a436a92b8a9b70b9431384790b8a0094162833b05ce449c7d9923729b5449e0128523242e1b5489354db8c4e11e424981d90f8e520c2e0882f1e72153c22487ab0fda) (q (ReplayFast.packedGroup 6 0x4c6c0d38de50e0a37ba0abccf9041a055c7a8923716c1055e0ab80a9041a009491b92450c7a126c98d88c720ea0d6c73a8f53252a066c2978f4f1da23436aed8d0d22f50d6e01280a9248a18f424d88c720ea4c6c91b82c3041a148c38b87051ece0d6c49f8d0d83da0b9c0574157815208346ee9245252a18f4704815726350c16182839099f302a4673c2c329b1334689d943497ff591424d4bfd85f60cf2431c1cd2825101683d86e70bb50d6e91b8e7d252a066c7b0917b1db10bf684487910ebe17620c1c34d2c7905d617e919282af556c5fe8bff0322066c6f995db0796167417b818d001e03b4a698390815308340ab835b015234646a480250c82126c4678855263a50d48ac81ad032a060a054c40520b6233c4248855118e41d41ad8157041a00940498493263a25140c882e51f6605d48ac81950152218c7318b7b85f6576a431d4d906c20a8c15a82c100d6051c9138f7f18863104b0640a981aa56dc4318de51cc64c7caed822f0151218ea6c82a300d200f401f930d1bf105d61728fb320b6231c468820d004a121c62e8c5b246e3d4caad86bb245a3d1c0ba8e0505f634b429a91fb05b20ad416086c729be5644335904e82eb41d4046803f0a5e222c90b80ab05ce05d4aed8ed0880b0d6c0ab901486b7055c1ad8713246e339a1adccd102ae0d6c0128097109a23a442788cb108e4fd431e89450e0a083491b82d91eca0b5c5bd86c92a6e33e476495cf10c6566cb24840499a3055c1ad870505ce334491b82fb10c533e604b884d11d2212c83a85231a8e49dc657c235228d2f2e17e91a886b7055c1ad4b7b804a069c0a591592636213c31e884710ce01acb2b810086b70b941ad8bcb004a48dc16c86c705ae0d3c6868caf0c824c743848b7b2b0606440ca8d3b1f8247dc7784caf85ae0d3c16c86c7246e0b945e583190e0a3f0caed8d3b1d9232bc67c8f25034e0384807884b10ee0c3269dc493006e566c1b094d90c7a430432882b505824c6c39594df03225962686c713246e0b943f196790e0a1c5c7e1846f20912f2e10692370e262d863828f6486b708341738cd106b60b9c668923705f62f2c5b08c27a76e388a5e5c7e316f74c7438481a71d752d8617d923705ce3344acd836129b218f4198931b032206bc2138bcb0e0a1c5c3e38e5886b748dc17d8e0d0e12382a10ec2d9297e142c05e41839f6634346a295a31a05055e0c18d43004a055c69d821d107218f404b884f108e060c1ad82fb080b0b6428582fb2b7202f21adc35b058a009404b884f10ce211c42988b728c2153c41c863d041a0bec16c828505ae0a0c28285110d9200dc1df835316c23ecc9f081ad080a04043d887b90bb23aaa5b0c2c5127e2d821adc2c5004a025c4278867108e212c43b94610a9e20e431e82190bba07b417d82d9050a0b5c14185110d9200dc1df835307aa5934080840f1cc640349508eaa843b0b140c182e51f6634ec0ab835b246e08721adc2fb05b2536428582d7017a0d3c006803d00ae0154a699285184e537a10ec157030634ec1728fb3041a3cfc49f821d06b62d8616c95db29b2141428886c70d92556c16b822502760e3c0a08b61050618f498d8195034e398a5b0c34f090e0d8c20784110e8e564c2a68e5b26650d6e10f85dd05ca3ecc01282d929b21b2416b964d0fce4c6c04a863d0db2212c427828311a2211c4338353081e10440808b6116f63a8475886ef297908760c182e51f663cfc0ab8d3b041a39e402c82a1043a14d4aed955b05ae08940a09665209e1a7419d8409050508762ee94d905ae59341a7931b043a18f41ad4f3f85f6055a781c8d110953a96a0a851105b534ee0c18d3a9aab0bec8fd4d3b841a3d32696c2e51f660bec16b94d92bb647ec1df8e751da207b40cd80e12b2d060e86681831aaa34b491b8d3a9acb1e3410e4d3b858a009404b884f10ce211c18c86730e0a4cec9fa863d249e34ec7524d5583064fd431e8157092614d473c80591a5a0b1417d82a123f6355432e96130dee1ac40a0844f0bf242843c685810e8a0e426aad3f50c7a1c141628025012e213c4338847249e3aec69dc1a72caa0402696c705041a32ce91b8f5c8307055c339831905ca0b140c18cb305f61c1465791a105b23ec428582d729b2576c1df8ea51e0633e40d3928501c2212c01e8877204a02f2659c2c505ca19cc17d8705041a0c648d08f3f1e965364aed933b1cfa3b640cd92808307055c659923705f647ec3828059091a0b9469682d90d920b5c1ea821903063f0400c9537006e23a49a88e949a5b0bec38282c5004a5364aed8cf9109e232c36a849a99f34a048ac911099ab20849894cb382ae0b94106849305f61c1465991a11e7d32ce8fd81ed00b214d41628cb30cba0cecb0986f708de4282659d4d92bb60b5c73e8ed9077e03840cd8177224a4a02657c51d008a434499d925b25021b5411d882c927f11bc19d415782ae024c10680d5058a0cf20abc20d004a0b9c49f8cb302ae33e469d8d190a52012c8438859109a0b1404b915905ca55420abc2e70ce60c640128e3b02ae351c8c5884b20ea41ec17e8cae996724fc1738093041a03540128cb319aa35946968705012e212c83a907b246e34fa66ac70505fa33f2659c93f05ce024c10680d50ce60c640128cd119663354382809726760bf471b4cd585ce) (ReplayFast.packedGroup 6 0xd4c06f800501c201948f782a3043e412a020c0590a6a0a8427084c10ca6069c8ac884f10ce515c4288885108e212c4298925011a007c0a586730d761374942806b26de001c02180411116085435d8319048607b405e82e70de21dc45a742158e06069c15084e1018e059c591858900b214d4260865b0cc2599473c915910a6249435d86070b5608542be857b0f4a40740f28cc51e811e96303854f0a2a42f49fc85d10c921e944bfccbf0e8d0856381821489bb016429a82a109c2130433096651cf2069c8ac8851110a214c4928855011a052c24986bb0e0608542be82f30296346c30384dd018e059c8088cbf20323d0478381e50b2225fc4724f4188ea08647a080bd276e1e3417391d889bb177433985a909b9087e0f68219043e0904620959108a21e341de51ef9e1e08640c7936b0c01137626e91ef0c35085610a9012a1331934a0f4215a2b22144442884b10ee069c9b68214a1071834808421580b214d436e82f30a6a138402c84c10cc2181c65f90191e0e3b5410a904a9dab016429a8e7908ea3d043c692e310620c0c22791fa9b33136c7ef42a18e0a0a826b2c1ab1b712d766b28830969f091c121839d085a420a150cdc105420f567e8830d818e56ac05442f3848607b482542a1818e350c6e082a11a36031c1798ea9034e4564425887716f63c1c17d80e106190a860638d431f660a841728dc086bf0d7c325828285430b147d98b4f1a361b74063831905f60b6416b86c905e647ec15083d485e712846cc42a1869e19cc0538e7900b247ec15093e10432085c970839305e52d3e76a81a91af10bce5a38b4f16ba0a3421c82f3286e0aaa7a0c21707220c0c05e4d999b7602a47e24d1b9246031c0b18d1b02c636647a08163246136669ed8d989eb703a48cb81c72682478a7a0c7091eb5366638281631b323d04266815682c71c140b1501b83be17620b1c0c702c6350a752c4c91a65134e84c94b90509058e491816288030bec75241638e0a058c0638dc10802134c968937b05f63a94927801d011a122404a884b11a2149c9fd8f0b0b22406a9bdc4ad26f54b46a3f816289a737047d984d3035a007404a884b11a24fec80a44d3a7b610066e092d102c6031c01b82fb05ae0efc2008fb329b20b1426994ca880300740d682e5012a214c42588b711a24fec7eb82c505020cec1a98400a9973f5c9fd88d7109252f691982a329b151fe162864d2a3550368ad927d0c9a13c2968c9230e0a13340ab8dc09ff3153ca4341639246058a269c4ad1ff234c42698fd682c71c140b18dc0843b0eb4b1541638e0a058c10e80c70e02352210ec04502c61c14918821d1d5e134c9fd88d71092587a918c7011ea10876968901482c7031c0b1940d02ad058e38280c702c64f6c69841638e0a52f4a3f821d2462131c0b1941f80761454253421da83e069c0a5947f0e0a4564425884f10ce0874918c64d02c5087604684890a4e1aec263801d058a48c47e9934f0b223f54779821905f60872918c2c5007612a42a79230a8ff1c14a3f94bda7b63a5aa3fd3a3283f1c149ed8f40a82b13240ab54138f4e1d1a9fdc0452a2d4ede05e8333016d4e5e0638d42a70313449d15351899a4e8a99dc5552b124ba296cd3a31d514b2696c92c8a66b0e9415553338f7216f2946c45325194c760e190c2a607122c017916ca577164c0f88195011a14aca4680950012212c45595b10dc217c22c2c1390b092f7e5ef8bdd07214a560168b60929b57144a64db59b6a065c6cf526783363bb272fce5f034206e4733524f832a06bc7844cd199a2508286dc5b11d691f063e094e096af1cd486d4b3796b22cdc2f28b56a45b00fc2b3440188a210028fbd38f03194796161802d24ce491284dc653213546a61619586a2770b0415a8390a24f339c39b512585f2532a879c1ef21e65282888d3fd1ea5437e28e93faa1a3006414d83908b8316740ec83cb0b8206343e087c901e2479416e50cd8346447a860d24d2b3d41261d1803f242e02ac1469048a143165c0e99568a0b707c46fc504f804a025c42788cb09362134474884b11a241d4a30900d228d4126096843721bd409623c833aa01f07bca50500d880a23da7e1c5a328293f060ac92ae9ec308c411d903a9e9f536415194589e9700fca2c85232702421a7a3c7390ad13cfe42192329de307dc8e84737858600b45b09245050257643b586510e6e124439d86392b3e0b6407482f928fd346683a821282af055c68c4ed98056021499a80889da3123495d4eb1877605a272cc6532c2923de2ed8b6723a241ec149891711ee54a2711d3130f221d741434e0d87220c141a08e0b88861bea68ccd190151382622382289bbb1ef4417415782ae0b947d992371bb937ce4648d5a9bbb0b940ab8d458e0a3eea69dc5290a6e4c0a182c301060934b61a8964e9a3358ec9224d0d8e661e4267cc77b0eee1ad20abc0a9018e055a5b0c34d0501031e16180c717f90d6e40b8bca8427465c0f691d082af055c67c821282af33e40ab931d01520b0c0168673041a124c922828106c6194431c941d0e2639d40cd8ed082af33e40ab821386b602a41618025246e491431e849b2636231c0d38195035e41d45b082131cc634347554b61804a4c6c0d78195034e0644ac187170e0a3b2c7358ec51d821f1ca0f939686b702a491b92450c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f645fc8567060e210c468955f0e2e194c8358bfa82034e8c614407181ca31cc64d807117d2031c08390d502ad01c608080c70082041c0ab8bd5098e52c40384101869e01045d440e5924631ca00dcc7306fe0e0c2ee8101044a079400d80c324e6427c15090b301ca07c46298163187d0a8666f81631975039684f8247018e0dd41c18165152a052c150401b86fe0e0c2ee8225018e0d4462380e50b8a091c2f6848d00b2006c00c45c5869e1b82072c34f01c62fb48fd8307169d038e2c981f10c22147c00e92bb291a065400480e501c64a044258851109a21dc45595af110a23a40bd85ef0be21e84122953708521ff43eb84d1129e23d42bc41e583ca17145938cb68bdb18445ea92bb1781171649180c7069e058c5ae81630a3e0d3c26893bf1751091e0638bd502c62f220f2c0c7179e0e0c1bf85dd044a0794061891124e6427caa488e911d621e44238247054330bc0b18c20848f159c9b68045187d0796063838306ea05942d486110a3e0d3c1a681e50542220c474890b2a6e131c26886e903e22f7460b8e5b135e052c61c8247163a0f6458f42a187020dfc1ba8383109a21e45918bdf26da2f62080c61118e6031c30c85c50bda552447488eb11da21348d5806d108e221c1508b2317ea248c5ec81ab003e052c2b3907d02025514123804503da0fc43d88be70f4a2f8a5fac0c7179d0a8663986190b8a17b4aa488e9054246ac063949f16f62f12150cc730c3217142f6954911d246ac28f85dd277e2fd4a4f8c9716f60a8264bc0c300624c74af88c8297eb31cc30c85c50bda147c9df8b272a9223a4464834f069a52742a7920117db2f9c0b18ba98dc22fe2593c351091a016493f45ed818e0d442638b270bda134426b8cb7091a016400c8039006201c4a588041195117b659380c7069e17b45e4816316bb2f54370c307232517b6263858b0c22147c1a8848d28ce01642ba8019007200c45e380711782121ca1a94b1011a212c5ea88ab11161b842f64b2792462c9a488c0c3098e184428f84d109ae24443988c969223162c1a8848d00b2533c84f8019122207b401a888720fa3072593c4c7018e2c9c5e084d109b62f9c5fa94b1169f01045fc4b27818e131c30c86110a3e0d3c1a889af03d6061c0f68b23109621444558885179e13443744b23a2b24eec5e149af818e2f3c0d784c70c22147c94084d1109621444558885212655143d886e903da32dc3d2c34f069a427c8fd8335083d1ba6abb907d0aea519c6104619818e0d3c1a893430b3a0f3c0c781cb03da2fa461481910c22008c04a8851110a090c0a58bce8beb008c5d445c598e6031c2e285f517da030c30c8c2b038642e428195a68c332f4430885dd06ea0e0c07a814b02ca18ac54e45f5818e2f44308851f003a14fc474884d012a06b45bd8c908b8b031c5e884c709a2135c26d8cbb193e336c2468059296245b466f8035008116ae1a88ed08a57072c1e744dd809a4c0a23ac3d921c22422200c36b07810f560709338879f1674ad3430d86f20e1423f430389ae3662179cd3309aa354a020c70500810a865f88bed293e2f8a083c4d702ad01060208d1b1fe501060209396815303a41e795e8808301046e0406b83624cca020c041015201ac083801d060614d427096650d761c0c15085f51aa90a8600e83d5249e0254429892100b214d427084c10cb61984b32857b0afa123401c916d1cf20a8480c846f0f7e16aa150cfb305ca406402c853509c2130433096650afa12348b68e7908ea16ac3d886db0c7a12a425390a50a061f7c5ae860080d7010400e80a900721aec03582a100b255ba035c041003a02a418182150c5614d427096650aea01ac9278095109622ac809965f1e0d01ae2008fb3035a02542008fb30dba2144849870305e6123402c80390a6a138426086612cca45b40358ed48607123402c803922da14d473c80c722b6158c93e851509c23d6c181859727f218e499e90270b2e18842e887c328250c0e8ad84e10d760a86380808d1e16407c0ca8593291a14ac04a8009260102a602086bb018e02a41508fd100b214d473c8157061a131c8088cbf2cca13049dd81af0afa15ec330865b10a62144490909307aa3c1c2c88619203211d426e85ab0bea17cc8fd882b0606481226ec7b10f7e16ec7d984950b890f5610c8d548543023435d862b042a0f547ea8fd3277606bc425885105424d3c84989af293e07147d943d5811a1aec24381571aa240449dd934f109502a61ea80c709ba131c0548fd08b8b0b9436d45ab906620bc3c687e50721137626e80590a6a39e4b3284c10afa15ec330865b0e0632fc80c84750c4217143a387df1bb9137600e80c70b563c1c0ca809510961aec3748fd509ba3bca374c6bb02ae354426e8f068b570164246930c854321dc15084dd269e3c2226ec877054258e2179d01d293e408a150c48700124bd4779421f89c24262020c70500810856841901280830104083c7012029040e02c8535091659948a680df80760062035c1411aa901060638d431d5201046e040438ed61d1a020cd1b1fe60a840a581a722b2214444280410a56016429a86dd0e061ba417980c702ce016429a84e10982196c33096651cf245644288885109e219c42381a70296404c2bd8043209617e410c81e5164d010e30385970f4a007c0a581070206) (ReplayFast.packedGroup 6 0x171e0ef94d4896f14dc25b45bf8b8e16fa85dc1d12acd42be01b9382a13f14449b8509181c2067c98750838ece0a1a83ec0e926ce2f1a3e2c02f0c9a0b2c25482832a4e1f12835d379296e212c936504b8fba1bd2495c0d1125540d683a8bdca04f167401c8563232e4324129929aa047165c9fb48f7a0ea234447b4fd381d2070c2d181ed03113d6e291803f2762496a7a3c0cf2c613d062f28fb69e77012c3f0853702571bec37a82e70ca604aa76ac2e724f12f8e01f88d710922184034832317a5149e296808f20ea222c0039328862312242934001834614bc0f7928910964ee4000800326710866188821917c53b468638ee89d7f212c42788d11196176c33a849a9cf713248274c2980a641e244cc4e7233122264748c2911cd1c3601f917d0a46485c146801d00ce0e8c055812d086e222444c870d05e9052621b83a3051a05248574ddd8a3237560eb91c69b3f030cb0d4d998c2e007c0a58ce49aff0a8c46496029aab03ac94c4d51820e586a672c51d09a2497a397c7410e5e15b266fd45525b5336e88d8b66999323445b34cbb88160b7265bc027267532a600780130109328e07e8e98977f203c5df4bb18fea1ff43f88bb0977f20245df4c9fa05e3f8c2aa8ebc992f3dc47c685551d051d161c187450b01324619883b12c41322621793c898bf06ac9b240a98b4e02a2629c0e92645312e0d390ef22b1311e0de9314987f06dca154c3b9246586a07bc01f01ed30e6b0d80d6985f14dc37c4c2b83d24732614c87920ea43ca610c531182f014c260956b01092fd60128487011a16445fa4c1190b2234c2024bfb8ac642825fac88b10962ba25f8c16715292fb6312929297cf07248e34be3809a56525eec1ef23a12f6604c885310a22484849929d0db52f560e780cb21852f461da875d104e1e425e7c26b28c6120421f944700f60cf25e4c26b07663cea157c35511460aba5e3c56b01d257945e48bc7215a00b49218bcf023a0564af6828700321da48e24bcf8ad603a45e48bc7215a4c2cad24bc98e563d1a5e3c7450e6615a25e2c1a3187504de09a8137016d183e6d98d75033e3612305c60b205e182480c460b8c16183c8084bc3a06a404c30a902897830e2c1bc816a97531c2491b8fba96bb1c4c7dc4b4f8b2e4b2c89188c4964f02e422580b696472c8c73d8d9e96472c8c6ea81a71d7d2c8e0d581af1afd2c7e3cf83c0864f0c9c22e4b1d805a0a141d595ed248657da574c1a301292b36268851d277d152e2a5813d01e52afe01f9532957b1d7c3c849af888610f43d740df8036083415080de92bb0d3c16b40df8e0a1c4c6548ce500760b1406f491180b214d4260490b90f205e247ac517217523b60159090910314dc8e5486b86a21234a6b47a583820f3a3d0c0c72c351cfe1a783510e7d1d0e33e869515991cfe0df81868dd3185c013943d0aaa13d4a1245ef8a3a50fa2f6c0290e861ccc1a68289050216de16586508037006c295c319289d0e06a6480a083cb0e041bf834f05ae0b743628316838b13442b3410181b61cc2072c7430e660d34019873101ca1944144401b98e6006c62f81011821039601980e4820301c40e281ef02020654a888bce838b311c038810103ca071442590750a560a843828bd48a57148c1a78247848e485a0e2c19122b24a0404c8bc3038a0b945e2424785ce0b5a080c07117d204042918351048e14ac01e804b007e2f2424695cc8a5741d41a783510156421c0f682e7236a063a123c247188d04062958be9048e210c44088e711fa16dc08081e5188d04060808c4b17a2070c01f8c2b0ace131c26b84db193e466466d4101988e54d426387330e8a070c0e481010ada521a080c6170a46040460e925b1785040630b85ed020241f45e345ed8c2e21ac2aa806b178916de47388c70a562fa4123873f0e66033401485ab188e07940c881c303921f449aa85b70bda3084a108c1c8bdb185c47e88810a460d342f681011906090c3dc806b01fa2ba22f6c617287e15540358c888b6f0d3465d8c2b193e009c38984c90936336c31e82d1050d14ae5f482470a56311a27ec51926a5091e2f68be906fe0e0c0b8822103de148c0478247032603842f786170b224ce4a50800710f621dc27e88fd0b6d17be0f785230bde41d49ae91d117a232ec370c0290b5517be42185ef00e22f422f7c03f02964d7c27c9469098e153ca438c9e848f07bc291873f0e660d3c1a68351048e0334014895f12ba2afc55e8019007a02ac42c85b9185657c43e885ef192116e68d58523011e185c0cc8591115216de36685b8848f091c61586191785091e0f7852300621b845e8861703321644123888111fa090c2db81470a9e34b2370ccc90c33148c0f7927710b246ac01f808f0c2e06642c893390b72002436688a88bdf0f9456345ed97d2146485a834f00664e4c5b045c5866a0b5a150c34f02e9091e83a887721e507961bf8383069e0d440c3938f2b4d058e9c8884a82030d3c1a881ed03de07dc61e91af194503961628b6081bf0d349ab407185864a5200dcc5f18e6006c072807109160d44080805901bd0406080816309a232da080c10102c717141234101820232dc245803922da00f40f281630b8a2fe20f2c51d00720d341a8801d277e07940938129028e064497841e58ac63322080ccb717ea058c022810117e2)) (q (ReplayFast.packedGroup 6 0x49648e6918505b20bec114460388f641449228602968b0eb48a48115249d2d0e9228164963b2c741d6843d0a9211ec17b925f2c822d149f74b1d875a10f42a4847b28c6051c0c18b570e564fbc1b49149232e431408c850d0a0614442d182d920e2471c17d8331007a0a1431e86e7163a181c4128b7116ea2f845f78be517ae07dc3dc8b4296eb2dd4631933118292dd65ba933116e631625bacc0b16e70b943dc8b5a96e31b9c7db8bf319b22dbe17287b917b12c763bc87770e562c6e3e888288dcf1b9c5f08bef03622f92373c6e7192606b463146e7835e06e462c4549887a09ac133825104ba2c7408c810b0dce2dbc2a4923116362cfc5b88183256a2fca5b8cfb72a4e09ac128929304ba099c5a293ef0f524ad46e98b7124fe3de25b8c7b916e52dbe21e956116e254b40c14b1b8dce094458e810b0232099c1d6843d1636060c5ab93ef22562faa58dc6e72a4e09ac1288b1d252609741338b4527de1ea495a8dcb163649b46c24b1b834a36c2373d52704d6094458e92930216046412e809325361b9c58d952d16e22dbc6c78b45968a43125b8d0c716e24a949f74b71a18e53725b7c26b04ce094412e8b1d0dce2c6c5a290c527de590414d895b20e12d16286851120e20a6c16c4b1b887a060cab08cca8dcf4a6ca93826b04a22c74949825d04ce17742a49231167e0d9c94a86e707fe2c3456385e71635152658e825d04a210f43be854903052cfe59f8b4516de17ac5ba4b458bce17945b84b3f96822cfc2f18b44a53709ac1288b1d2a4e4a4c7da929b2a4e09ac1288b1d25260d9c12e8267252a3de42d785b315554a6ea93826b04a22c74949836704ba099c5568aff0b6a3de494ac7a90fa14a4e8cb96530f524fba118ce1f1f5e08c469552899ef22ab493fc5af155549ce38d8fb2a4db1ee47bccab3160616c45864f6fa4da3de43828f6ea4db1c6c3838fd8a21324bc49c90cf122a522c5618a9f0b62187259dc3a522112c7621e83ad06d21cb439593ef0ed60d3459d8017163a05aa5b6c2e105c636ba59dc25104ba0eb41b4843d0e56060c39693ef03122cec0b54b598f7206dc2aa8b6c96ab2d645ad85af16a9152608c810b2a5a161c39e8549218a4fba92fc3ad06d2493e0b292338ed64912918c3a9069a1de49708bc1a90a467a15dcdb11a563ecc0838fa4852f0eb41a6839105762f0414b90718232552a18ec42b06393fe62638ff889bb02fc26e4c21834641c233dcc210cf541ae296906aa43f023c83a888b01561624a21520ba0ee4ca2672c025260e4ca247dc6df2929154628e8021099a011486f8ce511d2239c47588c911a2211c24c941900d2154409783a311f615da593c0212612462a095c04b0a5204aa2dcc52303de4ce405580090b72216209bc53b009a0c4c0418085164e04dca7552058e363daa900c523118e232c83a88d111d647445b385e50a7d41be83a8847209245f2458d2371f550c7618e906f116211728fdc6eb0fea10e43c1894b0fb547be14a831695f74a6457d87470eda0a228ecc5890621473628293cc9d9b0ed417e47ad8f5a567a277c48d091613ba112c1350bee08925cbc681172d2e5634a867d0d0e2e52701cecd1c05472e3519112a3831b9439051b58dba415223ac3a10ea211d28d7d0031fbd249e37587218fae1c84493895085530084154516d8a462224a9a514f83b64d62838c02515d230beab2931b109a30bc838510fa3a24eb486f507191d2437a812c53123813cde46493d49dd7065488f884b28d93afe06584ea963f22bc58f4d3ba60a41c485f45f5836a17d2664c1bd238d32360228ce499171444a7f4c2f9096234483a8ebf20192f8e2d385a524ad2e9657481a328f92e86a329134973f0a3418d82aa88c31a6c96f445f88c20dac22f4b8584da11ea5c0c3d32415235e3a8910f26e51c3622e90ff26e51b9e3738b9f170617ac5d246e78dce2e042f18b848dcf17942f38ba08cf7014c271802f259a0214865956b2aa512cea9b93ad265108c6268851d008a323464582311b6219ec42d88eb096641ec8e8853f11a6235c21b81ed0c0e232442486e71ed63bac7d2802128d251640a3812d046a0e8c1468f371082033c436826f2a72075c7da46e78cf6216c373467b8e3619ea373d07b255a0b9c8cf8fba84631344118884b1a763322118c01d09a214746468c8b012a462c373885b11d612cc83d91d10a7e235c5f182e7046221247b58f3724661c3415190251f791b9e26888470cf60ca491944b3808a134428e84b30aea557c329885b11d641ec8e8853f05ce07b437386070bca3eec7db914f185d34ee2ba84d10a3a212c426907511d230448e8853f1f7607b430385e51f6e453c69d467b8cf645b46d8467b91aa557c32988cb108e134425680611dd63e94010945909360a8c31e867b243e3ee2775cf6b1dd64ac479b4eeb89a201142b38e9126323ed49d593af03da07dc77593c30b463eda8b6c8d509a201147b592371f7654c47dc815722d34f6c7d24bfb8a2a2fea749c02f09c6014c0434303835e069c74942f386060bca891c71b2c9543be38d95e29f471c6c7d150e1845a45a286ac4db273d408e31190229fef03a49b34b1f886a2c7a1afc2c906bd167e2cf933c89bb13747fb50c9809e5702861c3a5280942f609a92f2827b04f49a24c5b8036316a056c5290159) (ReplayFast.packedGroup 6 0x479c286850f29ea15321c0c0330701180e0c886031ef12b267d981b7034a398a560cde903663882552cf6b1d0a06cc6d349558342369a452cf6b037206946c1474383222bd47bc81731e211b9e401902e8c1713fc281860089772c1425d8ac90bc62b022e2cd8f1f6d16968e682de897717942f38b0888d3015c0599527075a10fc23d818304d6099c128825d0e560da408c843f03061cac1b4952f159e0e043a185c50baa473486042ff887e0a6c0c142978c162f0a10bc05d0a6658420f1ce2f02ae35ba02bc2ff0efe085c085811903c6015c23484bb0632549c1d685a504f61b9c00c8b7100e605b485b905f08ce2a94085811905360a5c56787438efa558459f8cca8dcf26744d586e70e9e2c5c5b1828f1369169610b811908d212ec1d6834d0b4a0a14162807f09de41c22d2c073297e05b423385a48dcf26844ce8b2b13550bfe10b811908d20bfca8086898d4e1ab414242ff83c6015c23482ff04ce2ac22d2c2c5199a44ea17fc3ad02da01ec5584217875a05ac1d6923306d1078e10b846904ba04540f382ff03c6146403d90b485ff0eb4344421781660eb410b810b022a54bc1288bbb018e05b210bc3ad02d20eb41b4876b0e5602cc1a6846704a2097410b4057897602cc1d6834d03220bfc5b48bbd00ae0da43a1895516461cac3b58467042f44ec4524057977a2da417f819108d202cca9383ad069a042ca979343031a09445dd85090a1a140c2d185a50dce031c10b9053163a015cade84c5253e13b25decb69032211a405983ad256a099c03d80c302ca042c5dd952e96d30bfc0c8846909760eb45de92b504ce01ec5b4931902c92ef617f846909762e54135846704ce087408c810b02ba13bc14b8c9518a206845fb429783060a5cb33833c843b064410e860e92ab0eb410e826b02d12296add81868b8b2f3c2e28bc5192517160dc81a118990bfe162819108d202cc1d688a50ed61a9c1b4864d05fe0e2439a87790b8a2ef43e8882912aa518ca978267256a2f3c1068bdf990e06e46504bcf871a0e245f78bdf034a2f925dec3ad058a22943b5836905fe171439a810b032211a4a9385d50f9a11e45888bf32b792c46280850d0ba517161c4819108d2549c1d6826b16222dc4a31938d20e2209437385010a1a176217fc3ad058a22943b583690c8a06442349527069a0bfc81085c5067a10fc0c1829b20e214048e285d30bb21ef45e742ff858a0eb4452876b06d2193417f85c58166171217fc10b032211a405983ad069a0cf421f818316ae0bfc0ae84ea914b0eb445286b10ec24142452c469162e2ef419e460f914a183c72f81b524cd183e452860e97e701cc0b64bd7851a2d8a552caa115562a945588b2b851a4cd41d2874f16552dce8ff8fb2968717aca454b0f85e656aa234c34d075a11a4395876b06ce2c3c5a18467030644ec17b833c96d70a6c16b4b0f875a099c8f2816488d30eb4234826706d211e49898b0f01664524128952f256a119c085811909762f5c3e78b8f06622dac0c18cdd18a22fdc0d18b7296d70a6c14291e716d656f25ebc46901664524135952717ad2c3e16286b5162e0cf2582cb0f160a17ac5614bd7a39a0b725cacb951b6a36425cacb951dde06b476b4b958342065479e4b778f6a3e9a234c46916ed2da65b48f3d1dde06647df4b6996d23b5c0d28f5e96ef518c21f8b8e88d30eb423482c302d911a625d846919f23332234c3ad069a11a41b480b32642171476c4b698362065c78e42ffa56a0bfa25dc6732a0212ea17fcd81031a2e5428482fe96972d2c5a489a90d022c745b44b4b8d2e19fc4ce8b1d16952dae245865096cb2dac5b283e916a512ee05985c509752d365a686950cfa2d2a5a6cb4d0d022dda5ddc441176d2dc60398b108a9b15343d78746959f1de422181828e87094492f44bb8e8612ec19e4743959e12ec58b8742959f12ec5c78b17159e2dc258bc43f0ef60a740c14acf971e12ec33983ad069a2eec5678681162d2eee3bd830521452ede5ca8220971f02cc16b4b1184d605b2344c25d022a059225dc2c3264209ec19b84bb075a0d342339069162112ee05984bb06620b5a337c6750d121a1c5dd44bb8c7a19cca9383ad069a2edc5c78bbd0976122c57584ff0a0a2f5c5f9877b02d22c74706866e97e718f45b84bd789c605b25dec07b20bd12ee5c7863d0ce62dc43458bbd20e201cc25d84ec8d1718f4343868a977b2edc5dcc3ad02d12e3e31e8b8e914b2ee44528d71034a35f2452c19d11492ee60d98e5e976f099c233863d16e21dec0c1829d06792e5e5cb867f0d262ef25cbcbb90cfa2eda5cad1f7030d1a2e4f4868b15012dc65ca9059172e2ef25abc3ad069a123402d9070968b16d42d98a64963b0a7c8384b1b803a351a301c5b50b662bfa0c2d3350e9606122a4c7052081061687c878081670eb421e854908f602cc5ab82f72c8102ce1d6843d0a9211ec92f8367168a2c74301827b030a08a417d8bfd05b202cc2879070830b10f42a4946316e2061441283ad08f62d1492f83670c0609ec310816d271a1b9c58d807320e22dd64cf86d713712c6e3bb877b0d6a2c6a5b9ccdd17ee2dcc64a4b71875a10f42a4847b24be0d9c5a28b1d069a47148389243216d2c6e5738ccc830b549c21e8549075a11ec5a28b1d030a2dc43bc877724be0d9c58d946296e3))) (q (q (ReplayFast.packedGroup 6 0x15c20a8409082e0f5c1d6816d08d22abc5898b0115e22c543a5879b05c616cc5e4816510e62c1c1e288b3117615640d392451e5d16ce1b0805688d3015c1eb8417081201dc03786d502db2b5c56f8add15c220042348ade80ff01bc03b8057082a102420b83d702da01fc56b8adf15ba2b8456d880308d316cc234416d80ae105420b829502d916cea85940e88030b0c10e416d80de015c20a8409082e0f5c36a8aaf16162c4c5808af1162a200c3a5879b1542251c4a08933115e10045c9406f80ee01bc82f816c80df01dc037836584ce05b2037c76100ee015c1d695010f2205b40b48465103a01e403783650d6505b63b0877700ae0eb41a695010f2211c4232816902da060c15f8ed88b4b13bc0c144bb80ae0eb425d438d80ae0eb41c644ef96d613ba03bc057075a01dc25dc36102d501fe5aa807f09762e8a03fc5b50b662e6a03bc07f00ee0a122c2cacf03fe060a284cae115be0a543738ada8317015c1d6818a89df531c16e44bb8b622e72234cae115a62b7c3a5921c86cb015c1b2810b0232102420b834d0ef6060cace94c70f5e471458e43c38d6e41a4357429f875a015c14f838d84d6062a1b3c94d1fbd0ade0148b3c853f015c20a841708125114a6485d685370adc14241ffaac207fa10ec02d297e02120ffc7770efa12ec6278ce3043a07fa03ac07505090a563019288843b087414a8173155a200c559429595ea200c577421d9586200c56341ff95622bcc0b98ac483170d840b440b39af6362c6e54057816611a402b829505ad015e1d6805708d20e1423d825d04a2099c135847d0166549c1a684ef03161d9c88288190232042ca9781ff1ed6087414f84bb053653d4a95429f9dc606940d08f97216636a210ecf6b2a5e182c85c90a1114a255445a41ff870a11ec128825d08fa208c40c87ef04ce09ac116838d03fe087400c805b053e0a6c1b385ff0c16160c850873d0fa10d9e0ae952f06ce23d427586b515ce1c6c80f43678b4a171214dc5dd0b0a12ea10ec965064625820ffc29b003253d44b7897912c225c425d9109162d062e27783ad00ae11a41c2847b04ba0944133826b0166549c2ea818b0ec244e41b4952f03fe08741b3860307850d9e1c6829b06cd0f0e1e183eb1dda05cc55d8323156d0f0e565832315c508761d6805708d20e1423d825d04d6549c2ea8267071a02cc7b583eb06ce0bfc14f86f70c062bdc57186eb1f3507fe1d6805708d20e1423d80b304a2097413595270baa13bc1338af503fe3de410e41ff875a015c234838508f6062c3b0836904ce07fc568421d916a05cc56341ff821604641d6805708d20e1423d8267071a25ec00c832305fe2b920c5c3ad00ae11a41c2847b04ba09aca9385d504ce02cc342818b15ea0eb402b8469070a11ec13380b315e613bc1d6805708d20e1423d826701662b2c1d6805708d20e1423d826704d602cc5778057075a11a41c2847d08f608b42da87ef0c3e2c5a0c5c685075a015c234838508f613bc23e87ef04a2099c0c585b50ea60fac3cd8aa1128e250449988af043a07fc02b83ad08d20e1423d825104ce2b1210ec433078507fe58b8b9306d644d40b98ab683170eb402b8469070a11ec133826b161a0eb402b8469070a11ec1288267158e13bc3428347075a015c234838508f6099c2198ad10166015c1d68469070a11ec133825104ba09aca9385d5031654bc3a1418b8166015c1d68469070a11ec133825104ba09aca9385d5045a11f414583690e921dac0c592b50439062e2d887ef030e062c00780130a12140c05b809f162a2c6434795250ede2d241d2892f108207fc5608d6a916b3b84a97818703162a940078503013d1a161d6805708d20e1423d82672a4e2c0c1d6805708d20e1423d825d04d6549c2ea826715fe13bc1d6805708d20e1423e87ef08f6097412880b32a4e16cc3428b87175e10cc0b983eb0f3644d477688b52a5e25241b4874915411a1627785b3075a015c234838508fa1fbc23d82510166549c3a58a9f074a2aac347868515da2a844a389330f092bb6a9383ad14662eac5d6876b163a0da2555c2670fde16cc3a595231262237c5768aa187d6487254fcb7d171a10cc0b983eb0f362e8490e44ef875a015c234838508f60974133952715560eb402b8469070a11ec12e826b2a4e2a7c3d885d5154213bc23e87ef04ce08b45b18aad156216bc3c0861f9272245430f871b1f192d263c08ab5a3da187254fcaa109de015c23480b3075a0e1423d826704a211f412e826b2a4e2acc40c8aad156a2a7a550c3ad00ae11a41c2847d08f60974133838d0166549c3b0913910460da408c815d2a022a845ab836705fe2d245b48ab30da62aba5a4c6b30c9a02745a484a12bba34745b68aa295430e3414f836689df19cca8084ef075a015c234838508f609741338aa089df0eb402b8469070a11ec12e876b06d20574339950116962d342778b1c96932d245b28b5f16a60c6c7b54b71936600624d4c9a900312ad6555874f15612a9e3759402953f2a9c54f8ab1156a19be3fb866e88d311a45c74b698d4e54025b1c74f0ea62de259fc31b17ad2c5e1d28b92929f53dc4a74b09ac36036a582c7b91f492a865578ab10d1e2a8256bcad715be1a3456e4a9f955a2a7c2f38ab48cdf1e044a595068a9b19bc5cb436786ce042c08c834d20e2) (ReplayFast.packedGroup 6 0x3632059c0b30b322bb25aac3992a312d4e2da8e66969b03fc07d8988969719947134b499cee36da5a1c0fb1d6923ce13388f282a34fc487e8150853b1bd414e86fa963b06ac0d88d74963316848fe4b17a3ce19b22b2c55d0aca4832589c64d2b352c360d6811496030094a4940eba4fa03ac94c45998b32066c5808d0e960f189ca844b0196022c0e0d98af7022a069c0cd8ed323522bda2ccc5991603066c7834aff8ab64084ae54af38efa1dec25e459ba92641dc847459995de06cc1188af3034e066c76981910b32189c38b8f188b33145438b87051e323c5c3e3805f0bad128e28a85990b36495c25185610a224bec8104af395e62bde0cd871b1dbd2bce0cd8af295eb229c37a4af395e6055c77a4af389ae3bd2578d0210ab647749fc4aef833606d47884aed9d6a068c7324ae786f60ddc114435781fe0d5a572c1db238d25764ae95fe95c732ec0524adf887a10fc16f4add881e0b7246bc39b11ad2b6e2878491091e141c325869d20961d1a56bd24d0e8d2b4e3b2856895a31d9c1b44acf81c216442aa92e9118e233443b8869212650b2376c52311a2525401f9075210e023c0109601293a126c37691649597147426893a6958f1e9c8ce4917851a0c8c99a46ef85261bbc48b4ac5888208a2190c28d06420aaa560c8cf1092231c83a8f4a9567162c4a941159f6608c46958ab31b6200a40668c8f05860454040804f05020cf417f8342822b2acc6d88fb3046234ac06690b50a323ed4014938d0802131c3988fa505860a040a3819106a6045465b8e9088030b0c200808905021dac8a44abb8a6e231c6458a9e95673ecc5d48fb922d23ecc1188d2b018e387c5d48fb915663ebc9fe8d449567132455981571ed52ace26482e3209d2ac602984e5010d19ee017867a955f073c8e3423184622d72556c00d230508c61188fa527b64812118c23124092aae01f85230042135ca9d423184621c4c3828fb92cde3eea15dc7e11f6d08c624980610462586c61d82ba954b03a40e180311e6d0c9e1ce8326954720743f340d384aa02d4069417d8d8a05f2485d0bf03fa164c070890b10b12a7e26488c71196525c475860721bd1b26a6c80e72bd90f3636483cd05b903ae075803703be0d842ae812892bb4b9414446678042199a154c03f0551199e95c945880bb017433384c092ab13549bf45bf8a7616fa432c13302d1170e27390988b7f172c2e185cf10c902ee16295fe817315842df40558172015419e80bb2275254e04795a8929303e40a890fd2911251e21e8825081a11fa478c74f168623c43c2486f87421d3c11993e510de445a3c7c3b50f1d25061da88271579112e22592c491eb112caf348ed8ebe55520aac12f02a9238e20a950485ab0edc03c94810716089c33982d491c317ac21d8b432a2623844a948bb9032105c23e48b58ec2540a452c18110e702d41114143828651da3cdc417104611f23b7c12d046a4f8a3a1c12f0a8203f42bc90e502a5046e2a1811a8e73104c9c242d3818642d215fc2d12999020e0418051009e0b4a041c083010a0afc83945218a4614846b646f781be0a8464d46e78b9615a236cc5c90ad11a1626694948d071aec29788e48c070b1414142a1997e31cc00d820d0e0a180c150461f807e4e2a301c01b01ca31ca2eac07118e516162c5860925a9142683b8abe81bf31cc28480df197d151e00d8cbe8a132fa401a834f069a1cc416b8333050113e69af8ff909f10a861508bf889df0bec4ae44bb97622efc5da44698e2e3e521c6c259016d0d46836918a852b13640ab40e5819e039213fc01d012e486cb2841ff805a57ca0c5c34d06a223b20c3c6c505b904663418a80801b238c00684e1257e141436184a5094e150c92b410b886e04b442040a3807e20b2037c06f0975015e02b847108c60944037838d082a102420b83ad02d60464085952f09de1612037c38d00de015c20a8409082e0eb40c5826704a2118c238815d04f609fc05181ff00e6061a0ffc5d504fe09ec3b58085093e15bc24785472b79028e037818b02ba09fc13d82670ed6015c1a680a308d2180c02880848147015c0c5846d08e2028c7ca87171f05028e02b80a3071a062c133847129ca105420b8509052a0b8c6e54187869a021465480512486061c56781fe8c07127c2b5449d804a44a424e45ff891e122c28085d70ae116ce13f876b069a56f4a63959d0b4b1ebc8e24431887e0cd4241429b88620f02051c0570536042c08c87770812028c9894559888620742414365804e250c2aa958880ff01fc6cb8d651aed01d672d80751b1a35f40c98d9c853f361c6dc819f1aed0a6e0378b69075a0d940b4406f80de52a402b806f023a1db414f83ad069a0a6c0b4846988c641cc39c856c853700b414d446588ca3b3c7394465833206ac730406f80ae0d84037416da35e400c69740a388ca1692037c3ad00de05a203ac07521e235ca03ac1ab033235c2037c07500ae105420b826b052a015c03a806f053e10542048dcb2992028a0b2c029013901fe03f8e9b034e3d1203fc1af036a39ca03bc0dd0f42036203ac267177101be0378267075a16cca40807502c901be02b8417082a01bc0b6807f04d601dc2d983c515661b6455743c5835e06d41718e6e82db2b8455185b515b101de135829f00ae11bc318406f80fe09ac0378077053e)) (q (ReplayFast.packedGroup 6 0x3f1a22dc7650db1115e22b8f6908b63cd222bc45708b23ca26a9c47d081b103416e4d4781ae25e43fa897c9a5f34bc4f54d459006291a6a0c805101629e269cc50f2c4211f421e82de9a5f20044f4469989221234525911313b51a46348869915013456248848d14fe444c4f245f38be615fa343ca870d0e29fa684c80f014533663bc86798f46471208cc6790232296233cc67919b133fe008828499e316bc4d84ce38916123466ec07d09d9336633b8a5c99af00448748ccda21a0a02665ca151002285a65bca5d0d2a2772654d45d195526be287850d076a26bc23f4c9f992629e44008a7a992b26e440089b69927201c4068a8c991f295c4038a5e991712846994c5998b21ff44078a8e98c71ff44048a9098b329443fa8a4c98af018c4cc4c55986a293c4008a4c986b203c4048a8c9867203c53c4c1592f220044bd4bf983ee4c92051c48d200e028c6e8848b1fc64064264815717f12de61d88b7897fb004400a933697ef26d425789ac880b41d4468840497cf012c6724bdb8cfa1a044f44b3d853219c21eac9770dca25f20f1c3bf02f5028e24680a31ffa2fdc6cf8e43009614a40f18f550a0200440528bdb167a076c0e4901d1d660f547874bdb97b63e5405181e31eaa3ef4240845505c227d25edc0a317b62fdc6cf8e43091a3ff42878011019a35346ab802105b20b9c199907b1be62162209c41305b92aa656e8280953f216479b885a9113286c1f28a2e8ddb4d1c521454d93ca1a5454040a38e363e54280848b091a2ff460a90b5238e03340518fcf1a7238bc268854d0396077477e935f1d3d153669c84d11c5e3fa462c8acb038623ac74f88472459028e5f38fbd0e363e5428091c7032242d40668c1517fa12346ab80a3153e1ba42a6953511d2239c47591ab1192211c44481c31d4e34246198c350dd922266ab953511d6211c47488c92356239c29188891e0a345462a8c570ddb527c376454d8c2e064471c8df1241e50840e188e91bfe46aca1d40a397ce1c6c7ca8501216a03348e38c1517fa004424681cb03ba028c71c8cff1be201140a58713105a499472b40a3891a355c00880a31a8234546848bdd004e216438988c91ac6499424d40a38a4612346ab84910916004401080a30c7a0a2414288b505460b148898aa909da07bc2a68f2681470084051849b0296231c73690351d4d2a7e2468d570a1a0044283900b1ca2357402580210e2612cc821903f058a2a7c6ad4be78e363e5428091c7032242d40668c1517fa122c2468ae503c22f9c62c8d5718c639446ae8ec326be3c82631c6e91cda45b46f84c599a7238bc7f486191df90fa61f483db07be28121f4c9f507d2293a628c50f05b9313e62689f114560fa450c4c4d87c227cc1fd8a3c87c30f841f28a04982b14041694bfd83c61c6c7ca92370e0a3d9a5fbc501002202825e4c50100220292581d24d23892bde19489f483c712345e48bdb03c62bdc7ca8bf716062ff4060871b1c852ff60f18af717b612345e48bf71606586c6b74bf79aae032c6e484c91b7d2c0e5818af717f12c0e5ed8bc903c637240658d4d004212347fe850f17ee216442d88c9108e126ca2c863d05462c0a5fbd2a320f52c0e0f195ff1b912bde0f18bdb1792004424680cf01a203246e48d5719e235bc5fb8021093618f432092631bb1078e2468bc903c603445ed8d5702ad078e5818bfd03c63e545ed850d0a0212442458011091e005c80c8c0b032230bc2a78c1502462bdc0d98c9f2b4e335c7de87c10bb130be264802509325184463831f28a530565ed81e317fa406460581911606004400b854f02463af2605c4c9004a30bca0b4b0397fa024c0f180a71792035c5ed848f091a0574a24826904b6093c03d9019002e14340c485070bfa004400a84c914aa295c4e189a90bca2c0c7634bfd891a401a0f1c0931792078c72180c5019230e20f1cbdb01262f24245848d17f203440648d5703c52fe638d8f949793140400880a117912e5e1d28b9697ef12346df850d0a0e480454f8dd697932fe47ca901917ee122c5e44bf98e3640625fbc48b091a45747f14bf3891a122c2744bef891612340b695b697d3293c51583d914792f963a78780959f06740138ace97c31d8c3284bdb89163f8a5ebc48b0022123c00b815d29812f3e01580cd038602725e4cfe302ae37423c2c12f074e441c3c24215a1c208525e2c53724050496092963702412f0e1bc8369295d2bbe57791151d352e765f78be128662f6a181cb9d060606b40d881a91af92ef6a148942897312e47e842f385e62c3c7e84bbba41645625dcc4e1257d2ed63d1875b102a1f325d7c69b2a012eb6220824d08f52eae07e8b54975343fc5ae4ba1887e0cd45cfc26723792e7673883031ae606dc6ce4b9b86ee0de41ba837d06f64baa58ec2c7005a02241d6828086072e6c1818b1d1b652e6e7388d94972f57d41594b93809e57da5c7c3a7220e1e1a5c6cf911c8e031c6a94b87827204d430248f5876610fc47a8391027218123c3c74f0f0d21c6097887096fb04b4216884096f310fc198848291471d541aa88a3173d2dae20a90f696d3209caaa4b6590120cb422e4b63822a3daa39cc181088e1ce25afc687044d2d76215845c96af1a541134875851e0ac2392c3a70fee04bca8e886d10ea433c49d85770e4a1e12576ce670b32) (q (ReplayFast.packedGroup 6 0x644280801108e50ace1ee82b29867270407f89c4983b29b407f8a2c963f09440c88151014612442458011091e005c5268bb5163e17245348c35145204a41f780ff183e30746194c3597963142619c7c11d192f2e3b387a908221f3258fc48b091e2b4c051825102a229345da81910a1a14042458011002e31649f981130ece0624408c12908e7029414f446594d206440088017145204a407f848b1d36064428685010022005c0c68a3b053e3984232809f02e6095c4e6441381fe3a6a128c4130146203c408841308e609440518b1f0b9a2ed64098a78963f204456fc15115bb3154051489f8922122cab948119022104c23982510146227c2e68bb51553204c3fe8a7c913f21bc051841318c6143c248848f0ec2355a408c81110df00446668288902309442878adc900b204c61947958f820dd4844441384a200442098795100a106c14447958f2a20160a8841314921b4c527479588e609440a880a30b9a291c3fd880d14a22ed4526441388e609440a880a308261e542e687630f9a291c3d187ff8ff629423cac1510146293c24587b51f49104e12881510a1e104c56e80a300220a048868c548827143c209447384a211cc28781510ffe1e5452747ff81461ec40a88c55014620142458b770f62054428788070fe2291c52885f3148a2b740a880110ffe335c14447ff814600443ff8d5d1482202e35682868fff00446b184af050e1a8c525447384a21ffc2394805891612343d98fc88be7123c24685f28fff122c0518b770a1e0044554848b01462ddc28780110ffe443456e82888fff028c3d8815118a911ce287847304a21e5620987ce88e711cc61a80a28db30ee4245848f091a1e54a2485730d4629cc52f86d915111fe648c870312591a2e3af856888e70c04502838d07671b54541438d8022443498982808603143c3ad924d0f950af6248848b0ca21aa4acc425182a2028c4d38251057a26dc180880b0ffe26e44dd875b0f461f2a180c30113460af498989b6860326c415e89b704a205444d3848b0022123c00b8353072a0c044c08121071a26e43e7875b07ae15c43e593f313561ea44dd8759222e269458f889e871b0d4c15e89b704a205444d380a30922122c24787b10fe62ddc4dd842121a61ecc3af8e9b01fa26aa180c2bd136e05444d380a3226e20244dc42bd84a205444d380a3100a20443fc89b9136226ec3e793f302260f5c3b28767133626ac4d1886f130218c44d8826912b509460a889a70146094440789b684a305444d380a304a2204c4d8425182a2269c1289137130217244d580170022048c24593131946268a128c0a30a1a14042458011091e005c4dc85d9100a26dc47693130ebe0936090856e82a32b7c0a88265002e143412c818904a209348338c50849b2b7c0a882650a020044136809f071a09ac12c825101461434245848f002a005c246824d0f9e188c766857f028a3644051850f00220054283945d0df632440408d47063211cc37b8e4e849b2b7c0a88265002e143412c81890a020044136809f04d60944051848b049a2ddc4dc8a910c1e1fd4091894115190936132850104da14346d0415182a20ecc051848b060236420a8cadf057a098412e824d04a208b434586730146327c3e781d30b9e44145e58a791446264c4e4815114c92f2e406897882a304b41cd80fd02a10ece56f8251176a0ed428082bd04c2028c286848b157a17445bb897a857b0944051848b1b22365c15e83a9246e11f215ec0a30916364415e8adf04a2004400b8121025236a41d987650f9a1e8c1288d97179611f215ec2510a1a1404245848f057a1f3c2e987650add2f2e2838bca860309442838d97076a2f2c23e42bd84a22b7c34580a30a1a14042458011002a327c3bb83b51b66027c6c68d912b4e080c6cb839108fa0af418091769b67005c2868adf04aa06240518c9f076a0944287848b0a0e363406791392c421bec6c845ff8a1a1d7c2ff4da18bb2250460a4d8d8a1a140424585d7053e26e46b2c807136109462878cbb1b662b7c6b2846308da028c2868011002a141c00b848d1b1a04840948da904ce09ac0ae825111da448405b85fd27be351a6c6c50f081a36cc56f8d6508da028c6d08a05100e36344fe4da1884a122c38c86d71b4239fc4dc83cb0b3136ce2878d6e9b53028c0088017024204a413588ed193d367e00887632105367620b90969b2f143c283843f1c152b7e051848b1b2248dc56f4d9589163f826c8c7170e063f62571c6d313fd2b7e2878ae315be120a571c48115c635ae287840c95c7120400883a907660ed4051850f0a022b8c287848b0022005c16e840b079635aa6c7c173045e3b4a042c011002a021413380869b1b09b44b14d8b875256626c2c3a90501360e28782d89acb14040088d64900726e44db8803136135f62fb88a68e230044144468b8146122c38887171fad1536345854c86c7124424580110ca20d8c1404d7588620b6214fcaef053d35ce19a82d89ae3143c65d438d802a141c136838c9adf102416e4d6d891612342754d6b82422d2464a4d65814a0984050436d8eca15c2159c1731dd10ab6159836d0559358e52780a3091e123462a90e3100e1fc45258a4714a212bc2f98a449abb29043538c5498af315c52f4d419a822a344088a7a9ab7143c248848f1aaf434c16e46d9895e) (ReplayFast.packedGroup 6 0x29221a3c25108e629442f98a45049a290c03f8495149244343ae8d6313b655541cb898d00c61d0a135c1fd1da5098e9898adc84b30944051825904c609964038a4684c7094412c826304b209442b9824d1486143428089a70bb216d433c89a71486004400b898d02462d0a12cc5730a1a14041da83e5049a099413685d90db209ac686825884d711cc4be425988c60f5c1328017049a09ac1368259076a1ddc00a85f3028a0e44145839912d24c4c1a343998a1e50e49b54347802e0044091850d03120d1c4e089891346287c0b980fb16a50d1e1a380170022048c280809f0a1a06243e481510f9616d44c889c514c60e640968b5508661f023e5caed02e6257a3e4c3471356266c4c089ad08660e640968bab0f831dd484246d984ca005c008826b02461404136809f0a1a09640c486070c1e1b621f2c57308e614342478507091a1f041c3837f0886110421e85a508c629f451f89d10c021d842c38a2d14ea0f947a045718916123c3af85708f831f042b983b508fa143c6b7886f0ae51f0605184730f2a119c2b983b5246e50445514795900e29f2131c26312d515ce2b9880101451b6636c826504da256a36cc011002a005c4d8826129e515ce0518251149a1b6464f4473814611cc2b946d984da25e2350c3a9087a102423f45b3881216ca2d2c50f0a1a0e2421e85a48d33122c24789288d1f12344a6468b84da120a2b9c7f50fe22a32239c07f01460044239868b049a1a3c989869917a22a0c24a857314bd1a663f880a28ae715cc143468f8fe229aa345c7f10ff629ea239c25101461fc45274251814609443ea8c6286af29ac24a8a8284a311440518c5504a22a440518491091e1234239910d0eba438c4f590d315120d5c1ce832d051e28f43b986810be655541a3842914e626640978841111a0ac462b86a717e511ce128807f01462a0c1ab824d14d6125452f8bf30ae619cc35089eb15120e74196828f05561fe4446424d89160044247801711da1d7c55e83f7075e093222bc011050d104e5308a85092a29b21fbc48b091e172c34543dd891a5772129c9cb092a2712112c44f04a60892180c44f0fd10ace353880a853f125453b42519012028a0a8cb4d143e03e44c8407f8146122c128819100fe0f7414f83f7056611940a88a910f663a6c2b58c1c82a301fc05182b30602122c128819107ee119414f81510fe628ac1f78413133203e47468421079611ca209c07f056600441dd86d91c450c06128819100fe0acc1fb8465053e0544051848b149e286c3d98e9b01f203fc4c688ed14850ace1ee815101460acc34782fd95521ffa159c30100fe1ddc248848f0f2a0bf418085c900fe44dc3ad83f7053e09440c881510146143424580170f9a1ea40c6869908260acc84444139d1a39840cb8e72856706442808011013e005c286818d09162c841598457018644ca17ec30100fe1d6c1fb877704a2064428685010922122c008848f002e104c17e809f06ea47143e087a9031a1a6634c85991b5e06746c346999d1a39840d08d768d1f0f740a880a30cef2aa45234413860201fc3ad83f7053e1ddc128819102a2143428084910916123c89b85c904ae0bf41ba91c50f821ea474c82b38322005c286818909162c8461982b3143203e44c54301860201fa1fbc29f00fe09440c88011002e0fda1eec29f00fe09440c88011002e0f741fbc12911da04821eec15107ee0f7450d8a4f00fe09440c880a30922122c247846516ee1084869875f148616d420943f780fe09440c8850d0a021d6c3d18cd90f960dd417e43dd80fe09440c8850d0a020f7447685d907ee09440c88011053e005c03f83dd11da04a4280850d0bb2122c5158a6b01fe3a6c2d88a7b194611ca1eec3dd04a2064403f829f0022005c09083f708cb1434280848b091e17643af856e87ef09441fb829f0322054424584271f4d0f761288191053e004400b812102a214042458999145608e407c83ef1d1a39cc21088a72ab2451423943579012204c53d429fa62601fe0a880a318aa0d5c128807f0cee28ec1ee8811002e0644286818d0146122c5da829f022627340b98c3d19b21f243b384648cef34241abc151014631540a88a4d102233340518c9119b21d8c3b38a4906ae1a3c33b86989023054462c80a288cb122c2478ad308c91f2612881910922122c008848f002e30d42e487c1145204a453480ff183d0a7e12881910916004400b87cf186a1724514812914d203fc746407f82a2028c62c81510146124424790d3114e1f2403f8d41149a3514527407f84a2064428685010916004400b8bcb0eca04a42e987cf014a0a7caac807e8f93123c24890d30f5609440c885010916004400b8ca320ce2b7c2088b910f922042666c15101462c7c62a4ca38a1a005c0c68d7d03112c7e339815101462c7c1ab834d0ece336462c467984d225aa1abc251032205440518011002e0d5c094876519461724407848b148e1fdc64d8c9d0cf22942651c2510322004400b812907c71d941b6c48b091e15a21abc25102a2122c2478d0914360e6c3a883e30f9e0f5c9f8893111420d5c1b68a4287c7028c0a8825119220f8c52887f7148e172452180ff09163a62648c7190ded0f8e3d187790322143428084910916123c00b87c1238a1d9452185d301fe044c746818907c6419c51744738916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20644be8301156a1a923fbc96d12f602dc4b787650662028c23e8375076a33644bc87f712f925b66b5897a881b25ec05b896f0eca1ab44ad83310a02004404f850f081a124424784810dde19bc3a3837514ed19be1be838908f50cc628080110d5a027c05b897b0a1e1434248848f002a141c00b83190cde2064412847908de1bdc4b794f312fa256c3b283010dde1d1c3bd945d230a0cc2377c50d002e1ea43de818d1b0119be18c897b00fe0a84377876519b219ba3edc7fb0fea29e222dc48b091e116a377c0b712dd1ab64bd80b70916123c4b787650b9e15a2352c97b0146522441189788d1312442478a250a9a1dec089876321b10e663fa880d14f9044e248848d143219a205bc0b712f61244008848f002a005c1cc80a30d121de43d1811329e61a9440687470eb625e2089c97b0d12044c4af940912e204c4221839927be17743d18779016e0a8c248848f0d4a1d1c3b1875b0a9a2cec4bc46a580fe29b41504689873219be051897b12fa1fd4a8a8978873302dc151897b092200442478015002e2064412882312fa53cc4bc8695074a1d3c18091fb0cde25944b4834f0f520e646cf8746873325f400b8011002a53cc180850f0a1a141c8c2945d0922123482a833187aa3382180c9c1143d02de2a7897b0922122c0088015002e258418086890cda25f44bb83d507321fbc412882329e625e43a7867d0f0224bc48c912f016e25d43b183310d561942198c97b002e004400a882529e61a241ea896d0a7a405a05bc66d12ee25ec344897d002a141c377940112ca0dbc198843f23de1f6c4e080b6873325ec051807f0fea25e486e86ad0d520e62180c9610a9e25ec287848b0022005428380170602286437a82630d3e1a941cc896d163e2094a79853d1fa10c066cb8301076225ec28788191aa50c064bd850f0922141c24683310df61be440c91130d3e1a941804a7786fe11ea4e0c5dd0bc627044b8492d92321b944964a758916123c3b6856894db0ca44b14a638e0a36b2524c75106b11f563ea89ea944b2f6c4f38695150d288e4048be8943f179c4af4a198a1e004400a8507002e123414e8b170de9284e12c87ef092212343698a81144a089c33989ffa2261a1a4bdc9ff12f528464f88227140527fe36b896293cb004400a80170da62dc2021c491091e0d3402149c5931a286c5268a45138a290a444c9f507e227c2404c8091111277e3bb877910551a1e34386758cea19f454045c58bd6171245dc6a9117519b6248848d16790a6614c86a50cd9272e286848f0a0e12342bf8583028218024e2c0fd0f090d661cd835929112706247848d0282161a4d7c7550e9628a21b3c48b091a0d9a493c1191a2a296c3468a86922f004400a801712d653cc11f895684a3094412c8a4e88e709642398a9091c7516c7e248bb8922122c3ae8650914b0ecc5718a0487671b5c1d947e78e5a1f9a3f8c4a10fe1228e09a8ac490df179453a480b874a202a408c93b11861ffa404c3f107be2862403c39d100e23043ff88091476202e15890f921851ffe1ce87fe90130e741b7828f16ca0f7c51c48079266223c86182b1051e2a1a3ffc42907be2d923fcc69b0fe71b4c52c47f1abba34ca3f5c42907be11723f4c42f23811f564eb83f113b51c86248848d085e1c848e086dd20aa2a223e6c439124d18b61c1862c8b4b110c2d242fd8c0e0bf215ec75d05791f2e010913c8f930764583424b84962292190c39d06411f1634a891681a70cd406947c1888622ea3cdc3af0f351e962498b0e8f2b1ff45df4787804a126a3a1c3a70f0d1ba63268fac8ab30ed42ac405784ce015a36cc0312ba10176299805c8d13110c59a458f8542319212cc7b104b113d627a858e815b007405646798a523cea2e0c7a50b8118b61bd92488b6b141484f457399f24892231c4e70f8910ce3108b4e87cb06ac3744041845a01021c6c7772bf10abe029965c850709641288a4f05060cd44bd42838146096453d8c930a1e0044283848d0df2438c1428263892212348e54259814620046c1828304c6096419a897884b30a0c0518259055e01845848c14855f0a0c13180a308e60e34221825909060ea45148755091a124482e8a87076234bc1478bdb072612041eb82ae871b20045474301873201fa141c263076a1ddc12c8473050626bc23f837f088647143ae83008507098c1da825908e6143c1418bf30d4e1e443968301088615648b88aa286031b4c542428384ca0934131847300fe0a0c5e8841285070994131844305062f249f6886e85070964131826507ae0ed42ac807f07ca0a0c1268301071a0e62180c25904c60ed4132824d00fe143428080150a0e123421880d5017a1fac2fb83012a8218b439690e30bb21e3c471867308c615cc24a89f7141e27742198a1c8507004400a808716d24c4c3ae82828ae7284c4f289ff08662892231c9df142227e450f8433872e228a1f2c24d00fe443419b839992ea25b424a896e84cb028c239879504ca123c248875f068f434c628426581460994647825904c60ed42398795088611fc28685010ba20d1c88694d910de1d742868491091e005c8698b6b031a2f2403a8d64868f01fc0518807053f0a7c53242658146004413283470d1243a21a3c807144509961a9886e84c70944051826515ba09441318a1b068e29045f986a70da6) (ReplayFast.packedGroup 6 0x42c23b8a0f063e27da23bc69f078604d452b87fb01461a244118a5d0cee11dc1d887ff0b911a2604f8501002210642388667814a01da23bc6770d3e04d452b87fb0146208c1e1809f09220044247801508ed042e34f8a61026a295c3fd80a310460f0c04f84910022123c00a810b0cee199c23bccb70d121efcb0d8ba10b92021c23b80da8cef124424686dd0dca415452d46678ff6028c4118a5d0ffe0ec42878491091e141c2e487bf28ba31fa2e4c43f14ba027c5d0847b131e09541d38789138624bc2f3912f294d042e34f8a61026a295c3fd80a31046141c3b883c30a1e12442478a0f0df61bac63f8f8b18fa1efcb0d8e1b21de042c151866d0d5e18f433382cb1a51042e52e809f091a27742b9828d074a0de41c2847b173e1f1412a898f111a042c4e143c38786027a218c81919b2028c3ad880d14b90f0e19a8d82826b10c43918a5d0f8629843fa80a307860e841d3839b1482263c50e88250d3201bc52f8a53027204d452a88e113850f0e52e8a610fea028c3738a5d14c21fd405187ff013e143c228882b0b9224ec4618805101e28c41a787a90cee28741e1833305b10f0e52e87ff0922123c3b383ab0e8e27dc13d838f07120cac1e18c7a901f0f6c4fb4805885e1fd43fc845c8fff124424686730cfa444c52d47c388621c8c52e87c3102e1a7a3fcc32b13ed1f0e04f80a3101e290419b826d07622472391c43107721c8c52f882121111c8e218858f91761fca218c9dd0b1e29742188a5f04b21fbc413881b148229841ce832d085e1c8c0898a5b0dca1a04147894f27d51c8e2c78a5d0862297c12c88271482206c530842f0f3227741ce87ef0e462d9445e912f0fae1b943fc8a5a8e4710c452f858f14ba09644138a4107ea27da218c58f14ba027c287882101460f5453087fd148209b41da8431128e0b7a2c7c9dd013e00443bf858f0d6e29643f98a5f0e46028c40787f51482298413684431b3a0a1a391c7ef102e54945308113125e24b452d458f8b1e027c0518259101e1fd452f8a4114c21d8c136844319b20dd415083190905163e2c786e79482209434f46ad887617aca89469f94be1b5c4fb458f8fde27741d286950922123c19682a10b1e297c3b1881714c210bc2e4893b1186117434487470f7a0f5c3b1929513ee0f6c51846898a1e141c3bd945d19f233a43728a5a8cef0fb44fb45c98f061d3c22d8a528b1f11443f7877f0f62430c4ef882b1276230c3ff8a310f56010c50e83f116ad1036245848f0ed21b9a1b6c98f092a2652180c67309221234399876313fe1a2204fc3010146027c4bd896b06da203c4bc83d58eb633641ba94f085331244246829886db0c04051809f12d61ff44be43018602027c4bd850f0922123c28387ef1042205c206836d0ca61bd42c783a10d3e0d343b386770e4625f41ea842f0d5a11743e187470f5217223e1cc7f2cd233a2391c65317b609ec34346ad917a44bc4608933081a10bc2c783a106da1fbc3c187230dca1f5a34fc30112f6205c4be840d0d5a259c206842f0b1e0e841b687ef0cfa1f0c386458f860225ec410897886db0c044bd882106da25e21f7c34d0ece1d1a1b6c3ef06da25dc2c7869f081a0c044bd881712fa259c4b0842f27961f0e1f689628d3f163c20687ef0d3e259c4ba896307da2d7a33bc6ad0819163e180897b102e10343bd87670922123c1a687470f5210a43cb87ef091a163c497912f12fa2a9c3eb91b512c9163e4bd877b0ece1244247834d0e8e1ef420683a10fde122c3c1874f215a25ba1b6c30112f6205c1b643ef860225ec40b867306db044c4bb4301813e25ac0088015002e53cc1b6858f12f60fbc2e7896f0922123c05187c30f7a20144b3839506020f644b4834f0e72434c3a3895f12fa1df43bb897111e225e2180c97b0b1e1ef43e187c709160c021f7c58f12f61434280848b12b6174c3b2867701461f1c3de880512ce0fbc180c301190649cc150480592f6163c3de87c30f8e027c248848f069a1d1c1be8ad1100a245c48485cf04ee3182484cb1103a63182402c50d0a024f9c885458f813e163c1a182c505862fba3e0c9ad27ce288222fcfb30f82117a3fbc3d912123ecc3e0c8bd0e0a54322c7c09f0b1e25aa352d29505b9163e04f8677014610744bd84910916123c356858f0f7e1f043b392950d491f0633b80110f820af414447c18d5a027c051897b0916163c008883119b21d8c144479b947e0f6c5034429885e10a451f47259406281c4fc89bf13f60e8447846ef900a291c4068a4c8cef0db44b942fd85fa19da356c32b12c51a967b585c992c60f6c4b445c58922123c3df86ef0e8d103604f896a86db027c409896a8603005c008801529e625ec2868491091e141c66c874712fa46141808fb6866328dc51a85e3147d09be00880171356048c30740b78022005c917409f866202dc4bd8011002a005c4b7840d045a25b41b69527220a0ea43e0895701ea25f404f879b08fa25e441294f306021c944e58970813f0cc44bd836d07521f044be910512da02dc4b79527081a1ab44ad85010022027c286848f0a0e12341c384411fee583c137895f0b0e17242e2897086db25b44bd80b712de1d941988011002a005c1b685c929e61a943fb83771a711a9600b8011002a25ec05b896f0eca10341b685c929e616a44b3822d0fde)) (q (ReplayFast.packedGroup 6 0x1fbc215442f8922122c328827b0ce610ae508842b044e0c7618e8a8c88571b5c51543f987be0fe467c8362883b26944d589b90aaa48721fcc0bd03020c3441583f907bd105e4fc8a0313e2267c07f88d687f3005400b85b32b310c3605e83df0922122c008848d0ec6194420b830d06320b1449f82a10d6a33e4a69830520a90c360c080bd061a0fa41ef87630922122c1fc8650882f12442478383071e1efa1fcc10b013e004400a848d07f209a48b395dc87f3586c04f850100ee036c8e382cb082d0c362378688817b0f7c0c0809f0922122c00a8507014611cc3b18c59073209b4186833716f20ec43458441017a16dc06d430d83020f7c23987630922122c32880a30732027c62c826d08e6143c283848d07f2120419a86fb061a15ca20bc41b2b311056085809f0022123c00a848d010e03449a581590b060fec5b984c929f23eba1fdc48d2bbe2dcc5fb8dba87f3105cacc43ef804a4c421efc3df02150e663ed8399151d0fa6377883101450f9e2f190008233124424686730d2204644938d1522261a344f443e191460db6800829f853e29f443789d0853f0a7c4e485e3138d0a7e2f385eb14dd094e1658172847f122c246856b17ae577211ec10b053e143428389cb0bf608f47ae87071e5908f608586ed013e143c11f823d046e0db41ec82530e7242f416f436d86da26420c0c10b03020f7e246894d2bba0e7616586b686b32a341ac8a2a86671ee450942d5813e1a2c128429b89161234a2642258922123c1f74181830204d429582a0830b1c64150418182161244247818506a6060414d8333044a0b54534876921a6103421042d582161a4c085818503020a6c62a833307ae089a112c333021606140c0829b044a0b5436b89f485ab06141ca810b03020a6c199822507ae315416a831d0d261c341f388d7085a03f436b8987013e27bc4df85f721790b56085818503020a6c1998c5506320cb41958a0307ae027c34988d701ea03f44e9898704d20b52112c3d718aa027c5468a4f0d26235c07a80fd133209a41128319065a0b544f542258736293c1eb83530e1a10b44e7958f04490d16245848f2c490cce085818503020a6c1998355068a0c721aac35307f622221a2c10b030a060414d8c550d26089a199cc55013e2a345278a0507421a4c19583ed16ae1c347b589eb08560ccc50b429b813e110c40f8259151a1a4c1cd829b147a0d148dd83e108390d161eb869306890a6e40f82590922123c3d590d3114e35f485887690bba273c539916b14d506060c2810b193e028c419829b151a29ec29e869326e624e441e8181193e028c419847108de140404f801100ee35c4052418194f6027c2878491091e3ecc5028c4d07f21eac86993ef13721da40c082d914d6273c5d0876f13310a6e14d83258dae27f214dc29b063b1b5c501429b830a1d5464f810b0d264dcc49888a1073614f449c883d05360f5c1aa429b993e028c41981851f660ff41fd809f0a1e12442478c4d133e1eac86993e10ed20b644df89f917421dbc4c3418585360c7414d8259030a1de402187dd0ed6042c248848b00220054246827b0ca215cc1c5806f0601061614d8779064a286c02187ab145e10541f48184864b0a6c192877900861eac20a818507ea0f7c4f9432585360c7636b89f0830b09643bc80430fba19b4246849120ba1eac0c28a0d142a282c4ea88112185061612c877900861f743368185064a0c8c4ed4185891a124412c877900861f7433486730ce20a2c33687ab0f2e1fbc18e8a4d030a276a18ec2590fde0f9c51d89e9073a0c7450143e78e960e845d4878285371de4248848d151a28ac021829b04a2315452787dd07420f9c1eb841520ba19b450b89eb064a2d7487f951e87cf0f9c20ac76b0922122c328827b0d690f9e3bc804304a21f7452787ab147a1244246905d0cda285c192833b07d23daa14dc77900861eac51e876b02162a3434984910916123414d827b0ca228144f586b507ce0ca482e89b9142e53f45958a6a85370ea4221877900861eac51e8797151a027c248848d082a028c2178c9f20ba09b46658483066e27ac14d88b3111e1f1220ac10b013e1404008881f14f614f47d9846f08e21054333442f8752027c0518c9f04da11fc24183370d6a0d8a20ed0f513d50f664d5849513650c0604395dc82e71a3c08541358ec63362085c10b14821fe409a8a570216290440980a302e620bc418875b14c210bc20e8491091e0a843df87470f2e1ea451887f7143a0c04407845e8603004400a8017047a08fc4d494c5131d05ce180810b026a295c5208813014605cc4198a5f0922122c24783d911761d7432889dd21a619cc34d839d1462296c3f5828f29ee23021ecc17306eb1fcc52f430182e6042c09a8a571482204c051883314be0cb42c789dc82e705cc0858a41026a295c40980a3102a297466c87630ece0c0452c8a1d26e624c4450875713ed05ce09a8a570216290440980a3102a29741a6834f05422874518832d07b227743ff8226821704d452b809f0022005400b869f0786042c2218819014610c41a78375054228c4241847d0e3e0954130873f1882270c0b989a8821729841e1869f026a295c04f8011002a005c3fd80a310462974344810b069a0dd41bf8a1d173e11ec1cd898f045a095413089c3135204b44a4410b94c2) (ReplayFast.packedGroup 6 0xf74042825b04a6021a042c10b091a02144a640bd8a1a141c3ef85fa810b0f74008801522ce018c04280bd0ec21244247806f013e0f74085850d0a0e12340ae824f04d253d445a85fd20020a7c8698422817b01bc04f808504a20f74065806302161434248848f0a0e005c24680bd02ba093c134894d29ea11940c4878b0bfa400414f90d30842183c21840bd821612344a68011002a0f740438063002e048423285710216123435483d902a202f2042c06f0216027c28685010022005c246826d04ce09842eb817308e2061409095dd013e0984031826d0bfe143400b8255031214042eb810b010a032c45d860f07b106160378471013e09841338063076a042c00880170ec20da411f812282e7143400b806f013e098412a818904da099c031825908e6273c9898a7b1372143428085d700c61244008848f002e048451585ff03d229ac8699101147901be0b98063013e143c03783b51ae901be0b98185047a05cc051806f00c60f841fb82fc847b05cc11e80630216004400a848d221a0c0211ec17304b2018c1dd88ed0f2207a6031810b0eb61d741ab41858146018c128875b030a33620b9c06f00c61ddc085809f0a1a1244008848f002a141c246854702e61e2caee8747047a021ca7a824d019a356c15e882310421efc3d487bd067617ec85e81e8849b018c0b9848f013e12443c5850f00ee09346ab82bd80c605cc246810b2bba004400a8547091e1ddc11e808709221e2c3a3806f0a1e14343d788a5057a103ca62424d891a042c03181732bba004400a8547091e1ddc11e808709221e2c3a3878d00de143400b881510421ea4126818f0386558a11ec48f00c61ddc248878b0e8e143c28382630d520b444528823102a20843de86f507c608f21aaca4f065a27aa182c305149e0d5450d4305860a28ac1f68a04860b0fd4444406f80c61ddc085850d0922123c00b83050eb601bc40a88210a8e1d1c3d4818d049b1434283848d2bba272c3d083ae80df028c0c28063060a1d6c0378cd9057a028c03183e705fa09341f043e7aa2a018a1f0c10b0dda1ff4209436f8eee1d6c248848f07be1d1a182c10b091a2534037830500c61ddc085809f0a1a1404248848f091a1e343c595dd0f420dbc1ff8319019a0a845fe874707ce434c1f0845f0c5610942ec84c92bbe153c7a48faf05ca06b424e86d31371117e286848b0022141c00b8621170e42b488144258216123433295dd00c618ac800846502b23824286801703123c1c5b981fd13350f86a7a850d0a0e12342fd83e1105d0ffe1b7810b00c601bc182848d2bba1e843c587770a1a124424785070a8e1d1c1f387ab07fe3ecc7c18425139617ec800829f242220ba212c50f0a0e209c3838415065a11543ea8f5304c61bd220aca4f14360ff44d343ff8216123426483fb8e363dea1f3c10b091a199403780630a1e14342808017031a1ebc40d87df0fba175c800822303023ecc783842f16710dbe04f850100220dbc33343af8bf64004111829e86df01bc182846f084d0c16031810b0922123c12c847304a2110c1da847f057a10941ab875f21a501be085848d2bba018c3bb834d0922123c03783050f7e4c4a182c06f1792027c03b87a100c61d841d7848b091e1e4c5fe892916ea143428085d900c61ddc1a68491091e1d843a3850f0a0e474c9ec807480df2f2403188b5002a027c3d08761075e4cb41f380770f22121433987ef0216056403782c306321ddc1a68491091e1d1c3cb924506762ebc18283fb10362dd420a83ff140e28044fa836f0fd110562468a91149e2a2439086e52bc10ffe1ff8b6287f7018c45a80151792027c3d08761075e4cb403b9245175e0f9c3c894f50216056403782c30eee0d34248848f0e8e143400b848d105e434c3ef818d0446400420a83fb13362cdc4d389b105ca08dc70143e7a9ea018c3b083af0f221ddc1a68491091e1d1c1a9810b0a1a141c24687a319aa17142fd89bb0f820f9c4d84431935a26c42f2899a87bb0f74085442fa4563eca1c5c89f2b310dbe24681818e0a578205ecea31d51018e05e8181013e1244246830d00c605cc1b786b5071620ac41483f90ce2365c6c58b8488570cb457b4429933a0cb44d343df8a1e49321c5c50f02e60dbc67c83df0ec61244247801116c22b5a1b7c1730216123416595dc864f0dfc2d2406386320a8405e87ef07be0604248848f091a10bc218842b0ed6227c3398cf90d6a1d1c3cb806310560cec3d490550dba0e2c1d2845f1186225499a842906de2944503879b064d10a61d2933506de591a1c5ca8f149a280c51d842907b61f5c898832680c70f7c218842b0ed60c641508491091e060405e842f113e33e43a387970d6a19cc3f7810b013e143c00880150a0e123419a86fb0ce20e2c145806f010e11f45478a15132e1bac3e68063099234fa23ec3a5266a11de44a845f92761e22218c18107be02f421783190542042c248848f2b32274c4f489ed0ed6227c67c86b50e8e10c421ac6d713d510c63cb869306321fbc04f87a913b210c4412833513c6275429e87cc886310d44e983190922123419d89db20aa0e841ed86dd2a1e1172217c09f0922122c19b882b0ec60b14328442b80220a8c14043f986f20e145c2430d817a0f7c0c0810b061a0fe41eb87ef085e1dac325811308561a4c33f8a868857))) (q (q (ReplayFast.packedGroup 6 0x1bc28685010ba2327c06986730a02004405284171b960b8c7c640d38a1e32ec1e1809f04c2034a0aac09f0022005c0aa8256849b0f0c0628443013e143c0088017173e093412d8d6f0251096e04f83c30a1e03142218cbb173d09360f4806328ea027a113ca6b13560fac51941e9818a01bc04f850f1ae6207412c8a6b076a110c04f855922720b5447982612c8607a412d4075813e143c6b98075049a034e062844308f60ea41d8959880eb01d42878011002e034c65d812881a70d8403ac24d018a110c037850d0a02004400b80d3103e0964535822714561a849f6818d0bb2029403a89b8844f207c12c90ab00de027c245848d00c62a342f9818514e613b46718999025e01844f580fd0d2a2e3a069cd7100de034c07fc28314d626e42d88a7a81a703141268265103a1fbc037850d0a0217440698a6b13722a34113889f145603fc524422780de0a7c4dc40d3818a0934132881d061a131c23787ef00de143428085d101a626dc4f283d70a0218f444f931b1346471c6d38715044d034e13380c5049a099440e830d00de143428085d1013e143c283801704de471c03a818906c60a6403e80d30df109be062824d04ca2074037850d0a02174414f4267818a0934132846f103a01bc28685010ba2099c141826e853f042c5e48b2285072d1467889aa84df09bc7cc87011f3509be38387152081099e248848d0cd2143428085d114d626e453d8a8d151216c433e86550e0e4102132c44300de028c64f85590f1e0a0c3f3424d80de027c28685010022005c136826704c21744091824d08e20964535825b933226e453d80fb21b5093604f82610a1a005c12a81890022099c091806f0a0209b42e8822d018a114412d806304de183c40191c913722604096824d0da6227c4d9425b813e0984286801704aa0624833801104ce048c136881d116a099412d426f813e122c24680cb09d9096e2868017031214042e88a6b137228f453d89cf220228aa0b9cce3013d0316037848b091a11cc062882700c613a4062809f00de11cc413806304da0f0c58480772c3601f404f818508e6209c28785010022141c0b980a5114a1a7437a957b05ba102c1fc42578022005c09381e923ad05ce33984730fde0c740b982570dae27ba12bc6d7140e27e44c38799154e252ca90417393d629ac50b8a050e9e2cfa062c06f010a027c0b980c4849b26dc4c089ab28f2268a062c06f08e60314414418b86f647d2062c06f08e6122c24680c50f1613a2062c06f1ada027c03e818b00220314143418b8eee027c287850d0022005c1a68761238a1ebc20488b5024609840c541e98022005c8bc418b876a027c00880171a5a049c3b080c50b4a11ec19b905082ab0984091410b8922123434391130a9901ee248848b17c101be037810b04ae01ec1f4809f1ada01f4008875b050a0316248848b0d4e1942059c34f0f5208fa03dc0b300f6027c130806f00fa0cdc58440b3813e01ec130841901660c64337959907be0892059c07b0832027c1308257021600441e18481104603146c2847a80f7095c085809f0a1e01ec1f48d73016503161f4850d091e141c2468387088218042c3829f1f1d02ce0598501013e471c03b407b82aa02cc12b806f013e143400b882306de0d3c1c1837f0542569c62d801b18820c64584961b00f601f46078bb7018a10a40f7823b1305055612b810b01460e64a8a82fc818b26c44c98239148d02ce037809f0916123475f825700de122c008848f002e02cc5888765030a03143bb856f024208943de9312818b027c0598257162207a406280d10eca153c085848d02aa0e6405187bd238a31d465c8beb198630bc60941558916123c0c5856e8167095c085806f02aa09340594155813e143400b95a7031a06243d48255047e0fa2059c06f0216095c116809f187205545eb80b282ab027c03d807d00c226044ce83a3136226ec1f189cb135626b42f1812f02aa4394487425784b63354037810b04b60af41808017030a004422d8123220a140405287670a1a3164051825706d20df41d582250f521ef40c6826f0c1e26ec4cf8429136e26941ed8c8884af096c00b82bd00de0614008845b02464414085830118b2028c28080a5069a181c26387b1013e1434248848f08221f1c3df818d0efa1dec127863d06ae095c1268725065631d21abc07526362e72180c25b002e0af403781850022116c09191050a0202943b3810b0602028c97c8c588603005c0c2801108b6048c8828767069a1244247848d104229341808a450efa160c3df837b06d10c064c6812f134e1fbc04f850f0022141c00b812314861d3c07d95210a824fa43c2892f045a018486785c501ba03542bc945d1a3630c215ec25b0ece173420d850f0d49096e037848b091a13ac04f806f00fa5662129ce5d1ed60694742424f813e122c24684e909d601f4358424d813e122c24680d109d508fe3bb875b2389042e08587790f4608940378011047e1aac144423f8ef21e8c1129598847b054474881b11d6907a66b6806e830b027c0b9c48b091a01ec275410b8ef21e8c037809f19c6042c6cf91c48217122c00895ee80df05cc085848d2bba018c008801500de021c1dc875b05961e4a037c06f00c6042c04f850d091e141c2469137049e056c300858306d905ce03183d5010b01bc04f8011002a) (ReplayFast.packedGroup 6 0x54454441278eaa049a0a9c063091612345138a21145a054625786e51f99049e031807f0fde049c0a083f1082905063dd883f2a31049e1ca839713b503ee07d8119810a018c03f80c50916327464d91c50f7a229207cc06300fe123c283848d0afe160c0a087df2349031606980850ed21d7c0628119073a0d9a062c7690e560312069c0f90ed21d7c06940f981fa03e207fc0630a1e122c283877b0ef2517452d8a610dca32aa07ec0630916123464540fb8ed203e6042806300fe122c051869f0f7a32748e240a380c6122c05140d3810a018c245848d01a6042c0b68ca70189034e042806309161234357877b19160316031807f091629643698a5f0eca1ef48e280a399321c6c37b40858916123c1f183450ad215ac53a875f08ae03d43a48063091602141998fda810b018c03f87ef06b101be304910e80c7018c03788a480eb147486f93a10969018e24880d30ed2123c07c90d3091615bc07a80a30ce601bc03182510fde1234042818509d61aac353869d00c220cc20685f301f6031407e89e913c201d44c240c580de018c12887ef018a293207ec32d100d03ee031806f149e27ac5398a8906aa26644dc828f047221c207cc0a300de018c128882b0d4e0212069c49100de018c12880a3010a1a9c415848f01a61dac1a340d380de0214031825101461a9c419882b030a1a743558011002e049c1de80d301f603f418280f881f701bc0318085030a005c0088127060a03ec07cc06f010a03e47d940fd88921eac03785f300c609444ef809f0a1e141c3f686f901fa092c21340fd869e01bc0428185002a005c0a2948481f70f5c248806f00c6094405180850d4e20ac24780d321a61d24224834f1066061435583bd0be6277c33987ef0916005400b848d0bee13ac0a28061072227141458b2d063a1e0c49b893b1122230c07d842b0656274a07dc2b108ba10b44de40d3802e01bc0428063030a004409380d301f6107c7d940fb81a601bc0318085083e03e6037806304a2028c35388330c0e20ac26389df0c7a03e447488c90936009c60d8adb0e0a3a5207cc06f00c6094424687050a7e437c28f82bb1f61034e031806f144503163a58a450f0a263205bc04b296d028e037848b091a13a404240758e961e12031c06f00ea018c3b480b7018a1c42031c06f00ea02dc062806304b2028c0698829098e153c28685010922122c24790d30ad215bc2eb81df03ba0644ab28c4f1b61034e05b807500de027c287850d0a02122c247875f076a0c9c2b4856f0bae077c1308d7308f5018e05b807500de00440318a8d0ebe0ed405190a90f260314a3540a380de0212031c06f00ea02dc53d877f00c6327c0518829018a28ac1cd87510efe027c248848b091e1234274818509d619cc4cc806100fa4dcc4f589371272224441e9407139e034c539878501ea15bc3b486b120ba1f1450b40d3891e12342fc857e818b143428094fd0bae29d205bc0751282018c245848d013e13ac03e8061030a01bc00880c508e602dc54789e9132e0e8c06980fb081a0a1a069c94101a62a343f7809f04da0044247848d14ea18842bf8a71025e054c436912f22961ab450a89cd066a02d4111906501b1034e245848f01ea15bc2b5876d0b9628a407c89b6816f01bc03a894100c6027c0c2848b091a13a433980c508e61fbc275807d00c202dc3a58781125e24e4897883d01a603ec03780751282018c04f818509161234275806109d219cc06280b708e61fbc3a58781125e44bc49c883d01a609b426386070a9e143c2838a750c42229434e86f511de18f404f85010022125c05288cb00ee23ac0ab853f1b8103ee2458011091e005c090856f0ed20a1a069c4730fde027c136848b29fa172c2b5862b01ea1774069836b074e0e6ca898b2e81a7292451689892a260dc40a940b780de01d44a08063030a122c06284730fde02dca7e85cb145615ac07a8a48816f01bc03a894100c6027c0c2848b091a031423987ef09d601f44f5951f125e44bc4cc8a9104da143400b89b9016e063451e95070f3e363c2ee8aa7139e21cc50b40b780de01d44a08063013e0614245848d09d219cc06284730fde13ac03e89eb2a3e24dc4488999074e0184008848f002e10f406980fb0d3a1da4544856f10ea02dc090831908122e1207dc9eb0ce6124424686b115064154338874d142e0a2c19190fa81a7027c136850f0a02004428386fb066a199a062c09f04da250440f80a304b218c431789990b9617dc64a89cf045e1c5c7a6407580de027c062844300ea19cc0f483c301a609b440f868b0902028c12c83a9076234bc1eb8a8d21ea28aa069c3c303d201d433980c508861de4037850d193e360c12680d301fe03f41a683a901f629ac5348a65132226ac3a58781047624c449c88df122a2a8430e8a330bba1eac20492e1242611ec101948481f7031403a81e9078601bc28685010ba2327c126844302aa034c07f80fd1d6a19cc248848f0aae03ec4dc89b717ca24c436988df13661dac86990f707ae107207dcc9f01f6265c5f289991262237c248848f0ea61b4c4ca8aa10ed6434c4c540fd81a6031422183c3049a0554037850d0a02174412b83d702a23d5c75a823d01fa26aa0a8c3d70886055428685010ba2027c00b82550312419c1138eb501fb05444c080fd1345095e03a81e90786)) (q (ReplayFast.packedGroup 6 0x1a9c4524063aa02010a008c0bd0086005400882b28087010c00a807d00c61aac14c8a010daa29fa031c07d00860054031809f0916004467f869d010e279c50083290dae2a24140807b1b0601fc21f8ba1220a0cd40aa8c67010901fe67f8087008601f400a869d1402279c36b8a8900220a0403d813515161d8c1948a87149603e422d8a6719120fcc1ed89b51472173494a407d80c601fc248848b091a034c1c5854d00fa329cacc88a50cd2044c3ee822480fb010c500810b00fa0eca07ed55f1e06462a07cc34d00c601fc07c8832818b19e4aa48f74817b122c24684e90029010e05e8015013e122c24680430d563372021c0bd0ca6031402180fd00c6122c64d813481fb018c287848b0a0e1bd47b74043817a03145ed8043002a027c18c8d83066a280c4e98087051e04d499a83e9112a116c0c2893b13f21d0c4c340c597b602f4021801500c601fc2458a03140a0e2c4e9808721860a3c1d2893711220aac38380c515b63f8205ec653017903e63b38cd907d1034e0b98014810b018c03f848b091e1d940428568818b018c287848b0a0e32a205ec24f0029010e02183b3008619d4329807d0d6202f4031850f0916004414482c518ce493411240bd80c6143c245801105120b243b3807b06d22db498c86a480fb0054031807f0922122c247848d194e32943df8fa905c23ddc92284ec80f7143caa6404380fa0c7403e807b05465664043865300c6143c2458507026a1bd454786e519564934021407d80f601f4147806300fe1fbc1d2847701470ca4155408780222d8203dc015013e01ec3558ce280f710d4329801500c6143c24580110a0e01ec3b186ab16c204d437a89ed0dca32ac581407d8ce6005404f848b071601f42794079835a0b9404c4017835e2fe200ac01700c601fc06280871036122c051850f0022005428380bd01f9005e031807f018a021c410881b0232122c2468c9b193a028c00b809f0a1e143428383bb01fa01e40938db7019a478407c8fd106ce3dc45a5878b01fe47143028b870f5e111c3878391053a034a093c48b00c6027c1348f43028e01fc40d86070a1a141c0938fa5035a050431086051fb607b41218883109a0b94a7441418916018c04f82691f4a01fc41088270a1a140431585d9298a0c12093c48b00c6027c1348f43028e01fc410881b0c0e14342808507024e3a647588b871fba18acaae8ef503e2312a093c48b00c6027c1348f43028e01fc410881b19363274303850f0a1a141c0938fdb035e18ac30280f906ce07b43c58243238a220c3d780a910f20efc9508ef4824f1434280901a810f122c0318fd10916018c062809f010e12347e380a3002e133c07e836700f21ad4245848d00c63f1c267836701fa1c6c7b880c71696049c38280d2824f018c03f85070cbe0d6c031848b1936327403f850f0a1a141c07f87e1110223d441540ff891612340318fc70096027c1348f43028e181c28685011fba18ac84e9330810f018c24580a3002200540938fdf028203f407f80868283122c0318fd0824f124424686730d2619fc34b8a87222627a208cc48b091a018c0518011091e0054a2480fd01f23f44043836701ff0b4407dc71b1ee1031607d850701460a6c031807f0a1a1244245848f193a3f443df8fa5018a08fc40a80b310461ef44e585fb1fb63f743048331148e0f6c4fe40c58146122c0318fd1018a01fc07c836701fa123425080170fde14f438d8a651ee21d3c1688b9713c503ee051806309163f4429e832514f503e6031848b091a514447140d380c6365205ec08704c63f4437a80b58e0a3f82051c01701fe034c05a80a3238a295c52980630a1a140424580bc816b005c52980fb14ba1d3c07c80d301fe018c03f87ef013e143c248848b091e141c2468c9b1f8e1e048e2892f12761e5c89788c30232297c0938a3121a629845538a0f0cee3f849f5812b0876389c05a89c2824f297c031807f0fde143c286848b077e1ebc40f87dd14823f841d087070fd5046606980ff00c6122c64d91c500fe124424787bf0f5220947d28a31101e290207dc0d301fe005c52980630a1a140424580fb14ae028c8e280bd817a1e8c52f85d10b5e3f6a05eca5700c601fc2458a611396295405e85e31fb903ee031807f10421a7a069c7330e5a034c11f875d06e9034e07c80ff00c6122c7ef80d30c960dd207cca5d0ffe32da069c72d00221d8c1128288818b14f453c40858f7a471200bc063091603ec14d8c9d002e018c03f8085018a47143de8119091e122c2b780d3013e143c28685010022005428385c70bae045c0e98087117620cc2d283372451005e0628119091e122c2b780d3013e004400b840d01f201e413d812081f304642068085018a471407c806300fe1ef43cb80fb091e122c2b780f501a601842d4850f00220054283808702c224a40ac812702a2169440f839105160a740a08a8d145627ac34987511fa23f8438790fa8283018c03f87ef135e054c0c689e9136e0e5c1fe8140831b018c03f87ef013e1a4c9b988d7125e0f5c1fe912f174226848a589ba82a712442468a2913ae054c349880b20aa0c8c504415180c601fc248848b091e20ac869842102a220247d2415180c601fc3f78a8d06aa28ac52784751479049e031807f0a1e122c283848d1282206ca76869b0dea054c0938a731522) (q (ReplayFast.packedGroup 6 0x471a17fc71b1f350276067809c85fb024c3398069039e4d620a9c03303c20964930815284b309640199319058a078414291b10c96191445a836906f219c427586b48143029c050425980661464b0d80a181b6028205fc02d04b101a6034923700d202fcaf540ff8a3609b205fd23701fe056405f801b05fe0bf402585b900661c6c63d8ee5233e46dc0088f6b290a0c34aec8f9d069a145c13642ff85fa226438d91df20ea239ca108f7085fb05441128acb28420bf205fd237017d08c602782ff050102fe05f815111321c6c0bdd1a11c3102fe00d817b098e13241188305194e02fc7154305859647841ab423189a213248d08cf682f703fc0ac817b00361c6c11880330f4217bc6ef8c05233e576418594850512050c8644231a342383a0e4c6c5283905ee07f81590a3a4e9c475884711d2232443c823102f6468436282dd01b60efc0e4928706a908c6475884711ce234447488c92356185c38d83050b224684601834a82f714749d388eb108e239c46888e9119221e48d5861723421b1416e80db256a0efcb0481c903224a2c0bd8cf51812387460392a129c61af435f94190262154a07fc159066e08c4193902b0e620334025864d27820b1430180ff06760b9c83d885b108e0d146a7432784620c9c44c871b1f310c9e0a88231846213247ed4231809612cc1938231019a42d42828717205219e48174231809612cc38d871704623e5a193d237014e1b7406d834f0e363dcc69183271d090d3e01996090d8a0b7495a80a1038613fc833812a866f48dc12bd61b0e36385a034c337066a056403482570fc6012c81585b90e0a145c792871b1f421cc48e380cd038635846cc8ec884af1f8c02585490b721c1412b434d9eee17bc74442d5a9b21cda12bc61700963fbc1a68f25099217bc88784b31d9207b48c8904680eb1c6c70c406982b20d3c3828069068e3f8402585b900ea0b2c2f7942111ce41d483d82e705aa39ac38d8e8b019a059412b42d5a842239c83a907b05ce185c88781ed0096132425985b900ea0b2c38d82d5019a0cf216acee7278a3e7a03ac04b00ea34dc77d84d115964eac25988eb03da3fb442385a3038a4f0c74e40758c2e012c04784c90bde508403a910f096623a4473877303da07cc0fa88c920ea234483d8b6705260b546898d07278a357a034ce450e0a01a21abc71b1c1d0d5638d8dde8697185c06d81c90e360c147078cf3180213d20e4c1c919ee387402281c52c12378a0e4c4c90bde0d2c6ed8de103924ad21a5c0332c1233d4b058df680d3185c71685ef284237bc47491ab00d233f438d8e1b019a4e34b04834b1c4a16441824069a84223ac42388e711a223a446486170e3601a20efd60903bd0d3e44c93db02010d367f78e55099217bc8b68ec903863c921a5cdef038637f2184c02d29ce576c008830886930084ac143478e0a40b21a2c1c51d690cde61d83358e0a373a199c7051fdd08861c7838904424622198c5370b2e461428c82670d8607742b291cc865b1464195c6c504cd0c9e013804b0992159c0a58845108620b49d288c911ee512a192c71b14c50c7678d907a82cb03340e48164861b3bc49b1949e860b1ee48cd43018ee61dd425842fd8e3634720a7c53728be4612034c4c9008a0084646955f00d2053c24d42d589120084646949d024e22b4a45416191d6211c2648493008a008497e81608593153c9594137836222e4aa240bf805202fc09b42bd81224e7215dd4bf08c50ace29b826485631ee42c242a185a200bc3268284853f14dc137429d83da0b9c25b401180222e4a14dc01116310a660088ac68517004496142898022112a0a1c01102850a0e008886482670044099427d802241c213dc0112b790436008810c84df00448d3426d80224232134c0110f4d099e00893dc84cb00442d04263802209f212dc0110a25042600881088033004400c42598c9a598208ec011005e139c32682cb04b255e4a559223023a0eb4432425989ce41e2058d3630161095e8f2833884ab23243c3425182ca0b0c1c0840f2361077e9a98505179e077c0088029256a0e0405095d90a0a0b64acf84450e5a1cec92190af02124b3c328424f8a3242d2126c93525dd092e16191e50685090e2b0864928dd02ee31e80ba847f10cc2e9423d899258ba11dd5d9290908e69d69548845f08bc118cf950d8a19e2117c7b70c2a47e48a342278cf23e52112c8e720ea477a0f4c1fd00dd077e39a959e83a71eb416e418da2a64a8205cc01124c2145429d84a7094a191c2df80b915fd030e3f080c28313067448541858bca50620b9c6090be9030e022907511a22f4c72c955e80ab0c1c061853b00a905663828cb302b1058601084d100c223a447388c911a2126c910955e82b31c6c79641558b2e4f1a0a9c64d24fa25720a8d1a1020105060dc9234826b06eca97412786920d2c41a40858d02021208ccd330227031c713410b83fa14b40d1932481ff4d64a7e946e81f308c469540d38b4e4dda05ec769240d02ce0ee859d013d028e2a794aa813f0044074803103123fdc9618228810f3c1c7548e3b20264c146e04003809614a499c8003264d021614780a280ff004422690d080fb0e7c5be90e680f70654031d2e717b9010e294804723a241ec0fa923e802b138ca3340118022010c0598c5080230044021801500c6) (ReplayFast.packedGroup 6 0x14ec05c815309e101be02a85192ba6002a034c1bd066d015602a80690992133c0378fdb113240aa037c4cf09a2131c1a291991ab10156049805500de095c050c0cf014101be04982572c3601a47228055037a0cdc0378069044a009c28e87130096023c02a8489095a04ac38282ff0e363e6438b8f9502c24a5c29f8f972402512c24d86cb06b222a42f085df19b602aa037c09304ae01a40be822700a901a6061806f01ca03349c680330126131c26784012b1601a2061c06f01ca4e3404980c3037a095a072c09304ae094c07284c901f5039603780cb018602860de92b480df0284129809304ae01bc06792b5037a0392050c09304ae0284129834c8143094c06194ef018a06f428e804b03a60c14843885920ea1c5c38d88c911ce3e54974954901423dba0e9c04b037a01bc28e8305210e41d438287170e36239c7ca8e8b2a92074a129c09304a608bc12b42538126095c28b8253099e3324061425385223a0412942918ce6466426382538016024c0348227837a4d620e9d2971d0d071646392010121067642c88d30401061e1e9831c81434a5c7ba4091a0ea2344100400b80aa146400580a101220b4c6fd4153a4c249bc3268af10955028638984ad00660154048918d01420184005818702a61c147924187a46e0242050c0330016015428c84ad014242d48c680cd246e344c38481531a210286005871b1a16002c38d804b00aa48ec0ac84b31dc6146419587051dcd024638d8edf001701540ce818701220284005851905a60184116806f095a48dc6f7870902a637b2050c055033a061c0488061045a01bc256935f0e261c1491b81531d9102460c38061033a08b438d80550a3201bc25680a10016377c8d08e8b0e12054c744400b808a024424480e1038a007c3898705108a210c00588d12abe0a4431a8252814300cc030822d0141061e0e9818700aa146416990b5019a1c1411341d3830e1c6c02a851906aa571c70a4187833a08b438d80550a3212b43898705030e42d4066923702a635820c3c1ef03c22f7442c887900de3dac0cb8e8301c205dc1df81871f2506760ac8ddd00ab024c12b80552562030c78880c300aa08940708517047a1c6c7b5819d0e62030470b824d1f2e586407cc53704de1b140e940558126095c07c8055018605f638d8f728187024c12b817d2562030a0bec09304ae030c07cc06f01cb033c85a85052a9e00ccacf872d0e76257432882c523620b3c1b440c38e26039402a809300d21c6c76f851d09121644070819f1ee208f438282b50e6223a406580c12a921c5c7ca80c31c3243bc025817c818703e46908e151f263e3c06188fc856b21e4b1a82bc81f3145c32680f915d61ee48d94253906e247c32b423d83aa4d62117c0cb0e6107a68d08dde81cb01bc38d8e8280ab024c12b81e9045e08f43828713019e42d428284ff01ca1c5c1298055208a59ac8204055a8ba0152129ce4d2cd6394211ec22f019e42d428292b503d201bc382823d246e3c7a11ec191047a038412687130e2e094c82190410cf240f2129c2c5276640ba11ed2371d8108be0f4822f0e363b82117d61b1c8a1c14112871b1f3601bc249823d192e2aeca25422580de1c6c74241e9845a1474244803303d24ba438988c7119641d446888eb0e2e1c1438d83632a921bdc1b38201019e562c78c8479071a37ecb3480551e4907a603781e9044a033c3898e69058a1c5c9d98e6c844b01bc38d8e5c83d308b40378705045e1c6c38986f7044a033c0f482b50e2e094a15ac2c5056a37b4616939b1d91094e9d9833d1be20c1c76541e98a3a0084389848903d22b042a8949d09360d6436582bc844b1474010871309121c1438d961b1d16377c0f485511d0e089455d86b9293a126c15e8358845f1c14019806f045e033c07292b504a60b0c24984ad06d656cca5f82810ed62dac1a1436b85861c5ca5693b3059e119c12e8c37255d094e91b8d06845f01bcb0d8de70e0a164403781e90e3634047458e870196553c129822f1ed508068e8907b0bb62d9c21b82930262080448d887e86cf586c6fa8ee715763b8a1b1c5550122164495e819f0d9a1b2c5de435b8e123a2a1acc85911a64032126c04b049908f67c68e83047a18247c7406fa63201ba198c62306610d5e0de91d480eb2aec9008d2480df024c03780750992133c0348e8117aa3f7a04ed2371fcd01d6389809300d2073c018809d012601a403a806f0e36073c9ac8f76864f00c48cf830f061657641c88289219101d63898075012601a417ec1cf066d01d6049807504af1c4c0344227a46e33f2095c71b1a4501d63898f4700de586c03a806f044e43bc0e7871b0255089e38d8d2680df024c3398069039e0cdc03740c58e363852037c327246e0bf41a6834f04ae024c3398069039e0bf4193871b018a34741138d2503d201bc68581ed2c09089e3628717044d031619380930ce601a40e7812b018908962ee85510c2a089a062c6c5044a1c5c0628f94869f1c6c1a74355ac3633ca1a7d61b1c290d362688ea48697080c67d4257812619cc03481cf05fa0c9c12b83450e36348c7b9812b8d8a0084025803105b2471c16e830f09fe1c5ca7f812b1f2a210c46387dd0c662ffc0749212868b13242688d34866f032c95a4327812619cc03481cf00620274186c7050e363e4a182c2e726c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c00894150006056403990d702ba004c0e8809500f20d84016819126160b0c068923d009e014418c85d517be018c2b4926b034215147fb8ef6812b0c642ea82e5190e3ce203cc0fb008601cc008800302b2435c18c85d505a6505404c884b0e2e41d483d82e72bf622fc656925080c701cc001815902ba004486b801303a20452001c2d30022505404a8003035a3e92001c09500e60b4c0089415000603ec08a82e500f2018c4258d191de9000e008924500060b4c00894151fb5000e31e80fb012a01cc1698011282a185c00180ef160a2f62077c3190baa0b0c01682e5190e3ba4140912501d25764921827a812b0dfc039c04300220b0c03982bb00e60b4c0088113012a06cc08a409585a6044c01180110086048c0ac80ef282a0254425907520f60b9cafd87171fc5048e077804b05a60044a0a851d0226008c0d38bbb264a07b438b81231fba3f8c46280b482471474169811322b203bc425907520f6069c0258023264a07d411680730086004400581eb05860184149867306322d1c156888d112e2d1c14683190e0a0bd2089c2d30022505474c40ef8086004415080fa80e7010c00882c301de01cc2e1864d022652640688505060501ce00882c300e609d2077c01100860b4ca0a82c301de0564068834105ce044c07d907b10b22134ab68e988227139c326821c81f70b4c0089415022503be008804327b601ce039801100860b4ca0a82c301de008c8ac9327109641d483d871705ce24fcaed8efc81df49143258645058600b414094e7079a556c18c85d5183e490c3a3827b01de0e4417b893f0e2e3a7a039c01100864f6c0088043063217541699415018e0b0c0168c0d0e2e38bc49f92452ab60f34a73828105ee1914325924307221d1c077827a8087004416182d300160ccc07d8191008605c43898367032200b411681af035a2e547df80e924fa158c8ad8123025201cc13d436782b203440ae923d0112127c922434185860d9a13ad58702b103ee00883190baa0b0c169851d008603ec389837102b203440ae90d70112131c1b480991096213438b907511d241ec8e8853f05ce07b4303834104ea33ac9284371866603ec0b8871305a614741b48099109621444269075212623a48e88ef103da1c1438b8383206e40c481c88c520550da60b8801105a60a4e172811484af01e442688e910a2424c1728617274e131c12b417186fe010e008804302e24794a56417186e2010e199801105860c6401682d3095a056407d81710e2648dc922828109a6193c45a836907263ee417280790e0a2e9c4258ccf20ea010c83d8293051a2e2a1c1c617274e131c12b8fb882e3056407d871305a605c475c8023264e3c520b8c011058600b414094e7079a556c92283330632175416981712bb60e0c17392ed22b10e0e6168e692532490c078827a86ff339c0084371a3520042199c2d3002250543899237066500461b8834f06de0b2c339871b00220b4c1be8e7b1ee10df617294d91ed50dee3898f7686c306e47d241d186c207447bf41539c563fc47f581531fdd0dd62ce87c91f450c0e169800b1cb650741814371817e0dba008c36f017e00421b7c71b038b1c4c7c840fb8e3601843898b8c81cb1444072401180223dc4008834f01f60b4c005870f05c6066c74c859903664e64425907523a207b4b168fa4833705645a481a7035a3a740e48e8c80230d3c07d82d309921c4c73d871b05ca3dac1b7822d00220b2c1b8819b0e0a1b540e2878686e31324169871b005a0a1431e87050f0e3a2c9008abb1d0d0046639802d18f63a242cc95db29ce0044a4290ee86df31cc0168159078a069c0ca8e891d0a306472e82cb10c6507414280f10c9647a207dc2d3069e302c07d436d8f6a482215dc64d05750dae0dc8f6a86cf03448404363a79e1bea1acd0f729590d367f381b51d390cde2cc963f02b10cae0e48598863f02a42af95a0862f06e40da81a31f6e3b447464307a4021e1a182d1e506750bfe016828981d20062055c515007602aa113cff7044d05161b080370d8a0b74a7382d9295e0f1ca42828924861b240998143028904ee1e6959b1aaa0062026c04d005a485400c813b23590a7614e914711ce41d446891d10bd22d9a14ec5e10bbe0a72169c2ff246e0b4a17fc00b2bd50b4e0058334856b0b14ac2429d99b64742108c0c904210a46268840510850a2e3138515038216749e985d70ab61ef432c8746830b41d4468818523a109664688127292a1dcc05640fd803a1344025808d0912462c07e884b109a1dcc09380ac84af06bc3dc806b01462f62129c4d1011a14742448c11109a02542d688a90dc61b7c83d911b2929089e1458228844b41d4824417d891205f20e9c5df111505f644588d111f505b6a42924323450586078923882a71f8436280e5809641d44689087053a4742051c63d014502e619192ec80ab2b340ac801d09a2012c28e805500de14fc303924b109a2ba48c5809106523cfa037c8e911d62134423918b065245f202ad5490c12239c89f9075063e421a005c4ad00aa146403780b9006642d48c69065019a002c0b6923704b102e603780550a3200d485a9065019a02e4005406f80de132438d8f710e3601bc26784d11f22226469040c380520b2c14291b10c960da45e18377062e590490982d68173131c8cc8e808157) (ReplayFast.packedGroup 6 0x2562aa8bbc8123490c14440858a3e148c71a4079805a0574ab881bb2986081c5e3407580563f02039c6132b7d002e294804b0015019e0d28d8880c707dc1354043998625fa008c27f16360894425400b83de0632001c00b0022000c256940d0085002e00882d300c61c6c001800b0086019c339864d00e6029c07e87170daa1b5c9ed8f9501ae01443e38b1480e7004403393db061a004403393db0022010c38d8003095a037c70a8c750155019e03392370e262f32033c2d300c61c6c03380752502462c028871321de0cac7444067808601cc0ac806700221454169871b00f206cc2cc83751ed501e616980630e3643547c840678e36019a039c2d300c61c6c9c0806783d20272021c01100ce4f6c38d80431f19019e38d80430e0a1c4c82092371f31010e1698063003a1344046851d09124efc021807500f2462c0398ae90a7e552412985ad0e261b3c048404380c60b4c008871b012a06e405680430c9a4f6c38d806680871474169806309a21c6c04a81b9010a4efc0ac90ef008649546134043810a018c169871b012a02b40d1801101be12b4268851d277e056401d87130e0a134c72a8ce900863c92056c51d05a6018c268871b012a06e40d181b5277e056400880ad27b63dac6ef963f1cb902b616980630e3602540da80850e261c14764409d86b63a22042c06309a2147416993bf011a122436e871b012a068c0428075231601cc389853f2a921b3c2d6809191520672042c2d300c61c6c04a81b9036a021491b80110e363dac3898b1302f5021691b81e880c7018c0018d0480cf566c7b54063a46e000c38d8d2080a30b941718f6a80874bdc18f85110c8e18ea008c00305a6002c256801100a21344031871b0122462c02182e5014e1c1438b86d7013a22c4256800b0006004402884d100c60b4c38d809123160b9402180a700e61c4c28e87170dae0074940853f1ec2056404e86070e0a11b4033884320ea061483d815305ce0b1419d4067895a002c001801100a21344169871b0122462c1728043014e01cc28e87170dae0074940853f1ec2027436780450b520234244917d00ce0a8c1d1833b05ce41ec42c885b1152235414e9495010a187448a8892813b035c7b58f950f8e13ac57e409185a6014438d801d008a1344046851d0912212c427884d11a2211c4749419292a45f403387050e2614fc1d1828f025e0aac4468919219e195c39386bd03a615da021c2d300a21c6c03184d10022023428e84892502462c1728043108a210c42388d111d65064382853f0aea1b3c45485df012202740ac92371c5a45847f6409d832a48dc7168fab16f63bea048ce0f23423dba021c2d300a2462c172928100c60114268917d0546010c048809d24aa387204ec09105a60144031928123161344022917d0546010c008846d297a56146068de30b821662048c00b05a60144031928123161344022917d0546010c172815927020244a5e81148123066c68d8de280870b9438d804509a20df47078f6b00864a1419b407585a6007402284d1011a1474244884b109e213483a88d1024e211c83d8301292a45f41918681015901ce169918b003a0114268808d0a3a122447388eb20ea2344093884720f64744180917d00ce0c6c146812d086e508c1d183730e12226a031c2d300a2007402284d1011a147424487130e36018c73d86d50f0e231c464825880c70b4ca0a80511aa2031202ac46d05f6556cac2916f05b20b04285915480a3018c00182d3282a0144382871b1a5101461698051282a132400187131cf61c6c36a80750f0d014616984c90006055c028401180e602740088fdb01221c3c02a409185a650542688c7918ee1c4c73d80ad00df1b5412a405589a2012c169871d155630bc0378e7b0f0e437c19488f710865942008c09d09a201cc169851d277e01e40d18091002252f44218847052241d446888eb2a921c4c100401180aa0b4c039809d00f20044382834c80ab48dc039809d00f2064400882d3014e000c00580d700aa3dc2048c2d300e6027403c81b503720044268851d277e05640258317190a320430495492656239c83788ea80ab1c74387805480f313441699281012a02e499f401189a2147416993bf1816308400880790e261c1436a83070121027600182d3013a34d41a28157000604aa04ec073000634cc169941505a6302c03c907523a207b400184c91842343c6688159037258b4902407989920b4c46388e7293616c486f407385a60d3c18c86f700e601e40778e291942027407d81131fce1c2415a8fe482270644064917f2482083c1898013027e08149358aee81f7328418c86f721aa3f94382820b1fcd027603980ef1c520d3c68d809c81df01cc71382d3069e0c6403c809509a214749df815900e603bc06481a3032214fcaa48607062e11b41088273040a3be2077c34f00f2134428e82d3277e056402288eb108e45f41519584812b0b4c00e804509a2023428e90d52502212c427884d11a2211c4749419292a45f40339549051e0e8c09782ab111a246486785770e4e16340be865680f301cc08c834e80e70d3ca0a82d280c7000c69940518e360d52021c71b1cfd0046a3085b12281000e008804327b601cc00883190baa0b4ca0a800302b2057486b801300a2013c0e8809500f206440778063034232747258ef481df)) (q (ReplayFast.packedGroup 6 0x24c3d28142808740640f2807904ea0954b0d827705c60b2c0168e3b01e23ecc01282e3012e212c83a94711fe6330caeb8f0700be474493781870c9607b40b0804281e3520c2a7925d0939017e16581ff005a3fccaeb8f0723a249bc02f82870382061c101831d03da0f4491c816d01e247c20f2c1e500f2087412ad23b1b81087680a82e300a6251438084c704b6405a0f2c079247625340a1cdc126fe405203cc71b00f104feaff91b1236e0bfcac0408d8a66581a03cc0451fa240440818255028609d42c5961b011a01e40f28d43043a405c36285330cba04fc57a82dc827f467c36285330cba0c3c173945d027e131c853945500b60ae43c686b484c730fc48192e884ab09d42c5808d00f2350c10e95dd027e0b9c8cf9016843b121c12a92ac827f00fc010852d027d050e0468143055240520a1c7151a9104fe843813f1afe2162081d61b1c7502de25e9455052102360228fd120220234b0d807904ea02dc08187150e0e38fc9fe8e408207040c7d980290e2a050c1658ab129ce09a20a1c1031f6600a42d58f51198e18340fb91b71e16448ca1381451d5d040e17087b902063814a4f81b108aa23fc482890103da018c45b88cb0e0e100c72083bf27fa476c71f8de50c82250a081c1030e0e3d4c9fe87151ea102de1498086811b40447f982752c3601e4022821d1c7614942c58487011e012c04681431f6617b4131860d03ee02dc994857510b221748d588a9121a4b5c35c85f10dfa002c8db94e705b2088c7318f0d18864324a4242639ea631740a2919f236e39d417390911da5050e243858b011a00a40818f5318ba316c8cf82e720f621648d58c3f1cea0c9caec81432909087603c80cb2a9e1c547d987b905c240541c082cb15c259dc94a40798e3601e46e0408d84aa44b203cd0110516087413a80791fe60b8cb0d8e3b009633947a64079808a0a2c13a82e31eda0874243961b011a212c42a82bb0542162c1718f6d10a2424c13180790d720b8c16c82e707de38ea03cc2e31eda212c7188ea1219a01e477f42a19b8240441458275043a586c243808d05c63db4425885505420aee2c5954323e62392150c6cb2bba20e2145c0451fa1087638d821d010e09de9fe95d684c706d488e85550da10876043804504ea586c6e0821d2926212c83a8d431c76575c2968ed5242d045e29681128223014c088811704c5096eae4927082270074089420b806a145ca9e816f22a21da482691c7022215b20f8c0031ffd0306060873083a7000c6de41b798a6465a0c2cff70695011638d804482df014cb14413b8c4e07642388121290653b413b412989fe54f2022c045010d02ae8a680ab025100ee01d813a826f06e484a81408243189c3e386f2820707dc47f40878e2a4052022c087270e011206ece790a6a21ac0e9825a817f00d4435816e808b021c28b80bf04ea03746ea8ff301ba350c808823d1f66145c3268aeb0a9e46642638045155e3aa2022c7b90b16011400f81b70b762404423872881bb193406e824303c250340e840dd9a8618ac28b803520223d3415080dd15ca3ecc17088ff08aa1ee40f890ed026e3c1c0a38353237d03767a681672c462ca2043c0bf04ea021c270864d21d60a3c06e87071b8d03766a1810324ea212c83a84e12bae4afc3be8745001a460c17392ff1c7502ae8658120810f370405f80dd1a86021c93a884b10ee1c1c65f8cc324c2193493e901701560a2a043c0bf1a8649d4428909310963fcc046864d04ea1494808858b0622405c043959b1f661ee40dc81412a7e46842a78e3b21d6131c0c24087811a162c18890172a861ae429288770c9a3aa40da91a11c76021ca0e8fb30f720504a9f81850a9e131c875416b8c4e076423887c704e209dc41983bb02d5037605f827501ba3d3432682bb281a18ac1058b0b0da640442c58dc11a860074a4842bb82ce0b04315820b05750b0684c84c71b82350c96c8ff285772a7415ad6231a850ab617082b71f65096e8f4825a855700bc142428ba032330c043828b202d0a861058f4c853b014c865854b04c7098c749429381960942148d14d2c650a3e270865d0a66337c5dc410389c2040a134d4d9050505be28b853509c2521c83180590982196ca3380bd04d2150c33082cd08c218ac0b785811066453c0c542759f1e1c6c809426b820a4d242dd42598a66017c137425590c20672129c7d1214a193c255407383ee551c997807284a31394614423389ae4502112c5092315087600e80251a61015e02b92ae84230b841b6400b8332002a107c4d7069103e613680f883d31cf40f4420b8bba085205ec77d0179081e0668250840b14c431640858a3a0212100c03b15f507ae016840083d31cd45c041d389c2128a0e8c03312b906ce24f867a833b023c341419b9b460dac7be406380c6416c702405782b6015ca579072831b15d4835417b82f63eca007c10f001e0a020bec02d058e0eb4040417b9f7213547d241738efa56d2033cfb3067e019c6e141718a3e05ca0aecbb109761e544008bb282a703a401b907d025104fe01f852d28b2215c843412f829600fc62f412b89b63e4203ec23300f9048e28f91190a7d046630b8d9a822700fc00b40fd9b8a3c2c775901e81f707bc5c140efa02638ec7758f06818b4ff47c840b980ea0e42056cf7d22da3b6a04ec4d51f21) (q (ReplayFast.packedGroup 6 0x21a033c625029e019c04b806f1fe5025e8ca8e3a80df0b8c94b805f0b32068c62081451cc5019e7f985a9252e019c17191951c76017e3f086250a52013c04c81ed1096039449e405b80064012027c1630131010e027805f006a145c021805b00de3e0c03c8097008607147c1409784861384a43855b01b901be02d804f00be02740218f95012e01e405f81c480b7013c02f809d008609d40378e151f0600d479681f700b6036c9ba90b30446059c0778a9480b707dc02d851700f254f49ac81cb0b96173c1118b830dae2e22037c0431f1a0274027805f020201bc04e82750086013c02f820b000638440ac8c6918d601247b591b7015a3b6c26385b9290e0014164406f813a013c021827518de31b47958f851c2618342c580491f6618ac8db8edd0446066407d911f0dae50c202fc0431ee209d4021804f013a3e0c796805b0152586c70a81f700be3d6c690405f80b61c4c02f966303ee01bc77295370966164c47488e7000a1c140918879223e05fc0cb86fc80bf3e44029802900be01d2024c52d0c1a162ca4f804911fa1aec293404983ee162ca4f81b111fa241c83a88ab0a4e221c9948047015e17c435f82450092500c21c928c813b013c0218f951f060274060961700f2145c12c8f8c818309d4021804f1f06027405480d701821384a43828f2c2d03067c1812b2a92030447390750a2e385485f8cc91dbd035e1178d20813b09d4021804f013a3e0c06b8ddd1f19035e7b8961b1a42135c01084870b1655248a188e71c2a1b2c4a940a980f23e0a04ec2750086013c7c180cb005252cc91d8f6b00f202741498f8d06f6032c13196311d050276149806f813a3dc2028d2a90db5013e0218da5009e09d404b8051008602a403c806f1e5a035c38287131f220b347c940d781ae34840e2927b1c2a00fc5dd8e8281af147c382871301ae3e340898e1481af348c6798d271a5206bc2708533031a2ee2037c05b0a3e035c03780f12c36038a078c51f1a42496c7b840e391d2239c426907522b203c407195471bea568c6ef40f19a3a3404a3680451a1d01be7948d1709ae496c119806f11d1035e02d80d72c36040c70b8d231ee607dc7ad40d78a3e3ca47978d17004a03f2054c043012e013cb0d80d900f2018e12881c480b71844796404f80863694078806300a2010c37b8f950216586c09094830ebe1f1c2388627105e277c0ec80d7009e04ec0b5827304e255f405493430f1a15749eb92db00b651cc869410b81e2018c04b827500a2010c0a08f8d0dee042c0a18d211d0605c426384db0e0a24447c8865d1f25050e02c8e790075042e37b80d70216348400e858b1c2a3a0c69d81b528363b7c2c2884b037e1b344ac89528217348400e8e1518ea00fc0858edf01d20f2485d41419f1a040e7b886090a3e009469080fd89ae08cc36a914281e3025c021807880c7025c02180ec80a3010c13a805100c63e0c7b88079043e0712077cf2d1a42052c74140c58ef6130a03cc0031ef5018e6d280c51f05014602182752c36018c03b8f83000601446c98d671b4618440fb8f5b19da014c3898dab09ca41e2028c7131f2201447b6884d11d201e40778e0119e6135ca9b40ef80a23db442590751e5a551c6904079800609447bd406380f2010c7ca8275012e369428f961b090e3dac0288f6d109603b407781c100c633cc6fa93f50d9657f2031c0631dbd03be61c80511eda213401286272c36348470a84d7249503b638980031ef6598c7c8409780863e0a03cc04304ea01e404b40c59ed63e34028858b0c1204da04bc27500863e0c6d28f6b00a23db4428884d212623a404b95491f19025e26b853d1a46162c0a040799f061c4c3828079018a3e4a03cc0031ed6066c6d18f7d004a0ac2027c1d90c4e1f1c238827304e220bc227822a808b07342ce804e80871c6c02280431fa1018ea38884b1731017e165813e80871c6c021404f81e2465a021c1030086013c584807904ea017c7aa8d4d2a8e2164426887924ea37248598eb326da5754787405f8086013c5848079049e09d4021804f2c362c24243805f0446018c55c82e30d9e33bc30f8d8880bf01e4021961b00be0b847d988630796576c3e381cd22f603b4211843f0451017e13a80790086013cb0d8f4d0b3a2c2404b8ae701de07340788cd303ee017c15a8a93034e3702078cff72afe489a077d61b15ce2c247a68fb32422115407782b519a62a62077c59d006e071c11340979e9a07dc8cb82b517e1017e68182251af1013e13a80790086040cb0d804f0052146415681e11f6657541118063012e471c0ee87150e0e017c22a8b7f0316418403a9014812f07847d985191e9a3c1c0cb91c71fe6077412680e11d5101d61658ab080bf44447a8404fac36025cb0d8077009e07347d982e101de3d32027c04f0446018c02f82cb156e0ca455c404f810e0f3c2ce82cb01e22b9c03a9563259e004c027936880eb2b9c7fb8229071e01d2078c2cb0b3a00b486287d3002603b4967816902fa0a02077c1f708aa2ae456a8ae71759025e6e080ef1e99017e38a80fd1ea1010e80c961b1c7601e46ee827500f2017c021804518723704296862705c6009404b884b109a41d46a18707217e4bfc17380f12496070478340f1894249e480b405f808601e4b0d805f01e237746b440f19bba33bc1548dc480bf) (ReplayFast.packedGroup 6 0x16c013804d006a016c01380990156005402984e300ce49c402e801b062a15ec2be83912302413410c80f281571c6c01a8099002a016c9fe80fb006a005402d8027014e02ac04980d90132014c2719271259a04e494783b700ce006c5e040ab802a026401a853322ea198c02984e300ce49c402d8027003600bc062851720c6521c327816f017a0acc069829d01ae044405540c580b657aa04cc00300b60fea038c1ef2cb501a6063806880b748dc00ac70500064014062870500b6005401a84e300a6019c0178027125601c4068929123724a3c1c3838501324b7c82b872f2955005608680e5006a043c00a84e300a64cb401dc2c300a600bc1408133075a00ea087c4e3019a418c0d99486821b005408c80350036043c06c810c823300d427180530a6212fc2be91750036043c01782c3265a0aac31b864d0cd60a041bc803b84fa05a200ac035018e1c6cb0e8705006a031c27184dd0036005438d805300ce36b47cd8f3304ae00ec7b5410d806a00bc271853100a612fc2be92cd182e455c08694aa8077413401d83090a95044e08c8dca821f138c0298531097e15ec8ba80670a2e418ca4386370ed209943a340bb83aa471a00cc03301760062006c65d001a042c02140bba63241942a540358e3602ec91b8034821714dc9be4035806a3412046c013229a49c404684f2806b1c6c01a41038a3209ba077d64105ae4fbc19c40ed8062070c0528503044e4f0a05dcd21006b00d405d8468813f070ca688503013d02ee01a80a900f200d438285311f261f84362871322e63e4201ac035124603b201ac03501de03b4085810f02264c6405d814b0066135c081820f2a6e18f44758285108e56b2081d2370e0a394a05dcdeb041e02ec0814113a48e381a087c10b01da03bc01a810f007e135c259931900664194089935f1e25044e01f84d709663ada087c0ef01da491c0ac410b81de03b408587050b2e1464001810f0a6e14c471b410f84de3922085c0ef01da1c1492380ef2632165c28c8035053e008426b810b0932153c7ae8ebb02964d7c9d292c71e2d042e29188c7119e232c83a884911d649dc98f8caf1eb902d628c81d7228a408c31185970a6e461414c80b50865041e91b8dce81df03b4491923701de536a081c7131bd903be1a380ed006a135c01f8103020e1c140878f6301de552476988e911d6232442392e9021639f2087c03f09ae0f948b6953509663c8c47488eb154a3b12085c03122bd041e01a80ed068e040c26b87130e0a041c7b283e50c324eac7648fd31e49041e38284d7020e0b1401084d72c05041e46588eb2a6a3d72081c0cf0042135c3828f4715824ba475d40eda46e03b2080c7131b9903b601a8107066902d628c82670d8214cc0eb90230c4645142da82990af6055201ac0b5006a3dc2064d1c727a246c201ac0b5006a032407640fb8e263862064c07901f6039201ac0b5006a3e3202ac0c900aa495207ec1c7036d02d691b80b481f7145481240f1ab860a1205ac0b501db03b40018705200903b601a8347018b1c14389821f206d019e3be80c4806b032c69080cb00f200d402cc0cb1ee100d6065803500b2019c0a8961681af035c087935881af09ec9ac811f28dd019e02c91632c2d0166b0b80590a72039201ac0cb01da385403386f7006a03c406b87131e62186477240f180ce145c13680e4806b00d403340ef847242fa01ac6f701ae4d640ea873104c200d428b85a901ca0acc1298bed1f4503b606580670a2e1ba487740678dee019cb0b85331b4a03b460287171f2a1c4c70c865d001a1bd43f0804281db00fc29185330dee3cb49df93bb098e136c4258af320ea421c1738aad1f21019e07696171b4a385400e803f01ca1c4c7c8865d1dbe068c033871703da4aac7ca40edac2e039494b846881cb1c5c02140cb8e0a032a071c53104ca47ac2af859f0401032e065923727b61c4c81b40dd85ca04da06bc4e120c6190ca43851717720a3c15980bc81971c1491b8fe081834a2c42540bf8ad6070c83e40ad96a2026c56a40a98fde010a04ec5a31855003e95a8019001e079a04cc4e300a645d4aa9811b0251025e2988264810f000c7e54083842e4534a96406f8e5a1cec32881d080d3000c7194027804e03b47c180278e32009a02fc3bf0421009e02f80ed004d019e291932480bf1c6c013cf832032017c117805f019600a4a59804300be48ec80882fd0c4a032c01480670dc2014c298817300d2009c27294cd010652ec3f2846b0d4620c2013cac900de3ecc0438ea9004e1ee47838591159e03842dd84c71202510443392b680cf0bf4037923b0ad6025c7e8862500ce2b247d980cb005202643d8809d196232d477f8ea10b222b3c04a84c70c7a020c1bb82cb20f22b44911409d8c4a019c0658029232a3aa404e8acf25d237e446388cd0e0e23448498f0d16ce4ef42dd409d898e330c65f87070106405c1878bc481333ecc75480990e0e2d6480b825d17d902667d98099159e3c1a04cc4c72af1025e06584e9010e253457c4067837a311c2d1820900ce463a043c7151fad01be75485551fa1017e7c18dc12032017caeb4067827a4ed202fc067008601bc17192970c4a053c8ca808708e22fb43e38cc51fea38f402f8599028a3aaa043d1951f660b8c94b8ff31e0e38ec0d0805e80cf010c033806fa7fa)))) (q (q (ReplayFast.packedGroup 6 0x62c0c191b080f30724058809700f2132c974410781c2064c90c40b185960a1431e894300990266047859103de4b22037c067233e0b9c0818099020e07dc05892d680870054021802903c21b148cf82dd20ca01bc9694043802a078428c80f903c20b2c01480270152120436282dd23624194860812b008622d40ae4137a46e018c9fe80690e2a00d2099c1bd252e1f3c5ac40b583c202d2081c7190085031e0108bff119e21247a74083806206f48e380830a062e8c06382e1020504063da87b9020104b6362810a825702a44534129913248dc0a84051803a1ee40284123844618ac5a040ef81de503206dc5970c4208fa059c51904da02ca051c8fd02ea21dc0f1406b96de028c03540bf81b6059c0908a9a817303a40e180bf2bca054c36c924304f900ee161803b1d2500de01b8281051244947fd4091858600dca6c80b9224a576404840fd857a21649d440f3819a081c125407d825a01f202ac4ef00a903be81380fc81cb0e1c10240c783760612060c1a301822ba202dc70700b502065f184e1007252d42af84a880eb016403a812305e614bc28c91c70396077404080c700c64d7c08940c7818e01fc08d802101dd0206072808126be03ca091c0750a32471c0e581dd024501d609487070a324d4c03a41298e1614649a980348247030c08984f900c503be0f7903a8173576407782f905ee02e2001c0030971048600182b4823f000c217411b8006588a08cc0031f65044e0018f068223000c65f410f8006330a086c0030c35042600184de820f000c7c24103800631c2080c003203903ee001901281e7000c69840f180063f52072c0031d2d035e0018fd081a7000c61240cb80063ab2063c0031a0503160018c228187000c75440bd8006405a055c0031a9502660018f86812f000c785408980064062043c003197902160018cc08103000c779407f8006398a03cc0031e1101d60018f8880d3000c80a406780063fca031c0031a85016e0018d1e80b3000c71d4057800640440018f4d1bba0052026c003202100d60018f828037000c7a6401580063702007c1ef2649000e01a800f012600540268057063201dc02c8251000600d43d0801b1c65016602b800f002a255401a87a10036391a02bc00f002a013401a87a10036024c02b805904a2006406c405980063844332815680af003c00a80350f42006ca3d81571c29013601a802d841a009a00ac71b002a016200dc71b001e029c0498035003600b401380d900c500b601a801b003200d4161801505aa003c01a801b019608340538157098e014c049932d006a0b0c0168015209a03c4026813300ad006601680752aae0b0c14080c50031015e3a086c7283a03ca00dc079001e02f40ab92370301003e007807e80330eb4141400f8036016c0078035019a00a415f8068801f016c00d800f0032020402b81590c2207dc01a80cd26a61464063862b1586088c03380d28103003c00d805b003200d49a98519019a00a415f805702b2000c80480671e0245b42dc84c7007a41fa033c035179e019a02bc09900b5006601a938d0322031c0668029057e021416880190e2e0cf41a182e708a2015c0ac861103ee4d6c1224057806a0b4419e8343087e00549d98cad00ad006601a80cd00520afc00c405b80b601fe00780e480b71c14083401b801e0404072801b006a0c642ea80cd002a077c06b401b806a00a4ac580a100b5006600a8086801f1c6c007801900f2598c01a401986de003e00c801b012e00d406690b50a0613fc9c680290102003c03f80ab00cf00d404484c7019a09440ac8067040e000c1f28e8e80cf00d406680c2801f00d4066806701ae58245e7800f0229035e01a80cd002a022427480532506035c103811481af00d41eb804c810300d406680d3010102aeb048bcf0155034e01a825103e1030e1eb824a80ff033485a84ff271a0b0c014958b01423d1c061928300fe097c8c340c3858652fc140864b06b102269c682c3019a00a458e81eb0112582414140818e2640aa03fc50317360c642ea808102b6097c12e82490672182c2fe854b00fd025e00d8019006a033404b8251017902ae16180c70442079c1a1833d046204249414099806a0334014958b1e8e092a04bc097006a00540338099015605947d240ab806a031c10380151e6a38740bd916d1dd1026601a938d0586033400a83d703d613a40299283027e003e01a80cd002a4e341eb81eb09d2014c03382c30052003a033c035019a42d427f938d058600a418c85d5002a562c7a381eb09d2014c0b992831736097c12e824900ce4d3419c844d0c15025e00a8fda803700d400d80970032040404c95df27fa0cd204ccdcb022600d406381d327fa148429f88e911924ba40628d7a812f000c01a81012aae36f200cc597003214dc08195eb246e006604c80ab0e361c14b0d803500063e040149065263214c402981e10a32165c04b80c3003247ac262940b0cd60b5c1c29212817b000c00a8fc681570c9404cc03501320adc19a4099806a13f401a80ab017a0264062c2c3005a0abc14040bd815600d40168101009a01d2055c03509fa074a04cc035002a1cda033d2452b0252ba02bc2c3005a0c642ea80d1295a0b3c02b405b806a0b0c0168015248a03c439d86392b3d0136161802d248a5604140401b9b6e005601a80ab002a) (ReplayFast.packedGroup 6 0x464172870100be01840a580d502ce2a5a02fc06905ce03d403182d10609006600580bd0e0e00d401f804b0e02019c031801900d100f6263800b017a1aec2979217210e02bc83d9395007a07d403380fb0a62130432986f10e061c043ce87d9021223744a84023834e008c007405d80a2016e00580bd0e0e016a01dc03b00cd016e9ed8034804f0114013803f0046016c2cd803480b7016c9ed805080b7017402d803480bb0114013803f0046166a02dc20d01ad0156106803480a300a402240498e5a07a2017c20d1fb900b693b8abf0a5e40ca013c02d008a1b7401383190dee035c031810f005e034438180890e02494c0344045801602f2016c02d00c5009e013805b015500460d580108083016402280bd0092006c4918040809301140878054808b00d438380bc80531c04034400da052551c7ab400ba46e00d40228029002a48dc01a800d004e018c93a884b20ea012438c853701121f8400540498052005491b8035001a009c0319275109641d407d91c325fd003691b80350052005400d804900c600fc93a884b20ea4ca407d85370e3202243f0804500170224088810f0d8a002c006836300cd01260149237014e036401a800b023a0112014d2370016145c8e38049004e08f401481cf037a018c08c80fb018606240894049801648dc01a81290089010e0d785a901260b943dc94e9009e214c42881ed116e424c04e83bf080608dc0354017877e08dc2014013836204bc03980d3018a0122008c19900fd002e06b8011004a002c021820d004e00d403182e329260aa4425806920ea19743628013022642fc00b40138016197401380630a66004c86380fb044a4bfc0f682e700de04d2021c011004a006c91b80352926212c83a8043008b1c5403440438d8a002c9fe865d00c6551c00bc01701f5004600880430632002c009810f022200540138031039e018c15480690cba01140898051066203940e78031233e0c2c187948502be0d741af812480a3002c32e802700c600fc088810f0a66004c07d808d25de216442d88c9108e18cc263805d016e01dc187815e808b1b1418c8111218e46dc59880a902321f3c0268629052e1ee404140118086002c00980150022018c154809f015a01a200bc10b012d0046088810f0016004c826919f01ce08ea005c01301ea035c042808700ce14a4005822d002e00541068035004e2c0417195dd0022018a00bc0130016017c863811300ce035c08881cf0662013491b8035004e577403180c70d8a046433c90c105c206940808b5a8017035c03380130036005c0058015004a4c9c0898045006a2c04425826d20ea084c28d40458036035c00a8025264e044c025852901fe004c8cb81ed264a55d4586400b802e006c033804b0a52035c2438013008a00d4028811300f20134058800a80f3077428c80db012d0146009803101ae044408780a7038603a49e280b30b4607b410d80950172018a022c01700ce006c009832d009a008408980790015008601880d7179e070c07493c500c607b404a40178036019c025852901ae004c05380fb00420054012932719ca005c08982e5009a011408c4021803603ec0fb806701ae004c04f803500a25774275806300424e24a5280b50c7a190415186530d6601a204fc01b01f607dc0539319009a085447f811903b646dc09181990225014607d801b0026029c06690b32c12027c0268115023e044c051949e808f4eec4289093109e211c425907510a622dc49081af003a00fc17287b900a213dc27d92c12946011c06e85bb046e08d420380650eb20a9205dc1ad258102d6294804b262d02c68e780fc812b00fc2668a9f23a101e61df8174805302ec07c401381ae030c009802900d20aa402140138052004c02f8095041a00d403c8067015b197438c812d0111025e38c8088812b00a40098093007e018405380d50036059c08d928526a234f4b37803505c62a5a009c09700be00a401080b1002a02b4033832d009a000c2b58013098e126446688cf006621a442494590546025408980e1033e04141a98280812b0cb402691b702660462009c65d214e004c09680890f660d5c08980e10b22067c04a826b0c7a0d4c9ff40ad8222021c042822d0a6e177401084cd016a013405f92e90c0e231c467962f20ea212405640bf845a133497488c711a250bc2ba85290602233c4248021007e023c243812720ea15542ee91d120f61f2ca2c80ad243e07ec0fc828d029a038435e837304f220ea058c061014e005400d832d000615ac05f4097812e017c29b8029016259bc03340b18a52133497488c711a2426c34240ada3a241ec98f814928b1025e026805f065a005203cc0212926213c423884b11a241d4171803f011e14a41f791d1285e0bac17481310042121c09388d105c6133413f8b2728c20c0407b82a70c7d017e02f804280ef1b1416f806f82561bfa02fc3190205010e91b80348053018c06b80c30052010c91b8027012601dc00180350ad60b8c56c40438052009409b9237004e00d4033801b16020b8c99381a710a62f9c1f7804f022622dc07d82e703da1b1446282db2326022402f8118805348dc00a8043018604dc013801b00de019c01480270d8a467c16e82e7061e0c2c1df803520f6216442f8879119222740838079023203e40d482e108aa0cbc05682a30cde)) (q (ReplayFast.packedGroup 5 0x465c08c81ed0175003e0ca800e801b0064031801d001a03bc5fd927b0226006c9938066804b0064031800b006a043c37b8027001a00042cb829501ae1454071940c80171c1c0224001808a14bc00c800d00160214043804d00c6030c35d803f003a1c1c01a8029003606bc9dd80012582214c425884f022607b40f981f5116e41d44238fc325ba485c08a83bf05de1ee41728047004900a6022801900c6007435d800b018614bc00690c702262ba4060884b077e41d412340258806114c03e884100ca22341904023858a00da00cc045002e002c061801901a2043c18c85d50121006600580c3002e00641728ce70231006600c80d7002e00ec00d801901ae002c061801700f6044caba8115035a013c0f681f7232e03ec02680430e02139c034400f804a003a00cc019004a14bc00b80610016030c01580230ce60b440ab84c70116006c99381951dd651b40f7806702124c9442588511562236446d800520ea21dc4428147115e244c0bc80af21e605dc03882410b2a0bc41e084590219008e00580c30926449c00b4019802e008c0148019129a055a00cc1130016030c02580250a5e005c0ab84c70116006caba8115035a505c992885303da24848cb804d2b1a0062014c0670047002c02980c305fe044a00bc0450e0e00d2006c063008a1b7400b8027005e003401180fb22b6131c2b180390a5e007401f800b23162c6c425884f028e41d442391e325de4ca4a2c8c49188a4122011c03f1fba462c4259075005a4bbc0f691971de9003600b80d7005e0114013803f0dba023c8c5884b20ea00b40f680fb25de008c0148f11001a3ffc8ec92a680531aec047954300cd008e8c5884b20ea03ec297835105ce00fc99486dd005a07b400e859b01be008c087801b00924a9c0408028805f011400b802701f6044408780d70e0e0b945b19575079a03ac0114017804e0114297801705da0b8c1a84017802e00d2011c01d009a2e940894017804601142978017007a1aec10694fb005d00f610680450046005c0ab84d90a5e1aec017803d022e06b481593d91f6900f618c8f57037255d45b1402f890e505c960884b03ee2acc7ab401782ae124c243852f011e40a401786bb1eb22fd49dd81af1e26214c4258851258203a4aba8921116e222c84981ed1f6e162400c82e50f72063c24a80170b79008e07d80450046007401f859a8047008c0f681fd004e465c08940278016030a011c00b018608941728b6300aa006c77595a30225006635d82e52115002e02e800b004e03d404980a7003602f406b852f090e4564429884b10aa249483a8707033a00d40ab803d05ce006401181132bb6) (q (ReplayFast.packedGroup 4 0x1f84054400180020162001c0410003000c026800b006a000c000804500ae001c002852f0a3213f48e382c500c607740e5803f0186046c089801f01c24ea442c806d0191001e0008014800b000c00080a700ea015a001c001002a005c00180cf2562553c7a380a1216a1414019959f0e5a1cec0e88651058a0a0487b83428007006c0038003000a01142978011001200342c880e103de05e443d885d24ee018a006c003022500260018007002e011429793550d76002404c81128013121c06b4007800a030a001c051000a000c03180f3002d000e00291b70232006c02d80170362004c00180f10196052c019800c8007168c00d8061236e0464002805b0f72005c18c86f70b52030c08780d702ce04842b58007000649a45998a9b01361fc41628531291e59dc14d40078b52030c06b8167024215ac0d585551649001600d8045000a044c0038009008a005c29780a701d203b48c781ed24ee216442d88c9108e00c40528517014e03b4074803f00c20c6437b810f0042035c033863300460bca004c017271a018a003c1c302260114002c005000e14bc00480058b221aec29780fd033a001443e900e8013002499c400d858a0a0414283530c7a0d92000c02700160004022852f0032018c01a803f004a01a400680d7041a006c00781132aea) (ReplayFast.packedGroup 0 0xc0048719011200040038004800323e40004009806a001e91b8002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33096 : (runProg 6 (evenMask 217) (s33096,get4 s33096 0) p33096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h82 h85 h86 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3275 56),(R (R Z7777 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z747,(R Z4352 u86 86),Z747,Z747⟩,⟨Z1521,Z6121,Z1521,Z1521⟩,⟨Z2432,Z7070,Z2432,Z2432⟩⟩,⟨⟨Z188,Z3469,Z188,Z188⟩,⟨(R (R u82 (R Z930 u81 81) 82) u86 86),Z4684,(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨Z1656,Z6493,Z1656,Z1656⟩,⟨(R u56 Z2654 56),(R Z7230 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z480,Z3745,Z480,Z480⟩,⟨Z1181,(R Z4870 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1890 101),Z6752,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u54 Z2860 54) 56),Z7365,(R u56 (R u54 Z2860 54) 56),(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,⟨(R u91 Z1384 91),(R Z5214 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z6917,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3073 u44 44),Z7658,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3302,(R Z7810 u104 104),(R u1 Z39 1)⟩,⟨Z771,Z4440,Z771,Z771⟩,⟨Z1549,Z6198,Z1549,Z1549⟩,⟨Z2464,Z7122,Z2464,Z2464⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3564,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R Z985 u81 81),(R Z4752 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z6548,Z1758,Z1758⟩,⟨Z2681,(R Z7257 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,⟨Z1206,Z4910,Z1206,Z1206⟩,⟨(R u37 Z1961 37),(R (R Z6822 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2884 56),Z7387,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z679,Z4136,Z679,Z679⟩,⟨(R u27 Z1401 27),(R Z5487 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),Z6972,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3123 57),Z7683,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,Z7838,(R u1 Z90 1)⟩,⟨(R Z798 u8 8),Z4516,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),(R Z6262 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2553 54),(R Z7150 u104 104),(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨Z381,Z3616,Z381,Z381⟩,⟨(R u82 Z1026 82),(R Z4776 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1814,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1814,Z1814⟩,⟨(R u101 Z2738 101),Z7281,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u120 120),Z5066,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u57 Z2067 57),Z6855,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R Z7445 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4204,Z701,Z701⟩,⟨(R Z1469 u21 21),Z5954,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2361,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2361,Z2361⟩,⟨Z3194,Z7725,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z817,Z4588,Z817,Z817⟩,⟨Z1632,(R (R Z6324 u44 44) u108 108),Z1632,Z1632⟩,⟨Z2630,Z7178,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z411 1),Z3663,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u54 Z1110 54),(R (R Z4811 u8 8) u86 86),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1847,Z6684,Z1847,Z1847⟩,⟨(R u56 Z2808 56),Z7337,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z605,(R Z3988 u8 8),Z605,Z605⟩,⟨(R u82 Z1350 82),Z5113,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2160,Z6879,Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z7477,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,Z4284,Z717,Z717⟩,⟨Z1505,Z6044,Z1505,Z1505⟩,⟨Z2386,Z7042,Z2386,Z2386⟩,⟨Z3245,(R (R Z7752 u44 44) u108 108),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z3279 56),Z7782,(R u1 Z16 1)⟩,⟨Z754,Z4372,Z754,Z754⟩,⟨Z1527,Z6127,Z1527,Z1527⟩,⟨Z2437,Z7076,Z2437,Z2437⟩⟩,⟨⟨Z192,Z3483,Z192,Z192⟩,⟨(R (R u82 (R Z934 u81 81) 82) u86 86),Z4704,(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6498,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2659 56),Z7234,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z486,Z3750,Z486,Z486⟩,⟨(R u85 Z1186 85),(R Z4882 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1895 101),Z6763,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2865 56),(R Z7371 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),Z5296,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z6924 u104 104),Z2276,Z2276⟩,⟨(R Z3077 u44 44),(R Z7663 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3311 u120 120),(R (R Z7818 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z775,Z4460,Z775,Z775⟩,⟨(R u27 Z1554 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7131,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3575,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1008,(R Z4758 u8 8),Z1008,Z1008⟩,⟨Z1762,Z6562,Z1762,Z1762⟩,⟨Z2688,(R (R (R Z7265 u44 44) u104 104) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R u56 Z1214 56),(R Z4959 u86 86),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1971 37),Z6827,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,⟨(R u91 Z1421 91),Z5599,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z6977,Z2329,Z2329⟩,⟨(R u121 Z3138 121),Z7693,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z7851,(R u1 Z100 1)⟩,⟨Z804,Z4532,Z804,Z804⟩,⟨(R u91 Z1592 91),(R (R Z6267 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,(R (R Z7156 u44 44) u108 108),Z2581,Z2581⟩⟩,⟨⟨Z387,Z3633,Z387,Z387⟩,⟨(R u82 Z1030 82),(R Z4783 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1819,(R (R Z6630 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7288,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z567,Z3879,Z567,Z567⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5078,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2102 121),(R Z6859 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R (R Z7454 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z705,Z4228,Z705,Z705⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨Z2367,(R Z7015 u104 104),Z2367,Z2367⟩,⟨Z3203,Z7735,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3417,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z821,Z4612,Z821,Z821⟩,⟨Z1641,Z6457,Z1641,Z1641⟩,⟨Z2641,Z7184,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z437 65),Z3690,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1154,(R Z4836 u8 8),Z1154,Z1154⟩,⟨(R (R Z1865 u104 104) u108 108),Z6696,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2814 56),Z7343,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4004 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1356,Z5152,Z1356,Z1356⟩,⟨(R Z2164 u108 108),(R Z6893 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2980 121),Z7633,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z721,Z4304,Z721,Z721⟩,⟨Z1509,(R (R Z6074 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2395,Z7047,Z2395,Z2395⟩,⟨Z3260,Z7758,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3283,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z23 65)⟩,⟨Z759,Z4388,Z759,Z759⟩,⟨Z1533,(R (R Z6142 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2444,Z7109,Z2444,Z2444⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3512,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z951 27),Z4732,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6510,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2663,(R (R Z7241 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z492,Z3757,Z492,Z492⟩,⟨(R u85 Z1190 85),(R Z4889 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1901 101),Z6775,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u54 Z2870 54) 56),(R (R Z7377 u44 44) u108 108),(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,⟨(R u91 Z1393 91),Z5377,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z6928,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3101 u108 108),(R (R Z7669 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3315 u120 120),(R (R Z7823 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z781,Z4476,Z781,Z781⟩,⟨(R u27 Z1564 27),Z6228,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7137 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z326,Z3591,Z326,Z326⟩,⟨Z1014,(R Z4765 u8 8),Z1014,Z1014⟩,⟨Z1786,(R Z6570 u104 104),Z1786,Z1786⟩,⟨(R Z2695 u120 120),(R Z7270 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3859,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z5003,Z1232,Z1232⟩,⟨(R u101 Z1995 101),(R Z6840 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7430,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,Z4164,Z687,Z687⟩,⟨(R u91 Z1425 91),Z5750,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,(R (R Z6985 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z809,Z4552,Z809,Z809⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,⟨(R Z2588 u118 118),Z7162,(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z396,Z3642,Z396,Z396⟩,⟨Z1034,(R Z4797 u8 8),Z1034,Z1034⟩,⟨Z1825,(R (R Z6647 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u54 Z2758 54),(R Z7299 u104 104),(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R Z588 u44 44),Z3884,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5091 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2122,(R (R Z6864 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u57 Z2950 57),(R Z7464 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z709,Z4252,Z709,Z709⟩,⟨(R u85 Z1487 85),Z6006,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2376,(R (R Z7021 u44 44) u108 108),Z2376,Z2376⟩,⟨(R Z3209 u118 118),(R (R (R Z7741 u44 44) u104 104) u108 108),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z175,Z3436,Z175,Z175⟩,⟨Z826,Z4640,Z826,Z826⟩,⟨Z1648,(R Z6464 u104 104),Z1648,Z1648⟩,⟨Z2646,Z7191,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z450 65),Z3716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1168,(R Z4843 u8 8),Z1168,Z1168⟩,⟨(R (R Z1869 u104 104) u108 108),Z6730,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2832,Z7351,Z2832,Z2832⟩⟩,⟨⟨Z618,(R Z4020 u8 8),Z618,Z618⟩,⟨(R u27 Z1372 27),Z5171,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2168,Z6901,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7645 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,(R Z4320 u86 86),Z728,Z728⟩,⟨Z1513,Z6082,Z1513,Z1513⟩,⟨Z2406,Z7052,Z2406,Z2406⟩,⟨(R u56 Z3266 56),Z7765,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3294,(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z765,Z4424,Z765,Z765⟩,⟨Z1542,Z6188,Z1542,Z1542⟩,⟨Z2451,Z7114,Z2451,Z2451⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3539,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z4740 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),(R Z6538 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2667,(R (R Z7250 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z499,Z3784,Z499,Z499⟩,⟨Z1201,(R Z4901 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1940 101),(R Z6785 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R (R Z7382 u44 44) u108 108),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z675,Z4116,Z675,Z675⟩,⟨(R u27 Z1397 27),Z5409,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R Z6938 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7674,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R (R Z7829 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z789,Z4496,Z789,Z789⟩,⟨(R u27 Z1571 27),Z6250,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z7144,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z349 u69 69),Z3604,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u82 Z1019 82),(R (R Z4769 u8 8) u86 86),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1799,(R (R Z6576 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2700,(R (R Z7274 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z548 91),Z3863,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u86 86),Z5060,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z1999 101),Z6847,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z7438,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z691,Z4184,Z691,Z691⟩,⟨(R u91 Z1429 91),Z5776,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),Z6995,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u54 Z3178 54),(R (R Z7714 u44 44) u108 108),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z813,Z4568,Z813,Z813⟩,⟨Z1622,Z6308,Z1622,Z1622⟩,⟨Z2621,Z7172,Z2621,Z2621⟩⟩,⟨⟨(R Z403 u104 104),Z3652,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R Z4804 u8 8) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨Z1834,Z6656,Z1834,Z1834⟩,⟨(R u54 Z2771 54),Z7305,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z593,(R Z3979 u8 8),Z593,Z593⟩,⟨(R Z1331 u18 18),(R Z5095 u86 86),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2140 u44 44),Z6870,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2956 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z713,Z4268,Z713,Z713⟩,⟨Z1501,Z6034,Z1501,Z1501⟩,⟨Z2380,Z7033,Z2380,Z2380⟩,⟨Z3234,(R Z7746 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z184,Z3443,Z184,Z184⟩,⟨(R (R Z852 u18 18) u21 21),Z4664,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1652,Z6471,Z1652,Z1652⟩,⟨Z2650,Z7196,Z2650,Z2650⟩⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨(R u85 Z1176 85),(R Z4859 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1881 37),(R Z6740 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2855 u120 120),Z7357,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z640,(R Z4040 u8 8),Z640,Z640⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),(R Z6909 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7650,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z735,(R Z4336 u86 86),Z735,Z735⟩,⟨Z1517,Z6094,Z1517,Z1517⟩,⟨Z2427,(R Z7060 u104 104),Z2427,Z2427⟩,⟨Z3271,(R Z7772 u104 104),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,(R (R Z7778 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z751,(R Z4360 u86 86),Z751,Z751⟩,⟨Z1524,Z6123,Z1524,Z1524⟩,⟨Z2433,Z7071,Z2433,Z2433⟩⟩,⟨⟨Z189,Z3470,Z189,Z189⟩,⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z4688,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨Z1657,Z6494,Z1657,Z1657⟩,⟨Z2655,(R (R Z7231 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z481,Z3746,Z481,Z481⟩,⟨Z1182,(R Z4874 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1891 101),(R Z6756 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u54 Z2861 54) 56),Z7368,(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,⟨(R u91 Z1385 91),(R Z5215 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2220 u108 108),Z6920,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3074,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3303,(R Z7811 u104 104),(R u1 Z40 1)⟩,⟨Z772,Z4444,Z772,Z772⟩,⟨(R Z1550 u86 86),(R Z6201 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2465,Z7124,Z2465,Z2465⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3568,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z989,(R (R Z4753 u8 8) u86 86),Z989,Z989⟩,⟨Z1759,Z6550,Z1759,Z1759⟩,⟨Z2682,(R (R Z7258 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨(R u56 Z1208 56),Z4911,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1962 37),Z6823,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2915 57),Z7390,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z680,Z4140,Z680,Z680⟩,⟨(R u27 Z1402 27),(R Z5492 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),Z6973,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),Z7684,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7839,(R u1 Z91 1)⟩,⟨(R Z799 u8 8),Z4520,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),(R Z6264 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2570,(R Z7151 u104 104),Z2570,Z2570⟩⟩,⟨⟨Z382,Z3619,Z382,Z382⟩,⟨(R u82 Z1027 82),(R Z4777 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1815,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1815,Z1815⟩,⟨(R u101 Z2740 101),Z7282,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1253 u86 86) u120 120),Z5071,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u121 Z2093 121),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z702,Z4216,Z702,Z702⟩,⟨Z1470,Z5962,Z1470,Z1470⟩,⟨Z2362,(R Z7010 u104 104),Z2362,Z2362⟩,⟨Z3196,Z7728,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z818,Z4592,Z818,Z818⟩,⟨Z1635,Z6328,Z1635,Z1635⟩,⟨Z2632,(R Z7180 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z417 1),Z3666,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u54 Z1111 54),(R Z4814 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1848,Z6688,Z1848,Z1848⟩,⟨(R u56 Z2810 56),Z7338,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z608,(R (R Z3992 u8 8) u86 86),Z608,Z608⟩,⟨(R u82 Z1351 82),Z5116,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2161,Z6880,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z7481,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z718,Z4288,Z718,Z718⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨Z2388,Z7043,Z2388,Z2388⟩,⟨Z3246,(R (R Z7753 u44 44) u108 108),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,Z7786,(R u1 Z18 1)⟩,⟨Z755,Z4376,Z755,Z755⟩,⟨Z1529,Z6128,Z1529,Z1529⟩,⟨Z2438,Z7078,Z2438,Z2438⟩⟩,⟨⟨Z193,Z3486,Z193,Z193⟩,⟨Z936,Z4708,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6505 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2660 56),Z7236,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z488,Z3752,Z488,Z488⟩,⟨(R u85 Z1187 85),(R Z4883 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1896 101),Z6767,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2866 56),(R Z7373 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z668 u69 69),Z4076,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5322 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z6925 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,(R Z7665 u104 104),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3312 u120 120),(R (R Z7819 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z776,Z4464,Z776,Z776⟩,⟨(R u27 Z1558 27),Z6210,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7133,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3577,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1011 u18 18),(R Z4759 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1763,Z6564,Z1763,Z1763⟩,⟨Z2689,(R Z7266 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z511,Z3835,Z511,Z511⟩,⟨(R u56 Z1216 56),Z4980,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1972 37),(R (R Z6832 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7426 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z684,Z4156,Z684,Z684⟩,⟨(R u91 Z1422 91),Z5674,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,Z6978,Z2330,Z2330⟩,⟨(R u121 Z3144 121),Z7695,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z805,Z4536,Z805,Z805⟩,⟨(R u91 Z1596 91),Z6270,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2582 82),(R (R Z7157 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨Z390,Z3635,Z390,Z390⟩,⟨(R u82 Z1031 82),(R Z4787 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1821,(R (R Z6636 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7292,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5083,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2106 121),(R Z6861 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7459,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z706,Z4232,Z706,Z706⟩,⟨(R u85 Z1481 85),(R Z5998 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2368,(R (R Z7016 u44 44) u108 108),Z2368,Z2368⟩,⟨(R Z3205 u118 118),Z7736,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3420,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z822,Z4616,Z822,Z822⟩,⟨Z1642,Z6459,Z1642,Z1642⟩,⟨Z2642,Z7186,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1156,(R Z4839 u8 8),Z1156,Z1156⟩,⟨(R (R Z1866 u104 104) u108 108),Z6700,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2815 56),(R (R Z7346 u44 44) u108 108),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4008 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),Z5155,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2165 u108 108),Z6895,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,Z4308,Z723,Z723⟩,⟨Z1510,(R (R Z6076 u44 44) u108 108),Z1510,Z1510⟩,⟨Z2401,Z7048,Z2401,Z2401⟩,⟨Z3262,Z7759,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z3284 56),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z25 65)⟩,⟨Z760,Z4400,Z760,Z760⟩,⟨Z1536,(R (R Z6144 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2445,(R Z7110 u104 104),Z2445,Z2445⟩⟩,⟨⟨Z247,Z3514,Z247,Z247⟩,⟨(R u27 Z954 27),(R Z4733 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z6512,Z1712,Z1712⟩,⟨(R u56 Z2664 56),Z7242,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z496,Z3760,Z496,Z496⟩,⟨Z1193,(R Z4891 u8 8),Z1193,Z1193⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6777,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 (R u54 Z2871 54) 56),(R (R Z7378 u44 44) u108 108),(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z672,Z4096,Z672,Z672⟩,⟨Z1394,Z5379,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6934,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),(R (R Z7671 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z3316 u120 120),(R (R Z7825 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨Z783,Z4480,Z783,Z783⟩,⟨(R u27 Z1565 27),Z6229,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z331,Z3593,Z331,Z331⟩,⟨(R Z1015 u18 18),(R Z4766 u8 8),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1787,(R Z6571 u104 104),Z1787,Z1787⟩,⟨(R Z2696 u120 120),(R Z7271 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3860,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1233,Z5027,Z1233,Z1233⟩,⟨(R u101 Z1996 101),(R (R Z6841 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),Z7432,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z688,Z4168,Z688,Z688⟩,⟨(R u91 Z1426 91),Z5751,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,Z6986,Z2345,Z2345⟩,⟨(R u54 Z3172 54),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z810,Z4556,Z810,Z810⟩,⟨Z1618,Z6286,Z1618,Z1618⟩,⟨Z2594,Z7165,Z2594,Z2594⟩⟩,⟨⟨Z400,Z3644,Z400,Z400⟩,⟨Z1035,(R (R Z4801 u8 8) u86 86),Z1035,Z1035⟩,⟨Z1828,(R (R Z6649 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u56 (R u54 Z2764 54) 56),(R (R Z7300 u44 44) u108 108),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨(R Z589 u44 44),Z3885,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1307,(R Z5092 u86 86),Z1307,Z1307⟩,⟨Z2134,(R (R Z6865 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u57 Z2952 57),(R Z7466 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z710,(R Z4256 u86 86),Z710,Z710⟩,⟨(R u85 Z1493 85),Z6014,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z7022,Z2377,Z2377⟩,⟨(R Z3210 u118 118),(R Z7742 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z176,Z3437,Z176,Z176⟩,⟨Z827,Z4644,Z827,Z827⟩,⟨Z1649,(R (R Z6466 u44 44) u108 108),Z1649,Z1649⟩,⟨Z2647,Z7192,Z2647,Z2647⟩⟩,⟨⟨Z455,Z3718,Z455,Z455⟩,⟨(R Z1169 u21 21),(R Z4846 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6736,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2850,(R Z7354 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z621,(R Z4024 u8 8),Z621,Z621⟩,⟨(R u27 Z1377 27),Z5176,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2169 u108 108),Z6902,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7646,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z729,(R Z4324 u86 86),Z729,Z729⟩,⟨Z1514,Z6084,Z1514,Z1514⟩,⟨Z2414,Z7053,Z2414,Z2414⟩,⟨Z3268,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3296,(R Z7804 u104 104),Z35⟩,⟨Z766,Z4428,Z766,Z766⟩,⟨Z1545,Z6190,Z1545,Z1545⟩,⟨(R Z2456 u44 44),Z7116,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z288,Z3540,Z288,Z288⟩,⟨(R u91 Z979 91),(R Z4742 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1735 u38 38),(R (R Z6542 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2675,Z7251,Z2675,Z2675⟩⟩,⟨⟨Z500,Z3787,Z500,Z500⟩,⟨Z1202,(R Z4903 u8 8),Z1202,Z1202⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6786 u44 44) u108 108),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7383,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z676,Z4124,Z676,Z676⟩,⟨(R u27 Z1398 27),(R Z5474 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R (R Z6939 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),Z7676,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3327,(R (R Z7832 u44 44) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨Z790,Z4504,Z790,Z790⟩,⟨(R u27 Z1572 27),Z6252,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2537 u81 81),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩⟩,⟨⟨(R Z350 u69 69),Z3613,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1021,(R Z4770 u8 8),Z1021,Z1021⟩,⟨Z1801,Z6578,Z1801,Z1801⟩,⟨(R u54 (R u37 Z2703 37) 54),(R (R Z7276 u44 44) u108 108),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5061,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u101 Z2000 101),(R Z6848 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),Z7439,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z698,Z4188,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5780,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R Z7001 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,(R (R Z7716 u44 44) u108 108),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z814,Z4572,Z814,Z814⟩,⟨Z1626,(R Z6318 u104 104),Z1626,Z1626⟩,⟨Z2623,Z7173,Z2623,Z2623⟩⟩,⟨⟨(R Z404 u104 104),Z3654,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z4806 u8 8) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z1837,Z6658,Z1837,Z1837⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7334,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z596,(R Z3980 u8 8),Z596,Z596⟩,⟨(R u82 Z1344 82),(R Z5100 u86 86),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2148,Z6872,Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z714,Z4272,Z714,Z714⟩,⟨Z1502,Z6036,Z1502,Z1502⟩,⟨Z2381,Z7037,Z2381,Z2381⟩,⟨Z3236,(R (R Z7748 u44 44) u108 108),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z185,Z3446,Z185,Z185⟩,⟨(R u82 Z924 82),Z4668,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1653,Z6480,Z1653,Z1653⟩,⟨Z2651,Z7198,Z2651,Z2651⟩⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,⟨(R u85 Z1177 85),(R Z4865 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1885 37),(R (R Z6741 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2856 u120 120),Z7360,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z642,(R Z4044 u8 8),Z642,Z642⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2207,(R (R Z6910 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7653 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z738,(R Z4340 u86 86),Z738,Z738⟩,⟨Z1518,Z6098,Z1518,Z1518⟩,⟨Z2429,(R (R Z7061 u44 44) u108 108),Z2429,Z2429⟩,⟨(R u56 Z3272 56),(R Z7774 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3277,(R (R Z7780 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z752,(R Z4364 u86 86),Z752,Z752⟩,⟨Z1525,Z6124,Z1525,Z1525⟩,⟨Z2434,(R Z7074 u104 104),Z2434,Z2434⟩⟩,⟨⟨Z190,Z3472,Z190,Z190⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),Z4692,(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨Z1658,Z6495,Z1658,Z1658⟩,⟨Z2656,Z7232,Z2656,Z2656⟩⟩,⟨⟨Z484,Z3747,Z484,Z484⟩,⟨Z1183,(R Z4876 u8 8),Z1183,Z1183⟩,⟨(R u101 Z1892 101),(R (R Z6757 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7369,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,⟨(R u91 Z1387 91),(R Z5221 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2221 u108 108),Z6921,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3075 u44 44),(R Z7661 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3306,(R Z7813 u104 104),(R u1 Z42 1)⟩,⟨Z773,Z4448,Z773,Z773⟩,⟨(R Z1551 u86 86),(R Z6203 u104 104),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2471,Z7126,Z2471,Z2471⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3570,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z999,(R Z4754 u8 8),Z999,Z999⟩,⟨Z1760,Z6554,Z1760,Z1760⟩,⟨Z2683,Z7263,Z2683,Z2683⟩⟩,⟨⟨Z508,Z3824,Z508,Z508⟩,⟨(R u56 Z1210 56),Z4912,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1969 37),Z6824,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2917 57),Z7393,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z681,Z4144,Z681,Z681⟩,⟨(R u27 Z1403 27),(R Z5493 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R (R Z6975 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R (R Z7690 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z7842,(R u1 Z92 1)⟩,⟨(R Z801 u8 8),Z4524,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2571 82),(R (R Z7152 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩⟩,⟨⟨Z384,Z3620,Z384,Z384⟩,⟨(R u82 Z1028 82),(R Z4781 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1817,(R Z6606 u104 104),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7285,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5072,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6857 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),Z7447,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z703,Z4220,Z703,Z703⟩,⟨(R Z1472 u21 21),Z5986,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2365,(R Z7012 u104 104),Z2365,Z2365⟩,⟨Z3197,(R Z7733 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3413,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z819,Z4596,Z819,Z819⟩,⟨Z1636,Z6454,Z1636,Z1636⟩,⟨Z2633,(R (R Z7181 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z424 1),Z3670,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u54 Z1115 54),(R Z4824 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1854,Z6694,Z1854,Z1854⟩,⟨(R u56 Z2811 56),Z7339,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z612,(R Z3996 u8 8),Z612,Z612⟩,⟨Z1352,Z5128,Z1352,Z1352⟩,⟨Z2162,Z6883,Z2162,Z2162⟩,⟨(R u121 Z2978 121),Z7484,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z719,Z4292,Z719,Z719⟩,⟨Z1507,Z6060,Z1507,Z1507⟩,⟨Z2389,(R Z7045 u104 104),Z2389,Z2389⟩,⟨Z3247,Z7755,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z3281 56),Z7789,(R u65 Z19 65)⟩,⟨Z757,Z4380,Z757,Z757⟩,⟨Z1530,Z6132,Z1530,Z1530⟩,⟨Z2439,Z7080,Z2439,Z2439⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3508,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6507 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2661,Z7238,Z2661,Z2661⟩⟩,⟨⟨Z489,Z3754,Z489,Z489⟩,⟨(R u85 Z1188 85),(R Z4887 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1898 101),(R Z6771 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2867 56),(R Z7375 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z669 u69 69),Z4080,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),Z5354,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z6926,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3096,(R (R Z7667 u44 44) u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3313,(R (R Z7821 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z777,Z4468,Z777,Z777⟩,⟨(R u27 Z1559 27),Z6220,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2485 u104 104),Z7135,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z323 u8 8),Z3579,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1012 u18 18),(R Z4761 u8 8),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1765,Z6568,Z1765,Z1765⟩,⟨Z2693,(R Z7267 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u27 Z518 27),Z3854,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 Z1219 56),Z4988,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1973 37),Z6837,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,⟨(R u91 Z1423 91),Z5675,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2333,Z6980,Z2333,Z2333⟩,⟨(R u121 Z3150 121),Z7696,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z806,Z4544,Z806,Z806⟩,⟨(R u91 Z1597 91),Z6272,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2583 82),Z7159,(R u82 Z2583 82),(R u82 Z2583 82)⟩⟩,⟨⟨Z391,Z3637,Z391,Z391⟩,⟨Z1032,(R Z4794 u8 8),Z1032,Z1032⟩,⟨Z1822,(R (R Z6640 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7296,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5085,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2112,(R Z6862 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2948 57),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R u85 Z1482 85),(R Z6000 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2371,(R (R Z7018 u44 44) u108 108),Z2371,Z2371⟩,⟨(R Z3206 u118 118),Z7739,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3432,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z823,Z4620,Z823,Z823⟩,⟨Z1646,(R Z6461 u104 104),Z1646,Z1646⟩,⟨Z2644,Z7187,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z443 65),Z3696,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,(R Z4840 u8 8),Z1158,Z1158⟩,⟨(R Z1867 u104 104),Z6719,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2819,Z7347,Z2819,Z2819⟩⟩,⟨⟨(R Z616 u108 108),(R Z4012 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1364 27),Z5163,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2166 u108 108),Z6899,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2982 121),Z7639,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨Z1511,Z6078,Z1511,Z1511⟩,⟨Z2403,Z7049,Z2403,Z2403⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z761,Z4412,Z761,Z761⟩,⟨Z1538,Z6148,Z1538,Z1538⟩,⟨Z2449,(R (R Z7111 u44 44) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3515,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z4734 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z6520,Z1726,Z1726⟩,⟨(R u56 Z2665 56),Z7246,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z497,Z3762,Z497,Z497⟩,⟨Z1194,(R Z4892 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1936 101),Z6778,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R u54 Z2872 54) 56),(R (R Z7379 u44 44) u108 108),(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z673,Z4100,Z673,Z673⟩,⟨(R u27 Z1395 27),Z5403,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),Z6935,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3103 u108 108),(R (R Z7672 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R (R Z7826 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z784,Z4484,Z784,Z784⟩,⟨(R u27 Z1566 27),Z6231,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2503 57),Z7140,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨(R u82 Z1016 82),(R Z4767 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1788,(R Z6572 u104 104),Z1788,Z1788⟩,⟨(R Z2698 u120 120),(R (R Z7272 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,Z5036,Z1235,Z1235⟩,⟨(R u101 Z1997 101),Z6842,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2935 121),Z7434,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z689,Z4172,Z689,Z689⟩,⟨(R u91 Z1427 91),Z5752,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z6988,Z2348,Z2348⟩,⟨(R u54 Z3173 54),(R (R Z7712 u44 44) u108 108),(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z811,Z4560,Z811,Z811⟩,⟨Z1620,Z6289,Z1620,Z1620⟩,⟨Z2600,Z7168,Z2600,Z2600⟩⟩,⟨⟨(R Z401 u104 104),Z3645,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1040,(R (R Z4802 u8 8) u86 86),Z1040,Z1040⟩,⟨Z1830,(R (R Z6651 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7301,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3886,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1329 u18 18),(R Z5093 u86 86),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2135,(R (R Z6867 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u57 Z2953 57),(R Z7467 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4260,Z711,Z711⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,⟨Z2378,Z7023,Z2378,Z2378⟩,⟨Z3211,(R Z7743 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z178,Z3439,Z178,Z178⟩,⟨Z828,Z4648,Z828,Z828⟩,⟨Z1650,(R (R Z6468 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u56 Z2648 56),(R Z7194 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,⟨(R Z1170 u21 21),(R Z4847 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1879 37),Z6737,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u120 120),(R (R Z7355 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z622,(R Z4028 u8 8),Z622,Z622⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6906,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7647,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z732,(R Z4328 u86 86),Z732,Z732⟩,⟨Z1515,Z6086,Z1515,Z1515⟩,⟨Z2415,Z7056,Z2415,Z2415⟩,⟨(R u56 Z3269 56),(R Z7770 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3297,(R Z7807 u104 104),(R u1 Z36 1)⟩,⟨Z768,Z4432,Z768,Z768⟩,⟨(R Z1547 u86 86),Z6194,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2458 u44 44),Z7118,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3550,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z980 91),(R Z4744 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),(R (R Z6544 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2676,Z7255,Z2676,Z2676⟩⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,⟨Z1203,Z4908,Z1203,Z1203⟩,⟨(R u37 Z1959 37),Z6819,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2878 56),Z7384,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z5479 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),Z6940,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3117 57),Z7678,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z7833,Z88⟩,⟨Z793,Z4508,Z793,Z793⟩,⟨(R u91 Z1580 91),Z6254,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z7146 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R Z352 u69 69),Z3614,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1022,(R Z4771 u8 8),Z1022,Z1022⟩,⟨Z1812,(R (R (R Z6601 u44 44) u104 104) u108 108),Z1812,Z1812⟩,⟨(R u54 (R u37 Z2706 37) 54),(R (R Z7277 u44 44) u108 108),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1250 u86 86) u120 120),Z5063,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u56 Z2028 56),(R (R Z6849 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2940 121),Z7440,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,Z4192,Z699,Z699⟩,⟨Z1446,Z5854,Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R (R Z7002 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3187,(R (R Z7717 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z815,Z4580,Z815,Z815⟩,⟨Z1628,(R Z6320 u104 104),Z1628,Z1628⟩,⟨Z2626,Z7176,Z2626,Z2626⟩⟩,⟨⟨(R Z405 u104 104),Z3656,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R Z4807 u8 8) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z1839 u44 44),Z6660,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2806,(R Z7335 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z602,(R Z3983 u8 8),Z602,Z602⟩,⟨(R u82 Z1347 82),(R Z5101 u86 86),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2150,Z6873,Z2150,Z2150⟩,⟨(R u121 Z2974 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z715,Z4276,Z715,Z715⟩,⟨Z1503,Z6038,Z1503,Z1503⟩,⟨Z2382,Z7038,Z2382,Z2382⟩,⟨Z3239,(R (R Z7749 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z186,Z3449,Z186,Z186⟩,⟨(R u82 Z925 82),Z4672,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1654,Z6485,Z1654,Z1654⟩,⟨(R u56 Z2652 56),Z7200,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z475,Z3742,Z475,Z475⟩,⟨(R u85 Z1178 85),(R Z4866 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6746,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2857 u120 120),Z7361,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z643,(R Z4048 u8 8),Z643,Z643⟩,⟨(R u91 Z1382 91),Z5199,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2214,Z6911,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7654,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R Z4344 u86 86),Z739,Z739⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨Z2430,Z7066,Z2430,Z2430⟩,⟨(R u56 Z3273 56),(R Z7775 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z3278 56),(R (R Z7781 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z753,(R Z4368 u86 86),Z753,Z753⟩,⟨Z1526,Z6125,Z1526,Z1526⟩,⟨Z2435,(R (R Z7075 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3475,Z191,Z191⟩,⟨(R u82 (R Z933 u81 81) 82),Z4700,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6496,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2658 56),Z7233,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z485,Z3749,Z485,Z485⟩,⟨Z1184,(R Z4877 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1894 101),Z6762,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u54 Z2863 54) 56),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4064 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),Z5282,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z6922,Z2222,Z2222⟩,⟨(R Z3076 u44 44),(R Z7662 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3309,(R Z7814 u104 104),(R u1 Z44 1)⟩,⟨Z774,Z4452,Z774,Z774⟩,⟨(R Z1552 u86 86),(R Z6204 u104 104),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2477,(R (R Z7130 u44 44) u108 108),Z2477,Z2477⟩⟩,⟨⟨Z300,Z3572,Z300,Z300⟩,⟨Z1006,(R Z4756 u8 8),Z1006,Z1006⟩,⟨Z1761,Z6556,Z1761,Z1761⟩,⟨Z2687,Z7264,Z2687,Z2687⟩⟩,⟨⟨Z509,Z3829,Z509,Z509⟩,⟨Z1212,Z4920,Z1212,Z1212⟩,⟨(R u37 Z1970 37),Z6825,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2926 57),Z7394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z682,Z4148,Z682,Z682⟩,⟨(R u27 Z1404 27),(R Z5500 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),Z6976,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),Z7691,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,Z7844,(R u1 Z99 1)⟩,⟨(R Z803 u8 8),Z4528,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6266 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2577 82),(R (R Z7154 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨Z385,Z3632,Z385,Z385⟩,⟨(R u82 Z1029 82),(R Z4782 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1818,(R Z6616 u104 104),Z1818,Z1818⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7286,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5073 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),(R Z6858 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z7453 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,Z4224,Z704,Z704⟩,⟨(R u85 Z1475 85),Z5990,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2366,(R Z7014 u104 104),Z2366,Z2366⟩,⟨Z3200,(R (R Z7734 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3415,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z820,Z4604,Z820,Z820⟩,⟨Z1640,Z6456,Z1640,Z1640⟩,⟨Z2639,Z7182,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3689,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,(R Z4828 u8 8),Z1148,Z1148⟩,⟨Z1860,Z6695,Z1860,Z1860⟩,⟨(R u56 Z2813 56),Z7341,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4000 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u82 Z1353 82),Z5139,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2163,Z6889,Z2163,Z2163⟩,⟨(R u121 Z2979 121),Z7488,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z720,Z4296,Z720,Z720⟩,⟨Z1508,Z6066,Z1508,Z1508⟩,⟨Z2392,(R (R Z7046 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3259,Z7757,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3282 56),Z7792,(R u65 Z21 65)⟩,⟨Z758,Z4384,Z758,Z758⟩,⟨Z1532,(R Z6138 u104 104),Z1532,Z1532⟩,⟨Z2443,Z7108,Z2443,Z2443⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3510,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6508 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,Z7239,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3756,Z491,Z491⟩,⟨(R u85 Z1189 85),(R Z4888 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1899 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2869 56),(R Z7376 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z670 u69 69),Z4084,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),Z5376,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z6927,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3100,(R (R Z7668 u44 44) u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3314 u120 120),(R (R Z7822 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z778,Z4472,Z778,Z778⟩,⟨(R u27 Z1560 27),Z6226,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7136,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3589,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1013 u18 18),(R Z4762 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1773,(R Z6569 u104 104),Z1773,Z1773⟩,⟨(R Z2694 u120 120),(R Z7268 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3858,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1222 u8 8),Z4990,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1974 37),Z6839,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7428,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,Z4163,Z686,Z686⟩,⟨(R u91 Z1424 91),Z5677,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,Z6982,Z2341,Z2341⟩,⟨Z3155,(R (R Z7698 u44 44) u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z808,Z4548,Z808,Z808⟩,⟨(R u91 Z1598 91),Z6276,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2587 82),Z7161,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z393,Z3641,Z393,Z393⟩,⟨Z1033,(R Z4796 u8 8),Z1033,Z1033⟩,⟨Z1824,(R (R Z6645 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7297,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z582,Z3883,Z582,Z582⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5088 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2117,(R (R Z6863 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2949 57),(R Z7462 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z708,Z4248,Z708,Z708⟩,⟨Z1483,(R (R Z6002 u44 44) u108 108),Z1483,Z1483⟩,⟨Z2374,(R (R Z7020 u44 44) u108 108),Z2374,Z2374⟩,⟨(R Z3208 u118 118),Z7740,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z172,Z3433,Z172,Z172⟩,⟨Z825,Z4624,Z825,Z825⟩,⟨Z1647,(R Z6463 u104 104),Z1647,Z1647⟩,⟨Z2645,Z7190,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1167,(R Z4842 u8 8),Z1167,Z1167⟩,⟨(R Z1868 u108 108),(R Z6723 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2824,Z7349,Z2824,Z2824⟩⟩,⟨⟨(R Z617 u108 108),(R Z4016 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1371 27),Z5165,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2167 u108 108),Z6900,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,(R Z4316 u86 86),Z726,Z726⟩,⟨Z1512,Z6080,Z1512,Z1512⟩,⟨Z2404,Z7051,Z2404,Z2404⟩,⟨Z3264,Z7764,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3293,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u65 Z32 65)⟩,⟨Z764,Z4416,Z764,Z764⟩,⟨Z1539,Z6170,Z1539,Z1539⟩,⟨Z2450,Z7112,Z2450,Z2450⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3536,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),(R (R Z4736 u8 8) u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1733 u38 38),Z6534,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u56 Z2666 56),(R Z7249 u104 104),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z498,Z3763,Z498,Z498⟩,⟨Z1199,(R Z4895 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1938 101),Z6781,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 (R u54 Z2873 54) 56),(R (R Z7381 u44 44) u108 108),(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z674,Z4112,Z674,Z674⟩,⟨(R u27 Z1396 27),Z5405,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),Z6936,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7673,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3319,(R (R Z7828 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z787,Z4488,Z787,Z787⟩,⟨(R u27 Z1570 27),Z6232,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z7143,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z348 u69 69),Z3603,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u82 Z1018 82),(R Z4768 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1791,(R (R Z6574 u44 44) u108 108),Z1791,Z1791⟩,⟨(R Z2699 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,(R Z5058 u86 86),Z1244,Z1244⟩,⟨(R u101 Z1998 101),Z6846,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z690,Z4180,Z690,Z690⟩,⟨(R u91 Z1428 91),Z5774,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R (R Z6994 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,(R (R Z7713 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z812,Z4564,Z812,Z812⟩,⟨Z1621,Z6291,Z1621,Z1621⟩,⟨Z2616,Z7169,Z2616,Z2616⟩⟩,⟨⟨(R Z402 u104 104),Z3651,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z4803 u8 8) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨Z1831,(R (R Z6652 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7303,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z592,(R Z3976 u8 8),Z592,Z592⟩,⟨Z1330,(R Z5094 u86 86),Z1330,Z1330⟩,⟨Z2137,(R (R Z6868 u44 44) u108 108),Z2137,Z2137⟩,⟨(R u57 Z2955 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4264,Z712,Z712⟩,⟨Z1500,Z6032,Z1500,Z1500⟩,⟨Z2379,Z7030,Z2379,Z2379⟩,⟨Z3233,(R Z7744 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z182,Z3441,Z182,Z182⟩,⟨Z829,Z4652,Z829,Z829⟩,⟨Z1651,Z6469,Z1651,Z1651⟩,⟨Z2649,(R (R Z7195 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z463,Z3721,Z463,Z463⟩,⟨(R u85 Z1175 85),(R Z4848 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1880 37),Z6738,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2854 u120 120),Z7356,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z639,(R Z4032 u8 8),Z639,Z639⟩,⟨(R u91 Z1379 91),Z5184,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z6907,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7648,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,(R Z4332 u86 86),Z733,Z733⟩,⟨Z1516,Z6088,Z1516,Z1516⟩,⟨Z2418,Z7057,Z2418,Z2418⟩,⟨Z3270,(R Z7771 u104 104),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3300,(R Z7808 u104 104),(R u1 Z37 1)⟩,⟨Z770,Z4436,Z770,Z770⟩,⟨(R Z1548 u86 86),Z6196,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2461 u44 44),(R (R Z7121 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R Z295 u69 69),Z3563,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z982 91),(R Z4751 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,Z6546,Z1752,Z1752⟩,⟨Z2677,Z7256,Z2677,Z2677⟩⟩,⟨⟨Z504,Z3792,Z504,Z504⟩,⟨(R u56 Z1205 56),Z4909,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1960 37),(R Z6821 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2879 56),Z7386,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z678,(R Z4132 u86 86),Z678,Z678⟩,⟨(R u27 Z1400 27),(R Z5481 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),Z6942,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),Z7680,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,Z7836,(R u1 Z89 1)⟩,⟨Z796,Z4512,Z796,Z796⟩,⟨(R u91 Z1584 91),Z6258,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 Z2547 54),(R Z7148 u104 104),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨Z380,Z3615,Z380,Z380⟩,⟨Z1025,(R Z4772 u8 8),Z1025,Z1025⟩,⟨Z1813,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1813,Z1813⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7279,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5065,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6854,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),Z7442,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z700,(R Z4196 u86 86),Z700,Z700⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨Z2356,Z7008,Z2356,Z2356⟩,⟨Z3188,Z7719,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z139,Z3388,Z139,Z139⟩,⟨Z816,Z4584,Z816,Z816⟩,⟨Z1630,(R (R Z6322 u44 44) u108 108),Z1630,Z1630⟩,⟨Z2627,Z7177,Z2627,Z2627⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4810 u8 8) u86 86),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R Z1843 u44 44),Z6666,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2807 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z603,(R Z3984 u8 8),Z603,Z603⟩,⟨(R u82 Z1348 82),Z5105,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2152,Z6876,Z2152,Z2152⟩,⟨(R u121 Z2975 121),Z7475,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,Z4280,Z716,Z716⟩,⟨Z1504,Z6040,Z1504,Z1504⟩,⟨Z2383,Z7041,Z2383,Z2383⟩,⟨Z3240,(R (R Z7750 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z187,Z3463,Z187,Z187⟩,⟨(R u82 Z929 82),Z4676,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1655,Z6488,Z1655,Z1655⟩,⟨(R u56 Z2653 56),Z7228,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z478,Z3743,Z478,Z478⟩,⟨Z1180,(R Z4869 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1889 101),Z6747,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,(R Z7362 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z644,Z4051,Z644,Z644⟩,⟨(R u91 Z1383 91),(R Z5211 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2217 u108 108),Z6913,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3052,Z7656,Z3052,Z3052⟩⟩,⟨⟨Z742,(R Z4348 u86 86),Z742,Z742⟩,⟨Z1520,Z6112,Z1520,Z1520⟩,⟨Z2431,Z7067,Z2431,Z2431⟩,⟨Z3274,(R (R Z7776 u44 44) u108 108),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33096 ok33096)
