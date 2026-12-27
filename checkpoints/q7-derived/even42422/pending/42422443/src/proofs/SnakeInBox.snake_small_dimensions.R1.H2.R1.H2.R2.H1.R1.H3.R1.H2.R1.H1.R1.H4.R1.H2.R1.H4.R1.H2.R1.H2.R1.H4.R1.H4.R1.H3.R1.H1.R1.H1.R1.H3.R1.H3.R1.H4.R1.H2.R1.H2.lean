import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 1044943972181000224) (lf 57349)) (node (lf 15906349229) (lf 1144037463741677664) (lf 15906349229) (lf 15906349229)) (node (lf 5704933445) (lf 140749501890568) (lf 5704933445) (lf 5704933445)) (node (lf 1135037413930598572) (lf 1062939679260966920) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81605370723245044522893318) (lf 3293533) (lf 8707863105269526151228) (lf 81605370723245044522893318)) (node (lf 2023615) (lf 900812294920142876) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 135805658841102) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 120952453333004) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 1035935126880305176) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472861) (lf 1008916279237279788) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 990890335318802468) (lf 15504023779) (lf 15504023779)) (node (lf 16846119099) (lf 107756703186958) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274414894044026257412) (lf 1144021519413788718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 9150593983432754987092) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 1071978764487606323) (lf 66528037642281) (lf 66528037642281)) (node (lf 70927023611969) (lf 7231862351899992031258) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1204359) (lf 3391789) (lf 1153051255569743904) (lf 1204359)) (node (lf 16174669993) (lf 1144050657881211000) (lf 16174669993) (lf 16174669993)) (node (lf 5839052823) (lf 107756703342604) (lf 5839052823) (lf 5839052823)) (node (lf 132507192058031) (lf 1071964470836232200) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848893111255172) (lf 3539303) (lf 8707854102468317904964) (lf 954848893111255172)) (node (lf 12416622745) (lf 8486529180390187106332) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 999897533902471194) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389566565) (lf 891816085010481164) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1116999920441557020) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 8264979113515059462196) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 891816085010481203) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224768221) (lf 1153011673150554126) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3154452519) (lf 1008913531397734458) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 9298240002412830916708) (lf 745551) (lf 745551)) (node (lf 136905372803301) (lf 103358119641096) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358969585) (lf 8191237158922709663770) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8117459195324550135844) (lf 13221798021)) (node (lf 483379) (lf 8265006119719660945432) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 135805658841100) (lf 8120967253) (lf 8120967253)) (node (lf 70926084186217) (lf 1062977062656868360) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671546503) (lf 3482023) (lf 8781650087062056714310) (lf 10671546503)) (node (lf 16845856923) (lf 9150666011339979096094) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195679) (lf 107760126033952) (lf 123710025195679) (lf 123710025195679)) (node (lf 991351) (lf 1044943972181000204) (lf 991351) (lf 991351))) (node (node (lf 122058542669978) (lf 878304193193394216) (lf 122058542669978) (lf 122058542669978)) (node (lf 35738222010401) (lf 963880284305670208) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307497435301) (lf 990899682174271556) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445872513900345131196) (lf 990900775847247886) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920940896786378440712) (lf 1144021520621748288) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449862223) (lf 135800021008392) (lf 7449862223) (lf 7449862223)) (node (lf 7449976939) (lf 122052099031048) (lf 7449976939) (lf 7449976939)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188972292462395396) (lf 3342663) (lf 8117450201319434911804) (lf 1188972292462395396)) (node (lf 9002857885867424759972) (lf 9298167903037351002136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 135802839924750) (lf 16846135515) (lf 16846135515)) (node (lf 16175177961) (lf 140746078404620) (lf 16175177961) (lf 16175177961))) (node (node (lf 50029859659795) (lf 3416479) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738221912093) (lf 8855464068462118993960) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051105) (lf 129749620252704) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153058410315284712) (lf 1071986461069115404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6644080675) (lf 109964250415148) (lf 6644080675) (lf 6644080675)) (node (lf 1728707) (lf 1035951073020133472) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 1044943977214443590) (lf 131407143526599) (lf 131407143526599)) (node (lf 140203773386943) (lf 1071984262045827086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 128655344107682) (lf 1135023667417153620) (lf 128655344107682) (lf 128655344107682)) (node (lf 1843401) (lf 108856349188104) (lf 1843401) (lf 1843401)) (node (lf 62129722662957) (lf 90162369658888) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244301) (lf 891816085010481184) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3211553) (lf 999920069864292384) (lf 90119)) (node (lf 61027123585039) (lf 1135032463510175844) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 12012601356) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826572574823) (lf 891816085010481160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237139) (lf 3244383) (lf 8781695117560772362300) (lf 1237139)) (node (lf 9076653869361316282518) (lf 900814493943431196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 140754065293326) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056419) (lf 130849265942540) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 878288799225069596) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 1144024268058640428) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 1044925280483172388) (lf 15504007331) (lf 15504007331)) (node (lf 68727732019293) (lf 127550328406030) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 99517413531813) (lf 963877534721294388) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 8855464099248444571744) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044840) (lf 1071984266676387944) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 70926889525345) (lf 8560027925209495666714) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597587) (lf 3473717) (lf 8191201135623248773156) (lf 1597587)) (node (lf 12953428137) (lf 7822131139562495524888) (lf 12953428137) (lf 12953428137)) (node (lf 122609976533143) (lf 108863664209932) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773452463) (lf 1044943972181000200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519273092) (lf 3195245) (lf 8707863109667572662340) (lf 954862087519273092)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034719) (lf 1071941381091909658) (lf 53332690034719) (lf 53332690034719)) (node (lf 7852564533) (lf 1062952873400696844) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165847) (lf 878307491057238046) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341855) (lf 9371810779537410097204) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 1112511166368432188) (lf 128108474425509) (lf 128108474425509)) (node (lf 139105067049149) (lf 999902477677985806) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 12175328519692063621130) (lf 9298276037806919712880) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 128108474212521) (lf 122052099014664) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304224751841) (lf 9445615755937240875034) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9445624768634053771300) (lf 2617319431)) (node (lf 1532083) (lf 1117002668952191000) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272724) (lf 98416625664014) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1657395039200706664) (lf 1153051255569743880) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 18143619768329) (lf 3424627) (lf 8781650099156684619868) (lf 18143619768329)) (node (lf 35738222026797) (lf 8265006128515753967656) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 135802974158880) (lf 140202833862815) (lf 140202833862815)) (node (lf 2040055) (lf 999920069864292364) (lf 2040055) (lf 2040055))) (node (node (lf 53328528793629) (lf 963877533915988008) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 8412724209487914467392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8707908163813707907236) (lf 1112511166905303108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 9445872510601273245884) (lf 1071965570347876366) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12416524453) (lf 125357748936804) (lf 12416524453) (lf 12416524453)) (node (lf 1827023) (lf 90163376324616) (lf 1827023) (lf 1827023)) (node (lf 16040960235) (lf 140746078404616) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 8781695098869074690074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 3260747) (lf 8781532987974186729532) (lf 106507)) (node (lf 516135) (lf 9372026936926361485336) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 135802974158862) (lf 14967070875) (lf 14967070875)) (node (lf 1974509) (lf 882790193923571724) (lf 1974509) (lf 1974509))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570810925) (lf 9150666016837537234984) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838173) (lf 130849266098208) (lf 8657838173) (lf 8657838173)) (node (lf 1153058410315186360) (lf 738675003700232206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1368227) (lf 1080971124496269356) (lf 1368227) (lf 1368227)) (node (lf 1459221260487139394) (lf 1080989268317175908) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 1153057307581481030) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445881518900173848766) (lf 1153052355081388046) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59927477723173) (lf 1035945575126450262) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 135804450734088) (lf 1728595) (lf 1728595)) (node (lf 13429734148749317144620) (lf 120952453333000) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162383) (lf 1062952873400696864) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 1153042459476590624) (lf 286739)) (node (lf 1958063) (lf 1117019164512288870) (lf 1958063) (lf 1958063)) (node (lf 14832804037) (lf 135800021008396) (lf 14832804037) (lf 14832804037)) (node (lf 69826438324271) (lf 1062952873400696840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 3514795) (lf 8117459212916736180292) (lf 14161207443)) (node (lf 4362543145) (lf 1135017067730141212) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 738675009270349850) (lf 139103053766813) (lf 139103053766813)) (node (lf 1859763) (lf 891802890870751244) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520101) (lf 1062939679261089828) (lf 59930162520101) (lf 59930162520101)) (node (lf 68727329366109) (lf 846766893925957646) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229502117) (lf 1080971125033140276) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 1071986465699643500) (lf 128108608659657) (lf 128108608659657)) (node (lf 70926621089857) (lf 8117414153830718210074) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 872488965) (lf 3506487) (lf 9445579732637779984420) (lf 872488965)) (node (lf 16174817453) (lf 8264898033328603856920) (lf 16174817453) (lf 16174817453)) (node (lf 1108007568553853078) (lf 135804450734092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8855513644349823500462) (lf 999920069864292360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838725143) (lf 3342701) (lf 9445777908613570691140) (lf 5838725143)) (node (lf 11585104751533025091634) (lf 1008916278297755678) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 90167939727392) (lf 69825364451359) (lf 69825364451359)) (node (lf 16712114389) (lf 990899676335603724) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 9298167918430513791028) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 1112518862949941308) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224653533) (lf 1153024867290284046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 16576307214) (lf 1794243) (lf 1794243)) (node (lf 136904835670185) (lf 140746078388232) (lf 136904835670185) (lf 136904835670185)) (node (lf 141303956250817) (lf 8707755000186771390490) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 8781641061171104284708) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 8265096191712208519192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 16576151566) (lf 1794139) (lf 1794139)) (node (lf 16175194349) (lf 103358119657484) (lf 16175194349) (lf 16175194349))) (node (node (lf 2214797321) (lf 3408249) (lf 8781713149551467921500) (lf 2214797321)) (node (lf 33539064504349) (lf 1035937876733116456) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265145767599913156766) (lf 122052099334176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2039929) (lf 1153042459476590604) (lf 2039929) (lf 2039929))) (node (node (lf 35736342732825) (lf 1080971124227833896) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559293) (lf 9371954901322555981888) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1112518863486812228) (lf 1892455) (lf 1892455)) (node (lf 115457138711704186634747966) (lf 1062970465587003406) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1044936279962468516) (lf 136352865214584) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040845519) (lf 103358119960584) (lf 16040845519) (lf 16040845519)) (node (lf 16040943843) (lf 882790193923571720) (lf 16040943843) (lf 16040943843)) (node (lf 3178761) (lf 891802890870751264) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1206980094170578948) (lf 3211609) (lf 8707755018878469062716) (lf 1206980094170578948)) (node (lf 1515687) (lf 7084261378811794538524) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 122052099334158) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 1044919782924828684) (lf 2105585) (lf 2105585))) (node (node (lf 120409073885339) (lf 3309953) (lf 120409073885339) (lf 120409073885339)) (node (lf 139101174472891) (lf 900818893063749676) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 140749501890592) (lf 15101321437) (lf 15101321437)) (node (lf 17114833147) (lf 990876586591076366) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528088969251) (lf 878300895061114926) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377215173) (lf 1117024662405972080) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1062970465587003443) (lf 66527500755045) (lf 66527500755045)) (node (lf 70927023841393) (lf 891797393312579610) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1417381) (lf 1135024766928781398) (lf 1417381) (lf 1417381)) (node (lf 14698586323) (lf 129749620252680) (lf 14698586323) (lf 14698586323)) (node (lf 132507057873125) (lf 130849265942536) (lf 132507057873125) (lf 132507057873125)) (node (lf 3293455) (lf 990899676335603744) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1062977062656868384) (lf 1106053)) (node (lf 1433773) (lf 1117024662070427760) (lf 1433773) (lf 1433773)) (node (lf 1761367) (lf 16576151564) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332567638062) (lf 990899676335603720) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295474329) (lf 3457381) (lf 8781541999571487998020) (lf 14295474329)) (node (lf 8120639529) (lf 8412724189696705167388) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 882790197346467866) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389599349) (lf 1062939679260966924) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 1008913529384468508) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 9298194935630231552044) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 1071955128611618852) (lf 57731139018789) (lf 57731139018789)) (node (lf 114852675792889672658419804) (lf 999889283538255886) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412490009117514285188) (lf 878307492936286266) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 9372081019704308629600) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 939622408) (lf 132506789404841) (lf 132506789404841)) (node (lf 116061638501487749844697152) (lf 8781496940485470027802) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 1974465) (lf 8264916047727113371672) (lf 1974465) (lf 1974465)) (node (lf 5839167513) (lf 129754385448972) (lf 5839167513) (lf 5839167513)) (node (lf 1974385) (lf 1044957166320730120) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 3309935) (lf 8191345269503022563398) (lf 10268893319)) (node (lf 12685107355) (lf 8855446048566051340318) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 103362079457312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549813) (lf 1071964470836232204) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 1144021518340046878) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 8855301948771138011194) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644005) (lf 1153057306910392380) (lf 134705812644005) (lf 134705812644005)) (node (lf 139104664527037) (lf 1044942872669356046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 16575987720) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 103358119657480) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 9482770506747171569856) (lf 8707854079378573721626) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 12416622757) (lf 8412724187497681911832) (lf 12416622757) (lf 12416622757)) (node (lf 6241869851) (lf 135802302988302) (lf 6241869851) (lf 6241869851)) (node (lf 17248952559) (lf 122052099031052) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269787) (lf 3539321) (lf 9445795942803289505896) (lf 1269787)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 127550328561696) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 113643749955258445950943288) (lf 1153043558988234764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10625756967207516225564) (lf 878297596391964716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 680003) (lf 9298276011418640646208) (lf 680003) (lf 680003)) (node (lf 108203214782563847118798886) (lf 1153029268759904324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358887647) (lf 1062971565098647566) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15772115107) (lf 1008922877850550356) (lf 15772115107) (lf 15772115107)) (node (lf 16175079631) (lf 107756703342600) (lf 16175079631) (lf 16175079631)) (node (lf 2056427) (lf 1044919782924828680) (lf 2056427) (lf 2056427)) (node (lf 3293449) (lf 1062939679260966944) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9961448981879698046982) (lf 3178845) (lf 8707854098070271393852) (lf 9961448981879698046982)) (node (lf 1466535) (lf 8412426952121298173980) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 127555362160654) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056437) (lf 90162369658892) (lf 2056437) (lf 2056437))) (node (node (lf 981886983818403986) (lf 954870333587488792) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 8264979109117012951084) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668572) (lf 882803944261713956) (lf 140752589668572) (lf 140752589668572)) (node (lf 17114816747) (lf 1071941381091704846) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528894308389) (lf 1035935128356700206) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 1144050658216755320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 1071977669606621276) (lf 66527500754985) (lf 66527500754985)) (node (lf 70927023808609) (lf 1062934181702795290) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15906218149) (lf 1080987063388209219) (lf 15906218149) (lf 15906218149)) (node (lf 14698569875) (lf 130849266098184) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590573) (lf 891802890870751240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162395) (lf 1071964470836232224) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 1062958370958917664) (lf 155653)) (node (lf 130304812884133) (lf 1035953271707844708) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820741) (lf 140746079264776) (lf 6241820741) (lf 6241820741)) (node (lf 1135039063399366828) (lf 1071946878649925640) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1204243) (lf 3342685) (lf 8781650081564498575420) (lf 1204243)) (node (lf 1368215) (lf 8412471988117571960860) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 140746078707726) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023651) (lf 122052099178508) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 1080971123154092056) (lf 51129505521691) (lf 51129505521691)) (node (lf 103915996946589) (lf 1080973873275338796) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 990882085961695268) (lf 15772459235) (lf 15772459235)) (node (lf 9372081034554964132026) (lf 108856349032462) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517145063587) (lf 878304193998700596) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027664488512300269574) (lf 8855446079352376918102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 1062977062656868403) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 70926889590897) (lf 7305649328194964455450) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335431) (lf 3359023) (lf 7231970443788607258660) (lf 1335431)) (node (lf 1581231) (lf 1144052856904466556) (lf 1581231) (lf 1581231)) (node (lf 52232641470535) (lf 107764152565772) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735759) (lf 1153029265336860680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087519273106) (lf 3211625) (lf 8781641078763290329156) (lf 954862087519273106)) (node (lf 16711622837) (lf 8855464061865049227292) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 1044933530176258074) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389566549) (lf 990895278289027084) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022454287) (lf 1135014318951071772) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 9150422829054728552500) (lf 8523341883) (lf 8523341883)) (node (lf 107598678058756990325784612) (lf 990895278289027123) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304224768189) (lf 882808885621522446) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912548903) (lf 1026927929907249210) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 9150666050922397696102) (lf 745539) (lf 745539)) (node (lf 132506789388489) (lf 107756703023112) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304358969569) (lf 8560172040397571784730) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3408193) (lf 8560181053094384680996) (lf 1105927)) (node (lf 417827) (lf 1008916277895102488) (lf 417827) (lf 417827)) (node (lf 6510256153) (lf 140749501890572) (lf 6510256153) (lf 6510256153)) (node (lf 13577380161132323242088) (lf 1071984262045827080) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429708439) (lf 3539313) (lf 8781713137456840015942) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 8264916056523206393896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 135802839924768) (lf 140202833862871) (lf 140202833862871)) (node (lf 1040503) (lf 1062958370958917644) (lf 1040503) (lf 1040503))) (node (node (lf 122058542669974) (lf 878307491728326696) (lf 122058542669974) (lf 122058542669974)) (node (lf 70922862567457) (lf 1080973874617516096) (lf 70922862567457) (lf 70922862567457)) (node (lf 134705543946405) (lf 990899678147739716) (lf 134705543946405) (lf 134705543946405)) (node (lf 9445872513900345000124) (lf 999907975236206606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766245) (lf 116561655914580) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 3422814216) (lf 6375989263) (lf 6375989263)) (node (lf 7315742819) (lf 127550328258568) (lf 7315742819) (lf 7315742819)) (node (lf 3195139) (lf 8781650062872800903194) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 8191237177614407335996) (lf 9740061028098481635332)) (node (lf 466995) (lf 9150611964845915668504) (lf 466995) (lf 466995)) (node (lf 14832853147) (lf 108856349188110) (lf 14832853147) (lf 14832853147)) (node (lf 16175177961) (lf 84664543035404) (lf 16175177961) (lf 16175177961))) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838175) (lf 129754385448992) (lf 8657838175) (lf 8657838175)) (node (lf 9445854497302812360888) (lf 1153051255569743884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11208532131) (lf 1008913530458210348) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1117015866312949856) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 1112518863621029958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9445881521099734106334) (lf 1153049056546455566) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128655344124066) (lf 1144030866671910996) (lf 128655344124066) (lf 128655344124066)) (node (lf 1974473) (lf 135802974158856) (lf 1974473) (lf 1974473)) (node (lf 68727060930605) (lf 103358119804936) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260685) (lf 990895278289027104) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3244321) (lf 1044956066809085984) (lf 155655)) (node (lf 1360147564766552102) (lf 1144039662764933220) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14832804051) (lf 7986069516) (lf 14832804051) (lf 14832804051)) (node (lf 62129856897071) (lf 990895278289027080) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269907) (lf 3277151) (lf 9445777904215524180028) (lf 1269907)) (node (lf 4362543157) (lf 9371810766343270563868) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 98416625713178) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056403) (lf 140746078552076) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 878294296783290396) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084401006900703232156) (lf 8265096202707324796972) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 1044933530847346724) (lf 15772442787) (lf 15772442787)) (node (lf 70926889492573) (lf 129749620097038) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125905692598437) (lf 1008913530995081268) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 8855473106447699329120) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860028456) (lf 1112519965414375528) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 70926889525313) (lf 8707601877799440515098) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597603) (lf 3359031) (lf 8560136017098110894116) (lf 1597603)) (node (lf 1417385) (lf 7895918115857467949080) (lf 1417385) (lf 1417385)) (node (lf 1108007568553951430) (lf 120952453488652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773255855) (lf 1062958370958917640) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2080579607) (lf 3244397) (lf 8781650085962545086532) (lf 2080579607)) (node (lf 16711622825) (lf 9371981903129110954012) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 1153019921233346586) (lf 69825498701911) (lf 69825498701911)) (node (lf 7852433461) (lf 1071960072789655564) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 109961766527006) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575611) (lf 1080973873812209716) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 1044938474622779443) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224719085) (lf 1044938474622779406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503515811) (lf 1135014320964337722) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 9372063014101892137072) (lf 1695939) (lf 1695939)) (node (lf 136905372803273) (lf 127550328242184) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304224751809) (lf 8117459189826991996954) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 8191345250811324891172) (lf 4764803079)) (node (lf 1466531) (lf 1135017067461705752) (lf 1466531) (lf 1466531)) (node (lf 1549291054145634328) (lf 3422814222) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507192107241) (lf 84664140283916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214797335) (lf 3539315) (lf 9445732885811436437596) (lf 2214797335)) (node (lf 35738222026781) (lf 9150449844055423057960) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612375) (lf 120952453488672) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089207) (lf 1044956066809085964) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 1008913530189774888) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806492703664705568800) (lf 8855446067257749012544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9003056068993060733092) (lf 1044942877702815812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 2089087) (lf 1153030364848504846) (lf 2089087) (lf 2089087))) (node (node (lf 15637749925) (lf 126457260564582) (lf 15637749925) (lf 15637749925)) (node (lf 1958095) (lf 98417296834568) (lf 1958095) (lf 1958095)) (node (lf 15906726115) (lf 84664543035400) (lf 15906726115) (lf 15906726115)) (node (lf 3326211) (lf 9445804907121590779930) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122891) (lf 3293515) (lf 9445615774628938547260) (lf 122891)) (node (lf 93696104730989123072213014) (lf 9372062965723380514840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 120952453488654) (lf 14698569883) (lf 14698569883)) (node (lf 17248952553) (lf 891797393312530444) (lf 17248952553) (lf 17248952553))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899919622172) (lf 9298275998224501112872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321697) (lf 130853897093152) (lf 6510321697) (lf 6510321697)) (node (lf 2056315) (lf 846761396367736846) (lf 2056315) (lf 2056315))) (node (node (lf 1859747) (lf 1116999921515298860) (lf 1859747) (lf 1859747)) (node (lf 1459212463387459588) (lf 1117018065336205412) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870067985174806694) (lf 999920075568562268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9408965512754617893054) (lf 738675003700281370) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 59926403915789) (lf 1080981565829988363) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 122057803939848) (lf 5839167571) (lf 5839167571)) (node (lf 13429788193594314407980) (lf 122052099178504) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211535) (lf 1071960072789655584) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 1044957166320730144) (lf 548883)) (node (lf 16040452263) (lf 1135033563021803622) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 3422814220) (lf 16443482325) (lf 16443482325)) (node (lf 69826438291503) (lf 1071960072789655560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161240211) (lf 3195235) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 4362543129) (lf 8265096193911231774748) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 846761396367941658) (lf 139103322218709) (lf 139103322218709)) (node (lf 1728691) (lf 990882084149297164) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239958042) (lf 109964250284060) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9298010295745849426076) (lf 9298167914032467279916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 55531981545509) (lf 1062947929356861476) (lf 55531981545509) (lf 55531981545509)) (node (lf 68727329366077) (lf 882795691481792526) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125906229436549) (lf 1116999922052169780) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 9372026976508780085344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 1112519965682810988) (lf 128108608659625) (lf 128108608659625)) (node (lf 70926620958785) (lf 8191201130125690634266) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 1974445) (lf 8412471985918548705304) (lf 1974445) (lf 1974445)) (node (lf 9076798001593970114710) (lf 122057803939852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762365821102) (lf 1044956066809085960) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84023517438318590189256710) (lf 3162479) (lf 8781713136357328388164) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665754) (lf 1035937876062027806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 135800692178976) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114357) (lf 999906875724562444) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915343) (lf 1080971123556745246) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9150666023434607001652) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 1071960072789655603) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224653501) (lf 891820483057057806) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 135802302988339) (lf 1925315) (lf 1925315)) (node (lf 9150666052579048063176) (lf 84664140283912) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141303956119745) (lf 8781541976481743814682) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8560289139485441769508) (lf 4764917767)) (node (lf 11363716799950966136882) (lf 9150539907251877609496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376104027) (lf 98417296834574) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363561) (lf 107756703039500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825475609) (lf 3424633) (lf 8707908159957497610334) (lf 3825475609)) (node (lf 68723570860085) (lf 1080973873006903336) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 122057803939872) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8121131113) (lf 1044957166320730124) (lf 8121131113) (lf 8121131113))) (node (node (lf 53330676293661) (lf 1116999921246863400) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151800) (lf 9150666030031676768320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 1071964470836232243) (lf 61029942616135) (lf 61029942616135)) (node (lf 115457138711704186634616894) (lf 1071977664975962126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550791341) (lf 138551888470140) (lf 12550791341) (lf 12550791341)) (node (lf 15101190345) (lf 103366105989128) (lf 15101190345) (lf 15101190345)) (node (lf 16846282987) (lf 891797393312530440) (lf 16846282987) (lf 16846282987)) (node (lf 3211529) (lf 990882084149297184) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1206988890263601156) (lf 3227993) (lf 9445624781828193304636) (lf 1206988890263601156)) (node (lf 1515671) (lf 900806797361922076) (lf 1515671) (lf 1515671)) (node (lf 68725987057755) (lf 122053777408014) (lf 68725987057755) (lf 68725987057755)) (node (lf 958563) (lf 1062934181702746124) (lf 958563) (lf 958563))) (node (node (lf 837756402579759250) (lf 878287699444989976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665325) (lf 8264952087519248678956) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 140746079264800) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980599019) (lf 999883785980035086) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528357404707) (lf 878307492130979886) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571875973) (lf 1135039060915486832) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 1062970470351863900) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023841377) (lf 990876586591125530) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1548461) (lf 1144031966183538774) (lf 1548461) (lf 1548461)) (node (lf 14295916691) (lf 129754385448968) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639781) (lf 140746078552072) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326223) (lf 999906875724562464) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1071984262045827104) (lf 1204357)) (node (lf 16174669997) (lf 1135039060579942512) (lf 16174669997) (lf 16174669997)) (node (lf 5839151175) (lf 98417296834572) (lf 5839151175) (lf 5839151175)) (node (lf 110621361574202983892762670) (lf 999906875724562440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295670937) (lf 3359079) (lf 9445624786226239815748) (lf 14295670937)) (node (lf 8120639513) (lf 8855446047466539712540) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 1112496870435356698) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8121131109) (lf 1071946878649925644) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730843) (lf 1026927927893983260) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918501) (lf 1153019921904435236) (lf 64328745918501) (lf 64328745918501)) (node (lf 114852675792889672658419772) (lf 1044925280483049486) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526037914533249156) (lf 109964250529850) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 8855473108646722584676) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 84664140267528) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304359002361) (lf 9445579727140221845530) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630814725) (lf 3309885) (lf 8707745998485074772004) (lf 4630814725)) (node (lf 1080969475363537064) (lf 900815593186639896) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 8120967255) (lf 135805524606988) (lf 8120967255) (lf 8120967255)) (node (lf 62129856946281) (lf 1062971565098647560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3408241) (lf 8707854103567829532742) (lf 14429659287)) (node (lf 16845873339) (lf 9150593953745941037086) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424395685918) (lf 135802302988320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16443547861) (lf 1153029265336860684) (lf 16443547861) (lf 16443547861))) (node (node (lf 104464276209814) (lf 878296496611885096) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325167) (lf 9150449853951027707962) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 891820490371940420) (lf 128108474179749) (lf 128108474179749)) (node (lf 139104664395965) (lf 1062957271447273486) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999369) (lf 1080971125838446656) (lf 57728185999369) (lf 57728185999369)) (node (lf 6375989319) (lf 12012601352) (lf 6375989319) (lf 6375989319)) (node (lf 9150666052579047833768) (lf 107756703039496) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 9482770506746634698944) (lf 8781641055673546145818) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 108862792450183) (lf 3227975) (lf 8781713118765142343716) (lf 108862792450183)) (node (lf 12685058213) (lf 8486511163792654336024) (lf 12685058213) (lf 12685058213)) (node (lf 6376087579) (lf 107756703342606) (lf 6376087579) (lf 6376087579)) (node (lf 17248952559) (lf 127550328258572) (lf 17248952559) (lf 17248952559))) (node (node (lf 17044376608787) (lf 3187075) (lf 9445804952201567518828) (lf 17044376608787)) (node (lf 35738221977645) (lf 9150593959243499175976) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 127555362160672) (lf 1843297) (lf 1843297)) (node (lf 141303956283625) (lf 1062977062656868364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756967207516225560) (lf 878300894926897196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 811075) (lf 9372062987713613070400) (lf 811075) (lf 811075)) (node (lf 128108608643271) (lf 1153057307447263300) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358887615) (lf 1071978764487606286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102266259734690) (lf 1026937276360065108) (lf 102266259734690) (lf 102266259734690)) (node (lf 1843407) (lf 107764152565768) (lf 1843407) (lf 1843407)) (node (lf 1941613) (lf 1062934181702746120) (lf 1941613) (lf 1941613)) (node (lf 3326217) (lf 1071946878649925664) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9961593097067773902854) (lf 3195229) (lf 8781641074365243818044) (lf 9961593097067773902854)) (node (lf 1466519) (lf 8855148809891132719132) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 127551335628814) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007267) (lf 103358119804940) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952621714) (lf 963877532842246168) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138589) (lf 9150422824656682041388) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 1112496871106445348) (lf 6913040483) (lf 6913040483)) (node (lf 17114816731) (lf 1153006175592333326) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894341157) (lf 1080971124630487086) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8265105231896812109908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 1044957171353976926) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023808577) (lf 1071941381091754010) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15906349229) (lf 1080987068958376032) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 130853897093128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135039063399416036) (lf 990882084149297160) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195163) (lf 1153029265336860704) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 1071965570347876384) (lf 286725)) (node (lf 1433647) (lf 1080989267981631588) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 140754065293320) (lf 7852499029) (lf 7852499029)) (node (lf 1957999) (lf 1153011673150554120) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 3162463) (lf 9445732868219250393148) (lf 1812127763)) (node (lf 2023591) (lf 8486258964412544385052) (lf 2023591) (lf 2023591)) (node (lf 12839366271999406669852) (lf 140749501890574) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023635) (lf 127550328406028) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 1116999920173121560) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 1117002670294368300) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 1112510065246175268) (lf 15369789603) (lf 15369789603)) (node (lf 2072701) (lf 120952453333006) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130211) (lf 878307492533633076) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 9150593984532266614870) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 1062977067421630568) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 70926889590881) (lf 8117306067439661121562) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7305757420083579682852) (lf 1597575)) (node (lf 16174817455) (lf 900805697581842456) (lf 16174817455) (lf 16174817455)) (node (lf 122609976631495) (lf 107760126033932) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735727) (lf 990900775847247880) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087250788484) (lf 3309929) (lf 9445723865418042146884) (lf 954862087250788484)) (node (lf 12953526425) (lf 9150611967044938924060) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1112516661644951578) (lf 1826911) (lf 1826911)) (node (lf 8389566517) (lf 999902477677985804) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 1144021518205829148) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 1112510066856788028) (lf 130307766132963) (lf 130307766132963)) (node (lf 139105067180253) (lf 891816085010481166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 1035935129162006586) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 9298240003512342544486) (lf 876611) (lf 876611)) (node (lf 136904835899593) (lf 108856348868616) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304358772929) (lf 8707745992987516633114) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 417811) (lf 1026930676404617240) (lf 417811) (lf 417811)) (node (lf 8120868889) (lf 140754065293324) (lf 8120868889) (lf 8120868889)) (node (lf 1657395039200723052) (lf 1153049056546455560) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429642887) (lf 3359091) (lf 9445795924111591833670) (lf 14429642887)) (node (lf 1548349) (lf 9150359772062875484200) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 108856349188128) (lf 123710025162911) (lf 123710025162911)) (node (lf 974951) (lf 1071965570347876364) (lf 974951) (lf 974951))) (node (node (lf 18144022470681) (lf 109964250382376) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208975238779568160) (lf 1117002671636545600) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9003074085041039229124) (lf 1112510067393658948) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445872513899808129212) (lf 1044943972181000206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447402149) (lf 117661167542358) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 12012748808) (lf 7449731087) (lf 7449731087)) (node (lf 8255283307) (lf 129749619949576) (lf 8255283307) (lf 8255283307)) (node (lf 3227907) (lf 9445732849527552720922) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188972293469052934) (lf 3195211) (lf 8560172059089269456956) (lf 1188972293469052934)) (node (lf 466983) (lf 9150666008041444212760) (lf 466983) (lf 466983)) (node (lf 14967070931) (lf 108863664209934) (lf 14967070931) (lf 14967070931)) (node (lf 17248952557) (lf 738675003700232204) (lf 17248952557) (lf 17248952557))) (node (node (lf 85231410240267290920763402) (lf 3539325) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311901) (lf 8855473075661373751336) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338081) (lf 129750358917152) (lf 6510338081) (lf 6510338081)) (node (lf 1153058410315284664) (lf 1153052355081388044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1351843) (lf 1026927928967725100) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1135030264822464608) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1071965570347876403) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445881521099734106302) (lf 1071986461069115406) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 1974497) (lf 120952453488648) (lf 1974497) (lf 1974497)) (node (lf 68726792429613) (lf 107756703186952) (lf 68726792429613) (lf 68726792429613)) (node (lf 3293453) (lf 999902477677985824) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286727) (lf 3277089) (lf 1062970465587003424) (lf 286727)) (node (lf 1433767) (lf 1080990361923141643) (lf 1433767) (lf 1433767)) (node (lf 14295916741) (lf 16576004108) (lf 14295916741) (lf 14295916741)) (node (lf 69826572574767) (lf 999902477677985800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1728659) (lf 3318163) (lf 9445795918614033694780) (lf 1728659)) (node (lf 3825639465) (lf 1035937875927810076) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 135800021057562) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056371) (lf 846766893925957644) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697964) (lf 8412724198492798189612) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 1044925281490239524) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889492541) (lf 130849265942542) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229469349) (lf 1026927929504596020) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 9150621011627589025888) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404901) (lf 1153049059969204328) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889394241) (lf 8781388854094412939290) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 8707709969688055742500) (lf 873787397950718084)) (node (lf 16174653609) (lf 9150296712871999160344) (lf 16174653609) (lf 16174653609)) (node (lf 1108007568553951382) (lf 120958292295692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762366017742) (lf 1071965570347876360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838675991) (lf 3260781) (lf 9445732872617296904260) (lf 5838675991)) (node (lf 16711622809) (lf 7084360459103108497438) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 90163376324640) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980582645) (lf 1153024867290284044) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 109964250300446) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575599) (lf 8855446060660679245876) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 1044938475629772860) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224719069) (lf 1062952873400696846) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419399) (lf 1144021520219095098) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9372081028500401651824) (lf 1794255) (lf 1794255)) (node (lf 136905372803241) (lf 129749619933192) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304224686273) (lf 8191246166121964421146) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 8560280132286187012132) (lf 1543626759)) (node (lf 1466515) (lf 1144024266716463128) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272664) (lf 12012748814) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303419363565) (lf 2147598348) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910025) (lf 3252619) (lf 8707908158857985982556) (lf 1677910025)) (node (lf 68723839311931) (lf 9371810772940340330536) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 120958292295712) (lf 140202699579551) (lf 140202699579551)) (node (lf 2023655) (lf 1062970465587003404) (lf 2023655) (lf 2023655))) (node (node (lf 53328528793625) (lf 1026927928699289640) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575613) (lf 9150593972437638709312) (lf 12953575613) (lf 12953575613)) (node (lf 9003074083391570215076) (lf 1112516664463523908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023726687) (lf 999920069864292366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128105521160357) (lf 131954818023491) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972615) (lf 90167939727368) (lf 14966972615) (lf 14966972615)) (node (lf 16846266603) (lf 738675003700232200) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 846766893925957664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3342667) (lf 8117459208518689669180) (lf 221195)) (node (lf 1515699) (lf 6346391615862070296604) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 120958292295694) (lf 16846119067) (lf 16846119067)) (node (lf 17248952553) (lf 990876586591076364) (lf 17248952553) (lf 17248952553))) (node (node (lf 85232590957989897410068490) (lf 3473791) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95509714816837451367415836) (lf 9372080988917983051816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313249) (lf 135805658841120) (lf 70925010313249) (lf 70925010313249)) (node (lf 8523849851) (lf 882790193923571726) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 1135014320024813612) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 1080990367828803686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1044956066809086003) (lf 1908841) (lf 1908841)) (node (lf 2105473) (lf 846761396367786010) (lf 2105473) (lf 2105473))) (node (node (lf 59927477723149) (lf 1080981571400237142) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 127555362160648) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429788191944845590572) (lf 127550328406024) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244303) (lf 1153024867290284064) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3326245) (lf 1062971565098647584) (lf 548899)) (node (lf 16040583343) (lf 1144040757645852739) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 12012748812) (lf 16443416773) (lf 16443416773)) (node (lf 110621361578709332567834702) (lf 1153024867290284040) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12147990675) (lf 3375461) (lf 8560181070686570725444) (lf 12147990675)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 882790193923776538) (lf 123709890928797) (lf 123709890928797)) (node (lf 9224480056518695862450) (lf 999889283538255884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10478164998020038606860) (lf 954870333855924252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808193998979228) (lf 9371954890327439704108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971973) (lf 1062939679999754276) (lf 59930430971973) (lf 59930430971973)) (node (lf 68727329235005) (lf 891802890870751246) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6641602578041397330052) (lf 1135014320561684532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 1153052358504087662) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926084087873) (lf 8560136011600552755226) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8117450188125295378468) (lf 4630585349)) (node (lf 1581225) (lf 9150341748868272947224) (lf 1581225) (lf 1581225)) (node (lf 6510272597) (lf 135804584968204) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762097385646) (lf 1062970465587003400) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893331) (lf 3211631) (lf 9445795923012080205892) (lf 10268893331)) (node (lf 12819341499) (lf 1080973872335814686) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664186958) (lf 103358119960608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549861) (lf 1044942872669356044) (lf 16980549861) (lf 16980549861))) (node (node (lf 52231030431771) (lf 1116999920575774750) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325087) (lf 9372026952319524274228) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 1112519962461585468) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224522429) (lf 990899676335603726) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 135805658841139) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063144) (lf 2147598344) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 9482770506747171700960) (lf 8191345245313766752282) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8781650068370359042084) (lf 4765048839)) (node (lf 11363716797751741530148) (lf 8265105198911463276568) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241869907) (lf 103358119960590) (lf 6241869907) (lf 6241869907)) (node (lf 16175194345) (lf 108856348885004) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410057) (lf 3449251) (lf 8781713150650979549278) (lf 3825410057)) (node (lf 33539064438813) (lf 1117002670025932840) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161129118) (lf 122053777408032) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658034793) (lf 1062971565098647564) (lf 8658034793) (lf 8658034793))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 57731273252903) (lf 1071964475467087940) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358985967) (lf 1153042459476590606) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12550774947) (lf 139651400097918) (lf 12550774947) (lf 12550774947)) (node (lf 16174932169) (lf 103362079457288) (lf 16174932169) (lf 16174932169)) (node (lf 1958123) (lf 990876586591076360) (lf 1958123) (lf 1958123)) (node (lf 3227913) (lf 999889283538255904) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1206988891270258698) (lf 3277145) (lf 8191345264005464424508) (lf 1206988891270258698)) (node (lf 2023609) (lf 7895918118056491204636) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 135804584968206) (lf 68725718605909) (lf 68725718605909)) (node (lf 111830139851395718072385586) (lf 1071941381091704844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590655615122) (lf 878307490654584856) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665309) (lf 9150395803058917769260) (lf 103916399665309) (lf 103916399665309)) (node (lf 17248821471) (lf 140754065293344) (lf 17248821471) (lf 17248821471)) (node (lf 16980599003) (lf 1044919782924828686) (lf 16980599003) (lf 16980599003))) (node (node (lf 29140078370853) (lf 109964250431534) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 1144046260170244208) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642343) (lf 1112518865097424988) (lf 66528037642343) (lf 66528037642343)) (node (lf 70927023841345) (lf 999883785980084250) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1941677) (lf 1026943873429831776) (lf 1941677) (lf 1941677)) (node (lf 14698602707) (lf 129750358917128) (lf 14698602707) (lf 14698602707)) (node (lf 139104396091621) (lf 846766893925957640) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522835) (lf 1044942872669356064) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1153049056546455584) (lf 1335429)) (node (lf 12953444521) (lf 1144046259834699888) (lf 12953444521) (lf 12953444521)) (node (lf 6376054855) (lf 135800692178956) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735787) (lf 1044942872669356040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670941) (lf 3408231) (lf 8191345268403510935620) (lf 14295670941)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 990890334647713818) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8121131093) (lf 1153011673150554124) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607389) (lf 1035935127148740636) (lf 14832607389) (lf 14832607389)) (node (lf 8523358271) (lf 1080973873409556526) (lf 8523358271) (lf 8523358271)) (node (lf 59930162274341) (lf 882808893070671932) (lf 59930162274341) (lf 59930162274341)) (node (lf 114852675792889672658288700) (lf 1062939679260966926) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412526040113556504708) (lf 954870335869190202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 9150621013826612281444) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 2147581960) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304359002337) (lf 7305793443383040573466) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1351813) (lf 3326269) (lf 8781532974780047196196) (lf 1351813)) (node (lf 1466419) (lf 8264925054926368129048) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 130849266098188) (lf 6510272537) (lf 6510272537)) (node (lf 70926084202605) (lf 1071978764487606280) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546515) (lf 3441009) (lf 8781641079862801956934) (lf 10671546515)) (node (lf 138001394393243) (lf 8855464062964560855070) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195735) (lf 107756703342624) (lf 123710025195735) (lf 123710025195735)) (node (lf 16443547829) (lf 990900775847247884) (lf 16443547829) (lf 16443547829))) (node (node (lf 122056462254230) (lf 878297596123529256) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 1112497972765573188) (lf 134706081079493) (lf 134706081079493)) (node (lf 139104127525053) (lf 1071964470836232206) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920724715757726105608) (lf 1116999922857476160) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731143) (lf 16576004104) (lf 7449731143) (lf 7449731143)) (node (lf 9150666052578913616040) (lf 108856348885000) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 9482770504547611443392) (lf 9445723842328297963546) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740061028098481635332) (lf 3260743) (lf 9445795905419894161444) (lf 9740061028098481635332)) (node (lf 16443220149) (lf 8855446045267516456984) (lf 16443220149) (lf 16443220149)) (node (lf 14967087323) (lf 107764152565774) (lf 14967087323) (lf 14967087323)) (node (lf 1974511) (lf 129749619949580) (lf 1974511) (lf 1974511))) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 9298167911833444024360) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 127551335628832) (lf 6510338141) (lf 6510338141)) (node (lf 136905641238713) (lf 1071984262045827084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756967207516209176) (lf 878304193461829676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1614019) (lf 9372081002112122585152) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 1112510067527876678) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358756543) (lf 1153043558988234766) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 128654538801314) (lf 1080980471888609364) (lf 128654538801314) (lf 128654538801314)) (node (lf 1974479) (lf 107760126033928) (lf 1974479) (lf 1974479)) (node (lf 68727060930667) (lf 1071941381091704840) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178765) (lf 1153011673150554144) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9961593105863866925062) (lf 3244381) (lf 9445723861019995635772) (lf 9961593105863866925062)) (node (lf 1564839) (lf 9150296715071022415900) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 135805256138766) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007251) (lf 107756703186956) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 8265006130714777223212) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181492323) (lf 891802890870874148) (lf 7181492323) (lf 7181492323)) (node (lf 17114816699) (lf 90162369658894) (lf 17114816699) (lf 17114816699))) (node (node (lf 88253503491431971867082756) (lf 1116999921649516590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 9150548947436481200212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454227497) (lf 1062971565098647603) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023743073) (lf 1153006175592382490) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12684992677) (lf 1117015865977405536) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 135805658841096) (lf 1744981) (lf 1744981)) (node (lf 1080994218402152620) (lf 999889283538255880) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3277083) (lf 990900775847247904) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3178785) (lf 1153030364848504864) (lf 548869)) (node (lf 61026049777679) (lf 1117018065000661092) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 3422666764) (lf 7852433477) (lf 7852433477)) (node (lf 62129856929839) (lf 882808885621522440) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10109185075051814371347) (lf 3211615) (lf 8707908141265799938108) (lf 10109185075051814371347)) (node (lf 2023575) (lf 9150341751067296202780) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861148) (lf 140746079264782) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023603) (lf 129749620097036) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 1135017068803883052) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 999897534573559844) (lf 15772475619) (lf 15772475619)) (node (lf 70926889607277) (lf 122052099178510) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125906229436579) (lf 109964250480692) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 8855473100950141190230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004648) (lf 1062977063395098728) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 70926889590849) (lf 8191093043734633545754) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3391797) (lf 8117414159328276348964) (lf 1335443)) (node (lf 1974447) (lf 900806797093486616) (lf 1974447) (lf 1974447)) (node (lf 122609976631447) (lf 135802839924748) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773485231) (lf 999907975236206600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519223940) (lf 3178861) (lf 8560289157077627813956) (lf 954862087519223940)) (node (lf 16711688377) (lf 8855473069064303984668) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 1062947928685772826) (lf 69825498701915) (lf 69825498701915)) (node (lf 7852564565) (lf 1044938474622779404) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022421519) (lf 878294296917508126) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341871) (lf 9150449850652492824628) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425541) (lf 999902483382517820) (lf 128108474425541) (lf 128108474425541)) (node (lf 139105067180221) (lf 990895278289027086) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15503532199) (lf 1080971125435793466) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 9372026979807314968678) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 120952453169160) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304224751857) (lf 8781532969282489057306) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 8781541981979301953572) (lf 1543577607)) (node (lf 1482931) (lf 1080973871933161496) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 84665818103822) (lf 8120967193) (lf 8120967193)) (node (lf 1657395039200723048) (lf 1071986461069115400) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1253401) (lf 3391859) (lf 8707863122861712195676) (lf 1253401)) (node (lf 35738222026805) (lf 9371720700947792756776) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 108863664209952) (lf 140202833862863) (lf 140202833862863)) (node (lf 974935) (lf 1153030364848504844) (lf 974935) (lf 974935))) (node (node (lf 35736342749213) (lf 954870334661230632) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806492703664705601592) (lf 8265096213702441074752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074085041039229092) (lf 999906881429028932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9335178535360133824700) (lf 1062958370958917646) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749927) (lf 123158725681248) (lf 15637749927) (lf 15637749927)) (node (lf 1695943) (lf 16576151560) (lf 1695943) (lf 1695943)) (node (lf 8255299691) (lf 130849265795080) (lf 8255299691) (lf 8255299691)) (node (lf 3252619) (lf 8707908122574102265882) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972293469052932) (lf 3244363) (lf 8707746011679214305340) (lf 1188972293469052932)) (node (lf 417831) (lf 9298239960631389061144) (lf 417831) (lf 417831)) (node (lf 16846151899) (lf 108859637678094) (lf 16846151899) (lf 16846151899)) (node (lf 17248952557) (lf 846761396367736844) (lf 17248952557) (lf 17248952557))) (node (node (lf 85232590831888008332066826) (lf 3359103) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 9150620980841263448104) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329633) (lf 135805524607008) (lf 70925010329633) (lf 70925010329633)) (node (lf 1121531563521933496) (lf 84664543035406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15235063971) (lf 1035935128222482476) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 1035953272043389028) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 1153030368271532102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445881521099733975230) (lf 1153051255569743886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538124849165) (lf 1026938375871692886) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429406408) (lf 120958292295688) (lf 131956429406408) (lf 131956429406408)) (node (lf 13429788193594314408036) (lf 108856349032456) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326221) (lf 1044938474622779424) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3326241) (lf 1071977664975962144) (lf 548871)) (node (lf 1564847) (lf 1080990367493259366) (lf 1564847) (lf 1564847)) (node (lf 134705007206597) (lf 98416625664012) (lf 134705007206597) (lf 134705007206597)) (node (lf 61030076833839) (lf 1044938474622779400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403111059) (lf 3342687) (lf 9445804925813288452156) (lf 10403111059)) (node (lf 8120639541) (lf 1080973872201596956) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 738675004706947098) (lf 139103322218715) (lf 139103322218715)) (node (lf 1859795) (lf 882795691481792524) (lf 1859795) (lf 1859795))) (node (node (lf 51131384602653) (lf 878304192388087836) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697948) (lf 8855446056262632734764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 1112516662316040228) (lf 1876069) (lf 1876069)) (node (lf 70926889361469) (lf 140746078552078) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125905424130181) (lf 1035935128759353396) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 9150666047623862812768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835916005) (lf 1071986461069115443) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926621089889) (lf 7231970438291049119770) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8781496945983028166692) (lf 1089541)) (node (lf 1581229) (lf 900812294651707416) (lf 1581229) (lf 1581229)) (node (lf 1108003719927611542) (lf 120954265763852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017710) (lf 1153030364848504840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080563219) (lf 3309933) (lf 8707908145663846449220) (lf 2080563219)) (node (lf 1531963) (lf 9150449838557864919070) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 98417296834592) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114405) (lf 891820483057057804) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030448159) (lf 963877533244899358) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953575583) (lf 9150593965840568942644) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 1112516663926652988) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224719037) (lf 1071960072789655566) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503581351) (lf 109964250579008) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 9372081032898448162936) (lf 1925327) (lf 1925327)) (node (lf 132506789159081) (lf 130849265778696) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304224555201) (lf 8560181047596826542106) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8707854084876131860516) (lf 2617368583)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1482805) (lf 1482805)) (node (lf 1549304248956256280) (lf 7986216974) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16175194349) (lf 90162369511436) (lf 16175194349) (lf 16175194349))) (node (node (lf 31338296188937) (lf 3375481) (lf 8781695135152958406748) (lf 31338296188937)) (node (lf 33539064504365) (lf 1026930677478359080) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194702) (lf 135804450734112) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2023639) (lf 1071977664975962124) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1035935127954047016) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559295) (lf 9298167925027583557696) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 1062957276212330564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 69826438225983) (lf 1044956066809085966) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15637881001) (lf 131954818703472) (lf 15637881001) (lf 15637881001)) (node (lf 16040714439) (lf 135800692178952) (lf 16040714439) (lf 16040714439)) (node (lf 1941739) (lf 846761396367736840) (lf 1941739) (lf 1941739)) (node (lf 3383707) (lf 882795691481792544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740957888517) (lf 3162451) (lf 8191246184813662093372) (lf 24740957888517)) (node (lf 1564857) (lf 6862900449926877265948) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 135804450734094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1974505) (lf 999883785980035084) (lf 1974505) (lf 1974505))) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899516968988) (lf 900815594528817196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 140746078707744) (lf 8657838113) (lf 8657838113)) (node (lf 8389615675) (lf 891797393312530446) (lf 8389615675) (lf 8389615675))) (node (node (lf 24741763391523) (lf 1144021519279570988) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953940565910645915652) (lf 1117019164847833190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243941) (lf 1044956071842349148) (lf 62129454243941) (lf 62129454243941)) (node (lf 70927023841401) (lf 882790193923620890) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1351139265865949220) (lf 1117010368419266646) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14430150867) (lf 135805256138760) (lf 14430150867) (lf 14430150867)) (node (lf 13429788193594314358828) (lf 129749620097032) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260687) (lf 891820483057057824) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 1071978764487606304) (lf 77978150488493595035746308)) (node (lf 11745468585) (lf 1144040762276560998) (lf 11745468585) (lf 11745468585)) (node (lf 1098999269653364932) (lf 7986216972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 110620845065368920025317422) (lf 891820483057057800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147990681) (lf 3424613) (lf 8707755023276515573828) (lf 12147990681)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 882803943590625306) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007157) (lf 1044925280483049484) (lf 2007157) (lf 2007157))) (node (node (lf 12684861595) (lf 963877533110681628) (lf 12684861595) (lf 12684861595)) (node (lf 4362592315) (lf 8855473077860397006892) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 1071946878650048548) (lf 59930430971941) (lf 59930430971941)) (node (lf 68726792364093) (lf 990882084149297166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526040113757855906) (lf 1144021519816441908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1153057310265835630) (lf 132506789404873) (lf 132506789404873)) (node (lf 116061638510497148659695712) (lf 8707709964190497603610) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 8191237164420267802660) (lf 2483134469)) (node (lf 1974441) (lf 9297915701458217795608) (lf 1974441) (lf 1974441)) (node (lf 8120885333) (lf 127555362160652) (lf 8120885333) (lf 8120885333)) (node (lf 9372022478413690945710) (lf 1071977664975962120) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 3285391) (lf 9445804930211334963268) (lf 10671562903)) (node (lf 138001528627387) (lf 1144024267119116318) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 103366105989152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549845) (lf 1062957271447273484) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572614550798358) (lf 1135014319085289502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 8265006138411358617658) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 1153024870713393212) (lf 134705812644037) (lf 134705812644037)) (node (lf 139104664527069) (lf 999906875724562446) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833158153) (lf 1026927930309902400) (lf 31338833158153) (lf 31338833158153)) (node (lf 128657491869890) (lf 12012584968) (lf 128657491869890) (lf 128657491869890)) (node (lf 8855486620552901755048) (lf 90162369511432) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 9482770506747171700928) (lf 8560280126788628873242) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 8707908128071660404772) (lf 13355901063)) (node (lf 103916265447589) (lf 9150548914451132366872) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 103366105989134) (lf 8255152219) (lf 8255152219)) (node (lf 16175194345) (lf 120952453185548) (lf 16175194345) (lf 16175194345))) (node (node (lf 12349284502) (lf 3473785) (lf 8781713156148537688168) (lf 12349284502)) (node (lf 68723570860077) (lf 9150539916047970631720) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 135804584968224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8121032761) (lf 1071978764487606284) (lf 8121032761) (lf 8121032761))) (node (node (lf 10625756950164884652056) (lf 1144021519011135528) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 581699) (lf 9372026958916594040896) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 1112519962998456388) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358985951) (lf 1044957166320730126) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15772000419) (lf 963886881576763476) (lf 15772000419) (lf 15772000419)) (node (lf 1695945) (lf 135802302988296) (lf 1695945) (lf 1695945)) (node (lf 1925347) (lf 999883785980035080) (lf 1925347) (lf 1925347)) (node (lf 3260681) (lf 1044925280483049504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9887652997285959254020) (lf 3342681) (lf 8560280145480326545468) (lf 9887652997285959254020)) (node (lf 1564851) (lf 8264852999531353325596) (lf 1564851) (lf 1564851)) (node (lf 51133398294557) (lf 127550328561678) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023669) (lf 1153006175592333324) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952629915) (lf 109964250251288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021045) (lf 7084387488397454164012) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 846766893926080548) (lf 17248821469) (lf 17248821469)) (node (lf 16980598971) (lf 1062934181702746126) (lf 16980598971) (lf 16980598971))) (node (node (lf 55528357437477) (lf 1026927929101942830) (lf 55528357437477) (lf 55528357437477)) (node (lf 954873085387358340) (lf 1135043458961997944) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454243881) (lf 1071977664975962163) (lf 62129454243881) (lf 62129454243881)) (node (lf 70927023808625) (lf 1044919782924877850) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12684992677) (lf 1035951072684589152) (lf 12684992677) (lf 12684992677)) (node (lf 14430134419) (lf 135805524606984) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823917) (lf 882795691481792520) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277079) (lf 1062957271447273504) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1071986461069115424) (lf 1597573)) (node (lf 1433769) (lf 1135043458626453624) (lf 1433769) (lf 1433769)) (node (lf 6376054807) (lf 135802302988300) (lf 6376054807) (lf 6376054807)) (node (lf 140203907735783) (lf 1062957271447273480) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733705035399300) (lf 3424615) (lf 8560280149878373056580) (lf 810733705035399300)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 1112510064575086618) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8121131061) (lf 882808885621522444) (lf 8121131061) (lf 8121131061))) (node (node (lf 120958896808090) (lf 1080971123422527516) (lf 120958896808090) (lf 120958896808090)) (node (lf 4228341807) (lf 7084387492795500675124) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 1112496872717058108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224768237) (lf 1071946878649925646) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8412526040113757855876) (lf 963877535123947578) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127556839325892) (lf 9150666049822886068324) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608430249) (lf 90162369495048) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304359002305) (lf 8117450182627737239578) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1613957) (lf 3350935) (lf 9445615761434799013924) (lf 1613957)) (node (lf 434227) (lf 8264952076524132401176) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 130853897093132) (lf 8120885273) (lf 8120885273)) (node (lf 70926084202601) (lf 1153043558988234760) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642899) (lf 3457393) (lf 8707863110767084290118) (lf 14429642899)) (node (lf 12819325083) (lf 8855473070163815612446) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 107764152565792) (lf 140202833862875) (lf 140202833862875)) (node (lf 16443416757) (lf 999907975236206604) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459926) (lf 878300894658461736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 954873085050912832) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 990899676335603763) (lf 134706081079461) (lf 134706081079461)) (node (lf 9445872513900345131228) (lf 1153029265336860686) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920940896786378440740) (lf 1135014321366990912) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 98416625664008) (lf 5302181903) (lf 5302181903)) (node (lf 1925227) (lf 120952453185544) (lf 1925227) (lf 1925227)) (node (lf 9482761497348356702400) (lf 8560289133987883630618) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188963496369373188) (lf 3293511) (lf 7305793462074738245692) (lf 1188963496369373188)) (node (lf 16443154597) (lf 9150593950447406153752) (lf 16443154597) (lf 16443154597)) (node (lf 14832853203) (lf 107760126033934) (lf 14832853203) (lf 14832853203)) (node (lf 141303419347177) (lf 130849265795084) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 50029859676187) (lf 3391869) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311925) (lf 8486529186987256873000) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 135805256138784) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956185273) (lf 1153049056546455564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2617548835) (lf 878307491996762156) (lf 2617548835) (lf 2617548835)) (node (lf 1630403) (lf 1008923977697722454) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 1112511167039520838) (lf 128108608413863) (lf 128108608413863)) (node (lf 140204578824415) (lf 1062977062656868366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128655344124076) (lf 1117009268907638868) (lf 128655344124076) (lf 128655344124076)) (node (lf 16175079625) (lf 135802839924744) (lf 16175079625) (lf 16175079625)) (node (lf 68727060930661) (lf 1153006175592333320) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195149) (lf 882808885621522464) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9961593105864873598986) (lf 3277149) (lf 8560289152679581302844) (lf 9961593105864873598986)) (node (lf 1564823) (lf 9371657643955939688476) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 129754385448974) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007219) (lf 108856349032460) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 1026927927625547800) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472877) (lf 9371810775139363586092) (lf 139101174472877) (lf 139101174472877)) (node (lf 106993846205060452603936802) (lf 990882084149420068) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 16846250171) (lf 103358119804942) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 1135014320159031342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1062971569863491678) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023743041) (lf 6936714446720102334490) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15906218149) (lf 1135030264486920288) (lf 15906218149) (lf 15906218149)) (node (lf 6241820755) (lf 140746078707720) (lf 6241820755) (lf 6241820755)) (node (lf 1135039063399415980) (lf 1044925280483049480) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3391773) (lf 999907975236206624) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p38462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc428525b88ba127292cc44309112bb637d876695d71c5c2f54add95d62b743bc8aeca4af1f4c02f523f893e127437b86b7247d0b0e12483350585495692a810b0202043c7365255a4aa04440848e62a4ab3a040828f72a4a713b4243525184920b0a217c6cf085d493e34a920b06c60eda926c7df11ba1f4c925c0d100bd49260b281e0913f235444f52478baa077a922c3ef0d29490e33e8740918f231c33a524180460662402c891100948fe205923da42a1a5291dc8b70fad48e601c85150f8d48de1ae837ca46b0ff4919c4eb090948c62778158a45f0f941f08b42a45b0344032522b824a48a6272806781a2055a032c06700020192913c39d24214896201919ca4330d7490c849aa447103c204920aa443104490dc35d2435487e05b90eaa43b1f8c8f6815ca43700fc1be5219881e1024906519b8d9e466a90bc65507cd48561b185d7076d484e2ec85d70d29484633583e68ff31fe446d8806a41f03f48a5480f907e203a906d20b076d46663679198a417174c2e88694a41311748f0918109a9481e2748482a40b11a407b520382d6078a900c7590c6547fe3568746a3fb0d8c34a51fb88ba47928fcc027013d47de0b281daa3eb05940ca51f389be121a8f8c46901f51f9e41f87e6a3df0ff405080c700bd194e32987550c6547b645b880ca3d7237443d51e98baa18ca8f3d121090d47962ea83b6a3c7117426a51e188ba1d6427984d4a3bf043c24351dd81161d228edc5d503c5476604591d788d203d28eac03100e5474e36786cb099d474613c86910ac9473e01a851903722296452836ca39b00c403047fd857203da397c8b70ff91c8e391872f0d29472e8e18072a3931c5c0f681110bd643cc03a51c789ae22028e2c24d049600b28e1d0f30bd547062ae8399072546fe1d08484a37b00fc2088376a377068c86e48afa1e617a226bc88d115d0aa615480d689a7135c1d684d28c470ebc1da84d08c3b188c30e83b6a37302fc21651718d960cdc8b847678d961d9a8dbc6ed0d861dc43068750a36b017c3f4c7e911b61f42436c86d075146ce151809ea26f1b2489b51b18fc201843eac8cd0fa91ba636482a70b561ba28d7c6c90dd122a646e88a8a20b1b248825173a2e6094a8d6c2ad220946a62d691a88567090406e82b2a357090415948e791d2239a8d4c6c905561b8a8d3c45b0266039a8d2d19500e5468e3f5884d91ba21328d0c857114d467e87b87dca33b0d548cbc039232e01c289bc5b1226d466e061919987de10ba8cbc36b232b1f9c41f885491cb216c46687ec908f211c42488e4906b23a441a45998b3246428c9c1071b9546460d38566a31f149434a518d8282094a8b7c6c9055645ba8c5c6c90b4e1b8a8c4c6b50bea1cfa8c3c6c905561ab42d686e2a2770cec31850ff837e09ac87f8816900704dc135913b1005094e11f8252a30b1b2c3788762903b230440e48d391aa234a8c1c6b50e85460637887408283209c468413d827a09fc0a0517f82ae45f63ef917b91ba20223e6c7cd108d45e67db8ecb01fe402a8bbc6c90d5e45d413886e2918b1b2435982a30dc51f3e3e788c50ce945d62808566a2e7210c413c8e1104d45c637e876690571f3c415826a9037211446a881a913723a444d516f8d5a1b8a45fc8c1117d45b63468288a2d721041a2516984921b2c37e869484c3091c1305167863e0ac637782410561459644d88e9102d458e3788764a2c3173c8afc16503b91d2623180f48e8b1d2433c8744a2bb1b3c05d83ef0859456e36486af14a545663448546a2ab1b248aa515786322b361a58acb84d643fc4204a558d9229522a7c6cd035614242b245498a9219ec2a74ac9959a2b243bc8acaa2ab0aac35886e6a2a72d445c98791172d454615480d7050607428a7c26f04fa07428a6cb5317521dd45d5514b811603d28a4c6bb0a89451e57e877b1629229642985850f931f244525145a24e44a48a1c8ab109f23344275141854e1ba289ecadb0d9244f289fc84d11ba21c289eca3122622b6a89dc8d5105d0e4e1af8392a2731b2489bc2ab0dd1228e2c588a911ba228a89ac6790d16105a899c2a90176035a52bc1a70ad1294e15586e694a329445298a57086a297a898c2ad0dd1295615686e694a3293c52a843714a1293e21d8441149d44be0d785010ac944b635786e0a2570844318512986aa145401a836c8f8f01cc3f087c7109e0db2893c5150bd1449614e8352a2471f8c890c8b710fd447e1aa851d06d944761aa851d00760db288dc3f10d29446601981b900c1445e2e783b6a22b05ac34a511390a6204e4468812a223119434a510f8c9e17242fe510d88d20eda408c1b3006e2044039510b83b20eda884c7170bd901ce0348072a20f012c03051058d5a1b9203ec06b00f911d623a85eca2072384463485791b6215a880c26b104a43fe474882aa1fb014403e50f1867a1bc487850fb8fba43e646d87e8a1ef236c3fc50f58ff623743f550f3915e22343f2481182fe1f8446688108e3b11ec351871ca1e31b2c264879d0ecd43be19b86fd058543b60c2818f005943ae15280d68c531b2c3148ba3835e15aa573d0eb174615f457350eb8ade15cc57450e98ade2dc2873c1a70ac943962b784fb0a41438e145823f02f60b6c12850e1817610b20e3c1cf038e0a2286fc28b058e0d1a86ec4fb0ab1) (ReplayFast.packedGroup 6 0x469a98bc3c3262d4cfe15186e4a67b02341fd533b804e066299cc5c9252d4cde1e29335a5c201f2999c54124c14cc61c280a991ca43f2051c0a90036028a997c46108c64942996d26723994cae0d9928ca6530814993c5cf03ea0772992c1e500e54c8e01881b925da4a6c8e653218be60eda98fc46b0d294c769338072a63717ec931c7370e4a49bc9318694a63300f40cc802701414be62e481ff25f14c5e099807aa62b173c0fa92d0a627173c2fe53118a824882987c85924ca01da986c7310bf54c2e3f5926500e94c261fa84cb08594c1e0228060a60b1f7403b53038082150491b476b8f7e1ef4378876aa6030cdc37e876aa31f14c48c752ff8a02159297ec3af0bf946c68d88076a5f70fbc21652f98ca217f2075c45901d54bde2298484a56f114c95b52f590aa4bce3f38070a5e34bbc1b552e78a324b9a977c85710954bb628c836ca5d705dc1b652e98a1e0db2973c36d0aa6212c42b8384a5cb198c29a85fca5c702641bb52e1840a458296fc33324a14b7625b92db9116217296cc85925af499403852d58d6e1d0a969c8570fa14b4633185330bf94b3e42792aaa59b17a4455884f06d94b2e3ac84cea5931c0416152c7817a4b16060802ca58743e403d52c18e5e1fbc03d52bf8e0a17b295ec55d071d44361e8910ca577081403e52b98d76151a95bc4dd09094ad61fe9236a56710743e8885707054ac6225886910f94abe33a81b710654ab601c92ab88060daa954c16300594a9e102929ca54b103434a52a3874e121a950c52f0a861a52943c8b90c2d489687b8459244a039a91fc3fd090948e687b845901d6489600987f6a413154c1c251e19172217a8e8c1b300c147060188070a37700e41b551ad873246f28d3c55d0c614676022807aa32f010c03d50e9808a017a86fc04500f9437604580a0949f114441748f180a223a620e8382916f04cc45b800b00f523862ae839291bf01441c148dd808a1f7487c807c91b700c494348d5849248fa452c355114923361e89208919701a48cb48c980d24892463c35524712306034919c8f8f0d543e346538ba6194a45bc06d234d22ce36291ba9133111c52748978d8a43722acc6c50ab10dae1aa836a86df0d541b7436986aa0da21b6c35506d91b6636086d88ea71b0c3a947518d861d421c3c357070d03b603680ec81cb01b407240eb80da03aa074c06d01d10e061ab8380870b0d5c1c248938ae243a2073c06d01cd01fe035807e84a308fc1284255847e095203cc06b00f10206035808080f701ac03d438386ae0e0a448c31721bd01c6034807080eb01a403a407780d201da446c3cf238121261e891e0810f2124043481f9092207a431c8d510c51fd646a87f4907f235444b47cb907e1f2a41ec83f1079205641f88148fe720fc3f944ff91ba13fa417c8dd105d005e46e80169003224440048859182226243ac8e1118d21ce47088de9043238441047ff91c21ffa411c8e9104521be44688f09077223441d40b3916e02ca435c8b710e91f1646687c490d32334439485b919a216a1f6c8db07d91fde46d87f68f83236c3e0486791b622ca432c8db110919d6465867490c7232433a44ff912613fa1f6c86f07d90ea643483a89063219c1d4482f90ca0ea2416c86b07511fde43183a884d720c413547f5905e09aa3e1c82d04d502ce3fb80b2810f1fd404340178f86005a3e5c7cb002d1f163e280168f831f0400b50fd877e01ac87e47b18d9246b2374c7b10dd146de19391b6a3231b348c845998d9a16628dcc3f72371458e3659162a3170aac8c551778b1e45da8bac6cd22e944c63649130a25b1b2489651418d924502529c6c914a544be366912e94af1b3452b439586be0e521c7c35f071d1d8e36587628ed71b2c3b547658d961d921fdc36107f51b9e36486e68dc71b2437146e18d921b823b4c6cb0ed11b9636486e48acf1b342b34ba38d9a2e8a2b5c6cd0ad5158e3668562a1c71aa487150e78d9a439a2b2c6cd0ac915a6366856887230d7c1c8450d86c614321bac35d06e90dee1ae837a86f30d741bc50e18d9e4382215c6cf085510ce3678432885b1b3c21644318d9e10c21bec35d06f91a1e34391d0a30f1e9c8c3516183f245828adc5a722b54a7e1fe849c911722dc44541d5804e075407c529d83e2457a94dc84d0fa54a660f88198a4af072c0cc47df80e61f7c46e925686fb0104207854306f94a5e1e783b6a52b1d345d5526f88c249ba949c1f1032922e644688b8a523149c29b86948c331d3430c528f8a1e4a360b2928b807a06623e3c03903d614743e352898dee0782943d1cd00be0a5c87f52858aa6160a8b2d165037d4a0e21c805ea37b0d748de47db907e1f6a940c6b50e8149fe2ea821103b949f680183bb202949ee38b8486a4f3012c8e6527781a213ac0ae52758096492a881c26b0cea440c416419f839a0a220cbc19f003a065a939c6b50e8d49c61f8846ea4df117c34a526d80721f1a91dd20b0c5920ce1358849106547fe3dd91ff0f791fee46e87fa901b48ec4065203804e02928bdc5d7240521ee8bd887aa4d716f42dd85010ad50dde1ae8376a4d33e4473d8e6702063a8a7c8d26901fe04347c852699fc6041c7b652678fa6499646e87dea4c70d841db526186ba01041bc525fa0c21c2c83550ef849243ba92ec9b513821de44de487f90fe)) (q (ReplayFast.packedGroup 6 0x1ad4a6092212169530684694c11dc6042c81054c382664672a60ce49006a031ca5e87d324ca52fe0388ee2a97b06cc03254bb83ce01daa5cc73d0e761512a5bc4930d6e1cfaa5ac4c9067a1da2a59d4b31e263c6c28a8f1ca96752cc28c851d1ebd52ce79d85171e7152c62168a50a95f4a84a48c041246d2b46a488ad50aea2b42a56c1ff287d52ae02292c300c11f7e01887dea95302e405a802ca94f00d402f54a5807201ca8dac045236a01f2a51c735094552862a281f90a95527e28e85171d6922de87b90f9078622daa4ec64d287d526e2879378a93314949375497808a01446d2537980724de2a4ac0bf0059473e1aa91ce8c6f1b343658636a927011403c53dd8d3e4f72a48c5810aee2dbaa47c039234a0daaa46c3b5075a522e36686cb0c5952260828074a90f015c1c95485807a027a5c2c3b104f62e0602d91c496fb166c3734a5194a222645bdcb7b087a10e45c04b7b96fa110c5c24899888a226421f8b7a959f2b3ca428b690afe2dc2a42c57d0b022daa567cad315aa15ec5675483879619641f35481824213429f4d3e90fc54b3e96787e0a8ff041c22c80e69047448c242420b837e082c4118816a8fb01441c2547b857e0b043b254798072508aa3bd1ed02ad51d6890848aa8e71d3425c51c3a38601daa38c5cf03c151be43f8488a8db100ca35c36b10fe1212a34c031008a437c03d91cd00be0c9405581a111b5519e01381e0a8cb012c1c15463820e518601c8070a8bf022ca2ec2b901f1516e0ca81990b422312a2cc7690ec609bca2bc6790dc951562d88a52835300b48e281a90511206e40d834a8de71bcc37a83b6a8a70064011819ca8a31ef43dd86ad14a5503e01b8517281d49b61aa926ca89f175494e544d86564942a25c2fb06a551263768750a88f1ae437b925104de0ccc8b0826086931dd418e8348a88b19e433e84c3085a09fc3b354438c3e1da230ec61d0ec95106a208ad515a215c45675441a88215fc2bc8b66a8832dbc2b98b6aa87f17242ff542d8de21d9a8f9c66107cd447e22991f2904301ac099845b10da01ea40cc7e124ca213c88f942d06d907be0df81ef10422062a1ec45d07a20edaa1dc03703d601caa1cc073001a4cb2a0bc357282d50de22984b4a86b1614a19c7c910bd50c60f88165076a118c230915f25be0782a17c7050935188e1d78623099e0cf43b2542d80961f4c42c805f00c20e1414b9164a857207441453d3a7a6452aa14c3b50bf9509e27992caa54b105495254258062508e0868070a8431f5493a52cb87a24b2a961d2c30fa1507e083845909094d7e30185fd0de64d7aa0ec7c50fc1506e2e685cb081e50662048694902b20544585417a41217049f554158e62126a9d2c5412749504e99e920aa82300c4a07c5e921e601caa06d3690d2948361af920ca81743e49f6540988d2050aa03c035255550162e48632a807212c8f7486d8fe621b2a00c035077e46748d1836ca7ff0ddc1c8840908594a1e943882ca7fb1bdc92853fb80664aca889d11302fd4fe6016809503394fde01a8403246621fc1b553f58a021a529e4c46727914fce2338465279d4fc601d851d06dd4fb602893eca7df0f1403d53ed877e01ea9f5c85b106147be01a91ef06d54fa68909232a7cf139409683c300a2107425b888f27cb1fcc9c8539981a24e629f1c4b727c310641c8520d879e48329efc70b09da122a9eec28f0db14f6e24f849d0d6e1bcc34a53d98f9621541b653d78dfa0cdc3b253d5824246729e9c33501f12b2e5658346a7a311b423593cf8a5614f434a53cd88ae440a9e5d2f727221fcc44153c98bb20eda9e3c12323394e660229398a78b14ec0cd5233880648ca9e1c41d096d4f06090914aa77f030c218513f86d644fc22553bd8d6a151a9ddc45d222d4ee61e087f6a76f03fc22d8125096e221c44487fb10b6039c0058382a6c74d8c03b53b588164d829d9c43902ad0fde1fb842ea5ef138497b53b18232022c07c53afa38249d2959d27500960eec95953ad88ba126a8e0c7d324ca4702213c42707f54eae04693a9884a0fea0c3c18700594e9e092845b01cd48261de9208a74b07fc0cb53a3a6c20eda8b2c1a322ca22ca3fcc4590246039c3fc8156a743011492652c188b2048c96080e6a73f0d5c9b541c19056205c0e0510da41644322c6c6330b1a18da9ced26724e94ce61af9338a737048403d5399825a13949c8939782ae47b43f753958fa243e49c850dd823243729c9c05905114e461e1812d00f54e3e02883bf271b048c07f938b80f643ec03853898b82182c2f4529982ca4a629c3c40b07f54e1639b841309414e0e2e4910ca70306e4883537f8542035a9bec0d121d14dee01c851526f34d8c03853778baa4432470c3cf11c14dd626f8482a6e715742db537182d6143299fc6b3267d4dbe20e9366a6db08340ee536b8806232a0c1c08b013e060c0165369813e1afc0505367877a154c1c0536580e64d8e8ca836ca6c317349afc5cb0d294a5636a9294a6bb027c05086bf04c14d6e2ff83b70e0a11442445359909a4ba29abc16b0a954d5633387310bfd4d4e1c282050aa218c29a8c85b10f94d3e3e4858aa69b1ae4300534b8fc21f5493c5349905e221a9a3c35d076d4b9e1de92e6a68b11b416080f8a68705dc030534183ea17f28d3c03f06f1192e2e483cf0c96) (q (ReplayFast.packedGroup 6 0x530e1e194c2a9c31f5491654df857e076aa6ec0512411536e1d9802c809b0134093807aa9b34b0c02f54818926029a917c3e50cba42cc70f866f215e520484b855329aa21843f9804b077a08e4338863907ba3fdc79d919d2722048c09090a91f4a022c9175481844e08cc11c83e31c3e197433890b50cde42bc11b8eb71fee3cec36a83c729b601148578639290206e481d94d916c5536e27790b4a9b323148968196a483006492054d78046153c1c9538180664e02a6ac3bd164d534e2b185690d1245ec90a827d08d24942a68c5010ac5533e44787f300f553369698062a997076c01380f8a993480c15c808b076a03e2a63c459024603a2917c469245e03eaa40d0b3078a00c4a5581231f4a04848e687d121f24e448548469245e51ee07d802703b548be23490b5057251ec83384d5068648ba883c04b220e4b4c90454158246056440488070ff643e403f80790742002c07353e584b606529f1c10701cd4ebe8918074a727080c2e78b28a6a714fc2968694a6470f1c1cf52f38e2e17048e142ff85fe1d12964c12d29554af6095919ca4070ae40ef48df877e237a8a3c39b07ce130c05c50e183f249225a4c5c9287a2bb41db4b4780a243e442b935300f92cf6478805127ca218259dc04b083a4b741c14b3988b2040c0734b37821e1384229927a966b042c03b4b33872e0dd2597c45310ca43e42709391025a010c9f148df90ae43e402888df00f61064a404b2d808a4c8a594c16505720782593c04b07092c8e38285e6964314ac29e926f09352c7e07e929e962306e4586c8550fb60192585c031021a4eba57fc36b10fe120a57dc10d27ed2be629a860295ef03f495b4af5872e0dda56dc48715b34bcc4414aaf81260fea556c4f50cca0f9a411c82300ed290643e8a3f909e0da251cd19f00e128c6038919f01d11cde22e84f328291cb608682e7904601d2170c05727250b5633785bc85a3041445b40b5a0421cdc05a82d109de3a1a168c6b50e6e408405a82d109de48847fb4049809220aa168c2d101fa51843f087d500721cdc81080b509de3c2c46084430e5902d616887370d6a1cec05a82d51fd2034470840b58d5a1cec35a86b70e6e1ae481080b505a20b84518869705ce28e41178b4d088a2d1a51cc6ad0e761ad435b87370d72408405a82d105c228c434b82e70e0a19e451c8a3f01fa488408c8a5914822a745568223289a076a556cb2502f62d2254ec027003a029252cc03d24060672520ce991f1640eca3087e323da05640918f1c947f2c442228b0a947303f49108ff71d0e51843f2883b147e2bf41778b0d046a065c56181791fb128c607e8343244204647fb8e87146228e451fc1e71fb200f44054a3194624de251cc33f15e62c448a382c721de2be2518c22b0466531c7ec8a3102f22cbc3c88b2c94632b6c3c88ad885cf296452f8a3f05ce29043c882db14ba08cc51c42e7851e08bc1118235147228f45188175034215fc95e42e185c20b9a405c16503390b9e06392211d6e03f416a8ff706860574404926500e200c470f42e1818e0b5407e82e705c20574404880b24ca1f54a308dad1cba2a4e01a937c85c303f474394610fc21f547438039018e0b82396d0e91bdd0b9e06380fd06863a1c01c94610fc21f54170cdef21d23c2a16ac0fd1fd2488408c90671d523e5ca3087e323da055c0918f2c85a302d481086b90e6e1adc396873b0146127422e846305a23fa48408f9709ce2a4c07f8ea885a31ae43568679153a2ab455782d105c22c94117944d15e60b5459042e18f220b84596823315e50b4633c82dd05a20b9c57a8b370552494257ac22f289a2be2557cb2f05ba0b9c5a6822f16212ab635c86ad0cf22ab45578af7164e1e541708b3304662bd257bc22f289a2bd416a8b22955f0b7416882e7155e08bca268afa955f2cec9649171155e2d6c0a484af20292ab635c86790f261de43c78aad05a20b9c58f8aff22e22ce41198af695ff2d5c1198afe963f0a94a26823906622cf2556caad054a08e41988b34955b2ca4a169171067a2c7c55680dd02923de254eca9309de138c80a4a938d6e1ab433e8a9d1526438421b8a94a98305d481d54bf86620a9295ec1bf2856095294bc22303b902d635c86b7092e02d4051505d86be4a5a5a2c1771fb102d61f080b4968313ec8814b3f81fe518205cc3cf257902d605a867d0d5a1cec35a8737204202e459f834320b92cfe39d872d0d5a1adc15482a50cfa2d1459f8437168213c487042a5854a0d4a93ec0bb085d0aa613f826f01ad02d639d86b70d72125c2478679055209fc05b80b501ea029c928801d0456087c0ed508787b60e4205cc0c71bde13c41f083e507b64054870908703660aa403280b90fa20e4442b900324fa012c47450878b7a2b3c80c505d87ca16f45679086a0431cec39686b50e6e1ae4a5f905d018e423477190210216392401894c100ee1f843ea90e91ecd1f7e02287dea0bb1ae435b80a30e6e1cb481094bf0e76423435c86b501fa532482e9221216a3b8c01d94c100ee1f843ea8e490076492c0228f66a99352fc35c86b70d6a531e01e80a5004e066aa60c1e503ce065c82e54bf8e6e1cb435c86b70d6a5304a5f54c5877e237aa5fce49244242d401a94c50fa64994a5f54c5a98a52f2a5fc0a301fa52faa62c0d12041530639d87370e5a) (ReplayFast.packedGroup 6 0x30f4018804500d609141218411007e2bd46b283570f821f449258ce8a22b517c15c85ff0bfa4d1423581e10d6a44529f2c03d27c955ce121823f006e060258fd1bb163e5182ab4c6650bfd4cae0358bf9008a30f40f28245048608fc01880730fca1f74409883b0f820d546a981f103e607d468b8d331b1e0604995850f244235daaa2c11923b9529e27b83e6a657090411f81110e2e0bb23d8c7a90f61423602594a6a11707cc15a820f03b542162e782b503bd41f61e484f111a941ce28c93789c2b139420e83bb096d34de69b8e14a0d70ab437248a58aa62292810c02b03b93fb61e683b688eb4fc423a882e9f37100c95b4f319096215487c87db28d13ab602293ee9a6f34dc7f64d39891e0eda69bd54520d63ab401a90211a6e423469c81e500e61f843ea884f10d244a48458f9b0a1e3cc4068924b24ea0194021907303660e6c2de83e707221b4426d841908993cc6756954520d600d469c81e500e61f7487c83c91e624214818c04527213e6eaa2906b1d5a34e40f2926c9a7334dc846954520d63ab401a8d3900e61f8442787d52a8a41ac756803501a21f1c1b680652062143c9954d399a6e4234aa2906b1d5a00d469c81eb20620594ab995690a1e00f49bc836d01fa043407f885520fa3e6c3ed9431011603e446a84f1210a492c959804320e655d61af802caad334dc8468ead03d640c40b2954520d600d401e81990396422c89488550fb655a2ab9d54520d600d41dc83c707923cc48399085025a4b24a0081b3211f143c9454d37a04255148358ead006a34e469b908f211655d40f285cf2ae617f42ff88550d6a14943f38071284a03f407f907d1f361c94937808b22961a541b0840b076e0fec1e383c9277d55d6810954520d63ab401a80730fc2213c0fa9573aa8a41ac01a85cf25d155c62298486aadf07fcab6c5cf25c9494608c91eea11f55148358ead211e40c45968f30a11f173c810954520d63ab401a8d391a6e07e48b090e10bfa17fc10283330a1e1ad429686f706da4de43a1926f0d2a494442580fd012643e407a812129263cc2810c669211a3ab4aa2906b006a423c03987e1109e55b4810907caadb5514a03906aa0434234756954520d600d484780730fba40842e0806906aa55b4228845d0fee0f04842556d9d5a5514835908d211e523c1fe9021006a01cc2e086390fca135c2f5870507ca126a847d0210b8218e4aa2906b1d5a34e469b81eb206219bc845937b2252145407e810d01fe214c83e8f9b09ae50c404585e7268a1c1424f84a107b2102c209923ca043423c32e908f079655148358ead006a34e469b9571211a1724ab6956f10aa1f9c0388073284a03fc0f2907d1f3650fc392902108c60edc8fec36123f955beab8908d0b920f2caa2906b1d5a00d41b6850f0bfa17ec0f280730fc21f5406892ab24ea019483e907320420d7c1cd86e1076e50f4845848f210a15fc2be84e5171d55b68479571211a1724aa2906b1d5a00d4ab7885506da143c2fe81e500e655b43f0556faae242341e583e72a8a41ac75680350fce1f6c039942503ca41f4a1f848f267255baa70d4e10fc155b63ea956d1e6155c6aa2906b1d5a1f1ca279030aadf49d4839556daa8a2a4c83552178796485aab5c8550fb649d29cac045272a492aab4d37d1e61559e35886e0aacb54243e8554d86ba4792aa2d54520e60e5c7568f31237a5532aa2cead00623fb47989545256642128d3c50f234d14ee1ce853aaac7175432b912a8a7714ec930556186ae114c1dd87f6aabf13243b3555d8a1e0dd2aadc04b0c5547ce1ce91f2aab30e742998378aaaf012c3ee88570c5555562e781dc965f0f0c597555387fa554601f8af4aa930f1c88b55459d5a5534aa487d3109a499422e84f12a89553e1cb83e6aa8b00c403880fd093a0ff42089544a227444c1b654cf825a0f0c2708453299d55367f6907d284a1f843ea9548aa97022c07d55499fda551e018937caa8b46ec8355543878601ea974d2e90bf94aee95d81dcaa8313c41f3553f873a46f2a9ec06b00a2505aa9dc6090bd154e61f7842aa773114c9dc55378b8218ec2f4553587fa54ce01f83768c6b0e748d3462f8c6a0ebc3174141aa4605049ee52a9811603ca474c35f00b24aa2315c3bb11d1189e313862b076d513e108944e8e371a8437785df0e3549a692a9268aa631a6c2bf952f85321b62a96c6990b021b62a95c1a1037d54a63528252aa4f211c38d55258b5a44e2a91c69f04a1548614e951f8d720982a8ec7ab054e4412a8dc0b70275546635686e0a3571bbc8d5551786761da2a8ac7750ea71bb43a95513a272066a9f1c45927c6467c03a51c1806201148e08060a95b1944a56551187362382a86c6b32a19541ea8380e6aa1f0cbc1a9481b8522206c0df550d85461b9aa85c2a30d660982a84c3bf168d541e1d0807aaa0b199ca81c7330bfd540610085fea9ff1cf42ff54fd909e20c2a7dc35f06c249f2a7cc79b220953de1da945ea9eb1ac452a54cfa99e12da447c7f3111d4f0e22993c2a9e7043403a54f1824603fc03f87eb24ca1fec038800301c95176231945ca9df047424f54ed8e761a52a71c45d0792538a3fec46302361ff2a75c25b032d53a615c80f2a8bf045ca2f4049808e0122a73c25b007a47d2a72c49f093a0edc39d8729081647f2a71c4f109a9)))) (q (q (ReplayFast.packedGroup 6 0x4e9aaddc6bb082d56e60139484ab6f17041de87f6ab6b17041de882eab670cc43b455b18e9a2dd2a3ad47510a156be092845b097156b65f08694ab5721543ed922c8a1b059c28655a9836648b2ad3c5c10bd5569605380270339568e2018e34ab4300d493a559f8a1e560aacec875113a22ca8f7c0fd23dd53dea7b8b2880db01b422d9349096d566e181819aab33000c87b8b38ab2f147428a8fd6ab2b091c125819aa50f093412380a4974f000c59c44b1a50e12c45d35593848e092c33f86910a8a066aac8c11729d1563e08b80f8ab1b107425b558b82ca07dc9f25589823a1272ac1c1f701d522c622c958290cf219c30a487b82ba21ec245483d907a22c2ac3c25b0619560e0818484838b0594ac1419f838a067aac2c4630941560e15c958183ee076a25bc12508b612daabfc08b022e5212a5ec06d2979552e234954aa763118c9d8419389da0d0c0ac41878326061a99dc01b267555f60e48259032d49565d1839b0ac93e4692a8f90aaf7552c08f4b0988b2041c2434aef96122bbc3068b02aaf30ed42ff55779fd60444807519580ee46541b5557384021cf430153418b9e4d025d8c73d176255b610094fea5ef043497b5549877a5192a5ec45b0fed296612d8a59032e031ca5e4af98cc62be2a3ec1c928f954f61238249062554b6126824901f1548e05e80b7290954867e981071ed554568fe802ca98f0ff417352df88ba53ba88ac1651015354e2a994d498d7118ca2f4c558116045c01e825b014d311e236931e97630ed424f480b83c24b7c0ee423d8b9e354a075c03d04b6202a00bc669002e03ac62a85cf0bfa143c9bc810b189503ae3348017176208f42e794ff18d603ac88a8c46a913007c0158194a8fb095c0cb42618d7a0982a25c6790d12152aa23c30d01de0c52a07c7332859500e2fe854b0d6a17fa9f4c0ff26f14f8e3e087d0a7b3173c0f08be526ad18661e08618a76f154c31f874d174d4dc60859378a68704349bc51158116045c2e79114a22700ec889532b877a54f2979c1ed25e5451e1e3914690430f0c41052c182064b020c1c03d03051fe608187f8a5db0eec9db523980da48e2912c06d24494ba608393e296770eec59d4b3d877e2cf2964c3c325914b9e0f5940ea5cb00ec97351dd806a492a8e4c069239105061478140a373040ca63519f8f0654b2478c3bf11e12cd60188b34a31707b4a444899818e22625c2c279170944ee14e944a86730ce40a150f580764bb2870c03325d942160ff92e489ff0d6c27f4087848a021a1f6c35907d935b60fd90849a570a3ca914d23863a545267bc3bf28f92ab61e48aac965307dc5944b7d8d622df2665c2f7288d22ce2b988b299270bf4a904be58b9e43825f0c5d726e12f0e05d9198976b1b3c8dc42638d5e462a0f7c3af0bfd005e0f7801703f6173c5da8d2283df15b400b81fb0b9e198ca7f8017058a176c5e1803906aa01ac131824504ce090c5f280450f821f743e8884b23aa0db4030934303dd03b687a80ec976b1cf45d9c6690bfd005e0fa801681cb0d7c1db40179766348c00b91612862513c1028bb51766348c66583c500720d5464980451aee2f8200bcd2b1766348c072801719ed34ae5d98ccb1a472f0c01c835500d609141218be51ada011459687c519fe1fb49954c9380d6091412187c50fda01f200bc5cf002e324c690c50f19fb19a42fe4ccb802e039401c835500d609141218051077e1f043e28c3d0fba1fb407e807321fa01ec0f38205024247748b08c8e976707d400b8ccb1766198c07285cf25ca17f42878c9319ef323c67e84631aed332e5e1803906aa01ac122824317ca01143e087dd00e6079cab68cfe998b4cfc2da4c938072079c9f48072976700e41aa806b048a090c02887c10fba4c9401c835500d6091412180510f82212c2e7866300724ba200bcbb31a562f0c69180e51926118c01c80171aee348200bc35500d6091412180510f82005c425885925da482489d8cf6995302dc0a14bb38b9e2f0c69180e51926118c5d9823d03ea198c2fe85ff0a1e1ad429287250d2a0d8488b803919520f1c6904ca986aa01ac122824327b1039612282412a9232a40919461233e0392654c35500d6332c6548cc499970f1c1af8bc3199651843ee88b72805552607f81051969519e1e6835f2775518e398849ea83b1d3425d5403a77633429ecc05127b14fa63f288132ae54cde2e785fea657363c89dd44f1769363e022933697874ab442a87e728f20d5401c806b048a090c42587c1008a2f0a6c0c453096d35de1af95489acb4fa4a3c4d538572519c0794d338d7a151268bc7d1280503ae0839463233e03aa674c211240503ae122824101d532a60288c3d848a090c01c941d28c12fe689d862c976b35946a98355187a00e4035824504862ed4a3087dd17f21f025dacc3d1aca354c01c8355265601ac122824301fa2fe43e087c50fba1fb40398d171952363c090807b078636046749479021635dc69984f11769363e68b8ca9011630f407e8749255235dc08882b91a65345e61e80ff19d12fe60228bf8976b118c24f873d1b1e12745da823d03d6345c59485d705724f6c1f980f89acb35945fc52358a02164c8734d65987a55dc6bb8031008a01ac1228243007e33a4a12810d0fba1f8c3e0912106ae0e8c6b2923515e953a604594e8aaef) (ReplayFast.packedGroup 6 0x1f843ea926d0a1e00f4916902b83664a627c1c0390f8e337466c8f092c0e513c80d4f7f81164942656c20b01d657e2105c03901d601cc3e3820b195a3c6a68bd275208532b63e38fd710331f843ea8a92853b091c14e420b807203ac03987e10faa1f1c1058a93007201cc3f087d524da143c3e38819195a56a416a4cad80721f1c03987e10faa206433786d1195a010c0258f15078e0e4420c886901a21134681c4db07cd32b601c80730fc21f548ee4c8f8422476a40cc39b24ea3c52105c039195a32c477e96071fb62064ab18fd081d703ac1054a31807253ac12d93e50a1e009c1b6948510aa031c23bc7db21d103ae518944f03da079423b93790a1e03ac8e08c8f0366562c84440eb81d63caa23bca3108ee07b40f280ff021a33fc022810d01fe03f401c8c570366018496487d3109a0db428780eb1a5e41dc7ca907f286241f49d84cff9e563bd46358f4e9463072c0b281e51462423c9bc4b4787922d1a518c1cb08ee07b40f280fd01fe04345188c57808a043407f80fd02ca513c01c803d27ca4a64287836d1096215487c87db272243a40a2919d29260f141028d351f3241ec84181db149f118c83e4a318396059401e93e5251a315c7938eeb18b214e4a18808b2a8a4ec49a291fd005a0cd4060907d0285082e23b81ed03ca1f1c01c820b20563c6c5279059079608442ea927f2406077c0158f89055e479407f812308a228c25a3c4f1063f0e6c1f3420b8cde11dc0f681e50f8e00e4b0e8045149e082c81783cb2ac6175493f9025004e00741df8819168e01c43e8884b23dd082e23b8a4f008a07943e3803919fe470403887dd0fc2206487c90f70faa4e4487480cf01d2082c901945f042211a482a420b9f1a558c7c140e9a78e048c1d080e92926068418f820a99ff03f407f810d19fe480c635821120a133fe022866f1f1a0f2cab185d524fe3e0c013801d077e2d1c68b4a4f83da1f1c01c85c1078a323c07f810d149e3dfc8138c91aa8a0484b274c8f8b8201143e3803900d20d5461e807126f21784af24a4f878a01a41aa80ff021a323c67f8d031f0a586c527945e991f0f1401c8c6b191e324446d803900d20d546478c912c3621344178451163e13c47c3812d2c9f0344a6c561d8f8e00e4b0e95dd00e24de43ee87e30bc2179487b91212c9e002c0258f1507362dcc547811d022e0c0478b8ee916862c240a78b38ac9f5774b26d24d00e1577607f810d1dd231ac78b447788ee07b40f287c70072593466e8cd91fce3c24a27901b078a5774b0d564d8f8e07b423b81cb1e6157963f288b911b60f14af24f31807a00e4a2792992b16143c77f8feb196a32e41b683c51e6111de3e38efd008a1f1c7eb866f196232b40f2803908ee3f6c1e595630baa49fc7e88027003a0efc40c961b168e01c442687d123dd11de02281ed0f8e3f346588cad007201a41aa85c111b60f14b14961b109a20bc1b5845108ee517c7e98f6b10422c7c2788fd494b307f452c564b8eb247a610891e882cf00f412d94eb27ca009c0b39149014d592615e8694abef57dc1b6466d8cda5902901d45f076a480a8bed17d00e1591e3e38de0ac8b07b40e5958b1bc54a2e0e5928aac871ea499f564186a208eab1fc165007a562c0ca825906a50bbe386834305dd58f6305885729a958ee2e085150c764b32b1cc45101f55836386960ca8fb07f4a3e55c3ab86501aae2c51d2b8922be8ea85c1115d58de2ae80b9290e18b45fc842d0d161d9ab1ac70b2c1958ce462819aac6308440f9823aac5f07cc93f48af8a3a22bab16c6b50e7d58ae2ad8be0ac53236c038562797de2fb4144562585c210a41ca56238b8218f42f356218b8218ec2f354d9808a5362b0ec1eb2c39587e3e3926d2c3b07b478855b984b656e2b0dc7d30fd651a2b0cc16503b60bdc25056178396562ab0ac4031bf54dce1cd9372ab7356e49f2561383e2078240cc0391031584622e88dea59f4b3c03b560f84b20b82b06c63d2b4d582e287929890330efc40c5609a3aa499c874560791b647529b2c50f26c9581636486cb0f7953ae0fe94ea91b70f1402287dd0fc243e43ea807b00fa236c02f560380d2214c425885509ae1fdc3f385ed08f201daaf7c66d079e1574af794870eb6071ab00c39b1bf157fe102823aabdf19b4af755fd988e03eaafdc7ed10b623c2afcc1cb24da57de287928b82ca07c494555f5ab16382a979c11125e557ce08391c0abbb2134aee55f18806523aaf7c3cf0aba23842dd948700b21b7c144875b842a1d6c31748db81560c9410388daabdb437c10295eb83e208eaab1c3cf0aba558aae1d5c3109557a6932884d163d579e27b9482a4a704343859252a32b00e424d849f07fa03f48ca4a43948e0f9452155e58d861b1430a557f84b655faaf1c4f72421561608c9584a75b13c49d65283aa92012c94155e189ca56329d9c4352765577e07f8156aae31384ab855dd86da143c07555db98d63e2aae9c10501fe3fa2a51c11d2945449e2e0863b224d229628a80390c76229251cc0ff1472574aaecc36302ce00b2aebc1af0ad1575623180faaba703fc9d355d18d6a1532ae7c50f14b157362ec81dc853b0a7414455cb909a4472a5ec3c1297957263cf9162ab8f1cd43df55c586da450c2f64089811200b2ae1c8572ab557062e093b8ab7f0484aa255bd8ff6)) (q (ReplayFast.packedGroup 6 0x4f8aa3ed57f2a8a1cf4a23d21f288d33fe07f810d19fd51ce3ed924aa8bb03fc0868ddb18d638d29f1c0ff021a3bc46378c6d28be022c9a29429270f11ac8c7537b81fe043477b8c6b1ea14cee38f8694a63300e451881b3260d4bf633192c58b9e55b28c9d1931bd14a3e782810728be3b9a946cd151a22586c700527f8cc64bf2936cd151a22236c7005251808a524c0308205036608ea847c5cf0146332c0f08027211d47be1e2845b026651ca895c0452956018406d93e2a11f00740505055825a4fb27f1c3310c653e0e19a814298af582c93648a586da0dac28783fd2631084e10988a497db045c8a54bcda73e410a5e4c6cd0d9216ea5a1c24704960652595d54511ab04849f648c78baa44aa452c2150511037e17881de812b025406f88c68a53548c06b42ed86da0dac28783fd163903ae08d945c81bf0bb404a80df0a5203ac583937a81d714a41768039012a14541b688550fce03ac06f944f2b1606cca3c8be917ce38dc04488a51c4914a6075803d05da07b401c80950a2a0db442984d701be14a45eb8bd3289e0594a18937b1c2603f407f96211b9e1c149d8808b2a8a561415f82c120fa050c06084132a2914a617681e5012a15b407585db06ca04740b381b326f603fc07580df289e31ac5df8bc11bba02244528dd285db07b404a80df1bc6037c075944f1be22f145e3958b011206cc4528de6812b037c29488d51b86523c04a84031c65038e87e860b19ed025606f8ded01d649b4287948f07fa2c74707810b007a00e403987dd21ee43e43f2883b09ae2fbc5f6806906aa513c0f881652862390c0ce85c1078a5834127825f0fee391427b9195093a1c143908119012a0bb48fe8dd901c600b409180432a0d2c7601e81fd04b60474ad248d58a522352583c10b021a382a582c3cb0c652bc612782ec91ab57e4075452981d6037c01c81ed0a5223545f68bef1bda370c70781c51bb24e3c0448e2891ab23540f280eb039607b406f8b05163a378c6f481c52325235606f80eb03ca07b433781cb04764a741d783b5160a05940ed80fd0656562cb1f8bd709ee2352294caf1040a07b407580df289e083410785291b86383c7218b2b021a2c1c7194b2b8b820f140f680df1c1e2fbc5f680eb007201c49bc87e50fba143c2f088b921f251f430b90fd00fe589c2a88e29025a0f1cb128e38960f03fc6358dd88a5303ac0f680df039614a45838b1d821a57d2583c0eb03960794582452981d6072c10781e501be14a4582d28f26f12bbeaf186e50b7914a60e581ed03ca03f407f8aef17ae2f4ca188dcf22964ec4946808b20fa0b0429c852902861a54061938695e3037c6f680df2c8a03aa577c1cb29cd1f1e0f9920281d72d0c3e380eb26f51f1e5e68b43163a037c01c80eb00ee1f743f0884f223a37fc6db866f15de1f1c1e595630baa54246fc4aef81be00e403b87e1109e44746ff836b0fca135c3ee806906aa17041e287f708a22bbc6fa960d1c0a2bc487c8051272237f41e484f511bd2bc66fc960117912bbe06f803900ee1f84427911d1bfe19bc1b682c503e62cac5448b0315de177c31e8b071c0a0c1c3cd8af102822c125e6c0df179a08443e3c7c71c052f361028b43163a037c01c80eb00ee1f943ee87e1117243e4427836b223a37fc6db8c5721fa18f46fc96011c0a2f261e395e32c2903ae06f810b0f8e03ac6fa4b4381be591a58ec0df007207940f581ed1bfe37845e68bc91bea36dc33780eb00e24de43f287dd0bc2179445c90f918ae2cac5478b7305f2077c2ea8e03078a013458e4b2b807258049c792031b992c765478b73163a0c1c180820704122cac5a190e30516440262bc2050422380c2e083c50c2e43f403e85511bf2580402183c7072503ae6f080ff021a37346358dfa81bf037c075408982ca422cac581c306be059401e958b03920a24170808881bf44a442a87db0fce212c28a856d0bb60d949bd88c701fa07940f68f8320aa037ca1280ff1fc601148e681b318ad3f8e8478c591dd63c9c01e808b02ca4a7423193b1057e551483e83b3258a050a06fd0550ada1454894884b10aa1f6c9bd88c703ca07b47c180fd21f2214c26b85db00d20d941aa91ef008a47340d99251289e4a747f585bf076a175cb1083c501be1c1403d87f71eda048423c80f51fc64cec8a484a0a4a344a442a87db008a47340d988c703ca4dec07e856d0bb60d940b351ef81fa3bfca27929d038a3c342df83b51dce588408394bd0e0a3c1478384f1093d415628a9129109621543f387db26f6231c0f281ed1f0603f442b90f90bb600e41029055284a03fc03c91ef18b23bac793803d289e0594107808b08c64ec4aa28f2f20fa354c0a18f25018255d28f7c56d06ca423ead48166a0ab1454894884b10aa1f6c9bd88c703ca07b47c180fd21f2214c26b8365040a15b42ed9055008a437c8e683c50366059ca278feaa0ab15b42ed8eff02ce096ca27821d1e1a0c5438296209f071f1c87c835520aa423c5498f82a11f03f477e8fcd008a47340d994c900d23daca9080df1fb60f2c32e927f2c6217548f4802b06a250f48b881de81bf43e42e083c500f6037c3fb50558f8e00e41028cad1f0601e602290e9028a01e27c1c7c72bba587a656c2051dfa437c10883c51fb5082e88286e50d621282075c0eb041632b47c1803900e6) (q (ReplayFast.packedGroup 6 0x114b14961b020a04444268fc7219a55147bf81212585033e337807903ce025401c80db0216033c9bc850f251601c49328e0124da4a348e0905b077e06cc65c40db80f2079c04a8f0b01b6072c06d803d012a00e4a2792990a1e0db4425885521f21f6c6728ce11bde407c518c3c528d1036e04a8fd8819f025478e803d0396582c9bc407981b6033c51880791e56383c69681e5002e00e40228cb726f247042878177221e58a48444cb79a5e19a401c80fd01fe04347ca90772762118c9a0907d0a1e41fc1b691a3272101e651880cf01b601e45e9c6692a2901e601c80fd01fe043465b956f03ca03fc33480390b9e4d042ff850f0a4a14c41b6884b10aa43e43ed807917a62f5c5838dcf24de1c94aa291fd0242445c9f683c71c1101e607e90e900f2031c0a2820524a255546498027003a027a65bcdb918b23bac79393b12a8a118c19a907d1e52050c95980c301823c941e3839b072128c606780db012a3cb47088039008a593469880fd01fe04347cb907927625514231812120fa034484081738786536206fc0fd2935033e06d80cf01be19a40b9951503ca00e41b280fd01fe0434518803d04b632dc42a87db26323764a3e8e32862b487c18a4cb786da532428795731f6d28c60f28a311f6e173c9a08c3d857217fc39c93d894631cf4ab9956d2af2172c9c2854a82e7037c33480cf01b633fca8a40df819e036c04a80391c823d7c06f81b325924c1c8e090d30fa603f407f810d109a3f1c866836b08c613c494f40df812a037c8e0937902ee143ca75905681bf025407f810d1f8e31ac86640cf81b619bc06f81b3019e28c461e866f00725212067c0df036619bc06d809500720d540b980cf28ba232cad1945d00e21f746358ddb271e22dc7158b471c75033e06d80df0366072c0b98095238232dc0674173812a00e46e2937b29c201c206fc66f01b605cc51880df187b545407e80ff021a4b146ea8be917ce2a06045938681bf036c33795150072079433785cf268217fc287836d1096215487c87db00f2081406f823a94634f8caee417381b6079404a8173150200f412d8b4327ca53ac01385050a1e14e49bc80fd01fe043451880a71bb638d45fb840b2c924ec2540c0db02e6025401c8355187a3804a2e88cb26f205dcad1945d023a31ac5408ddb07364e3c7154c3d812a036c337817300720d540348045196e033c61e937900e24704287926502ee4a3468a9629077e416c65cd3732089033e0f2809501fa03fc0868fb91ae635d489580ce996f011401c811d18d632dc07f964c996f011492587d30fa2213487c836b27220ff47e080e989e2496a067ce350072517c65b87dd0fc243e487b87d5109e4c1c874836d019e05dc68a8d11209e3e2c46d810d01d132de01c947900e232d607f8fb8914b04344644173812a00e46e2937b26f201c428787e129d61f5478e81772459036e0b980950072036c0d98de31dfe3f9c7f480450cde539c03040db82e6079404a80391bc63bfc7f48cb51972036c07e9379238201c4287817711b6443c7f540db82e63bfc7f380db02da3cc20b7c84d1149036e04a8fe90cde011465b8cbb03ca00e41aa80691f9a173c9a085ff0a1e1494298836d26f2212c42a90f90fb64c1c874816f018e1f04041908f1fca0f0c86f80db00f608147b68121047655549a2914b1926446c54e508fa11e3f841df93ed01b604848ec8f6ca11f0f241af839b27924eec55687428f970efc1e1906e82e705cc3e580fd1bda3c248e093790366143c0bb94eb1fad1f2e0b987cb1e12423caba81b3238237b2abac1e51bda28c48e0937902ee3f5a847c173211d5216a739306a51f0db42879340a11f19a40f283650b9e4d04ab685ff0d6a402c9ec810705723dda3e5c173012a40620b9c1732bca05ccaee817325fa4a3c84781cb0cde079401c85cf268255d42ff850f0a4a14c4393836d1096215442b87db0f95423e0f2866f02e6521497e928f0072173c9a085ff0a1e1494298872706da212c42a88570fb61f2ca2f82b9240608f4235846903c2083c0a1824b050e1a523e5c5cf03ca00e403495210f96041c6e58c8d191643a434a91fd018e423c1f883b7078e0f247b8955b1ee91f2e2e781e51bd2333c6668f7321d21a548fe80db018e0ee484783f1076d05ce947809502e603f46f791c126f206cc287817729d63f620b9d28f012a05cc3e5540da01a041c7bc417382e6079404a900d19c6339c0838f7928be44ae90182b901160ed4235846d08d2083c95481e1028600745a2c16b016e50320b9d28f012a05cc3e5c7cb036647046f747cb83ca02546f78a3123822d149bc4173a51e025401c80690f96072c6358def02e63f623e5c1e5012a00e40348def14623f6463581739ef2036c1df83c52006558c80f40db808a0d540b9836d1096215487c87db00f64c1c06d816f0f9505ce0bb8173225557d61df83c520064dcc80f528f812a3c2c94795e581fa57729c3d38728bd4a3e94780951e1657763379515a9364d02947c0951e164bf49479514aaeb087c901528f81164bf43378c51189a4a3c9c3d345270e4d02a8acf05020e3b9aa73c7d326b34d649a0536b821a4daa59cc12316715326045836d06d6143c1fe94290c0603e417b80a69adb083c6b6549388d2517a9f1c1e527c5521629a94eaa7c703f433185cf2ada) (ReplayFast.packedGroup 6 0x354a895c70b2c45446e2a9863b0372145ca1a94d4a227012c0dc94cd2411435e90491a10bd1434e14c81bea11f1c5c2454cad88c6046c6565089a4ea07ac98e507d968607fcac945898f92162240ac8150bd112ee1de874d09c6107425d505b806e52ea827c6d5171d41169128878a05b4c3c9b7502b883a385496d93669f2f0ebc9aa488992b605e44b2483d8d161d02177c83d05dd06b60f681eb2045039e20e8125096e116c080888711121fec42d81ad01cd3e2e1b183b328053a9e75381011d0932d60868cb49eff0434a904f3181fe3eea6c9c0b726b936466c88d930511361e6718ce705112ec608e8bb09b0722e430a4a9d8a961af435d8a9c8e531ca4a764d2d83e60772672c68122d90c2e12d830a944b2894782810b1e4d2bc6205808d01412b468c9810d01fe3752294ccaf021a3402176cad116e22db42bc8ad2819f0d0c918407980f20bb40678017291e025467285291a5a568a294cce5007a00e403987e1109e0db428787e51076523c1fe80951a5a38446f785291b06376c08c808b2762561405382af0e0a2bc26c1c0730fba43e445b938f024638ec71584f108ba0d7c24e803d02ca513c0f88e4727f20f148cb4d2d807a00e403987e1109e0db428787d520564c1a672c03900e61f8442790f50faa025467242ed9b0634b40fe80170ada0bb26c1c095019e34b40fe8dc5007201cca4787e107fa1f5442795cf06d934c6a0480f89a5f0c0c0524d2d819e005c04a80391a5a01cc3f087d5109e43d4672ce0119ca3f62696c0cf002e15b404a803906ca371478e94b3037250e48894cff8aa2231a65cc05125c92c7e62b84f10fba212c58f48cb878a53620b7c1c903860a22067c0cf007a01e400b809506aa05bc4658cff1972568a68ac20f29bd32e69bc850f197133fe01c80710fba43e43f2886f06aa232c1fe93790a1e15b40f282ed007a025467f8def1c2250c40b2944f1c8e0f1468a81191bb64e3c0918e2b00f60d7c02193f89a2b127425084db09ee1c147248d1186861b5431f879882df005c2b681e500f2033c17680950a5205bc52cca59021604448064a599fd2043483c45299bde042c708416f812a574c07e80cf00f2079401c804502de042c7bc944f2a8a407c09083c50a5105be0228fe91a623e5c9d884632a8a0cd483e908102864b249c880b7036605ba294d4ab29b201ec0d980c702df05bc3f542ed812a00e41aa82ed0a524de403888cb0a1e1f841fe87d514b2568a294c25b007a025401c80fd0a524c643e9884d06da0dac28783fd2b4914a66f7810d1c690bb612d809500720d9408e82ed02ce21540d981c90fce1f6c98380711bde03fc6ed95450a5255fa67fd3790a1e00f465cd02b2381033e03c801719720254067809500723f64816810b00e21f843ea8e0119cb00e49be4cb9812a005c65c807899c313c4af44cb999722cb428c8def28ba4de265cc0391c023f64022964d021a03fcaed904e819f2cb40f38e1080f3025403c8f5106aa4dac7854079812a005c2b68f0b00f200f401c8dc5019e3cb4085937900e2143c3f09299163b1f54ad4407986ca52cc03c9378819f005c2b6809506ca0d54067937911960ff42878b1d296532dea2c8b74835b002c31541a9835206b414440df8c0655e406f849e995b0ae4a654c3d8b9e30f263ec107116d3196944880a81cb4c8c072839e98af0f24278961097a7143c65840db83ea17fa00bc0db0cd2005a518c2010c061ce49af4a25821a044477f45c78e1e447a289cc6518d21a5200bc039002e01cc3f0884f251d0a5e1da84a081b7005c04a803901b605b414b8d831b0e3d7c7209607289e435a14bc0db039600f400b8c5681b7005c04a803901b63d7c720960901a2406206dc01701b60a5c3378095007201cca4787dd1bde219487c84031c6a144c71d83c327222cf409684e5008638ac1e3839b11c2578c1f390871c8e392420c941c8a270f24278845d11be0f9c1cd8e2a852f19bc04a80392c1247543ee87e1291e43e442b87d5109e4c1c1b686a70a1e0a5c0d9804506aa03442009407087203346708fd919ca57d480694c5036a144c03e807b2006048419283c707364dccaa2883307ce407c7bc867509e2171c410901485ab05a40f140db802e025401c8dc501b601dc3f087d5109e0db41b5850f14620254785866f07fa00e463e866f012a00e40689275245a2f4c7a381b31dee0f1c1cd82d52b0a0f9c3d88a2498fb046477b8bd3a49649d40058f4714720f1c1cd95411eb128c62018f5081b70254067cf0b00f3042c9bd8f2c802f32b406d80cf00f231f45e981e7021619a40f280170072513c9a0850f06da212c42a90f90fb637b466e8a31203531f6656803d01b6033c03c82c503ca00e463c8c7d17ca173c0b286690bfe4d0435a86f70a1e4d4c8fe880b06da0234235884b005a0edc42b8043078e0f247a2862b1ead32b606d80cf195a01e2658c669268132b60f386692682143c9bc810b1fad036e067956f00f2033c33180db0216545206dc0cf00f2198c06d81112a29036e067807903ce036c33193410a4a14c46f08039019e4d04287836d109643e442685cf03ca005c03c81e7195a32c46578cb31fa65554b0d926f00560ee41db40dbaade198c9a0850f26e23bf2067c07903ce025401c80cf1b06361c7af9057289e00f486b8e41078a))))) (q (q (q (ReplayFast.packedGroup 6 0x104401f8af50f963834648c0312c9d1d267948e0d0e921f2c69490631fca00d46485029ab7e5362694c4631a524d1c81485d5210540a6794874920de0ef4706804b237a0e7483f94dd10c21fcc9cd95449a531d2483783af07963ca4841953f20fe3834a6e88610fe61f6c028911921fa4a9c8144d278a0617d49de47498232118c6938d29259e418c3a48e0d073641fc7f280d1078e0d7c88b91e52102420c894851510a6214426b886b2c421c14250849f07fa136c27b844f0daa34da3a4c35f08c60f1c1db924301f21bfc3a45243878e4bec0108093085a0e423a4c3c725f60d7c23183b727761d241c98507248612741f793daa4870f1c1af84f724854eee97d83910e9300847c18748a487118c88b9242a5f7015c047839101861d22967c35f08c60f1c1db8397259e13dc9dd86ff2796006c00c87490722445c0619243a5f610b492184a0a7970e5c1bc8af50d76140ca0c53bb88c603dc07c801b004202f49ff52f5871e4b6ea4392faa59f0e5c1af83c7076e127c24e83e70d6e1bcca0d86710e81492626292fa99d307cc67451e183ee4922829d33f013d413636a864116e1410e088905aa07300dc0394fd791ca531278dd4dd23c218ec2a985c1077a185a74bd1490d761a3c20b4dff80724b3a687d59b03310cee312833b0ec93436a4f8e8e9a172eb48a68baf975a2eba5accb59229a2eb46854b598eee1dfc3b88b58975f1e2c5d74bad8f221dec5d64d0b8eee1dbc5aa4bad8f0e2eb2684c76f0ef22d3a349c27b0d2610b25e6c03925ea0dba1d0ce9720723c6c5e69053074234246868dff1a160e5c82188f110c21f6c3f994689a17342c8268bcd20a600fc1bb8f1b07fa415c7eb4d0b9a1e342c81cc0172071342e8de8dff179a414c78d8fd7025a550c3f680170faa342c81c50ff88c6046424e5057a5ee04349e5888300023e263f39422857b11b415e4e158c564b6c70a4bcd979a3c6a68bc46917d92f365e6904d074234246868fd71bfe3a5c086942509d6034402280310fba1f843f190f90faa47b486f804d00ba068487f4ce18ac24ae25e6ce971bfe00c47eb8bcd20ae025481c8ce11a160e5c3e88c572085338674b8bcd20ae02546704d0b872e345a5e6cd0b0fba43e45e68f891bfe0e847eb93c71e354816abd9204979b3c6c2e78fed208601445e64fed88d20d7c7f64bcd9a161f7487c83a100f60484aa2904d08d23a5c8a580fd0b9e4eec81c83c9076e0d7c5e653bb88d20f249a34d0b9a163a5c687c0311bfd342e74b807101fa342c82694231fad342e1e48d0f1a161174278849d093e1adc39291fd27755626278958887f71a5420683faaba7006402c92ff06f152762e785d70a8d51ce1e8964aa47f501c911c035008a51cc42a51fb86ba0f448fd5059a446574a670d1bd20712bee399949c87433f5c74b8ce11e360f1482c83bf20860f0c82983b9074219746ff83e709b613c48268afb284a043481c87e3007e448491f8af4a90713d4a414ce19d2e3f5c78d83bf208637fc1cb9039006a01141e190530742492c57d87d3209a11746705607a7e64d1a284c03100ed06ae0d585090acd580609193ecabf301d43f287e309ae4484951d2a30bd94b761e1841d25ba5312afac2a70d5e1ecc372559d8d8a13ecace55e58d2619fc20b55ddabba57945a6877f172d57963be879516b557763c8878f0eee2d42aedc03d04b60672aeac70b2395466e22e92cb23362122ae9c35d2879131e26384bf076d573e398949cab8f041c03855a9808a048c960800329b1550e0229542ab4b1ac437255a386620cac3815593849609240f881daa78b01040e593c4ab1f07fc0e58535032d561e1258247007a066aac2c5c9287901260248840a9cf07fca7355758a660e641bc4c0f9812048c60755558a6617eaaa0c1e528e154f60fd947184960924a38549b84da09ec123824d293554b63ea9118a9db092412695d4994f09241268ca723e235fa647c24b0492323a943c03f08224a1aa5dc11d2975303e0908249049a3024607812d01f611a4619540984ee09ec124824d01e65024a96540ba8161f72a73c24b048e15040ce4c97849209340908123025a325c8f88d46a9bf09241268c9d23e235aaa66c24b049207d4a3853c58496091c9e254cb84960934a64c03f005952ee39e953c947328e407f800b2c99224614582c722e62242a4dc0d7013d5266231952ca91f028415080a6a90b07f439e8af8a8fb03fc7d5545d847609c413e8352a8b303440dc8064802703fc00953a7900e055a009d0f7297a004c9d342bd81160af4ac7508f821e423aa1cc3fd18a950d60fe9586a85f07b4b06541d89ae4d52a0bc5070ac9296e35e8694947b28f43058a5aa1ff05740ab8291063643fa586cb0d225132b60f98caca80714c4a4c53f994ae53449f1c54f03314e7607f8f9ea70f1d346c1cd8310bd4dee42b8d52a3f300c412d803d009649e402f81b3018e47e49f2510b8056442a9b5c03324954c3e333930ea6ab0df402092370a1e14bc2f3926f285d4c661a895c69647143c591530f8e62180a964d39d16694b0e2e79346a53f0abc07d528f877a1074aad874d251b217444584b4a517332c05351a38066468a936d18516e9496e045958ea4a3012c918c3bd282d468e0dc9106a3430d5c2299197a7d6556a844c0332111464e894916da5de) (ReplayFast.packedGroup 6 0x3554561c041252508c632e86711b2a19bc136867f0dc609dc34687650cd22b241188ac3158e1de45624ac99b2a09dc34687650cfe2b2456e874103e62b0c3c98ac495bb2b2456e87750f0e1e345cb567b89c23602a3ec55313951a7e147869ea81b133419e80c30ece1a2c219539d911a00641cc80b90ba60ddc1bc83ef25214c7e19280ab1055203629e880ca4bf132c57651a5807246941b7525b86ba17fc2a64297852e53fa8f3cffd28fa3af2552caa51d6145e619887669f2b088c0ef4cb5996a5032753c10d1efe07aca064aaba4b60af498f4321a2f20c84738810d1eed0c861909178954b4e747f843218206041c74242b386420aca3a9c4af06521d4a550c60d0c162aaa543c91b00592a16489802c95072a0c5438aa495072a84541857115092a862bc857f154123b62ef864391da190a554c4630935224e4498aa89a633cfc00b8e609a4b042c0828f6e82c7058c0cc4cbb83e247da60fcc1f1d4e39c260fcc1f1f2a042c7bb4c1f820a03fc7f34b9d8a6a16f25b7cb6f24be38425b7c70f0e1a4282573c56d153e0664887854e94eb134c53a87489127224c5b7857b16d92b7e2878ae715bd2d9e04a8e1095532dac5b3857516d12a1e5548573150d03ce69880f297370ecc01581e295cf15fc2bd895095bf254c50c857d140d2a7e56f8ae7173e2e6c5ce447f890211fc4ec4a97821e07a438b91e6952b07b438b95f894ff29fc60c8c31021e307a53fca7f1a4a042c6674a7f821a044465d4a7594ea29fc54a84b3153d29fe25784ad152d29d653b8a75095629fa9a8c4031c0d3e6e37b944c830f061c1304b619f364d443154ab38daa2b52254c55326562d842548ab2a74f048c45b93a6a93f00c4a4f52dd825a138422992dc9f133e2444156799106203c0ab45dd8bba55c2913c4f5244d496622c9259161159de274870b161159d602294ce82e704b40b95673a1f64e42b38c3bf298a4f2c20c83b5259559be1be8740acdb4774b35cc570fa12c7e22e8b1eacd3173c0fc8be502ca17f42ff853f0a5a319437b91fd0d2a11ac1db533180a20efc99856678dc244b435685faa43b5094086921ca48f0844923554d83125532b32c69b0af61b62b31d3bf176a10ac1fa80fa8df31be43b156618c9e0f9a99dc65f2675597e0208165253a07c4ae685d7254252bc34a86bf0339597622892eaacb7173c0ef533ba6764d8439585310c054cee2fe85ff0a62149499d565980660172b2bc7011015427e28e8517213d56f647892ef2239039e1dd80e6ab1b139422d81250776563470a8887001656f2b28c35f06ba0e7aae2d6511fe9456633c91588d1f1a3c344846ea54747ac45492a2ab2f0d94acb9651203129062018a410915479e88e95c510a20e9c8f355c5807657128d0c3bb2341594e3d984f89f7f1a3c33d8416827f02dc264813e973715dc5714ae586be594a570c12d02463efa56fcadf17362b842b88ae4973715fc2bc8b9a95bf16042ba857b15bd5946b288fd90a323fdab2ac56f0c8d594e1e383b6aca3145428b8fce8b3b16748c846478c12191a1c6cbb5005a0e340628430ac9b1834323c7510c8e23b645f88ecac97182c32388bd113e234c2ac86730db14e8e0bc83a0901b0d749f993a28ff3040c3fc81230006055c406937cac93103420a935eac8f4fcca1456458372470296cc03125b233dab1fc5c907a24d1ab14c3972665587e319862d035e159a2f9c45d244210441ae83c92b124eb49a386b50de617cc3a0522b820648aab0ec03f279e0de2abacb2f0fba509297dc03f2ae93e0eaa293b102324bec7c14b3f81fe22dc3ee8b3eac37049407f917f167d584e81887ed10b6556ab08c03125655836278960b87920f9ab04c5cf222957561ad81610f8156de236846b2521566e98387d3109a4382accc3e32881211e3c582cd068e211c38d554d853e547a566c6c50522068c56642b186420ac28c6c1892a1545363d0833a8d3f1a7c8c693dc975b2d648a68bad16ad539e138828301ad16262c4885ea9cb14741d04b598e962d62684c77b1a114dce02094e69f170d747c552558caa4dca11ec1fb04792dee0d79254913322645bd53db879655329e9c08b27a54eae23293aaa4930594b094ce98baa33a257cc1ff15f1467e14c919e867302dc19c43f78186492205fc0bf07ed41e608e94e4a0e30ed49ed50678df20eda7f4c7c90fb13cb627582e69d53048c275840308b248cca35959910f13846708906700f23aa2708cfe92b3641c47548f2d1c2200c495992750e921f4c3e8926518ae509483c51138066444aacdcfe91d523cb470880311f2641e4a4fd3a1284951a62069290a8331d5431653ff824203d29e5c0510eb20f44998c6330c5a08142a89330a7770f0c03590f90fee003c9c8539b89ea1d22975c3572b6d4b3e08383c5024648943ee94230002000c96052a782720afcaa5524386da21fc2435083811a4a82840c3992bdd41d601a87d5109e4bac9834fe58e024832794c68f0a8d3a963168bf915d9383600c92f506ed1d26752874920ea3f9470694250fc21f54018937d1e5141fe0f5863d0b825752837d12d2ace486a831c39d242d3e4e20895509a530e6c90b47498e923f9240cc81928c11d263a48ea48f9719a403c47499e521d247c980ff0f96418c01c94610fc21f549be8e0c8f973ca43a48f930246)) (q (ReplayFast.packedGroup 6 0x1bc7bb8e631b9635848f98d6e9ac3372c731806f1eee3b9ca278f6b1ac235be6898f6e9ac30f842e483cb0cd20d7496885332aaa080410c822b06ea16f43798d390c661e6c96a406f9b963b9ca278f6b00de3dbc5968e6280df513c7b581b9006617241e5866900de0e5c7b88ee71a37012cab2806080df513c7b58dcb0372398c01b8ee7008a01843e9926500de46f47b9406f9ed606e47318471238201bc8ea4d13965a005a037cd131cc601bc0f2926901fa2b442e786690bfe1c9c9a08c8d191602247b58d1b279e0234206803f15ea029c7b88ccb2346491c7bd4d1b9ed63dbc5968ee681133234645944f0112562c7bd8f710366441a689ce6300de07949348c8d19163dcc753803d04b647d4b0b944f011206cc7bb8f7b1ee2441c5684d079cc64ab47b94d01873a0de2678c03f246e4eac4064cd38e2e2b6a655c1b91fb1329e07e81e5191a49a48fc80891ee1328e1e8864d2401328611f831b2202321264ec32b0f5e0bc41a940f786a6543c19580f6990b1a9416f825098a71ac483540c5818a5252624c885105130de17c93fc98531be48c285fe98370284052825b023d303e302876d0c7e1d349364c0189c64a3a5f9c5c123411a463828ada88eb2fcc23a869097e7533403c4bcb8a1e46925aec05116c12bbe2b6801695bb124c20b4691a99a30e223ac4750d2202545db8c15006a2b741b688550fb64df46044add848e143c28e8a6518351a4604a867f049a176c3488545176e30dc01a912910aa1f6c604804522324c1c60d81b32b0d2b1611787be88eb0934348867f0bb611d40f8854c88eb11d40f28ac5006a025461b963b15b92b1604a8bb688eb07c40f2822b08ea02545db8c1b182a30a4604851d181e500223ac1db0cfe09b41e3839b24aa2bbc04a8355176e306c60a8c2d181230fc28e8c0f00d617041e2919d0fd622a44268474958755ac88e4a658396065a294d5090fb91316090940a86e71c5c520424d849a14a41b983a126e6361413c827b007e0d745628c79170209b413c827b04ee589c018803f03b646f41bb8d6f07fa336c6c884c5284a415c6b087e31af60f1c89083e727be13d46c64529807e2e040ed93c5073a55645e591bd06ee344c6298d0107fa32bc294942520ae1f8c683912107924f7c1f384f51a3509361b98b8103b600dc651839d049a2eec01f91bd2ab20ddc5f38bf307fa07ac0398bc50fc6131482b912117d64f7c1e48c01144f13d41f3424d86e6328c1268b80898b03f408680ff281246f464e424d84f609dc2628143073a09b406b8a2714ca509427587e3224254d40868249049a4bdc242845108b203ec6504a6584f609b406b8247049a00fc8de809f01fa2b0a513c39d19a6289c8de8ccc944f09e413b826d04f6091c126845309ba00fc0529559013e0ff46c380fd03d60b9a262c39d06ba076c13c826d04f60f24b0683e709ea035c5ae867f04da1b9426d803704f209dc136827b144e31346668cf1008a1314645810708b22b6c38592fb1b0d1316626827704f6092412680f308d203f407d8071024213143ee80b921f24fbc6754a2789b600dc0ed8249049a03445138c6d190a0434a12921d0fc647b48908157024229945848adb2c723122532c78b0f0e2992513c0d109b6329c51380fd01fe502464e4a2781a2136c2528a27024213140ab80b9100e35e487c8eac944f537c0918a26994f011425281db0492093408694250fc21f8c3ea91ed2cb2055c0d98121024616f42878533194e07acafc870b23e232aa651cb8103b609e413b826d04f609241268c792c4e36241e3839707ce136c66d8d951af658346b7810d284a03443f191ed02ae048409191f11945365666d8397078e55d47c98d6e9b2331e466d8d91293e4df4b358d6e9b23336cb088d7a8d0f43ecaa143738ada0dcc6478686958731b46668be7273235aa1b9c67f04da15b437381db04f20dcc1cb82ed043e564c0e843738cfe09b42b686e7158615b40ed827904da01040e8837305d92e066c8839d186e0dcc1cb8ac384f60d7413c8b8086e70e7413c826d00820dcc0e88ac29b2346f4a998c2d03b60ff46048c15181e36241e383e709b62edc0228c1504da09ec123824d007e035c068809f01fa055c404880723d643e48df807a9b130d7413c827b16bb016ca654add991e30fa564c0fd25ad092e0ed869104f2092c13d824d0ace016ca6d8630958f2d646858b5c958715b40ed86910cfe09e413683970dce159c54f48dd873a14cc2db48af807a06520edc1db03ca2b0a2a3c573274508c646e91d483b7151c1188041049609240f88b430442076a118c669046248bc03c8c38846319bc1188d4b012a30da118c2310b82151c3388639049609244579145184631746ac803123aa0f1402287dd239643e4386807d1a3a0814ac048af8cd22f6c03c8bb68a8f09e4337826d03a21974343867f0ce21b8c33486910a8e18e41188ac72b3209e413b826d04f636146a59627186e22bc1d04ac78cde19a401f835d0cfe1a442a3827904f60de4562c39717012b0e1258249044e076a118c65d0ce219bc136867f0dc619a46c486870d22092c123823107be2b14a20854715861512562c24b04922b12118c65d17f6092c1248231158b088411681da8463197413b827b04f209b43348d910cde36241258247046206e468c8c3f012a) (q (ReplayFast.packedGroup 6 0x48ca8352d1885a3fb421752939aa63afa947c56324e70f2c936c1af22ea18b28b6d16d06d9497e2339352a4ab118c632524f802e3ce23b0c6d509de2d8a283c5670ad2141c3b083d10c6534be0528d2f2a1511deaad847710c1227e1cc80b884cf13ec44f886304ce225a921c6f10d5a1e6c3a0523d88ea093465f4a3f8dee1d1a4bfc97f0f0e25f2418ca3f106148062c894d0a3f302ec05b84d8815702ac18d882aa1cb1a940ba8251285654aa624c251189243928f8c82704a947463c58346a37f17e493940ef81de0cd461b51ab860a55328d3c319068d46962c0814182ea05028cdd1ab0226200441c514585c20e5230ed0670c39052606e814900dd242e485890d02f2246a0d7c62d035e18ca897c5410bf9440601b81e700e543ee9e4923ca1af06ac2b383630059070618c81a10522070284fc40b0826493a7bbcb191eed424e33285fca073428484f90349efb062c8af4f7b87920f1c8494f798a2a53925dfc40315fd2afe07e806f15a2042c6e78f791ba22f045df80951bb619a41008297aada2afc14b4f7980de10447c980e91ba6375c59e8db29eef488457392a088c311842504f75971e2e443c38b4a9ee744b4ab3923697970ff45e54d838aa6360c6a94f718d9e1b341c7431f8cc20f1c18f4b99809618ac1dd8553270d2e5ea278f8096a32e5c5cc878716a13dbe328943e8a1b15842864e63a4de102490593468e7b09cc1378142852f1cf414b4d2f9a5e0282279c45d09e6466c24d4c4da64a17fa300cc4d0c020d74780866903ea39345778f8a9b133a9c2ff4c4d9ede3932300c601189a39341ae8f0100723622626c6010a1e0d74780835f1e06393401c836d10aa1f6c6da804b23a2143c1ae8f011c9a00e41b688550fce212c42b835f1e060d8c015801f06c2314462681950d7a1a547b780171aa63c34a5687270e4a3bfc5128e628c0318047264cfd85ea0782300c3b30c02079467e8f6e8c033dbc30083b30056007c0ff934d033918061d98f6f210a31346288f0903fe0ecc1b1802b003e0d841af896503324d7c3009191230e259c2b8896a9edf0d7403c8f009edb0ecc1b18361075614e42c894190d293dae35b84169dcf1c7c39591fc9d5b154c4dc4ea78e4e1ce48fe4e63a0b6513c77e4dcb874e179a6cac4530e164dd26c8d15f043e562a6c7c5ff0bfa1c1428792429b1b00e439e94ff0bf636260f293649b0f069430988969b0b17246bdc64f2ccd35e61e48a269adf0ff4aae46278b82189a6b0c45315b5344e08c84632a8a4f4c0a14d0798ca17fa653c6ef056503b609994c308b603b2646caf5072e0f1c1f883ef27b648d41c74c8ba54a2bd258cc5d905764782573c08d007a047412d840b014d2aae1e48465076d05ae15c81e102d62aaa55fc3b5270a4ed2474c64f0c650f6638b9407080651d21eac3510f6d02262e486512ad901be0378f7901123dac1ec8f7107aa3ddc73181eb1b960fce01b931d27010f561ea806f1ef20e741f943d587aa372a408c5c10c76435a1eac06f1ef20fcc1ec8f7101123dac0378f7907aa0f247ba8e630deb555c258c1eb23a90f561ea8f770cde3b9c1ec8f7101123dac0378f7907ce398c0f590390fba12c42ea950887b30f6473144a98daa4d3c42943d980de3de41ec865d1ef617040448f6b0cde3ddc31c92e687b302247b5806f1ef20f647bd85c11cc612a47bb86278c764b9a254c3c709520e5c7318ee71b960f9c1ec84b19ef6469c1e280891ed601bc7bc81eb23aa1f7487c90df040a1f9426b806b0b8250442f6863d1efa13dc27a8f731eea1c5c9dc8f6d002a07cc408866c87e70fcc7b743d987b212a67b7806f1ef20fce04a8e6287b30f1c1af8c8d19160e5c6e583d51eee57bc2ae939d017218b45fc863124be189a1eace6301123dac0378f7903d640e43f087d51dce095e022911881130224a278f7a8113398c0378f79011214ec04a8f6e811301bc7bc85c10c0a398c6468c8b1eee18ec0448f71078e372c04a8f6f072e0104930837729ae143ca0883d50726521c12b81ed1ed9095e0fe908b05c205bc12b91f487ab010489792ff2cbe0fcc47440899dce3ddc04481f10aa60dfc0378f790c7618147318069191a322c02880791ede01049fc83d51eda0f649048f1b2462218410284510fb6597c6e5803125b2441c65380fd03661024b0c91f487b3398c028920910b249948ea8dca87ab0d74731806f1ef20b140f68b170ce23df43868b190e8a1bccb37408983e201bc7318f7700f23dbc02083c9027a3b9c7ba83af0aa60ef41ab837f1ef218ec30293f901120f541ec84a881133dd42e0860500d22afc924929d26020814258406f9b9602241e38f7100de3dec5738f6b0dea3dbc8d193151eed2b9e04483c71ee23b9c1d7806f1ef642147bb8d8f11ca354a37ac6f51dcd02260378f7b0cd2398c7738dcb006202247b78ae71ed635846c787eb109a0db4683850f2ae52b9e0448f6f1dce372c37acd131cc5022604483e11b9601bc7bd8669191a322c9998f6b0b9e07d49a09315268e17fc295853d1eee1bd434a91a307e20fd47b88af500320e42044cdcb1cc600c40378f7b0cd20f9c0448f6f073a0e5c7bb8f71220e468c0d98f6b03fe4e9402085412a1a2b9a044c6691dce372c73180311a26005c7b580891ac33234645966880df0f2ca278f6b1dce) (ReplayFast.packedGroup 6 0x9b413b923d1a3a34ec6a58d5506a60d0c7564cff80e6053412581f51f1633fc62183ab2cd133fe1af83630ac60d7469e8d4d1aae154c31f8a0e95bf00ac00f88c504c606522bcc57912a1092e621814d07660d741d5835f0ca2522c56f824b1a963b8c9368edf01b52b7e1d98d7a84970eac3288cff07560ecc328948b18860534039836306be092c50791910ace2b7c13c81af140a3b7c4e783e11ab5092e621814d06c60d7400f83ab06be40fc123824904da09dc13c8d1d0496159c1a98219059e269281fc3ab07661944a45807306c60d7c84d91910ace2b7c0d79049140e3b7c6ad83e1207d426e1d583b30ca2522c31692c91ede3b7c887504980e61e0c2c0894d1dbe255281fc9d10b022512771c65126813b7e1d983630756498c37891829887053403983b306ba0eac6218d4d1dbe355c328948a9dbf0d741af8d3d0d9a154c31f8669141d310e0a68c429b2f365c5094c438cd2310a74ec9430f0e254a6cbca110f0e26e26a0c9af13a21e1c4e94c4384020ecc1ae801f06be3e2cab68d89247a41f45ed8d3b1a8206cc0258c23265a50920a6c0730cc60534621953d1b11310e1d982010bfe1b243658c431766287450c877b1375310e1788c429ad325440bc89909acf0ecc1d882a72b460d4a577caef143628643c389ba9ab7356c4fe89ff0f0627ea6adcd5b14361e3c50f4d5b8f121e1450c4d59938e274c3c489ce988b262c3c08996829b01cc62294cd0299311633183b3210a0d7436486cb184e33ec68f81e703ea25bc4b4877712d5310e1d9802b03ea07825d9cbb30efe1e44510414d8cc607d40a64bff97fe1dfc3c58a2297ff28743ba8a1a976727043bb89bc95df258c4df87831379258e3c8878b143d07063c889fc829b0ecc015836127dd01ce1d9835d00560d840e08073029a35646ad90b512c6198c9f7496386ba053403990b51ab635640e083ab12c619a4b348f8a92c70d74039814d216a356c6ac86691b1105360a68aef029a01cc0e083b300560d846218c451dc64fbc0398ee30cc20536039814d1dc619a40a68db1006a3b7c0398ee3188a310c1af8bb303820ecc1b083ab0bfa17fc7c5850f26a61bc4936916d1dc905364b1835f00e62ecc1b1814d0cba19a42b190db28fa43620a6c14d002d258e00b83e3029b01e45d9847512c6012c01c81c107660eac2fe8f8b0a1e0db442588572412365c0a6496380e607041d58c051c9219a47c5814d9b1259a2039cbff012a07040a6807312c105361ae8bff03820ecc0f681eb1a6e364481f407386ba2ecc711804b17fe3fec01881c100e61f743f083e121f21f544b18f3f00be05349f64d21825a4e2a5ffc1c106ba00ac00f8ebb17fe143c28a851d1dbe495c74e4bff86ba3aec6d8803506da21543ed835d1d762ecc6d8803524ea3a2a5d9c35d06be3b1c84d8bb3012a43125d9c35f06ba426c76390071ad2359c0e083b317663a9c69b810b1a424de25d9c1c107662eca489c43b1389239647b844713a109c648c83e11225085e4729600838307cc10c81c122ae2ffc8248d3703ca0d7410b82711ff6388c79f90b7166a34c63ee8cefa1f2215c0714271a2ae005c2b69650842f07048ab8bff209234dc0f2822b042e52943f0884f0072005c9e28944842f0d747fd8e23216e33bc4ba963d0fb907068ab8bff0c72412469b81e51a622ffc31c9157042e08641d983ab0c620d8c1af91910ace09c413e83532ca225144d781c112e934c61d9835d07563fec79f852919dd085e10b9157209234dc0f2835d0ada34c400b8cf71ff6388c42c9265166933ce47290de842f455c5ff863920920ecc1ae83ab0aa218c4102821719e615b400b8d311ff6388c1df91b581a242c601891b499e7455c5ff835d19e6005c8584cf386c60d742ba85770ade254c679894ca69715d42bb8952a59318e41d983ab0c62284410b8581129d455e6d88e6120922ffc96487d122ad4b2631c83b3075643e442b950901c63b928abce8b06ba2a4c75d4cf38d5e5282677cb35294a388a601d34b16692ffe8248d3703ca08cc117822b043226ec4a8897b259207047458e611b620efc01a89cf07c227ec0a7815529b107060d08291209234dc0f294a50fba43e442b81c119de33cc300915727da02c4a6241c183ca52943f0884f0fba43e40d083190522042c9d28c0317fe37241df804d1056070440b90f503794e960f294a50fc2213c00b8079274a43d40ff8f20a5930d747fd8ebb1c4600c4964504983ca0d7c763835d213600e48038d37021601dc3f0884f209152560d3856aa0930d7c1ae909b1d8e005c03c90f503fe4122a3ac6b90335510617c81e0a85733f40ca5419930a0b4c4cc540180665362167d40112be0b3c4c2540185920b1c4ad53fda51247f29f7c5fd0bfe4a248c74d9787660eac6cb53c58afa0db29d2d1c125b215cc9bc4d89876608046c44d97a916365a9c3c9bf132a0b1c4d55385938e10d422192cd938a53ec47b4f798b823de4966448980ee448c244537593b2277c9b9c36106be111c21d88f924fa275a9b2c6b50a894b5e20e84dd13c90b66488899905b226fa008c011001a43dc87c92d6a69f06e4acd534d967a3af299bc45d06ba103c20490fa907b19f441e48e98b920f2c47440e789ca039a992c1ff17654c7624d809d093d14fe296853f0a8214d4a509336a5af)))) (q (q (ReplayFast.packedGroup 6 0x26e4442857109f6148a5b7c57d04aa0bd40fb83b10056007c5b7849b0d624cfc8d4819a96df449417a81f70416007c014849516de23149d24b6f8056007c964890ba67e066a12ad12505ea01cc577890b267e0952485c02b003e2314a89457d85ea07dc1059125029a01cc24b8499136a26c42be89bb0efa1e3c4e09243137915f6892802b003e15f422089bd22de58ca2bed1250afa1ec622089bc8afb16ac4d742f583ee082c892814d00e60d8c1ae82f50afa125c35a8741136a151437889c10efa1de44dd85a1137915f6892814d00e60d8c1ae857d15de1abca6f85448afb44940a6807329be26fc1ae922f0e1a0d8c83285450d5e1b544de42f583fa082c89283b30afa1ec417a91e08f6326fc03983b30056007c0ca8263137a2bbc3b789c11a5e3df22bec3b305f247820fbc20b03ee0ecc892857d121626fa2bed125029a01cc1ae87b116de15244db90390e1648bc85789bb0ade15f484d4b6f86ba01cc0a687b128562dbc8928e9d122226dc964894302f205dcad152c98b6226ba74ec35d00e605343d8942b16de1c148928aef25924494039814d06ba1c14577922f1d3a5864a6f89b6ac3317940bc95a392be0c0c4c247b18f6201cc382912529b7541c577514d87be26ba67ec02b003e16842d68d0e8f6301cc0a6835d16de1c141d9802b0f622b7e1818cfc8f634494015801f04aa07f456f819c84ab01cc015801f29be26bc2d8819a83ef082c1ae8073029a09545b787b10606536c0fb914ca9b71ec40398705224a08cc577514d86ba01cc0a6942b0f1624448a68a05132205e4a20d3ef12a150ae81d870b20694fbe89b89cea0930d841af9048a29b053448880730f1a0d74917870b206a08b448690390b56261c0bc8944921b0f944fa47b180e61e2c0a683b300564fbc8a6942b0f6208840ee47b1922225a4502890d0bca1ec44c8542b829a24441ae942b12a225a450285e502ee40eaa15c14d122201cc1ae922f0e1640d4a15890d0bca22244a6542b86ba40d40a6891112764cfc44453ef86ba01cc0a68b6f076600ac00f942b06ba01cc0a68b6f076600ac00f914d04c633f40ce514d80e61e1c3829125076600ac577914d22c509561d982550416242e0a68745061200aca20425584aa242a8a6cd2f03b943c635e854c9a5f0ecc015833b0dfa0782485c07327de27fc892857387ca2bba12ac20b121615cc82f825512330c0ca854255a0be26541458919132a05344888a090d5201cc1ae895502f240ec69782ad235e274c12a85ab0b36209450d8a13113618f44594d2f86ba0d8469790e38d62105a697c01f005234ba488c36306ba244282fc14d06c60d7482f86af29b6151282fc02b003e4cfc0cd8919a26e274a2b9c02b003e15cc48c819d0332072c46249198056007c131933f032915ce105814d06c60d74486857312231abc2a6490d876600ac67e950a8ae7242c504896d224a053403983b306ba00ac4ca86a905b6438c0bd88292076408c44285e1061a286c0ee82bb0c42453450984fb0a46274c2b9913720bd242e105814d076600ac3a286ad0e7e1bdc484c30903c11ec61ae922f207605ec4b4420ba24a053403989110416242449087b10f1a1e0449189250d5a1bc439f47b18f622434484933f12411ec648c801f0052093c04f89091242082c8928911029a01cc1ae802b003e44c43d8906b12461abc3c5891f245e16b4385819b121640d2484d125122201cc3c9879112320f9448f420ba24a244403983b106c60d741b080292b36082c49087930ef61e4448c8925123e1b2c87886f103b603d4484872923fa43bc35c890f121a0b1c7c78f2302463f7a105d1251222566c0a6807306c60d84364820b12321e543c0891f124a23ce0ed87292485082e89289112b361ec44798493122a0ec41b0835f041609cc2178439122d566e03983b1003e00a449184a10f0e24846299052ab3310e44f65587943228743b78a1aa8eb1de450c5125876600ac11792969fc700ac00f86b528e90bf617e9124865b0ecc1d5832d1fc5515e153833128ae1d92ac0c5df12c9543e1f2950eaaeb1adc053502187664082aaec62503c545c62649170a16b0d8c1af90b4aa9b28142f28a1aaa570bc40f0550faa1e54ac500876f13fd54ae3bc87851445543e50f8a210ee627f2a83c9bd0f0a0f944da462186c60d7c3108ba2a9cb03747c74889911205d40bb898ca9bf26bca6585a515dd536e2d289d2a8b7516ca65c5a30b423502a3ed47d14461e044ff547d8f1a1dd4500545b95de16944e753ef8f1a1e4c50f50b7a16e287c3c989fea78b007c01480a4a74b44c4052534b886e2792996d16903c14b262d789aea4af0aac8824add8d6e2b728b6caef0b5e35028b1ca210eea287a8abc33d22c5436e03990b70f0e1dd4a5a8a20a1b301cc4df89bd0ede1e144e094b5136943163c289b4a16f1e1c3c689fca16b187c2b1509b86c60d7c4dc91911285417e4aa877512ad4126261842aa07f28442bd8a028af34d2c2bc8a189dc715bc2b989509dbf1b2c37891fc9a7b26f42b889b6990b0a2c642424b8496272223dc47b123125fe1ae835f1a7a154c6ab497392fe25ca756ca1f05c626f26bdc35d06be417c2a9906899ff0d8c1ae802b003e516c621c6af0a950536334814c849715c44e8414d829a310c1258cff06be0d8c2b1807306ba) (q (ReplayFast.packedGroup 6 0x44e4cc80fd07620d7406e82b31f1e3e7c41c830f094220040898145013623d210dc07304161acc8928aef04360c1619b86fd0caa1d9210dc21b0416062407e9125061e0c1210dc18901fa01cc10590b70d6623cc8928aef04ba0c14188821b0d6609745cd4305831203f4039820b216e1acc479912515de0c1432a94b4860b0d74484878713520c1449a490986ba26ac182893684bb0d8c1b090ef04ba45a2479c3b1005203e48b880f48d67458c3c3877b1445082e10582558d66092e0a68303031200a407e83b101f20ecc015824b06ba09546928e7d020239a212ac35d04a91ace0c480fd224a01cc00f802906be029c04f86b717861a3424986b30f261e442dc89fb0d961bc40ed91fc8d6726cc21d89b48d1b06242d7c0fd003e00a4053857d8d6e0d741b08416860b0b2ca72420b831203f48928073003e00a44de820b03ee0bd624980a7031244944de814d05ea0c0e35c86f705ee1d0217ac0fd07620d7401480f913520b2c11682559f1e3f7c07f8e9e845b0ecc015824a83ef0d741b08f6b029a1d140c483b3005607dc37b822d04970c140f0422d81fa007c01480a683ef05340c480fd003e00a40fb873e841703f400f80290b7227f436586f10606076c8fe86b703ef1ae40534189a24a01cc10581f7031209542be868d045a092c24b85b90d961bc417a89fd0606076c8fe81cb1fc50bd60399125041607dc0c482550afa1a34116824b092e16e437886cb0f261e444fd81db23fa3f8c2d789c6849700ac00f8aef22da532c0cd422d829a0d74039857d224a08b41b185450d6a0bd2116c68d0afa09540c481f704164494039802b003e066c0ce824b0d6608b457746b38f221e4c24b822d13f5092e34682550056007c0ce819b0afa06240fb820b00e6092c24b89fd045a0c0a125c36306be095400f868d0056066c8c8857d1422281c27d89930d5205b40c4912500e62bbc85b8a1f190a20a41ef88850496148a346c57d0d1915fe1b1835d1a6515f612a814d0056007c2bf857d1216165e1b1835d0d5e16842a2457d8afa06240fb820b029a01cc2cb8497248616662cc87950efe28022cbc57f04aa0624892814d00e60d8c1ae802b003e165c0cd905f0d5e1e2c484459780e606245ff825507660d8c1b086b322d249222bfc0732a4a06240d9859711e515f62be818900e6082c2bf825520be1e2c892814d06c60d74015801f1a1e1abc484d45b0a8915f612a820b0afa0624039857f11e7095482f878b27dd09560fb820b04aa23cc08e950a91e70954346c18903ee082c0a6807311e61a3424b86b9230216e2479c3b300562b7a346c073224a0bd6577868d031109560c4912500e60bd412a87b195de1a361f290b684ab0bd40c481f7041601cc24b825503830c0c0e089fa86071e543c98a1884ab01cc0c482f5041607dc24b85b90d96126412a836306c2076c394868d0f26264c3d8817902f60c0c116896a8f630d7481183431f9d1a364ec89fd088a10dc47e94fb13c916e62dc8a010ef627f22dcc7930f022882181c94b0f26254a17ac18903ee082c0a6807305ea125c35683030afe490c2cb91a912961e044ab4597841607dc24b818900e6495c2cb4599943a1e044fd459792a21e544a5457f8d9207dc1b183610e5209b4882430385ea1ab410581f7092e09542878189029a01cc1ae83030d1a33e43a0830911110c0e35686c906c60d741b0872923fa490c37b8c4502f2408c16389a10f0226b217ac25505ea26544e98303226e2552181c189051607dc0a6807306ba05e481d8303074216ac2cd8a1b142618f48b2430380e60ec42b686412ace286c1ef849a85eb09540c481f704160534039835d0f1a0bd42bf922f0e1a0f944c5835d060515fe3c5835d13220b7c181c179023a408a17ac18900e61e2ca20818900e61e34a92894b07be251212ac18903ee082c0a6807304aa0d8c1ae849705ea57444fa8793140d0bd61b183610d9224444fa87950f0228144798a0a84ab0624039825514121e2c3c6890d14090956039835d029a152489281891222258ca2d4189a24a0534039836306ba062412a854d0a921ad4a6f425583ee082c89289b704aa0bd44df8497093226d44d883031286461c3d84303a24a26dc17a89bf029a0d7412a922f03b606240fb820b06c60d842bf830906061ca44448cfa8aff449410581f705ea26fc24c89b1092e26d43d8835d0312449417a89bf041607dc24b89b50afe26140bc902304aa05341d9802b0d5a1d0437b8999059e086c0f1457fa24a053403986b92a161d044de86f10ef2270217ac255224a01cca839125029a0d7412a922f00e61c340c481f704160bd4a92894285eb04741ae90232a1605e44c24255831207dc1059125029a01cc1ae89bb04aa26fc57785df20760bd44a1817902ee261448c895e85eb4494964913884ab0ecc1b1802b06c2125c4da877d0f1e27044de86ad248645a44844189841600ac00f82f5031215fc12a8307061206722bfc20b00560bd400f81891a1e0b1489289b7029a0d749178303130a1aa42cc89bd0afb33f489c4303860e0c0c4df85e512bd062689282f5136e0534039835d0afa26fc3508255245e1c342f2895f16de26f43c289b50b3206244a1857f20ca16e44dc8597135d16e62a883df0b7116664db816d06c600ac00f835f130a066c69585991052) (ReplayFast.packedGroup 6 0x263414690e4829701cc0d28d59022602b4153807301ba06940a5847506621b241d983b106c20eac1af81f7228249f4372859b0cf245e43b284d10c6202dc10941f7815a0a9cad2807301ba06940a5833106a6007c01481f704360bec050421b93161e244c841f7849e4f120d2c239015b02ac0d28073015a02ac1f089ae834b01cc05594da831304cc03740ad936a1e244dd80ad055a26bc2d591ae815b01cc3c489bb11ea02b422189b0815b02b44d7414b943a1e24500413f8316152206ec0dd00e61d2c09f950f2b0d04fe3bb8771143d037603980dd0296062409f81f7267e086c4ca86ab228257d42b681a513a5086e039814b031204fc0fb86a30ee203748a095f50ada273c0d2d1370b3606920fbc9e10ee227720d2c073034a282450d899512aa284c14681790c1222cc8f8889c834b1b0c3b886ed132228144a88a0f047e0a340bc84fb034a53ec4f683eb0f9e209444a82510e1a14820d2c3fd278906260c487710ee627ea0c4ca1b0efa27fa0a5c0dd0dd2274c0a580730ee6243406e86e901ba45042b685950b5a272c4a2933f130e05e414681a30312207c0df41899142361c112897481bb1d2c0558073137e06243b8914d137502ae039833f01561d2c0c483e517fd02ae039833f015603746a041a1a2d226aa06ec0ab00e642dc19f83df15dd02ae055807301ba052c0d040dd815601cc06e81a183ee0f844e9413f803e00a462995a5028e46ca06ec0ab01ba16ac4e940dd8156288c06e8a13118a274c89b8995141200ac00f89550336151a06ec595216902b62d59566815701cc3c6813f015602b4a3e81f7067619e48d481a4815b02ac06e813f0342086c11683df0c422754824833b0cf21bac37e906b235225144e189c911ee27144cd89cb0522068c35180ad0d8e0fac1208317168108b610d80730f160d8c1af8bff13ba281482486290d46273c4f68a0f226e1b1c1f58ee309f6254499f8991047e05e4642882510521f3c44287070a41086e039878b0d5e41ac0a58bff13ba240c82495988157037409f80730f1602ac11681a10496086c5ff83df13a9086e039878b07660eac1af904922e252d410d86eb07c209548bb814b0c61095630289cf128a270c4e489c51336187c35183eb048256744e5424ba26e275410d86792352273a116c0730f1a08b20d2c24b034902ae09f80730f1a02ac116d47d03ee549412a81a5845a27d40a5c1a50295095603981f7049716ac4e3422d8a1e252c015801f118a42d40cd898b0a8e27da0d0c35d06c21ac40a3959b082d02ae1f280aa8297098c2d08cfe815704fc039878b06c60d845ff897b1266412418c89ed0d8e02c41168a0504c61abc4a8906b22d20a440d08903134e052c12082cd015645aa116c0730f16273c89b8951267e0a440d0899102f232820d2c5f70b2d051e1ae8361092a438a09fc073216e0cfc2b940dd80e61e1c19f801f005203f4172822d15de42dc35988f3027e027c4829369014209740a889a9062e037449a833d0992510c0d240dd86ba0d8406e919b08e2105a09fc0fd00e608b485b86b311e60b943c3813f126a051c125831b0136264c1459529104e210c1a2424b828e0b9407e801f0052029c4ef825d090226a418b80dd233508b607e801f005208b4629933f014d08b607e801f0052414a0d2cd97045a1b1407e8073216e1acc479833f15de0b943c3836306c211c420991691352090418b824b0136241414981512336037449a90db07ee18944f78973015a06943fa883722cd092e17280fd003e00a44c9809f051654a44128835194e24d409fc33d027d08b636280730d6642dc19f8aef0f0e0d741b08417226a1afca22833b132627bc4b9823f051654a418c81a5104a20ac058893504370cf4aaf4189a8fa27044df8773136905362cc89c10efa26ea089c14d0226062407e801f0052029c629809e841700a407e83b101f226ac4ff8149126d07de0fb8a1b0f2a27fa0fbc78b0f1a27ea0a6d33f02274494039811304161ec2089c1f70052062407e83b1056603e410d9125029a01cc1b1835d06be26f44cc86c1048208b457789bf05b248bc85a86990e0e1c2c3c28d97136a044c49490d9067a503426486050c4a26cc3b389730cf206942a289b71a7a13ec44b9095214e22742118874845b449412a89bc83ef449403981f7137a27043b789bf045a1a3489281f7045a26f403989c10ede26fc19b818901fa007c0149480845b01cc89281f7137a27043b7824b137d07de039912517660624159821b06ba1acc116877b135a287416581db03ee0bd436a906485eb0d8c1ae83610e5252e43668d4d141615c450b422d80e61acc892833703120acc18182f5045a16ba17ac18901fa007c01482f48607062407e814d003e00a417a87448567062407e9125029a01cc00f802905660cdc18283030d650c16039912505660cdc0c480fd029a007c01489bd13821dbc4df83038dee0c0c18243378b724972159d12500e60d8c1b0916905660cdc85b89bd218a26fa19bc18901fa053400f8029060655d2159c6fd031203f40a6801f005223cc87782b305ee0c16a5b80a6856744942b9807284374494039820b15de086c4de89bf0ede2704182818901fa449410d8073041626fc4de8785136a1dbc4e088f3029a0d74577922f0e161c1c38683b30056044c494955d21b1))) (q (ReplayFast.packedGroup 6 0xa438e89c303a60d240a98155150a026447b41d385220a4c4a288f70b5a53d20c8cd23051a1294255892d0866271206ec02b003e0094014815302aa2a1404b88f6817702b41d583e6815b0f940c880ad13a2094c06e829505360a3c4d788f7130e026c87589c3017610dc4e240dd81ba27444e789d50eee01cc15583b3067e1edc37e88cf11b2226c3e682fd058a074c4c3829f2a3e087c94e41d38ae6266c37b82c513aa0ecc015801f004a0eac01482dd05b62a144b0849703a646fc31989751392110c6c389ca8ae70b1c16489872356258217ec31d0eee0d1a129c3e5139e064405689d10556094c3b6879d0f4a274c4d78699052a1b6446c87cd0456087c4b0897505c6469a155c36306be15b42ba91911395094e039879101bb08d44d740ad81ba27543d180ad1052274a06ec191055603744e987a9220903761f2819101ba273c4e586090e0a02b43b885730f6627244d785df0ade0c74321944883230f944e7894504a6274417e89d3015a1db43d987a3135e2754376831d03221d4c18cc9cb0aee191a0c8c25313a20bf44e980ad0f6626bc3d189d5063a1bb44a283e5139e0a443b6819123a2210447391b70ea225d4304833b139506461f289cf128a0bf44e9825313a202b43d989af0f462754376831d0b7a261c2b6876d058a0b8ca858961032216dc19d831912e916f614886a505be45cc8e842fd84a627441f289cf076600ac3d48073105227543bf89af054e088c64e81e284a725141f289cf0056007c368858104a616f44e4883913a61ba403987910eee26bc4ea833105fa261c444c19b27451ba64e7876d0f3a54c44ea8753119e1ba44e5483993920f944e785810f06467c2ef88d7117e1922129c25307ca273c03980ad0eee274c4ea86b5106b11d476f425387ca273c4a28253135e1ebc3d289d313aa467c46788e7236e088c4ba48278bc61922129c76d128a0a641f289cf0b020d8c1b0847504a6274c35a879d13aa0c7437e88d90f9a0d1c41a8ee70d2a1c8416286b5104e261c3598a3f12c20b244cd4835939e0ecc1d586cd29162f246c586091395209e16286b5058e0b6c4cd89610bf228fa37ec6d90d3a1dcc4e14253867e0a6436889cf06c60d84382919f0b3e1edc46888d9104e1f3419e899b0dfa45a42dc86bb130e270c16f8252905710dc22292cc8beb17d42d1854490531ab4412cedf100309b4a7c41a786c60d7c0d347cf848e1ae434a47b1820a01ba3cac2db12b91e3e3ca93748b3326cc21a89b0838307044da89bd0f1e26ea0a6c14d0b3226d23c6c30326ea53ec3c6479593fa10d44f7478d88824d2a3c3c36306c21c8c34a83b100521bdc39080f924d11df63c3877d0eee27f23c3d47513f51e163568ede8ee70d741b08adc8edf1e7ca5f4195836600ac00f819506c60d740bd86b50a9a17d44c8817512d11d963bb878f14011d4e1b1835f035e158a211c753084628723a9c60d0c26283a394c9f7087627a2383c317068d1ba644d860911651afe1ae83610d7e105a372c9e10bbe2772359c1910bc117de2fb89228d57068c869468d80724d8a314ca1b13220b7c4dd4345868a4e1a312c62302f226442ef89948c4725542ef8950835f0ecc00f8025075600a41af81af21ae18b2310c5a5064d187e2ba896a8bef00ac00f802500522a1c2ef891e8bc30d8c1ae90f08b730d8c1b0824714b5169e4af82df12b50d161a294188b3f1b2436587b68ae3167c50c859f141e15c4502459fa07e15bc2ba8a068ae7169c2b9444386c60d7ca4a41a7834e167c2b34303a6ea0c0c222844313f90c0e47e8303120916562dc88fb0b2a23e22dcc5b90b2a10f44ec45b993ca110c4eb45af8b3a16862d0859713ca111c4f745a191fa241421d88fa8b3b0ec41b083ab06be10ac21780c309a910ce1b0835f018610ca2cbc43f087a27f22cac439086a23f2055c0ab015a26fa2b9c3b306c60d7419386af031617fc2a245478a4225b4ac089688a4355342f185e11411132614a9664892b0c5c4234481895a27ca211c60b142d0fde3048978868b0b7c1668982867b0a4418b82cd23a10cee2b680ad0eda0d8c1af8ba30b1e18144e488ed0ea10cde18b82cd068d0cb674f87171d610cae74087171cf50c9e1b1835d18850c66193964c860b0ed4311422d84f608b20a6c4db02990c0e2209372802303fc00842538d56094a17dc36115550bd6100950485b3198446e421b867e086a109c77f04250b4e1dd95e085971174ac442b38792489a156c03906d90a363b9875284c70f2cb30425d86625722056c7050159095601888da84a30efc9e5424b83f630f211fc3cf2c6d08b61399624844b2f24935421b96b2342a109c639175d07de0818ea8834b141454e419988e23dfa0c9c3572b6905de0878192829719548a340dd86c60d7c2ce40ad815a01cc06e814b0472356a0a5c3e101ba274403983e50f06273a06ec0ad047202b415386c901ba0d8c1af814b1ace0d4c13b827d06620cac19691fd267e265c4d6856b0d2e1abc16989d5226e06620a5c14b07c205da0bdc889129a24fc0bd893a833328744ab8a171416265c2ef828d02f231220bbc0dd13aa02b411a86c9022611d46c482c507660eac1af8223045e45042b6945702ee45dc318417782264cfc00f802b033206944e7896100f225142ef81771d3106964bb894d12ca) (q (ReplayFast.packedGroup 6 0x15dc0399125015611fc1b0835f029210ac1b186db05fa169c3dd9169064e27b44d989f11292279c4cf831b0522211a0a4d12500e60bf405585a70f7604842bb847f0db6167c1d8836107560d7c26881358eae10bc13d91fc826305240988073224a02ac23f87a306c20d7c09a84f5085504d62038401080602dc23f85770ada0bf41938073224a02ac3b689ed13e2279c4f986c30dda009438c859b11c627a43048266826305241fe8121016e15dc0399125015611fc36d83b3064e0bf42fd859f0eda0ec41b1836100520d7c01287bb0936166c8b480fb080635cc6b88fb923fa1d5c21590c7136625244f48131024a04d4566414988060ff409085a7083202dc03983b3064e0bf42fd83b107560d7c24d84d1217610748634147886a27ea05bc073224a02ac2bb847f0dbe051c06b814701320d7c1b0927d016e169c19389db13ce10d44fa40998aee01cc89280ab08fe1b6c1d8835d06c2105c04c85a7093d02de28e8073224a02ac2bb847f0db60bf42cf827b23fa051c05b835f06c249f419383b106c600ac00f86e506ce00941f087bb0886126c8b481510292168404b819b08060d7c825904125663f4a0a4c029076203ec17e80730292082a0a8c36300e64494055857708fe1b6c1b082fd0f7645a41d8849b028e0c9c015801f2c2a066c12d80970b420bfc1058e0b05ca05520a3c2fd00e615dc89280ab08fe1b6c2cf836106be051c215842f04f647f43ab84f50f75051e0a8847f0aee0c9c0d08155028e068c14685df0b7a280a146c47f0aee0bf42de8a0e82ab0bf419391251376177c4db4147834205440399125015615dc23f86db05fa0c9c1b18361028e0c7418b85a30bbe282c8b489a282a30bf419380730519051e17e8327034210cc193814713ce10f401283e113e9051e23f85770ada0bf4039912501561db428e85df103627b40aa8151087227ec2d081470dc906861938073224a02ac2bb847f0db615b43b689bf12aa241c50489f10bea068428e843d0872206c4ff89e102a2051c49141a186c60d8418e83170342288a2fac07312aa11fc2bb81a3142616f62cd80248b470d8c1b0831d062e28748b489a688ff0bf423f45a185fa0c9c03985f68aef0ecc1d8835d01ca0092193c3270aee168c0124577864e15dc23fc073224a02ac266802488f725443558a0e868b44940398344864f01cc89280ab08f60c9c012847f099b0f843df447f88f60d742a48073224a1994055447d82ea263a23dc02500e6449405583e107c61efc357853f0a8905262ef89fb134e0524499443b86c20d7c266842a813b0ec404e849f0d7d078e8b481e28867240c2ef88fe869700ac94b434986ba10ca181c35d291215241a542ff85fe2784491847d13fd0bfe23f847b1229074e1d98239045e17fa0a6c5a50bf501ce0a6802507c201cc35b81c186c20d7c3c69375060627f421a927d13dd01ce0a6802507c20f8c1b0835f00e60b7476f827b04da10bc06b85a080e7053401283e100e61e7c2ce81c10b4202643c6878e8383053401283e100e61e7c2ce81c10b4243ac13d82870f0d07062ce8271124210ec48b4073829a00941f083e300e60d2441a81d3029a00941f183e100e607041a486b70e761dbc18141d3829a00941f083e300e607040e983b300561d1417f952a8b5b0d8c1ae9364829b54743568825029a0bf61f18024829b0bf403985a702990bf617e86c906c60d8423a87228b3316644da4323924a243c48f8323123915de2d2802485fb15dc88281d308ea12cc2bb82fd0dd6490c2bf86ad07620eac3b687a90f4e1c841f3854500f21b9c2ce856d0b36133c2d680fd0b7a18042fa89fb134227dc191c3230c8d18061af86011d0639fc5ae8e808beb13946d48e59247e3b222dec59d1402278c21a89f28b5b1e9c3b684b30dd615fc35686c90f0e2494487891f12362474191965485fb0bf488245778aee0ecc1d8835d07561ea43d386df01ca0f9a2bbc1d3248601cc2d3857683a7074c2d3c3e10049074e2d386f103a6200425941d38b5a01cc2d386cb07660d8c1d5802507c6070423a80ad24c63a9c0e945ad8b4e1b2c2d645a78b4e1c7c2de8475096516f61d585a70cca1cc41d8836105ba16742be84cf08ea3b9c14390eb296116b623a8ee68b4f01cc2d3802507c60d222d3c0730aef00941f185768a8b0d8c1ae85a50a8915fe12486f7096515d635a85748aef54740a6457586c60d742fa4573847608445d144b38d921ab48fe42cf859e26643ca8982895f0d8c1ae95d0890335a4502444387620eac3ab84ce8883252c4a484ad124d037622089bf01ba2612220c441132a0b6c4b6444185c6169a219c5490afe52220a9c153143d0d2e0bd83a086931df4510876514390bf6390857c85bb07043de807285570aac500848112710aae1558931095624ba155c4af0966279214fc9530d3e24fa147c3b107561674267428d8c462532129c36306c21f3a0e9c3b3045e17f43a2419186ba0d84add41539432178c4b540dd849e0ba42d340bb843e0772056c6b51dbd009605689c7224a02ec0a989af03a627543c0831d004a01cc16287a713a6064417182df11de25844c387cd231a03744a282910695074e0ed87a10f0a02aa0a9c9d111ca271c1af844113862f0c48940258f0201cc3d389d3032223bc3e688eb10e61bb4015801f004a) (ReplayFast.packedGroup 6 0x25ac49d89590532068cb25415382a605442a3802502260504562415380e60f8c0a9814f0132154401281130eda0d7450c8a0512d213ec34d822b0b6a25446a581412a62235c442852302da120464981758d723b7c16e41538bb618e40ba86090c16053c2a8802b003e082c10c822f045625dc4c081530b6a24f43788253111225c2105c14f013215444b789590d961bc410f82530b6a0c0a0bac551029e05d431c807303220f8405881c0837f00c468d40b1804a044c1ae83610d6e02c420b41758c7205d20cad5e50381064601283b306ba0eaca458d5682eb00941d9835d0756352c6aa85b5043e18c20a9c073004a044c1f0960482830f8403940998aa201cc0f2809901ba053c0a0815307c614820a9c1e5004a0d7491790af0b6a01cc0128113076600ac0ee821d0999050604c814f03ca03742a8814102a216d405dc1e5076600ac05d414f8aa201cc1f1857082830094089836306ba0d846a68d4b215e1c8c83281ed1d69037601281130766424a04cc1e5004a044c1d980dd2ad2037404c81b303ca01cc012811306ba007c1b085750e3e05042bc8b430a6a35349a94141804a044c399871f00e615d40f283b306ba0d841d58f8b2a82463c05682752916355c67d951f02ea0654304899681bb05040a781e5013206cc06e814702a21544012811307660d8c1ae8361075628640a980ad0c5a28843048d570e4641a20a9c1b30056054c9f28e10829f03740f280990366051c1a4815100e60094089835d028228640a78ead02a635447b682232166182c4be414f83ca05440a08a19013206cc06e9489028e154401283b306ba00ac1d580ad0c5a28843048d57251216e20a0c1e5013206cc1a480dd0a7252240b6814702a206440d1802502261db414c81bf102e207c44d88d90db219cc34e86990ab20504056814f13ba18244f1414f81361dcc2d7414183ca0ecc1b1802b06c2286c304932d144503760f28151032202641d9836306ba00ac257854d0bc21a5c0a0929701b90506105814f0281082e0f2802506ba054ca608992829f0094089876d234a54bc4ca88d7117e209a0a0c02502261db450c81411321051e1b1835d003e19fc5a1854c81330794039802507660d8c1ae801f032202641058151028e19fc6a5925b0b522d0a0a3c099041601cc0128113028e0f8411a87be828f02640c8802502261db40a3814f0bc20a7a0a7c951041625542f181471c2200941ae8d5103ca053ca444147804a0d744a8820b12aa178c6a881e5069201cc089836306c20ba416b893f12821af42f091691eda051c4ab420b83ca1544039802507660d74015801f075615d42d684af0d6a16a45a18951015a18b44ab86091aae4ff204cc19103ca01cc012811307660d740d085ff013216a46a58d4d1dcd02661d981e50bfe55044a88551004a044c1d9835d075602b4773862d0132255a0d7c02502261ccc1ae8d1d1a3e3b9a0d0c0250cca044a0c6c56d004a044c1d9836306ba0d841d585790bfe3e2c35a8733031a0684a4581af1dce1e7c8b482cf1a39068601281130e6625fc6bd8ee7049208d416741918ada0556b28807380e6054601286710225053e58c85b882930ec4abd4131821a348205bc42312f6108c1fb898080e701cc4e180b700e6270c9c289cf004a044c3b687b30f461ea44d789d513a60c74376813122b6251418c858f0ea504c601281130f52274c3d189d50dda1ecc4d7831d139e0ecc1ae83ab0bf627242ef8131215e052419d89750c661834859414993aa273c01283b306ba0eac4e5862d028f18248594131939e15b42b78753139502de41589d081631c848fe40ab8866241a04cc6091aad01ce039802502260eaca534073804a044c3b6835d06c215f40c884170d7e1ac44e989d11392273c4c3857b0d3e0b7c17489af045e2582012c5a701320bf40399125015600943df85b10aed026617e832700e64494055836306c20d7c2bb847f0db602c42d387bb22d204c493e80990b320a4405b89ed13e2279c24a899e816f01cc89280ab0aee11fc36d82fd0b3e02dc05885a7026211d48fe86eb06be0d8493e80990b320d8c3dd91690ada1db40a386491176230c43987cd029210d420184070e3227fa0a4c9e1067a26720a3c14713b904c6892807305fa02ac2d387bb0aee11fc36d859f06c20d7c23a91fd0eae10ac2ca836300e64494055857708fe1b6c1b082fd0b4e1eec8b480b707660c9c2fd859f07620d741d58417263a41e41a28e108163169c0398955064e253435080b1124e44944a182fd12a202dc2bb80ab08fe1b6c1d985fb0eda0ec41b1835d06c200943dd859b22d210ec4a7894112921b1427d82410dde0b34708871b11c6218c1f5894729de105a058c0b70aee01cc89280ab08fe1b6c1d9832705fa17ec2cf83b106c60d741b083ab06be048409885a70f7645a40a4842b029e02c44aa89410882251c1668d7f082e41e4708414f82a2169c0989125136226d404c843d11e902c61488151016205241b18073224a02ac2bb847f0db60d8417e85a70f7645a4012859b016e167c3b6847523fa1bac0aa824103420b340a783370d42549a0a7c31b064e01cc89280ab0eda27d40a78a0283430c6c039912501561db450989ff029f053c5664155863602c41d9832700e60bf42fd912501561db44d089a5029e12b46be8acc82a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b490640dd8d76491205dd29b223902de02883bf2582000c9c740b18e7a364c0a140ad803e2bb4833876681572b3c8ba82ec813303fc04c409d803e0f2423490fa8137007c1e484f1076e48548e9907081334c2cb0040738fba50ea015c3c7072e0e44ae9838e805303a41e49336804b07748af9356803f01cc1f18029003e1a5c03980990056176c2a283b106ba0d8404e8417004a026c1f0931c804b007c34b8073013200ac2ed8545013a151c05586c9004a0ecc1d8835d07561a843528713140a282c4c68247054647f45be87030c5a280c179860920d102ae00f869700e6026401585db0a8a009408983b106ba0d843d1879b013a105c98e809b0d421a944c6409d803e027450486a713c1027600f86a30139026e00f8a090d522652015c0250226026404d87a3005600a400f869700e60ecc1b1835d015642a42fd85ff0b4a5282055c01f0d2e02c204dc07307c2026a04ec6a113b5026e0158029003e1a5c04c8073004a044c1d9835d0f760a3c15390a9029a1b9a015c02901360ecc2fd835d06be009484b84a5003e0d84215841d005627c204dc073003e1a5c04c86210a8a14fc04c802502261eac056402b8d42279a00fc07307c20374014809900e6009408983b306ba05542d285ab0db617ec09a80b1003e00ac05d90a9021200a404e843d086a02ac04d86e5016d02ee1d9809900e605542d580290b4a17ec012835d06be02ec20e9097013a13947f740bb804a044c04c81550db61b2403985a5026a02c400f91fd0dd6166c2d5856d00521db44f689f113ca279c4f484dd0bbe13ec38c851f107e238a00fc0dd004a0d7400f835f048e34ecaca8d4719f2107405d40b1826a026436480250226110c05891fc826b0264364802502260d841af842b026a167206ec09900e60d741af85b1073d00ae01480990d9201cc012811307660d74015801f06be169436d85fb033647f422180dd207640cc81b841d021327b44f885df13cd0376012811301321b6c01580730b4a0ecc014836306c205ec11787bb0432078a05dc98913ce05e44a440b793ea10d44ed40b180520264039802507660d74015801f048e09ec136867f03b61b9ca2a85a5033617ec67c8d4f0c4a02744f3843d01ae02aa014c09900e6009408983b306ba007c1d5879b0f561e9c35680ad28aa05542cd862d0052091c6aa9595016e33e410c817a8053026403981550b3615b401281130f521e6c2ce828f0afe1e9c364876d07620d8c1ae8361005212cc39180b10dd61c842ca80bb016e0ce415580fb213a3e843a4810902920c8a05dc025022602643d383b30f360eac03981550b3618b43d4859d051e0d741af90a321324b5c85540ad81321ab42bf86c900e6009408985450e3e06bc2fc8253059d02764fd89ff0bbe27d204cc099015a02740128113028219943df4099815a027404c81af017626e406e82470492263c16389a481bb026405d814113ee027401281130e560ec41ae83ab1dce3b7c36791d3142e27a42558d488177027401281130e6201cc3668ee707c20652056c09d004a044c05687af0e62037436680ba81bb009408980ad0f3e027439887af0f5a088c05b819503223b9a05dc1951dcd02b60e9809d82a20264039809d015a069c05d8966815b02748108223013a03740a3809902aa01cc2c88967141e253c09f85e3015a284a09fc0730b22259c012811307660d74015835f1aa2425c09f8f6d21660ef479d805119ee21843f992ba827f00941ae85e108fa40ea06ec09d02aa16d41b1835f0ae6068c04ec35f013a0d7410e409d81ba01cc2c880250226069c36683e10056007c014822f013a1efc0cd81c1016215f413d826d2632126406b935c81bb01cc1f08099142227dc1b0835f0e52111c93e8900813b091c012811302ea1efa04cc09902a601cc1f0809d038102660a982470aa20094089835d013206343998ee704ea3534a8f865f0a6a082c06e409982a6091c35c8edf027e02642a8802507660d741d5922f029e18b485790b303421acc105d1ab0b6906864b4860912dd054e0a9820b02821544012811307660d741d587310e5606840ca8ee71dbe522c6ab9605044602da0cac35d0329082e03983e30416054a10ec39f00e5082e039802502260f840e987be82a704fc012835d1d6e387c2a8813f06ba00940a790af245e02640a980fd041616d41af90971aa2353c039811306c6007c014804b006214243ee87e110ae1f5402f80c7014a1aec2a68f6d216655241f0859684170d741af8025212e06cc70f804b006246c20d1c3b30695053e012835d027e48bc04c856d029e15e42a4818b0c3e25a20a9c13f02a5063603983e3029e0634115857882a701cc012811307620d7400f8029014e027c1f083e302a6353c6a880b1093e1efc850921f1fee03d42758fa5020609c20a9c02502260ec41ae836102a6518c20b415387661adc35d85fa827f01cc1f181530bb6026401281130eda068c50c89690d66264409f8579041612bc34f822f0c51082e2a885db02a6068c50c809912d21acc09f857913220094089876d27ba235c40e816d08f504fe039835d0b5204fa0d1c15300e60d741af81a30b520e7a0d1c1530bb6068c039820b04460864056c147015a0f8416e420b82a6176c0d184af07664a720d1c579013201cc01281130eda0f843df8223045e) (ReplayFast.packedGroup 6 0xe2431646fd8aa610745c346f9a81601d2379c87911611bbe01a93948dd700045b046e98c764bca373c0ff1a4a3e3a372cf011e46040477646e382ca1b1636295448db70b443ee918a895f0f3c2ae85d5095d1b660c4807a8daf118c08d95450da74f4c654957e8d8b118c01e811927a60a7a35fc3bb232d09e613d827900b6091a35ec40320ad1ae620192f111e11ace1e185b9806216e2358cdc30a2e36da355c5172a6d1aa69ce823e8d3f2ed434f80a689e7010427946a7855e48e20a3c111275e051a352c67d1e511a8e06887de85c70b0417146a188a615e234fd15d013d1436905850c8d3b0e642ae83cf25b6227a0a6c1ff0299102612681ff06fa10222fac74d0be910262a0840926bd17d6271826e84c31504130426f8eda2e4cad9918504de17d234dc3c5278d1a5e08b8a9a8d1f1be43b186fb03a50a5e10082968d1b0484aa286028d0f1bdc8c146738d0e47521d2c1f50749182e387860a8cdb4c04a8b965a8887440489184428cbf530c44791ee8c0f01a487c87f70c0e437a32dc797086e12d216fd5dd05be196c3c987811755196e16f95dd16ae1de45a946518b9e07e42ff464d84aa4752137c7690ec609bc33c86e28c930eb475240ab8ada02aa04dc45d0135191e1de8d828a8f03fc9d34297a9760a5a1fcc5472aed092612483f88bf344b42fc45f7876a17da06ec6cf01b906861da81a0845b0f34116464388ca4ea2314c65b0eb50aee2ec82ba8123119404842f185e23e6a312c03d1835188e2528c0e8c43575ca6945078a024a3a14bc11d052d09f613e85068c3f07cc6c8461dab26597a213d5972b8902460488426839b4cfc88281cd032d182e0888ada8c1319ec344874287f31c041fc86948c07180c79b8ff302463e82301c1891e020494776460188ca497a2fcc8c52272065a2fbc701222917d67ba85f5172a1e445a745f58f161e243c18b4c85b70b6c174cb511a122e543ba8b4c85b70b6c69b42e38116311c07c42e18116311c07a42dfabba454c5c7877b1695084e5ac8ac7175a084c3c18b5a83b7072417081da85b70b7c1718b3105b62d3a171c2e905c62c9216fcaf316260b7c57e41a38806068a2f1c04507864c1c2f0c7e900f905de38781770686048494f82ea8b9b14f493745c7a54a4eaa2ded4e1284516e602281308b5b1f8c89091ed0fba2194086812d078616b497b45b180164e2a207c40f1cc516be9d98d808b5b4eccb3d45ab8d5e1b9a2d4c11120b6448c95b45a7a89615643b3926c8b4710141ff88628b43146434642bb83f60aea2cfcd99002e36ea2cec459020e208a0c4c12d0311160e02885828b3317ec5e5849a8b2f041c92c4431818a10c22cad0f92669160eafd93168aff00dc9c7457dab8e508c0374579821a3cb22bbd44b0d1e11bc33e854a8aeb1d7c3aa84f88ae70234045846e8ae32e3c1f08b708adf4f440e944e189c2363a2acc27d22ea2fe22a6c08b049a01040fe825b0a9a5764297945282cf07f40b3454d857a4a9462a4547821a042c83d4545aa8a39a229fc58309fe131a291c08b005902fe05f8a508a43104c9da451f8242048caa28e6e871b0484091838c89f710449379413268d13ce0b28b192b06420c01643618c9a0d82269c75f26611026204930287d717341f544cd880a0ffc43a44c78dae1b4c88144b397c24a92257cbf9015a18b2256c849029e048420c8fd727d912ae0f28074893f143c15644959f0e480c3a44481a04e412c68b8f8488ff07d47b7447d836657ca14fc29f02850e961d2931288f707ac0f38e1088bf51fc09084d2888704442e344418b92328a21dc4932aa910d601a934e8867173ca7f819a8857482c0e944239bee145c70f44078baa5592200c45103a50fdea278dc686d314541b443eb88ce074a1dbc2230f790da62018368876711a496143b18e2e372c19143ab967a3a521d2d40303c50e36aa28e7286cf118c0f1436388c6099a1b0c5c926190d7e22e826686bb1754121434b967a3b4a1a4d45f1b410d160f48717021e4a8a19ec45128bd0cee0f982b928f50ce620682bd25210cde2ea82ff87a2090417f433188a621b482a4327967a37f2191c71723bd0c7636286c707010c661fe908e862f0f44a4691d2860733bc3e842ff87a2522c88881d285fb1ccc32f85fe85bb194416e42f383fa590216ec2010e4e50fa15dc2bb03c10b5e0f9866c859f0aec0ef42cd848a11ba00fc01f26410b1e00f90fa8557007c30e42a3803e34e214fc01f258d06a600f81a8818b007c0624299803e52a20c3c01f030d0a4600f838c851f007c9c1428d803e131a138c01f1691099e00f91e484a7007c9bb4247803e4712122c01f0de5090e00f943c8483007c9e4421d803e4432105c01f26b5060e00f818283c7007c88b41db803e43b20e9c01f076d00b600f802c8383041c03741af803e56120d3c51903ce1a320d1d46f06d105fe32d9472802b00541d2881502fd0686b2b81e08337173c6834195a1de491a0c8c73509e506360f581e91cf5050600f814126ee43ba0a9c1531fe905ee00b8ff282f33a040bac0171fe10556198879f2859054e00b8e84816b02d43a0415188be1024557414f88ba509a0a6c5410c05052601880351cf9051e088927a82830f448f4413f803e022ca644135848609143e0413382660f0c083938a8227172c9a38fbe8213)) (q (ReplayFast.packedGroup 6 0x52f4b10808f1c95151672c8d991caa446caad8e5b10b2213488e87fc871b36640688033071a396c337960d07360e7472a8ac31ca50e366cc911b037239547c98b0d1ca50c4e189838d07360f1c33783e709b6578c2a288bf008a034446288cf206204b437787f10fde3adc75d88b923da170432f863d0c32056c7348205068632b474f48cf9d663b5405d8e94918b54fc1c648bf9b5a36a46d891ad1f06368c6cd83550c511e363478a68871b0c4c2a2878d1f260e323c6cdab177236b46cf8da90a2e17047c98da306aa00ecb1d911d03ca07a4429884b0fd2135ca5e96211b36023e382808e8d9f19c4a5343138a8a0c4c1d5953f0d9e034401990e902e61f4c75995cb1da91b3e6d68da51b4656f46d44313a92e0eac18980d10066017c0b987d110ae1b3a189d4971b4a227c6d4841d062604b4272867109ee2ae49df8b8287570eac74845458f1a151445dc66f168d15167c984f1116a22ec1c6c8b5006603449be88cb0fa60484091884d071a44742a248bb9b5636b444f8da30a2e00ec88e8f7910a607a426b87e92c421c1496f48b58742367c7478e991143488c894478d8f1a19bcb06839d292e13c41e4845d114222cc46f8da51d863abc05dc0bb23b922ce3e8884b26d636b488e8da29143525c6cf8e8f2cda3a423c6c4f10f1a0e7cb0586390ce222841d08d9f1d1e3a448c98e989143525c4508da51d823b0c76380d1109300cc42448a1862600cc62b87d126f90c4e6d58dad1b62482428b86d50625227e6d5863b1b591e361e484f1170211748e99215266e1e323fed53f1ca50cbe2e781e328064c6a189c85f0f924a12188c66925890a767698f1b1da9023e15c811b0ffa32b4075831306220cbc106808f05392276942943329b92256028881090c73a043fdc7fb1c9a305460c889510c63a1c44e83c707492276330960d1d060f1473f805111e221843f993ed2b7e1b62431c89510c60f1caf18e8b0c7a19bc74586052c1a3a0c44dc68f2b61218ea9f8e7d1cfe36740a48862912b54fc73e839b1b3a39fc0a488631d0e305460c83d70749218e72688631cf2072c44a8e8311e2216444bc84d2bed22564318e7908ba0f2427888df109657da431d5bd223a3a0c62b884a89a3218c26847fb9d0239347428d9d112a39fc1e388970292226c3fd87cf1cf11fee02283c5223206e43e894ab21f20484aa2872f0ff5226e73e8355029201141e2806b1d0a3a1c2e091292c76212c42a84350fee07943ed8e7908a2018401e81b30f2b48543ca48979d0a367444a8f931cfd2256a6e91a310c239e43f993ed21fa048410292e12a8a3a1c94e872f0b8218ec1d78e830c8e13c43a591e2911f1d34137488da4262b92444c5f9110b18fc94a4629878a138c314487381d2102c04d486d879a11740e94863a2ae133a424c6d5107d211e22e83c903c52106a6e936f1cb120fe0dc851700c63fa42c547cf83fe173c0b2861f28ce1b143e747fba8ce3a0a0d8c16903610d3e1a7820f04751b8e091938a82cf045c0b3455f8dc6392a0d8c55f041a06c2314c45b0ff509f610a827d0c5120e6201844a906b04740b3482b81fa4f4c93448298246577a413d17d02b90ad60f982b5248d1e6643787988ccf199c9864825899a1f0a40fcea12876409240ed5db246a4f922a7c54f26da4bfa40dc73301b9205601f92e28e2b1c5443a480b88d2074a401c0ff157d0cce5f2916103c60ccc99748018206366a3fdc06b0b824d248f747e996ce36823e7d327044e066a3dec105157d1ece3cf8db08f5b005c6d547ab87a210942ae923a8d9f4a4c76941638386058a34ec88d113e0e6400c86cf06ee416434e47a783d637e23d2c1ed1be91e860919397278d107ea278e8e8167011c20f80b28cc7513c74943a58cc60e923cfc7310cce036a3cad2991a6647d23c9c65f1cd10c36980830c8f1f293451d860d148d1e3624d93bd2441190e8e9933680370e641e6933704820ddc1ba801b0c864a423c5c1eb03da40ba250c0fd0822488459184a0817b1ff4075820f01791e260f581ed204d1e1e0199394817b02f40a144618b9e1044230472f8312550a230c261004e202c63284608c2b104487f450d8a9e148a22fd4af2542105428692a481eb2ed4216846b01e90ea61ab845900d217041d4872f032622d442c855324624d9c30a800b08321d2c22f4785a4ca1fec5d394228bbb17743ab4783a89e367a3c0d64725851dfe38280db8b9e036a2d8c1e70b611df67b8876e84c300fc90d948f04c2029a3bdc0d11d0d1dbe29e876e82270fac678811325491de6045803f268a4a94a4747778c3a1dd620693aa844307d42e780410a82458489782212531076e0b2908b03e6560c27993e50042076a3b9c0cd10051dc6acf85e68edf4d842b74729a562423a354c1ed0e51195e6748fcc8b6f32ac80c41c7838e0f3c1cc8f710d51071e32b83d10732227c2ae8f71085210949ce862d17f21d7c0e392910b6d1aa632b839921021aa23b2c1ed028d1d8e98185412c91171e29785c725411d6e91288068eaf114c9dd47538b9e3fb23a8d44f1e250c2e1a8830a8e8707d4b2d42fd83f6173c17e46d38da62fb239dc46924091cce1e682408e5347241d381468e431fcc46a471dac064fc238dc50f17991c6639385fe8e271b5428b8b9e8b63041c97480030b61068e22c81a28e07) (q (ReplayFast.packedGroup 6 0x56c0d981b5036e0cfc16985510ab6088c0ea861b0e9e0a7c1628347108a210c3fa87ff0166021408a429f81fa49a4045803f268a322a0eac0fd1cae3b2409683c5040a183411d95af097207cc7368451105607548a5803f053d088e19f866f0b82088caff861685a70f1c7068392844707940f98ea305ca00fc2f7850f1a0107369a68ec8811f1f540d9965881033b340408ebd07360f146d3803301a20114337937d29b21f4c3e881210246213487c8e6d223a01f42348eb1040a0acc19d8ed11d461d1431e870d16e502061e28da700660344022866f0c0a49d4a6c87d30fa20484091884d21f2215c6778e6d223a01f41c284691d62081430982b3073a0cec5ba93d70e7501b674983c500da3b240968da701a25002036cecd1d9618ec74983c91b4e011406880332226446441f8ebd0fa61b544268ed1223a19c427a954f1d61000e431808f0006181433481ff00da000c0ff86690102181472d81cd1cb21e7c7308c29111107360408e5b000619a40ff84f1039a39842fc84ef0c7e413a0e6cc0d18121cc439b85212ad1020600186050cd207fc040806d839614d457c9085290a4c3c0e685cb173a16d41cd806c8103020400187cf0626151401a931101db3abc59e8eb28103211c001406d96f651742b54003800639742e08605010239641e080ed0a7619bc729806d1caa0f1c1cd95e31cc218f444d406d86aa3964272806c81db000c0408e591cba17046cc86051cb603b472a83c7053a394c1aa9129109652f41618e4a81db18ec6cc85c1009648248c9864710ba394c3a6888b1cc20b4c27b86151c9502060018d9901a2181422e83c909e2020429d81cb0cde394cb068035073639541de804b211a1f4c3e8884d10ae0dac1b68383070a0ff428784190aa24eb42da84cf0f361342040c4f10792000c604860501023e4c11b40819cba396c6cc8c090c0a39548c980291ca5000e04083c70446000c29d839b0cde578c1f388bf09b603441e282c30a3e00d430c4003844602041e383c50c0a0a7418380d10586147c00180351d6639a427293990cbe03b407e81011d760abc74f81fd06150c1e302808104460a741e38dad113e36a46d1812d09ca0d54161813d1b3618a46d8867109ee2ae2161c4630d8a442c9d8429d878e0e5c930804100562bd429783ef051310b41418565290d088e04088bb0102088c12c84f1078e181411b425988ea308a11bc03d08ba474c0f881650482069490a81c90386439c11a908b041e4a9c8fb82c321de478a11ac22d0511088e30283970a764984020802b15ea0934077c52f10350206040853b01de088c6d282371d7d088e1e281652c2e1b1411180d10a3e2cf401a8eb2844736a46d080e71b3503be0408605017f05940f884f1079211748e9866f039600f494c91f5060e09e429c931d04b20d3c163825d081602340488af1035203ba040c0bf04460c24a4b83c5237a08d4102829d025a02043f6885b1082369411bc6ef1d5d08d611b84f70c0a088c1a5868f03e217e40b2830922be175c2b183e505da224c0e48235031e4d9412e82130f1e03446d8434b87b608de0f8822306120d2c1d783b507ce19c411b85f9034a1d840178db11d8e4acc76c434b82ca4a74102829d025a139455886c502790a7614e8ebe860b54348ad91f484471814b0682330ce2089c27883c9048247dc8af93d7060a538c0618335027610bc8cc8cad107a2aa205fc39f049a02fc111430986963b020c2c041082248840c2825d0862294212ec29901ad088e1cf80410c0a059421883e1008209741118f73043e0bce0b281f100824a648fa837114a20a649bf4223841e07c4338821f044647d4a86876a84bb05940f8837d19764a74ae69301076a097491083710936127417c874084bb19c412e823528a109760b281f12b9a32ec020929904760bcc1b890ff289902fe1cf8605005313c41e4845d23a601041be81f102ca0b1c99b8029012252449d680ef041e08340b7805b23ea00b4a868097017d03be1e4824109e211748e98cbb01de0be48f192810eba0974338816f2bd501b620e806d0abd0c1e27883c908ba059412081d3060a031421791990cfa4eb40748741060e0c248fa438d825a0e320d2c1f10f29023e4318605011e19a40d28d99097639541e3879307365834af18e591cc21d347c18e4b027a04943478ab68f2706940478d99097639541e380d10cd2519c3cf8e591c9e366472d81b90c0a398431f86d50e9a1e348a8913115d112ee4238e592ab6217444582d31c9655143cf8121097639823b4c39d0a660dd230cceb30f263aea28fc17329b20e360918e6e834b0694068808f071a0f14a3386190066147a30cce950dde3e4c74741a5811e0e341e38bb717720e941c69467078e19a40d2879f1b5636a43028db10c7e1b543a6878d055244c43b48baa834b0f1c0638f930cd207d4658831101b6173c0f181a524a90e361c68847075600cc2a2c0d1078a147e0b9851f29b10e36a4b86691b3e369418988471b524c546d1862b00764d6442c43139b4a525c6d5920910ba222c4238da9025a12ec3d9408f8c0a0c4c7278d991cba03441c68e590a8a0f1c047866f0736578c730863d0e9a1e34154876916e9023e1898e4f1cba36641c68e590a8a17040198c0d1cb6145c7c98e5306aa58ec89481e503d2214c4258e5109ae) (ReplayFast.packedGroup 6 0x1c2c337960b0b132dcc122873f296e14dc1ba407b87920e4c2c486a700f61284105c30b0cd200dc3c0878708062cb428c836f10a2215489087e72086378c65881f50b9e092c568820a8f0f19a46f296450222041c6588fdf049601ba3c0cff1165a37a2250c30b0942151238ec0e31ff618fc36a8bd311391476201851c80f70f147e98fcf0072100c1b5884b10aa43e43f38de1008a232403d857d01fa1e92353c58907261a9c3c983c90c0a1c7433487810f0e0e5c015960b097a4b0a3c3d23d079233243c38cb08f0319a491e803707921e0466f878f1bd91e0691e94dd10b2218493287db2086095c6f18bc704021e0238ec0370f36157c1cb87b3203241fc38e901c8f6700dc1e286271bde16dcb2294ab01fa32d43d2c12123b1157e2af90008f371e5480c8ded01c2018403794931fcd1e56a6e885910c222a43ed82571bde07ac3554793a01633346678de92346189c7fe900d1962173c9f98ae48d4f0f247e98cb3195e378401f86a70f263f441cb8775101a0de23c9c031195e32cc3c7c13500de32c42e7856e8d4f0e847e98de1007e00c41e483c50c0a3f642e0863b0f1e3f441cb94d715ea0de495c850f0a0650447f681e52a4215f403781e10d4e1f723c7c0310dd23f3409a932b067a01ba3c3d3f3258516260018e791d0a162473e84351b39162673c8e851b3a06e43c38e870cd21e3c745863f0daa162473f839715a644e45b84589a9ba154c2c4478f955a0e5c8d18e7e8f0f06e488d85170c5239fc74583970e3b19c46bc451d86aa00dc2e081eb0a3a1c721bdc2bd06f6517a10bc3c7072e535c015803f06ee0fbc10b46118b961c54a6e861119e5196e32d8d94802b001c00a476ba8221d7628786348e9f173c120839705f65872389c70b0e26145ca8c8ba08e8301e4850453d8a7a105490d473ba42a158a39bc4531b46183e01d860e8e2b0f14a6e841d251918666d18da906aa100c30c46298c761b54314468d86aa100c418465f9b563b6c7698bf31d8118a6451912a8c3736a475f911b1da9186622988308c2f3b1c8d08ed88c1f100c2abc77f15fd0c76a49806e826b0d5c1e2806b08b2041cae392d90fba43e43fb860f21bd018601b806b20861f740288357026a1f8c89087e10faa215c87c81e702220f1486f9549164e0184941805f040e082418e841b084210f42ab81b705ce122c3e184570e29038e02892e5002d038602283c509621f7487c807b0fc21f5442b81eb0b8200dc035835724f2038c975941101c205c43e2437bab6e0dea1ccc399007e0ddc1bc873328d1184eb10952d1155172e1e2806b06ae4faca6e437b873200fcb1592a506f51596a7e93f088171c5c2cb805e8727102ca9f856d08e21fec1e2866f0726005c7e785650fba12c47fb831122023f7a2b2d53f21f2467409095450c0613c4b05839b18ae3fba1c9d53f072514862b680171f9d102e23887fb081614842b2830b08e21fec20585210aca00c41e285cb03722cb4a5588470d19172e3348605108e07d43cf85cf1faa30a4b3388851fb9159691e91bd244214ac29e856519be49bc1eb81e28acb3e4c30291bd244248040188045078a159488c91a303721f44a5590f9108e04847ff95450db1159633486051fa2211c0fa879f1faa30a49db8fdc8a43102c23887fb0a420c2c23887fb081637842908565078e379418881e31bc6118c3de81a68acb37842b290f50b6b212c42b94dd1bcd15962058de50a4319a430291bd24423e4c9008ded1bce211c0fa879f1bd630a49db8df2881711c43fd8521081614e418584a1965a189c7fb440ba4423e4c28784a10aca406420590008acb468c2afc627200512861d08fd91fa2170431d94dd0aa64cac42c92d908a222a4250452188e21fec29084710ff6151603c8de48a7301e47e74521a4423e4c2878ded1bc237bc6f381eb1129134601894d889770484aa28188881717040f584b11a6250421c9c56d08e21fec1c2c0171bc90d3e0f587de869707d4219433b8c0a389c717874d09c618fc13743138f4a3802185c0171fe90c1e7ef8cb91fc10b963a496671a6e18fc36a84e3171d088e0f68076842f031421641dd80664df20eac4e5274d073610b94dc810b048ca6c40038006395c036808510c64b841e282211d62369c02285e123b90216001806d1cae218c042853b03963ac46d38045006a477444b87d2810b000c766806d1cae218c30281cd010a3b2414e934c839b000c7658ecd1cae218c75888a11b4d0216001806d185a1814020808500560e5c57a80ef81de4982042c0031cae01b4765863b1b4e01041e485c1078a30c475e94dd1e36191c0f8816510c208143a587f303ba18748ce83b5081a04841bb83e109a901b60018e931cae218c0368085039a3b2498a80b2839b0f2498a8eb10076369c06888cb024639b40adc46903c502160018e5710c6021476487871b4d04560198172810b3b2c0428eb10076369c06888cb2346048c75e87531cd902161e48ecb0cd218146d380d12226011488c8ebd0fae0e5c015886b155a0f9c20c8ed109b6020636a844c80db000c7498e5710c63b3403680811d920214059ceb10dde369a042c00310c6395c0e6839b078e3b24272812d0cde17041e28c2d185630c461783e71b4e13e402280d120624e643b687eb0fe21fb43f788a911721f548f6888b2cb2)))) (q (q (ReplayFast.packedGroup 6 0x426345810884e30f2c13841b1872e0b4a02cc05903610e1e0fc9608863b0ed432441758cfe05d20b4c16926d909fe1e59404845b09fc116430788d62aba173c50f153d05de087817685b71b0426342d78f720b6a084c68102110a7e201835510621fdc28a884b280e1eb2135c4b32921082e31d83a883331174321417b848a1cfa0bac6770cfa19e420a94ae828f154c5c64133aace44b4a4840f98532016a07ac1c923e903860f687de819b170431d81ed15d501ee3ba83cd0e6652bc90a92a480bf038406a839300be01ec0668521006e05d42b6923d02f603d41e3839b1ee20c7c27c80f9008a04cc03785cf03ea2b94235933a81f3379420182fd0b52378a07ac45300d6005c7f78de52342018460085bf1fbe0bd47fd40e18726017c03d80d5019a05d41e2852101c2137422980370ada1a9c0f5851d1bca01141188765026608141358fde81c33fcc28e9014819b01ec98a839300be01ec06a80f501f20e7407083c71ee203d401b923d05a6156c06681991bde011401f81331a022bd40a3806e8333114c1ce83c70cde0f9c26d923d1ee207aca1d87dd18fa01bc01f8d0115ea0ff419c829f05cd06363e38de2819b03841ce83c70cde0f9c169855b01ea0f1427c84db247a3dc401b901519a237ac66a85c103d612c402282310fba1f843f18205040e082487c87d522424674066965903660b5c3a4829f0e2e1d74afc40e181ea038422984dd031a400c6f780611676384409095910311063626e8453006e0f1403585c103d6066402291a104621d94099818d1fc106662e083c500d6379c028841d03264bac01f8859110e229c6808387096a143ca9d40e1878a40546f58fff03d6018407082310e920636037816b840a1f1a07cd3152012333c666900d01f237a425887dd21f21cbc01f8d0115ea051e29b95b7081a223209bc1b305ad03e680690091ffa1bd46f440f59fa603d498a8fd881eb3f5426e8453195e32cc07a8de1008a00c43b281331f9a0dec03740f58b8201ac7e891a11bc1035603d805f000639e4741845309ba035473e803b0806038c74386610aad038e1aa83c500d617042b240d580f6035498a8e8681ab0e4c02f807b000639e46ce8045073a3a0c03585c1234239fc33783c707ce13e416980d52aa6137460a8c19078a038c15c86350a6e164cadb82d715ca0814909807d012643e407c887915ed038e1e385c1073a114c1e2832b031a120c440887909ae43e443285eb0bda01f4287860d1a0212d400c93e081ab01ec02f8e831b3a17041ce804500de04f40c4892b104101ee02f839300f6035407a813704160f1c0718781201504de7e98fd51f9e114c26e803908062324af88aff033204440f287050cd23f34abc945e81c700dc07190131fea1ae480040e3806e0f14035866901c6114c26e81371fde0d5428c840315fe16a44188705060e16fca80413788a600dc35c94dd0e3a172c42c85bf24ca0bd48218fde81c73fcc0718ffe81eb035409b8037028e03d466f8cdb202637b4022813300de173c01f853d02d640041e383970ade0de20b5cded0b9e336c66f806103ea05ac7f340f58c0a03d4158c39705a608f62e78cb103ea153a07ac037078a0ac407a8de7008a06e4b228133295603f4088806f024208f47f040f589ba114ca6e80f50b961c5442c85bf0e9a49946f9904305ea378a158cdeb23463ffa0a3c0d5026e00dc1e2900b199a333c8048de90372173c8d194ab1ffa062465893d115c904de3028fd3195e0e847ea845309ba37840228031026601bc01f80f51fa20f1c1cb802b15ea0de41f7877c81eb0f1430840d581aa128406a8137006e0f1407a9013203237b422984dd03d601141188147026608147f3826b8f8e01ba07ac60504d6157c1e3839729ae00ac01b83c5056206e431391c1295600fc07e8cb50242031407a42b18c4e37ba135c06b0f2a404c80c8bf31bd904de8058627201903563028fd3074214e47ec8fd50b82114c2e582171fa101ee02f80031cf201ec74184dd08a619a406a860f1cf903567418e850c0a367401981b901aa39fc1e3839729ae4ca42f140d589ba114c60a8c192ab6154c8898b3b10b2217c090818923d61f2406a93d1196103560dc8669229603f465880db0a1e1c142c38445091501ee74184531d0a39e41e2806b1d0e170428b932b1cfe01ec3468e7c80f73a1473c8e870a2e18ec30283971b3a06e43148e8b0ce22da4569923505a5017e1c9807b063a017c06a856d247a005c661833c81ab14e42b681750d4e19bc01b83c9078a14746f284b120fe1f747fd84f50ed60f9a066c0d5019a09ac3fa8805106e04dc083840b0b2e0ac491c476b879201ac1cd8fef2cba237a353c0171fed05d62b6817480bf0c7403d8003183239e460a8e7d1b3a017c743833d879232c42e7824105f6463a02fd40710aa1f6c42590f9008a00ec1aa8c13182e12941e2806b0b821fdc22c919d00fa017c103820901aa1dca18ec07b262a0e4c03d87870d4e0acc91e876b0f1e0cf4673831d0732400a18ec03700c2384409a831c867b48f401b907f19ea0cf41cc9006867b00dc83f84b10fba01ac070806125d601bc19e8d368f1f00dc6f7907f1be51dae6f4900d202217040f5863d0ed51a9e159839d07923f4c7ee86a71fb11e1e03d839300064c541598e8b073a0f2474386a78c7a) (q (ReplayFast.packedGroup 6 0xa1c142805a832f0f2490a859703e205d402082c7254a024402d816f29ce08348fa81e9032e028411d8a3d09ea44ea07dc06d00f614ec1e2800301ba03442758349008211c4302811f24d239c4735863b03e2154c9fc8a8d07c62a9a06ecb8100f6010400185c10c0a306429d8e8501f607f42a6806f08b2172c73f83c7072e2bd414e802b29ae498421493e50a5e03740b7834d056e0914a1a40fb80f614ec5c08041000611c4302832b01f603be1cb8af5053a03bc01540fb80f614ec7428c191702010400185c100da01ac3028e7f234253740f88e8310b24fe42cb88a904d6143cb10407b800601b41e2805f01a213ac91f834900f6075c61d8eb7187239cc01f839d01160de41bb85272b6e0ce49528e11021e4e641558ed502420f2407d86ff03a50aae9cb919c85430cb474f8ebb0e8a18f41a18a67054a2d520ebc0030b8201ec1e2806d00be03442758349247e011415081d71d1e30946108e69116600cc04590f90eae4df4465804d00fa4af475987d30fae0484103846923ae47ac8f6945f01fa49dc1918e9e83af0e6c1e38f710cde0f14036800300be03442758349007e2e0457a83e706f2103420a85270d2a075c155833900660e6428f41d7807e0de4287800300be034427581d700664df40b987d311520d14895860e83af3a34087871703ad0a8600185c100f60f14036805f01a213ac1a4923f008a01ac30282a11d1e39a44598eaf0066215cab092eb28ca232c7598451083204841e4954b11be136427a93d685430f14036800300be03442758349007e2e041ce8d0106ee143c15082ab00664df40b988cb0fa60484454912b05ae022c19c811723ae30d216bc51f056639da155cc1d06723992150c03f1a02149c287839d0006017c06884eb054200cc9be81730fa622a41a2912b0e920acc69b42a1807e0ddc60e8e8d07564a9408787170792075e1228a91102a292a03dc3c500da000c02f80d109d60d2491f860500f63adc74c8edb23460454761416ba4264b4203dc3c500da000c02f80d109d60d2491f80450c0a075c03d8115116a39a445990f902d601f208ac3c701a200fc1cb8af500560de41fe840d08324ae422585010a0621dca4387db25a24df40198e6480f70f14001805f01a213ac1a4806b00f6524c08a41d7800601b402f923f08e201140eb88b51d6a3434196861283af0f14036800300be034427583490c0a00fc5c0836f03ae0f1c1cb8af500560de41fe840d08324ae422585010a0621c4a4391eb25a2423c73341d7800617041e2805f01a213ac1a4804500d601ec0eb865f0756185c31d884883af000c238874520de00fc30283c908d2074c0eb82a10066232c090954b27ae076426c80c5233210bc3529236854318141d08e8d1d2218ec38b85530c422e920ebc3c908d2074c0cb82a929ce0a9415591f900b6035c09f82750542142c3bc81d7102a0f7c16b436f807e01b4338836f078e0e5c57a837907ce4ae427a850103610dbe1e2800300be0344275834900d601ec1b781158cbe0eac08a861a86df000c02f84eb079213d4234836f00664df43e987d124ca237c760881f0a2e0d121b7c60507423a4431d85530c422e2a1a4c1030f410c8e847834506460b9e1a0840507fe14449e641e9832e291c1f08a5c832f18e41f18a4280f739947388e73223639aa036c06d032e367403d800303ee366c33484eb19624e4c06d850f03d2368214fc03d03e205948fa85231a2a583a0cbc06d032e000c6ce807b1b5a072c01e84eb2c2e4a646d0850f021e0dca0cbc3c500063674275807b080636b42e085931b360d94035889f1b560a7c28a83690c32214c42884d7224244ac1d885e71b62368423c867109ea1a5a071c50f05ce54340cb406d8bc601ec02f806d09d6100c6cf803b01c636b41b78da1177219bc23a85f510020d221b7c07b0bc6017c03684eb0806367c0718dad0076043c1a4cbb908060cf46588da90a1e4adc43f836e81c70f142e093f101c6164c42884511b36448484783488c1f4e6c69b45f5822e2a022f1c07b06ca017c036840309d6367c6d590f503ee212c6cd885729ba36942f186690e6e1d4c6d445e39b5a038c54b8451069107a6382810f1481056e1e4815a80f707a403d853b1b4501ee03d8da2866307fc3b1407b83d22ee45c0860503e20594198829d03b601ec23481a0866307a400182211b5a227c0b281f11b3a13ac6d58bb9170200f43028da527f2537478d932b10b2081422c91eb115257346cd826b0a9a143c1d88da083d3000c0f48da300be0f1401f8b81073a34041bb955907fa10346d685c117724a4429b84eb2426165c6d483311b4a2b94adb87570de6366a2cbc3c904810cc61ab806b066107a60018da300be367c6d58bb9170218140f48dad0b9e32c411e85951b5204b4229902b036236922cac3c92c0d07a66d58bb9007e13ac1e286050b8207a46d28397078e00ac57a94d7018a0ff4206841524264b446cd85938206048c82288b083d3145c0288f1b26562044102845903ca07a46cd92031b41159627a8e1a8abf2b6495b45579c3a388c4428e1a8a73501c2ca884a8a4319a45f28cb10d0e1942263c6050be90e1e2e7824110160e1a259c1ed0c99128608b86d285c71a04171440b86ae1afa19ed4cd06790ea601b907e874b0f0c36c4393a99a0e92169c3bb2785) (ReplayFast.packedGroup 6 0x19a42b685cf108e1e7c18880db0e0a06345f1833b07a6498a0c6c05f29ba2cf442f87491c7e21bc2778d10829b0934013805f29ba2cf442c9265284638c45f48594826b2f3c2ca83271bf101ee013807900f604d2051c5c10c4e40d49678f8080f715b4013805f0c0a00fc03d83c7072e3e4c0158af506f21aec2069159257214042819487085a2b9425e84cb07ce19c411c906f01461cfc27782e880f7009c02f807b039a537442c886124ca1fcc9f68121029a55140c68e011c6a00dca11418d804e017ca6e88610fe64fb409095450c4e18ec9958dfb08a213ac354945f1be905366e686271bb504d66fb86271c3d028e72486271c09023e23d831280f738ac3138df880bf009c02f807b0146005c7fa808f2ade3fda047c07b0146009c04780171fea017c6608cbd02da585c2598fde8147009c047805f00f604d405140e38ada143c9f180e2826b48f41e291611962081428790df0fd61fb4426885b055a354c66180fb1fdd028e047856d004e011402f803d00f60f1403c8ff70b8218ec0b28135036607248e691c104ba1f4c3e880fd24ca43e48ea90df03da08147ef929d04b6560c2eb9149014504d601e958b25323f7c28780ef83da5042047c07b004e0e1402f923d011e03bc5e380fb878e19a42e7861f2cd103be013807b011e3794658850f0b6a0ab2054c0a929b9023e03d8545004d01ee02f8221004e017c29d807b247a1814077808f19be406480580fb012e400207dc03119ba336402f816d026a095403791d529ee07b47f3408f81de009c02f807b0a7648f430280fb078e0e5c14e8f710482023a07dc03101f6400c2a9910725b206ccac58a5881f700c431d80fb1ffa4bcc7f081c32b1611f403740fb80620f1403592511aa6154c883845110c24b640d987f301fa562c8ce93c11f2103be013805f0a7601ec0b6923d01de336466f901919ba09548ea81ed1eee3f9a077cf9300be14ec91e860502ca00a4362806f01de03e68018583202903be910850f1f2601ec013805f247a170431d941103da03bc6648f771fc103be02f81650d8a01bc0208f930862104403d806b24a23c6c2c18451040a335c99e861c819b05342a0930303fe1024ab9930f092609d414086c90d9633d41a982de80fb14ec02083c7072e0a7457a8f71266d01ee02f923d00f607fc3348bc70ec501ee02f853b1bda37bc5e3807b247a181403e8de7012f0e5c14e8733011f171c930407d804e3c6ca6e932b040a216422c88a900de03340c6407b80be01ec9888de880f7009c02f853b178e37bc6f68de91f2648846f3850f00a23c6c408820503da18745738de280db0c0c93a4027804e01b404b807b000648fc0478e8f2ade01ec013825900da000c04b923f184e0f1406884eb069239a40478e8f008a4b8403e87ed10b61f5475a80651aa606cc14f8eae813f11ac23693532851023e0368097000648fc013807b0066023c61380d1067a05cc759408f8066000c91f83c501a213ac1a48e691d6a05cc8d18eb30ea63aba013c07b044201ec1e2806d0006025c01f95590a7a19a406884eb06922e0402285cf1962036c29580ef0066009c8a8808f01fa03e40fa8743047643ac90f82f1050e0b82047c03309d6034402280f90cd2036c3828cb103ea173c3a1808f04760ff487582f106ee0a1c1eb856e804f00cc658852b0cd2036c2388b81008a03ec07c80fd007e1d0c99386f7004e027c05082f714fe4a9207dc03309d6034402280f90cd2036c38281f5007e1d0c9938027011e0ff41bb80a501420f5c66580f12585023e43d848b067e21f4047823a81f308142f0937c81df307473285950ade0f1c1d540d5884a00aa04bc09710c601ec0368045078a39f429c80d4812f01ec11080d480f701b41e2800300f6025c3bd8e87187630e4275923f06923adc739854d1c22043c9cc82ab1daa04841e4846903ae1dd4aa581d3072e1bfc06ed2a124c1025e03d800300da0f1406e825901de0344275923f0692309c73480f903960a7c036800301ba03e4337807b039603bc91f83c501a213ac1a48e690b8201ac75791a11d6653dc1e283491cd2022c2388e9f021e0aac090954b23ae0cb401e81f102ca34548fa82c10542097c04b84f50e8e298207cc06d000603bc91f80dd078a034427583491cd2309c12c807b1d6a18ec0f494e701f200f40b2829f0392097207cc03d01f103be036800301ba170403d83c500d639f41aa94070806214c42584d70fee4ee474180fb039603bc73f8003078a01ac73e83550b8201b4a03884b0fee11640378c1904b20a7a07dce7d08e23a1431d85152c4244ac2398e8b0ce213d45c48e9716fd03be00183c500d639f41aa85c100da501c42587f708b201bc9dc8e8310aa1f6c42b814928ca03ec063957f01de39ea07dd0e900d903be0459407109643e421e83d901fa4f548eb40dd80f6000c03683c50c0a037406884eb069214ec07781fd038639c407d863b078e0e5c01581e929ae44cc9f241c38a9a55fc143827501ad03ee036807b0a7603bc06e83c5000603442758349170201046088e710c760594279958b03d20a640e1805a81df01ec29d8b8100821814077807b00da037429d800309d603445c0804100d603ec0eb865f0c7607a4a7380f982ca03e429141d788d20f24045853b008218140f881651a2a18842918197832e))) (q (ReplayFast.packedGroup 6 0x165485c409d804e00c402f8a592732027493a949f0fa24dec866416b878e0e5c0158af51ee2535c1bc80c507de1aec0b5420f807e0934013803100be19bc98a839d1a020ddc1078a59021a32d46ba8338841f00fc1ce8377081a340429b852701a20f149cc81df041e089485d95a91f6108961ce83c71ee20f9c1cc84db0f423f02107c1850139077e068806d151e2054523409da17e358c04e4185878e3dc4623888c81e707cc045945f0f8e0af408b82b9076a11ac10780f3255207841438b4481df093402f804f01a2009c0188045078a06141158259073a54fc01f837706f246d407781b300ba1f4c3e8926521f212c4a1291d50d3634147c2816986721e22077c39d007e0de4293850f06ee103435d953f0cde009c126805f01a22f2495292130b2e54e4141820505321704302816903be08ec112856b26020b04b298f91023e04f453a8aa101dd0a660f982ce850707943ef42819a5a097e10290b084b3009c02f804f01a20d3c1d042398ce2289a115c24d078e0e5c7b8822b0cde0f9c7c9803f07322bd41bc81b109f21aec206858f2522484c1228ae50e021bec3db822f1f2908ae1cb83c7030a009c2e085db009e0f1430283a10056535c25881eb0fca1f7411884d7007e2bd41bc80c5257210342878501242a10b4a08938908a2132c3068a150c0d0616013824d00be013c0688031078a189ca4f937d0fbe42c40b994d90fa607940f682050242048c9328495090201c422e84f1079203f40cc849c81bb013c29d85db049a017c30280dd030a38cc7148029167a38e206ec53b053a01f41cb802b0b2e10945f480dc830b013c0b281f10bb60104126805f00d618141158175030a2fa47128051039a02a49188dd5040a114468a808b253a57340b785d7018a0fea0c2c53b02ea294c0e4824d005246f41f081848457176c0278041004e017c30292990a1e562c1158b071c1607b40c6422b8a7601040b2824d005246f4218853b03e2010494c830507c20bca0c6c075015743cca9b407b821645fc111407383da0bbca17404f80e601ec013805f009e02ac08684eb031a08ac3378239006e508c3f1912104b2036c382848b2ae2100c70d8bdf0679096600b8e1e84732f3c7008df7067a100c82b8dfc8457390470e8cb108061c6a0c6c4eb021a09340c6839d262a2fdc01f8d0106ee149c1fe92a520ae165c71d418d849a0e845f78e41006e173c3348cb101b616543828d611c7102ae7198e35262a08e2043cc4715c90166658801f01b5013e039802700be0f1403585db0b8202ac337818d021a13ac967825904be00dca1d81eb0a3a0ea43ee87e317ba2f646e88e2321f21d5c8f69121009a386c1e4846909ea4a9ca2f8e070e2e1d9484795f90746115c22a84050a2219d4043828100b2055c0ae812b068220cc0af804f0f81016621c84451602237c5b28b5f16c608ac70b86ad0e8e10a436f805919c90a061e4839b11be385a12fc4eb021a37dc201947920ae2f343f18dfd22424f7c847848b1c0a37d42f285df09ea07cc5874259804e017c2e0818d259e13ac055866f049a0e74120943b03d60ea43ee87e30eae448401f837707fa15e4847845104b2517c307960b0e9109666eb82b31bbd09061ce8bcf007e34041bb852707fa4a9482b85971bf9063603d8073004e063411cc0171c310636013805f00e637eca1d87dd21f22f9c5f480ab0b820e7401f8d0106ee149c29b840d254a484c2cb8e31025a4eec9f6845115ca3892055c0270b8201cc03d805f078a0e84719943b0a3a0ea496787dd1c3a39146ec87570ce238e41e4846909ea0f9c1cb88df1c5101ce03d80270c0a02ac0c6866f00e60e6c1e3960d2bc63dc434783932a7e005c01b8e1f1c46386c2e081eb0c7a1d348e58b1b0e1a07cc7034073804e017c03980170c0a19bc423879f03ea30a418893151c462f7c70d8e0709de1d341c981e707b62c52039c027002e19bc013805f00e654fc70b8e1f1c360144b39943a80e758341ce8e171c3e315c039418d80f6009c00b802700be01ec055818d1f2638720c6c017006e06342318c6b2a8a022c08c93d3293221cc654873d26ba00fc70e418d9bb24e3c71440ab80f602ac0134135878e58347c140ab8742005ca9f8df680f70634055813500f615b4013805f078a173c0fa866919622b9406d850f08a21c1435a93d9004a0abc1028239114a4de4a788dd504962c1a11ccdf71c3200dc08684eb15b5063603d80ab026a15b4013805f0c0a173c0fa879f28ce19a41e38cb10622036cb338c290546143c17293710aad02ae09a807b01560632106d1212ae10636013818d006e19a42b6805f0b9e07d465880db0a1e1c1435a854b004a0814054820d26f2042c08691e7049641b2106d091021a13ac56d845108a63dec90a418d8cd215b4013805f0b9e07d465880db0a1e1ad40128205015240cc9a19040815704d403d86690ada173c0fa8cb10f3e05a406d9667073e1ad4055821f004904d603d856d0c0a093409a83c7072e00ac0c6803f15ea0de42068113036210b414192fe822700fc1bc8f7127e6044a0fec2010e31063603d8669026a0e5c2b686052c1a0ac20a6c397078e3dc41ba941b091a2b9209ac18d004e017c03d8669049a173c65880db026a1c1401b814d17c638942ca810d09d63584713418d80f6093491091bd0a56) (q (ReplayFast.packedGroup 6 0x9ac06594230a1e001429f40bd83b603c204ec06d004a027429d83971c66009429d806d00be009c7148b3d1c7202dc6ec84eb021a2fbc020824d0c0a07c4110859727f23904075826b1c1e028e2878a94813b0094036802700be4ccc29d926117de38cc720850f021a13ac2e08a95259e383c2a68dd880db017c0688027006200941e2860500da027405180bd26fa42c4a6c87d1040a048c42b91612b264a746a98079075e02fc3018f9d09e208da05fc02700be03441e2803129b20484aa280a2817b027403680270062011402f83c5002e02f49c68fa2817b028c04e806d004e005c6a5805f01a2026c09380e120c9028e04e805f01a2009c0188025078a527c9be90b129b21f4c102812324ca458403c81df1f3e47540e281ed20c10276036802502ca017c068802700620f14302824d0082088404e807d005210c4051937d216205cca6c87d1040a048c42b8d531f5a357c0a8861c8147181404e802500da0934110807d0052017c0688027078a028c57084d08147009c02f80d1078a02740189028813b01b402f80d1004e00c401283c50c0a0274051949f26fa42c40b994d90fa208140918857193e3ed46a9861d01aa3eaa051c09d00da009c19083c500be00c4022802500e24e2c3ee87e102462b8487c87d5194a437c93a82050eee3eba04ec02504420104126806d00be03440138031078a18140b5809d293e4df485887d30fa208149328857038a354c112906d0216088a04ec09d293e433204ec0d1293e42c43ef820503da071483b406d80be03440128027078a18142b6801700da0274337956f0a761344301960d073602fa04ec02700da017c068812a80db009c2b68017004a14ec0e58031008a017c1e2866f00da02747cf820f0dc50276013856d002e0f1402f8025039619bc036853b013a427469f8d4301a200c40b6846929b20954090920f00e10276013856d002e009429d805f078a585c077406da84a013c3ee833f21f257b2027c0d109d64872012c05f009e03440138031078a0274012813700da028c00b86ef086a536403c8123108e3e1a051c05f01a2009c01883c529b2048c30188471f4901b60368137013a013c013805f078a025405181231f02189c7d1406d826e009404e804f004e017c2b6801700da02f497e8d4f1f4a03fc9cc90a90337047443940bd804e013c2b68017026e009404e805f078a19bc05181230c063e04b06908907363e72051c031008a46749c587eb01fe49942588f8080db009c027856d002e04dc012809d00be03443739399017a19bc0519341299a07d442385251a9201b41974137804a017c02780d1004e04ae01883c52051049e83290af0216211c9cc90a680db009c027803100be1d2481b8f7b03ce01b41eb8b02814700c481d8e1103ce01869d08b34804b027402f804f01a2009c1e28061024e04ac0f980a303be173c01240a3804e013c018804500be0f1404a80a3041e4e2c0918fa28257049c030809d009e017c01381a103be173c0fa8669196217fc0cd86b526ad049e030809d00be013c0688027078a15b400b8227024e083c9cc813702560bf419e90ad0c0613bc1554137806201141e2938b00e2048c3ee87e11f023e7c87c87d50752437c02e8fa9040a04da107c10d1549049e1e2805f009e027403080270ada005c11380ef024e083c19e812a844f03446a295a91935083e3a48fa1213a40dc30185b08257034485095a91f49049e0138f9100be013c0688031008a0f140d6938b00e208c4091812b024e1f8c1038f811f3e325464c8f8f224213ac90e8765152a0b9c8474061813a017c02780d1004e0f1407580610342077c2e781f5004b19a465885ff0d6a097c01241dfa93e1d020d0c05f009e03440138095017903ae0f982b928be045c1da940903c200740794061804e013c2b680170cde027402f83c501d603bc03083c908d20162077c5b92732042c83040619962149429894cd004e013c2b680170cde027484e90370e9235240308c471ef60162075c0eb004e013c2b68017013a017ca4f90a081d7009c027856d002e027402f80d1017b06b43ef409d809e03bc04e81a103bd026e08d80eb017a024c04d41df80be03440138031078a18147c9937d216205cca6c87d1040a048409188572a8a077c2e781f50cd21e7c42385ff0e8641bc9eb8fc506221c942308497289a0b7a0efcfc71aa63ec20d0d53f013902f605e8cac813b03bc126805f009e03440138031078a00fc107809d058a03cc0d08397293e05cca6c8121024612047d591131f6d0686126803f013a03cc0f9804f01de083c02f80d1004e0f14302837706f21aec206949d0a9e0684113866903fa077c9e780ff021a327a113c6bb293a4ae4282828083430f1c01594d715ca521c696842d097a089cb05409d81de093402f804f01a2009c01883c5013a3e449cc949f29b2048c7dc8c9f1f6a173c2ca8cb081e309341e3839700562bd47b894d706f203141f786bb242610b457284bd034208ccb05409d809e03bc107803f049a017c068802700620f14302808b02d60274a4f937d21621f441028857044a173c658874306e209841eb80f1268d08968668d5321750276302824d007e013c077820f02d60ddc1bc86bb081a527404e852b03be03f453f82e32c39077e334803f06f20934013803100be4e640ef949f1aba) (ReplayFast.packedGroup 6 0x3772036c00501aa1f7487c80dd02561cbc1e1806d1c6d037600280d50fc644848f687e10faa1f7487c83c902623eec71b80e101ba03441cb866f1a0620a2098c03f000a13ac0868131026a580405e88b101a20ff4aa88e2c826b00146ee8f8d04ae3f22098c39d05660ddc1fe88b127be3f2a095c0051c7a43247e180d109d602f2093c0d1006205ca08dc11b09e203a418b905881df13d4b3840dd800a414471b8257219d0136002949f1c79009e026944f004d03660ba83cb072e55440848f71081a117a013c00501b2355c710949f004e428a06cc0050386026c06c8bfd004e38da06cc09b000a03443ef81ed20f634d4013409b800a13ac086949f1c2607b454a94f30a1e1f8ca4891210631013604d83cb009a03bc06c80dd06c6386206cc24d00a2036402f8e2504a62cf4718405f807e017a06cc0d901a200c43ef817303ca07b40f5825301e3084424a40ef809a026c32e84eb021a03bc2a4949f1c3a37dc21181eb28762a54afc87dd0fc6381c3859121022e388c5518a990bba1592077c65d049a527c07780f129e603ac04740f180a2527c08684eb07961f743f1912101e2486c2878a9504a616b487c808b1c4e1d24a8493ed022e0ed49ff40f187fa10542068371090a11440e9920b0d9a09d414286c917de074454f40ef8cba014401f847107960f9c1bb837907fa105420692b920ae1a0c2e88501043a49b43188e3909f21e8c10f82ec80a300fc1e583972aa23dc41bc8415081a087467081b0809b026cab1804d00a2037470c8df71c2e5514262943a81bb0114018924d2876475481a8c6b035901461e5803f2a7e09341ce8d0106ee14dc206805117d256dc2154051881a14dc018805128764754682816880a301143ee87e121f21f549c892752172357410e404d8ada19741e5808b08e2043406e949f1bee385c01b81eb28760efc02886f90fca1f743f18131024220ec87c91ed1c36475caa590fd08d2045c1578205009a1c5c0bb82eb1c460cfc27a87590ca647fa06ec10d09d6197401f824d073a34041bb92170a1e0ff454a905701ba03bc44187e728760902077c39d007e0ddc1fe8d0127be122c307870506721b2436583d51809037608684eb01a250943f191ed2242055c24293df024211445f6860e818b09340e3409b800a026c06e803f049a0314077805f01c103be00284eb021a527c7018e431c5a07ac28b8b3d0df22a5471e81211a2e384a062c00501360374a9f80d50fc6448406280e19c6e414484490bc818b0e7400284eb0189037681e8e2121124262062c10d007e0ddc1fe905701d6031204dc00501ba0384068949f0fbe07ac3c58d1901364142070ce2117f600fc0b540dd800a0e6c337813501aa1f743f087e30faa448406e905103ba38da06ec39b078e0014275810d293e2cbc7108bfb2aa2034c1fe80c481ab50ec701942520a1034e1e3839b1ee20dea062d3df211e34dc3a482b320d102fe1c1885d10d6113205ec1230f0a20244144011821a43dc01b8123237200440ac8891030102c6258926704ad02a6068834e813b13d4908407587920fac2e7862105f61654ad640738792202a036c7e323da1f74432810d09d604b42d7905680bf31acaa293b10116046415f88730161009e0b293b10232293c362402587920eca002c073000a01b404e8025004e017c0b2807500f21f2c42386c5069501d60b281f1007a15b4049860517be02f41cf80fb0152387ca188e070b8218ec08581ed031a01d428787e5033a135ca1785eb1c461c1427b931c817b05940f880bd2c1a1b1409e8603156a10cc31d8e1e817b15b43388e230bf20f943b040a983e20f1c01e908b023a20d412d881d10e6072434f914480e7009401e8005013a01b4013805f03e2005c70e81cb2c2e55bc8fa92992862381c70f824f0a1e042c0f685c100e601d471187e509ee135c95f931c813b0274012853b049a0014036805f0c0a088403e8e2b00522cf471d409d800a11c403680dc800b01b405e80bf1c6a00145f4809d012600948b08205015203ec71240bf804e017c012806d000a02f404e88a51c3e19a40ff8bdf01260f145f291610b9e0abc10280a929e2385c6e8809f15c902f604e802700be009403680050bb6170431d80791c324b3c8e48dd129ee381a04ec027004a01b4002809d002e3874ab78e1e814719bc0e581ff0a6a563c57c8b9d24fe590c1f3409d804e017c012806d000a170400b8e1d1c32072c08684eb259e374401e80eb2532028c703409388ea2f6a026c0171c0d001604e856d004a0104126806d00be181411080bf1c6a2fdc0028ddb039a02f47154005804e017c2758025044201b45fa8bf117ee05940f8856d008209340b683c50c0a05ac68a8e2b27f22cf405494dd0aa638ec10282070412216443083c90b2e11a494e861d24ca1fcc90a85bf07d219f40499423009a4fb42e5802d000a115c0cb826b07f61034069931f0a1e0c1406287c3102e13fc0b781bd05b6133456b40bf813a0094036802700be170406e863b259e472405f8dcf1782032e58c816500820934ac5958309e60724297802104ba4a9431240bf804a01042b6860503e209340b593f9004e01b406e85c100be18ec8e484eb02ca01ac075813f1c122f445ea8bd700862cf4054923129ba154c3a482070412115c22a885910be165c0eb92650f92))))) (q (q (q (ReplayFast.packedGroup 6 0x3842036c01100da3ac4275806d0022368c06880851d660f0c9cc8349021e023c73440a991c2006401080b90852157432e814b0f5618bc10a821f03521b742dd40859b46034402280051d7213ac3fc8e69010a513c75a8e8f0152023e0758e9e810b001475c944f1b46001475c865d1d1e00cc05a95631d5d01b6047801100da2e046d380851d924e6481887ed10b6556c75e80f1018a03649344085811e00446d380d100da513c6d38e9301e200cc75e8253077e0214736408f802201b404780ef0cba0f2c098875909ea520c1cb8da504a259c41da88610e421352098c65d079636c438581310a7605d40998dab0c821b5409fc17b175104c66d8870b0cba2ee41e58b8101e2367c6d28131013236ac83786410daa1c4cb168ba8813300fc1ce80988263174c26940ef811e0044036865d170204dca2780d1008a13ac1e580ef02620efc1a482531cca39c42039118826301147608e9104a6446473587d70246040ca3b40ef807e0e7468083770d7604fa047c01100da2e040478da901de21e459b8da1022a031606280f0822b525c6d2841d299d03be09684eb079621941698da5072e2cba047c4eb002201b45c080d1011e02fc0e180c501de0f0c96e83491cd503be75f8e6f077e0d22062c175007e19741e583972aa23dc41f38379081a13e4297845f0e460d447f29434817f034432e83cb01e20eac019817326fa101c75f408f802201b4a27803f011e034402284eb01e20eac019830902e602a43a4408f8a76031468083ab0a1e023c9cc93fb021e3a82047c03309d63afc3a4808f24e901b60028ecf000a36bc0688c4109d6033c05f806d1d8a0efc1a48e7508d22fb42a6812128023a6a036c005170213ac068806d007e310457a802b07fa1064225887123d622c473a854d022901b601f8c41073a34041bb83fd067201b473a40bf807e00146d780d1008a310427580cf17023aac087871701de3b740548e9b02ea04c476283bf06920aac73a812100e6552c37f81d9147e148c045807308d205d490985d7254e103404883fb02de016c20c94e7017e07a42c08a36826313ac57a802b07fa106439440ef821e0e7415983771dca0ff41a1887a819f00147678b8109d6001476b8daf025a0f0c9cc84532cea03441a4810f1676106473a8eab1d8a034c01540b587a2101c93a40a98a2e4464047c3450fa501b609188b1020659e2008c07900da004404780ff024602a405a80ef01aa38acb008b3d0fde38ec8f684ad1c92033c708811b88220b2a05ace1f0262425a054c08f00da00447c980d51c3d023e0368011011e02a4077865d016a387c1cf80d1006205ccb0690a8816b0044077865d079609340ac8ddb17ee38ac2318b3d268e38ec2e984f1095a046c05a921882b347ec018937d0fa243e40688173217e2cac7e040ef800a391c86180d1006205cc9be966b21a902a60368011000a0f1c7c98d4f1aa242cc7d28e1f08c60344018905d02e6174c85484f108c6427c87f408f80da0044047953f1c3e425c018961124ea59ac854408f802201b4ab180052a7e42ca036c08f0246004407780a9002201b409bd44f01e102a609b84eb015104de71a90bb02630efc64840a9816e05a4715408f802201b4054944f002203bc036813104a6023a098c01100da03c61cb9551007e1034098837881df077c70f40a99bb6527c7dc40999a0251a41bb408f811e2cf4863949f1c75023e85d8e2b0d6642fa036c0051c8e527c868402787960d8a008c07900da513c0368027011e026407f83cb002203546fb943b0fba22dc1af8e1a802302a4ab18010815302a470b80b71c3102a60188169271e13ac8484011824603fc06a8df71c32387401b81eb287613ac22c878515b6108c3f287dd1012004204ccdd101522e5a047c06d004e03bc2088f9301e2513c07f809b1f2604dc9c78099167a00dc0478dfd032217ca09bc0ff1bf250ec3ee88b723f6389a078d44f01e2374c6e68b3d287604dc62b87dc81e30344018809b0fbe05cc07e810b03ca07ac07480f081df01b4077944f01fe00fc0ac8177072e026c0b54177849a060432e83cb06f20ddc1f386a509b604c40bb4181838e0e7490b84db02ef05a40b5cdfb0afe38920b4c0ff01a200c48be882882b3048c07f803f049a13ac05b84590f0a02f440480d102b205a41cb8df91c5200dc0f5943b0a2e2b6c3f287dd00231c2c3888813002105a61bc83770d4a0ff409887a70af105660e3839d1bf20ddc0f594c681df01b4013944f01dd0546a4f8dd681df03bc6ea80a91f0903be32e84eb021a05441cb839d293e374c6e68dd925ba07aca1d8517026e57e43ee870b10ae03bc6ef41518cba00fc12683cb06f20ddc1f383fd0d76103482b8131026e054495c85d1051a49ca0a8c137027f149c19b41379f0e375c8448fac82631aec1e5865d07ce09340628f712572482c280862d0362130c1c7406d804e00140368fa7000a020e06a8e2080db01b412680052a7e3e4c04181eb026204d401480e0826b00142728b3d1f6638b4068854681c33f0c86080e11c7904c670190471f1a0386018938e810700143518ddd013238b2036c00500da020c06ecfbb1c6e035607f809b80624e840384083800a026c041942517fa032a041c4eb0fba1f843f190f70faa448406a80bd167222c4063808307fa189206ac0052a8e) (ReplayFast.packedGroup 6 0x9409e812d24d2047c53b84e509d63ed471880d51d9107261e5864f0b921cc433395cf045e08643df86310d5e1584a5041c380fe004405281c2838b0a8c2fd41c389f20f2c32785c9037b0a8c06d40a5804a04f4008800509ee04b4934811f079617240e9864f14f613dc3b685db0c8a22f446188d30f9a02942bb85fb14f21ebc3d48a71099229f2052c3cb0b92074c3b694ad03fe17dc3d787a914da29bc5388a7d052a0b24383407f80224ce400885c9037a0bd46c2864f040250fc88782dd0112098c01284510aee0c742378573007a096c1c483f1014e029444c80fd06020aa43b382df00fe075471f90cb247e42b203fcfc51cee01fc7de41bd8022193c0d692c509f106b600885c905e906a610195b883430f2c32785c9051a49b20cec3cb0c9e17240a185a7040650fa0cbc0051f763e9c91f8ddc81bb001406e4191828650fa0c0c6b50a02152a0bbc4bf099629420b7c3cb0c9e17242208aad0eb20e5c316850702d7086488741698796193c2e48441155a13d43ac862d02d2166c1db4169955a13d43ac81690e560f2c2e4864f0c5a1104a45839f043e08642b08389221e152c965803d20fa18020b4c3cb0b92193c31685fb0f761ed42c882a70b55056e16681d282a30f2c32785c9063e15743ce862c825b048c096838d02a23ed20a7c3cb0c9e17243b4843b23e5050e9368559285903661cd823e809b0a8c1e5864f0b924c942d385fa804b0364008802500990186334960c809b001403080d90022050c067814f009a2cf41e18e2d0b7242f2026c0050099053e01f9315078e0e5caa88f7100560de420686930edd050e06c801102864c4402f414384f609dc0a194ec827700146d78ed720621fb442d955b1f263b1206cc061002203640ad80ee8263229471b4127800a3b3c91f8dae81df001406280ef214642ac3598e2081df0014077923f0dde4322077c0051c7a1af471b40d98022211caa28121000a018400880c506ce0ee41e380d9213242acb098e2081b3001401c80d9167a593c71e40d9800a38b437790c0818b00146d78eb90dde3b5a059c50f221d018606280110b920f2c0e9846b08da114414780b300c2043c06c812701de17241e5864f29160a3ca4f8beb1c4e15bca84910f0fba12aa077c5c90796074c235846d01dd049e008828f0b920f2c0e9845108da11ac0598061018a043c06c84eb0c9e522c6d48c330ade17ec38280ef1d7e54243e8887924ea122c01792b481b300449cc807f01b203be1cb815880c302cc06280110b920f2c0e9846308d611b4228864f29160a3c0778d6b1d9238c42b78031221e079403040ef8022049c0ac40b3818a00442e483cb03a6114414780b3021e04c409d8d6501dd052e28792f88263043c275812d273201fc0988da280ff04b427590570b5a01fca11880700024ecca674131a46601fc43c40b3818a00442e483cb03a6118c228828f016638c4764909d02162062059c4e5025a01fc3ee80b302164e64a308e1880ff0f0c32790f910ca01fc25c82050e9609fa062c0110b920f2c0e9846b08da193ca45828f018a04c401f8159072e09e42b7921b07fa053c0a58748829f114482b93e702963a82098c0110b920f2c0e9846b08da0a3c098814f0e9104ee6d4923f1d6504c60628131078604ec82b85b926a104ee6d0923f1d3d04c600885c90796074c235846d051e053a062c0110b920f2c0e9846308d611b4228828f0c9e04ec0ac8397024e031409890b9006255949be41598b920f2c327948b049a5872093c397024e04c209dc0110b920f2c0e9846308d611b4147813b0e9235ac0a5413b802217241e581d308c611ac236828f0276053e08b9409029717241e5864f29160bd41008a31063a50fc35a93f48277382c3779060824f4f9c0938e2482633b249f38ebc822b3e643a48b3f20d102f627580bd0786415c21c84b682030404081810d1ce904067988ece809b013486440f1824604b47e140efa93e386a06cc1151b5103167188b3d1c4902e61f083e3157101b653b83e114e5004605c806d0022001461f80c501b23ae46d78f932a7e3b1476e8c570fa24e040148e9a81b300147708daf15261f4c3e8884d18ae44a476288bb1db903160028ed7018a3ae47c98b3d1d8903160028ed70dde36ba05cc06d07960d7c03680b90022009c09e80c52ac6030e1c680c301a200d437794d9077e3afa062c131071a19740a580d9018a04ea06cc13101de036408080f0829736ac3778ed2827736c43778ed8818b1b5406240d98cba13dc06c41319b5a1bbc76a410182020d94a2788b5223a212c45b8ed3086a36a2078c7e90dde1d22077cd9b0dde39ba06cc3512632528c8aa9630818b14543208ac1225a2af205fca2d145210dc51540b980da004405c8f931b4603441ae8eb302e600cc20f40b9802202e4076806d0022009c05f80c39b5236946cd845b27cd02fea2780be81730d7403640b588ba13c432e83cb0822488430a953f05964eb435a88cd016a053c267875f250102d6061813b085e09f441e408f8422175469681ab118d01b60368011011e00147668ecf1b4e01148ee87d3109a4474331408fa47e00146d784eb03ee366c3c18dad152e33a43f44085a38e4f7a036c01100da3b3403680111d6e00446d680d11872001477084eb0ff239cc1298ed527324b740878ec3018a)) (q (ReplayFast.packedGroup 6 0x15b40c040238046018e1e58019002219740a98179118e558c2a880171b3a39fca0383bf25de2c9a011c56d07960064008865d289e47a403f80790046231c73c84270e960da46ce85510076214c4258855008a06e48e787c910ca1f6c03185870c8210fc2238e8b02fe3a0c1e1943681070e6caf78d29015213e200fc09f003d01fe74380791fed00a638586410bcd008e7f880791d01006600880050032008c03f802920360e74337960c8053004400c80051be215b403f802319d6020c8028c570fa24e047ed93110051020e7c9807f800a004400c8e891ff2005c0088019000a37c47fc8e8900462c7c8028ceb19da2cb47ed80fb00f1008e00c8011000a405c00c8011000a008c7fc8e891be200c403f80b3200901fe0088019000a008c7c98ff880470f0c002801100323a246f880310976550c33994ab0fd61fb40f281b3109a41d41568fdb0f96005c01e80e280330d7400c8023002201fc04180310796197405285c9029e0334044802520260e8460f8fe700de079c04d40a5804601fc00c802700223e4c32e83cb2a7e404c0529018816711dc2c180c700de00fc20890dc81070044a9f8dec80ff0d742b68011247a008c00c8083004e0f2c32e80b30b9202dc03f80ec816f0f2c2e4948b072e0f9c0d8814d15ca15842e640b3802201bc7c980f9002219741e5856d247a02947ff80b303da023c3a440b3a4420efc66b91d507e61f747ea885706fa14bca32841909f50296008806f0b061b6c0478fe0810700446f5865d004e01bc09e80831bde03340448de11bc600dc0f387bd01370b449824083804e0624008806f002219742c18de7072e579c55a86411be5008e1ae80190022008c2b68083004e01bc00b809380223fcc2c18fee8107008c32a8d2909ee12ba011c01100320c2c00c8011004e0f2c011806f0112020c0498ff30e922cb40828fd502964de2049c0310786062439794ab0fd606e4426809306663f3a049c673055a07940594083811237946f187bd034e0ccc6f04023802201bc03c8de51fe6180c7fb803107861b6ca558fdf036606e441a8fce8033008c8fd8018809b1974b0640198022009c03780231d063e4c00c4023809a06bc041804d0c9e1724008802700de008c69484f701b1020e02681af002236741e58027009a3a0c0c483c31d0a052404494ab03720ccc73c404d804e0f2c026835f002201bcab18022809b004401383cb1b3a0d7c0088e7d1d0e3a14894884b21f21cbc741402588c6074a011c0111d0600662c18e7e8023009400c80830022008c026809b01260f24002824d01ba02dc06a8e2d072e044a04dc0051f76527c6ee404d800a39d46d7804d1d9d024e002810101e2033c09593991bba38dc3c288870179020e00888470046009400c8f930106001409a80e08107008c00c813a809b034427587f88047009400c8023032e001402680831d71013600c8023004a00140808127103204c2011c011108e008c0088025003203bc0628005076a19a4ab68115009a042c002946101361f746ee82d11c79008e0118cb10021008e00880230be20f740e940238046143c00880250032001406280ef176204540859379009b030c710402380220f6c0f140198022172432783cb291601340118263003214f401f9315072e029422e846508ce2e149e786950c9e17242fd83cb291605bc51886088033004465880110046098c02685c90796193ca4580a508ba119423380190a6216442d2918f082e18b413d826d01ae05da00cc0a50022008c131804d0796193c2e4839f0032132c38140198022008c131839f004a01340b48d85014a119422e850f0b920f2c327948b08fe1c1435a841714a20aa4a8d812d0c6208b41ca820501ae008400c948f01fa024c27780bf0246505405c8791157502fe05f8f9f1ba2527c73440bfa6f229047364093812602fc8528e23293e3aea096c181071600f41238600817f4de40fb8ed081273ea473b88a51f79008e008804d004658fc232846707c20562011c011009a193c011910f014a12fc10c827e8047004402684f10796193c2e480230a4a14c40528465097a130425f82ff082e18b413d826d0b1e035c049847501a2325c05f40a58796099a011c023009a06840084023809a004432780a5097e09fc0b5801107961724327804d014a12fc316855d04fe12f423384f509e20f848438219043e008ca1f918327ca0602052d3390021013600883cb0c9e17240269315014a098c1cb824d01da04b417a82010322443a076c263072e4c5429e85c90796193ca459221082214ac937849b0e62050a052c04d007e00442e483cb0c9e522c12683e1237a0de41bb84f90a564a942ba871f038609fa03fd22109ee050c06d404d804a01fc026856d014a005c0618e1b167a385a061c0d1006203540b98fa0814b030c076404d80fe00441e585c9073e098c052804d09f102960d680a480ff004432785c900fe03640a8864b03870864a1f407f8022193c2e4807f038604b40e681c903a217ea0e4c1c903a3124499c41c98392361413183cb0c9e1724a1f94ad0432512c13f86310ece15841c482a92942104c52841cd839217241e5864f2916073488785fb04321c9413f86310ece158413b931a839b07242e483cb0c9e522c0e9831d0ac207349318181007a526a0e6c64f287e128c20994a0825b) (q (ReplayFast.packedGroup 6 0x147a442d1800a3cba167c0051dd50b360028eec8593001472542c7800a3be2160c0051b650afe0028eee856f001477442b5800a3bd2158c0051de50abe0028e508557001479342a7800a3952151c0051b790a860028f40853f00146334299800a31a214ac0051b710a360028bbc850f00147894285800a3c42141c0051b6d0a060028db484ff0014787427d800a3c0213dc0051cbd09e60028e5a84ef00146cc4275800a3982136c005181909ae0028ef684bf00147a7425d800a3d5212cc0051ca5095e0028e5c84ab001472c4253800a3d6a128c0051ed1093e0028f0c848f00147a94241800a3c9211fc0051e5508ee0028f22846f001477f4233800a3c12118c0051e7d08ae0028f3c844f00146dd4225800a3d0a10fc0051e0d08760028f56842b00146e0420f800a3cda104c0051e99081e0028f58840b00147ae4203800a3cca0fbc0051e8907be0028f0283c700147a541df800a3d920eec0051ec107660028dc283af00147b141d5800a3ce20e8c0051e1107360028e4e8393001478f41c3800a3c720e0c0051df906fe0028f20835b001478a41a9800a3c5a0d2c0051ecd06860028dc8832f001479a4191800a3c620c4c00518f505fe0028bba82f300146374177800a313a0bac005190d05ce0028c8082d7001463a4169800a31420acc005191105560028c6c82a700146254151800a316a0a7c00518c505360028c76829700146034149800a30220a1c00518f105060028c8282771cc45904067a84a1f8c8f68066826b1cc41d783ad03de07942cc4131800a36fa096c41d251a18aa095c605094a139c4474127800a3c5c9738e56824700f40d24115ab4e450c1b541138b8218ec32341079ada173c06d8c3703c1040643c88a7225635bc6ca40f98cca03c62e781fb2a0503be28a9620816b3e4c05a40ed872e02de01f80b72c39038626d859c81bb079c082850881b3043406acd7703ea02fa067d1bd07a6185202fc2c300bd01f67b8839280370f1c1cb8f7100364cdc436807d2c1a2ccc69393ac819b17040f691088197170431d8b98818f00147af40ab806e02aa062c11119a502ae0f58517015601da061c45b081502fe22886912af102f6034835529fa501a033c4eb00cd00b61e585d5042219743188633051a418c1f38397011e06ac0a091da803b02449ed83cb0cba47a437d962f19d2023c00e802c81230f2c32e91e9118e17541088637191e009c04890ef22f60b548ed840f0ace007457a40918cba0f2c2ea808f01220e5caf340b7881a0dda059c2b908dd02c62e4948b0add020e1e7839b1ee2020a050c10d0381025e88781811edd02468f48211056a0a643b3406b83fe027a031c6890de2587a02dc3cb0c9e1724299926d0ab202b2008c3a7002101162ae81b0803300645bb402da4e22bd2011d567225a2cca00cd159231100463859206800b001400880231d12004401180051be200648078045005a33ac6768669007e4c5480d83311fb659141fc810701e601ba022c0050022008c7fc8e89002200640028023201e37c4a0388550fb600d40228403005a473446090e9036603f41fc80c7002e06a45968fda805b001400880231d12004401180051be20114016901b00b63fe429d8fdb203e12c43ee90f900d6018c802406b800a00440118ceb005a406c02d8ff919da02646f8853b1fb6407c25887dd10ae556c2cb901680c733ac67680990d1219e4345839d073206141d2901680b70044002802300f23a22016c011000a008c80f8e8900f23fe4002801100463a2400c8ced1be202c47ed817500c640141df8165005a4a74102823103da3fac59480ca805b00440028023200a00fc6f8803119d633b400c900f00d616fc1da92130bae17648d0808d081a405c1fd802d0122106402d94c529ce216456480a080c7008c008800501623f6c2b68ceb19da025a011c02300c64c542e483cb0c9e522c008923d27b608448f481f51962036c46386fb264e591c9e78155003a06ac646823a81534a94aa840a5aaa616a2049c3e316ed018e049802300320044052806319c6339c059901880c7004400c80230baa02a405b80bd289e018c01885d50796197446395090aa21f7496c84b10afa044432b4063a0163f4c32a8062817b331c66480b3200102de5e28bc71bda02ce108809a8153008c1e580190022306460a8e7f1d0a0e7432a9217266215d404c40a58baa024c1e580110ada02947438def20061974a2785b7037d029600880930ada0f2c00c80a5015202c4a278fd31fa21974463808f0aa23f3408892d88153024c052801100464f6c22885d5079601ac6098e7f06ae0efca278e79006606e428b938129561f4c3ec87d1105e1f2487c88572a12170c2e290fd28ca2c9c31c8325083610842aa82db0b15029600885d5079600646f48d9d1bce513c6f081eb0a2e50ec3f287dd09ae542431c86590bde1c2c6f9409b873a485c1e5803f013234042e985750b19024e09b802280c70f2c294943a80470f2c03182670c9e00440118cbf1986513c65880db118e140435a81810aba311c19b809300dd01fe32a83cb0aba0e6c1c7862d290e4c22031c011004639f400880231bca018c7fa86551fee17541e5944f2ac63f3c7f785290961018e00880231fee39f400880231bca02c4a278fce8047008c32783cb289e018c65880db118e) (ReplayFast.packedGroup 6 0x27ac0d58290802300ec13d8021054e013416f8275002209542298c0104ed00460218257009a0b7c13a870b007609ec31e8021054e17040018277002214ec0e5866f04b200d4a038403022a214c42581e509ae215c2f394d50a1e15446628a6480230f2413a804304ae00ec13d863d0021008601d80030042096429d839724c214bc029804115ea052440d829c8043010c12b803b04f6013416f8003004209e4201836910a6214426b912101de449c382871703ca0abc014825504b60bd427588b1059211a408b957f062a452a014c04304ae013416f8279007609ec1b488512242212c20183550b82000ca5e92b700520b22010c02108320e6c1e382770126095402a809d04e9015602682df006a100c274913f01a20bd2010c39b078e00ec13d804d05be010c12b8003029209b41c882770042015c01a805504ea18f4385809304aa100ca0384e9022a214c4288aff03ca135c89084592c46122c164850f01fa475c9208139033d015613b805504aa024e02682df08a600d41aa804304ae00ec13d85c10006100ca0384dd10962bfca5e8717059253dc15740558cd60f1c1cd8a2680a714ec015402981fa014a008c279009a0b7c021825704ea015412c851506d2100c429885109ae4484008802880ab09e413a86d5009a0b7c274804304ae1c2c001813300aa150c09f817b01250156a489261013e0f7c02a8b94813f2e3c5d48245296d015635b817a8087010c13d83cb0006052413680550c9e05940fc8be504ce194404f8ccb115d0156021827b0c9e0f2c001814904da01540fc8be504ce59a4122910f013e332c17c8739031e14b49a9824907e2029a02ac5c90c9e50fc0c585fa8087013416f800304ee0154021853b073609641538087806a501cab582f4808701543028003009a09dc16f808704b20e7c9918403280e214442a82f510d644843ed91dd01a213ac458883900860b2420c8395007a1432043c14904da000c334833080ab000c026866904ee0b7c051933304f2096401a94071096215c6a982a7078e0f9c26d805505e9013623880870077513c001403387c60f945b14019aa32559c9d640038006095400c82a7039a09dc9fd82f4800700ec12c80a9000609dc23882f5079200ec12c8019054e073401980d1222609e41ce866f0566582c13a804d0fa2215ca6a8551015a095c385863d0b1102b6337839d0a661da416c85b3039e5692054c02d04f5013693a82768077073417a8019054e013401d92ab10aa1f6cad08276809b09dc00c82a705ea0734025804d0176095a026c00304f60f2c16f82f500320a9c2e48089004a0abc16480e704860952005c00b0005006613b82f501a2073413b801904b2013413c8b1121c101360e68019009a0bd416f825904ee13ac1cd8033078e0156a03840301a2215489f87db083247740218390809b11c400c825904ee0f1c0e682f5000609ec02a839b2bc654442ae8655009a010c18e91dd26721f4cae5825680ab073400c825904f2146413b81b908e2000c13d82f501a20f1c32e8055020209d405486d509de44dc8a7915114c6297c2a481af267202b4247957914d608a45ac410185ea034412c80650fa62134894879f04ad02a6238800304f619740e6801904b209e428c827703720bd4068826d04ea1b54277913d015228d457182a90a924ce414b8271054a123c10940a9a26244b45194055839a09dc13c81b908e2000c13d82f501a2579c13a86d5028a44c489c8a2e803305241cb8019015209ec34e95e700a902a600c84710005021e001827a803309dc0a482df0032071c13d82f5010e4bec12b4087829217040808275056609540d883c10ab6040c1648087021e034c15740878b820f0408182c92aa6052413692b71106203c91481212aa202a420a808b010e1bfcafe4103a456040c092875a820304040a4826d0731040631e85c1072e09540d883c102021d342a8886680330b7c00c827704f207340dc8397078e052433483e709b60bd406880650fb21f5c3e491ed10d601545568255036248ac2a882c902961b442278d6f0b0d052e0a2814b145e2b3ca7380b125fd052e8a88a470af629140589234828b051456a405584ee0bd40688279039a06e41cb802304ea015436a8145a2a2292200cc27704f20b7c1cb81cd04ae145c0a2802304ea413436a870b00322daa0a2c2790a2e06e41cb83c70472095417a84dd036203442a880650fa61f641a287c9055e161400e863b04f5015613c839700462acc13a405380a60abc22982f5021e4fdc13b405389ba114c252957f04b609dc01a8bbf0e0a53a490f830f066a32a2005c40309ba114c0a582fb083a0c84004836b00020bd43158e1510ba05144358838801310741dd840309ba114c425885110ae219443591210c560e0416984b5089220e424180090016014c02a83290dda1a6414d956107da20cc27e86748643114c375946a810b0214b1a4005800a1d4218fc0050dc90c6600286b0862f00142cf4313800a0fda185c005249d0c260028a24860b00142894303800a52ca180c00518fd0bfe0028c6085fb001462c42fb800a302a17ac0051c990bce0028c7085e3001477d42ef800a3712176c0051b8d0bae0028f5085d3001477842e7800a31ca172c0051e8d0b8e0028f3a85c3001478542df800a395a16dc00518bd0b5e0028c5c85ab)))) (q (q (ReplayFast.packedGroup 6 0x157a026c10d1bfd010627780078daa00ca000c04d05de001c000821509ca0a02017c0e72aa1001e001804d010a001c04381310e2e0a540f9805f0ce200bc0ec80030002085400e82ed0c760a0408680ab050601040b2829d27f210c437e82a2810f021c003870500be19c401781d9000601a4000821509ee02fc113809105da17041e0863b13f220b426b80a7052a07b4a9b8b0f03e20c62053c02f0002017c33880bf044e024427b835103e64c643dd950d0619021e003870500be000410a845308b604c416084f7017e2aa42088226800f017c0008215010e001c229845b02620b0427b8614800f000c00380a70262043414040a7810e017c338802f03b2000c0348001042a13dc04882ed0b820f0431d8b9113f21cd4416829509ae07b42f54007810e017c338802f03b2000c0348001042a05fc1468007026213dc04882ed0b820f0431d80ab17222a6c4fc8283093250744164007800601a40008215090e21e40538007006e57041898282814f2b6c001405f8342000410a805f0262114c01781d900061b54053888124a60a02053c1a10002085402f813109be1c2c01781d90c8221bc3cb874b014e08442ea865d1609017e000805f010e0b0410a80030502200cac68f930545021e05f822680bf000405f822702fe033c02f402f810e00bc098953f00ea089a043c56d073a0c5a017c02f044e000c140810d000208542298d64805f000c140810d0002085429d828303d600dc03b87e3224254d497b4001800600040178226800303ac098800109ea021c17685c1000605fc1e482b3047207641cb863b0c4e47241518283052a02ec02080f3058103ae00084f50ce2021c176800302fe0f24367845d017e4854113819905660e5c9d681d90ac60a8c39a863b0c4e154c14a828303da07c458b4001800204c405f85f3044d02fe001802f809a01e2000c08705da068431e85c100060a0438584ed000207b40f58295050600bc3b8408580f2089a017c003115a448458480eb058100063858003021a18f42e09635010a470c45383fd000200bc01c88572aa20ddc151839d24120762052c73b1715021e03a802d044d01d604a8002809b01345f281f902ca05fc146866901b64d0401e86b50dee14b49a98075075a01ac12483f12cd2041c9454075850219a49a0850f01b61c14052804d2ade08f40ec8221044e07e42e782ed00ea085413b80871aee074c15193b703420ab407c8f9710a20c241068130814b01343028312810f013403a930117c900ce019857080eb01d4026c04d050501d61e4828d02fe173c1c3808703a501360268075262a013203ac56d062d013603a8665009a03c414a40758006068403a80a5026202fc10a84df0c0a029c0ec863f0cd209bc06d83e10c4502fe0d0804d052a01d4098803707920a0408684ed0cd2080405f8058814b0a0401b8075009a0a5409881a105da08047b787051f1213b4086911f1612085414782c080eb01341888294809b000c0f381d901ee199403a83cb0502042c2d0822702de085402682c12b1a0a8c1cb86cf014a04c2026c10b079617240bf80b1004a17ec0988705009a410a03ac0f70cca07640bf828d0006079c1628101050213d408585a1044e03ec29e8074820303dc33281d90006079c01b82150502042c2d08227020204c482187e322421dfcab84101842a0bb433281d909ee03ec81682a281f70f1caa740f7850203ec1e5800303420f2410a84430262029c1e382a3075a0b1408583430202344c9d8811904e64c0407b8a8a82030854ac682c081f70684001816d01f6193c1408101026206bc65888c70122060406d4101a086110c276870f0fc60854890828f16120b0207dc1a103b20bb431f80030cd203ec10a844302620a0409585cf037903ee0d081d905da18fc0018281068613bc36a80fb026213c400c8b8e81f7410c38787990fc9015e27b873100ad039e1fe86a081af039c23a80e7000600c406b80ef21c221543f39425208608dc075857c81df22940e040d783fe11c433483c901ce000c01880ef06da21543f3942502d2035c30093790afa0c245f6801f04b6511cabf40d781ce00f40ff86690ada035a077c03d03fe19a4073856d0a1e035e2fe957d02c650a4a0b800301ae22940f740d7800611c40778169045a08d446480d7105655fc05040ef914a000a073c0e70406000c13e94250fc21f5417f82d7245a06e407d828681cf093406f839707923dc43a740df849a000c0f78299284a19a43f087d5245a06e419881ac81770ef410540ad80f20b8a054c2b505e20b1c15f84e90daa051a01cc0390062089a053c1a1042a1d3417640a389ba51b204fc66903f9027604e8bd3055902760f181d71096215c9b788470409024e08f8260810f1804ac1405781be0794a5291950fc20ed4427849f0bf5002600492ac80ab22a4208935480a753cc026d1232ae1010e57d819d221d00ee1e484dd09d6087a01ad1a3038100a611583032a6e0752010c2d503ee1aac0d64011877604b2005c4e509de0812001c021054e013416f800304b2021c13b4003802219c400584f500420a9c01d827b0086095c02682df000614ec13c863b0aa609dc17a84eb01a22e2c52e94e70ad1002e01082a7007609ec02682df0086095c00182550016114c20e8259008214ec13c863b0aa64dbc42c8193141a) (q (ReplayFast.packedGroup 6 0xd610f827f03a20acc13e400d801a00bc0db828b02f900be024834680430a4c0648aca802b0b9c0ba82db05660622007c191037e0e841598286800f019401180030002003c126800708a61704034840b002a18ec010805300d21704229840b0c76008401884dd018a0f0401d84530062137406281eb078e0e747b89551005e02641fe8237057a02842af4021874207dc0f58020802b01a42e084530816001c00a803500a706b40f581ef0d420ff4043403588a600c426e80c50782170401a803b850a07040698103056d00d62e0802983d650ec3f284d70eba17a2010c02f03a1005603485c108a6102c06c8069035a07dc0f585170372008400a95c1114d001e22984a50b8201a429d829d09ba102c0fb863b000e078c33880532b821f74a1281ee800f14ec03485c108a6102c0fb863b0eda04cc26f84530b8201a4205800703ed003e01a83c108a6170403484dd00761f943ee87e310de21949dc9121001e00a4118870b0c7a1d3432d4029806a114c01884dd018a08ec3388029061618ec029c9f907c22732014c4a50ada0204086806725ee50e4301400f80d2170401d87dd27720d64007835b0fc644843f087d50fca135c0a882db0bb600c414381eb005215b4040810d01a2019c97b805300ba04bc09484050e1206d4957403ba84a09f201ac3c108a6170405e402380020194001805f006a029c011803b094a11c43348201010a173c07c953d047a32c406d866d013e1ad4059839706e214ac05482b92cc60c1c9e78305276e0562054c08508e2017c01a84a5014e008c334823d196202cc1cb80f90b9e599c100866d00020194001803b094a11c406f84f901424edc054958d04fd02ce06d86b51ada54f42e7820126460e7c12580e527b2056c2bb83f505ee1a1401e80f52289021602f80230cd200040328003006a029c01d85cf01f254f406d809f0e0a188c0ac8453006213745df80b7046100ee01d81f708a603e460081d680770c2c2528471078e0e5c01594d70b9e07ec6bb82bb03c20fd40594023814e00d40008003004600ec0ea8031047e0444042403b8006029c011823f022200d402f803b2c520e8422180bf03ad00ee00180a7004608fc02f8035000207dc11083a12aae410a011c001000600c4032803b00460a140dc80d70476039c883824081cf029c01a80d9894a085a06bd0e110aa1f9ca128236804700ec01180030002033c3f087d5109e0354077828681ab06e4870922d04f9008e02f802300ca000c01d8111017e000c00080cf0fba215c6a980de819f509482181c0817f19940008003006203ec26d80d48077008c02f8665006a114c0008003006211c42e7822103f251c405f82fd047659a4184803b1b1d02fe33281f90b9e51c4328870508a600c408880bf2cd200ec56d40bf88a60bfc27081688047029c01a84a500be000c23880650002008c69b80bf0a4206fa05fd0430fba1f8442b884f1aa643840f182170461008e01a800300ca000431f80bf019e0a140dc80230476438428c84a880470004001803500ca033c05384530e9a129460086d504820f1c1cb80230d1e2de2067c4df08a600c430540bf80be11c429040bb88e2079410083091045029e02f931500020194001805f006a19841e08453006213740539407017a2efc42a85bf0e0a1f9c62640a7806a0004001805f014e080c26e86610ada00c406c8080814f570cb08827c80b3005c107403580be016401a8003000215b400b9315161609f202cc0350006016405381ef021a232498a8202814f0f341cd8f710679020600b827c80b300d4112856d0006005c97d820e806b0004032800300b2020401a80a39616074201acd5310b249944269425255a19a413e8035247a05a41984081844a035c0fb4059878e0dfc00180010cd2028c0408059049a03ec1cb802b1ee2029c06b84f5098610940e881d70046013c1a1821b047e1c9c9e78a30814f00c410e821f037216f202cc37f010211c433483c70616035c10790e110aa1f9c65881f501b6016482186b50aee1d2415c93d881470dfc00180012c520c2c06b820f280e21543f39425043d02060c880d70741017e00080030062019402f81c30146081c1e482e128461f743f0885710d2029c06380791aa60b8c1728397005608e420c81a509d2034404040a38006028c053c53b0159028e252800300f20b8c14e82e52c220b8202fc0030002028c02f80c7037200c42de82e080bf081c00180310ada005c17182e1021a017c04340a38002000c01882e128461f843ea80a324ea0b92051c001000600c417094230fc21f540519459018d028e1708001000601e417183c9072e08e40d284ed0062508c3f1912123da043418092770686384404380d307fa507c1354065800600040188065048e093c05181df00f208ac7c9841105aa4acc93a82530fa603a4165926501fa088c16840a382e6019412386690002093c051822b08120724a9f8f93052e077416a82d10372079c60140a38cd20344018817300ae094414b84ef05a2042c1a1882680cb000403281df00f208ac127803116160b541e383972aa6508c3f19121021a4f7c2af82510472094a032c00100ca08aca0388550fce5094127406580ca4c540ee4065800200c412780d128462c2c3f080df0faa58a403281b90391021e1ce9532810b114c051405f87fa) (ReplayFast.packedGroup 6 0x1141cb955106f24bd42b0944f257100a6013802d0019009e00180790096009c171800300720754000827d00a60164278800d005234a43f094210405014e13e84a52c22080c1e3839b1f0628e4166405185624acc15f404b8022065c03a82ea804f015c13e80570022065c013845d07920152013c00305c6083c272804b0476042c0138603000200e4068807a804f0b8c00881970ada118c01395450116046468993d3045632a439e80c101560a1c16186c52a46060c1e381ab2a1a061c541404b841e139400182e30022065c08e804b059a180c09e80ff00d9012e01386d70456189c14340118006019c00882e10002001c585813705c900460338001000e0044a128b0b0fc6448409b82990cba0f2c1268471005a0844112809b166e023c120401180a6001c32e83cb000200c403381c103d601440f7804b00e6136c8f4802d27b61d2c10f84510021014632e83cb049a071c1cb955100a201c2039d06307e60742038c3e707fa03840374067815a019c0b68079000a001a033c471012a09f416b8287021a00dc0f580770fc21f544278001000e2c2c101808301aa0752030d1d50001007632783cb299a47a40fa801d0162065202fc3cb0cba0f9a02ec003044a13940f4863b006a0b92005c00b0005015e03c800280ab099c0064053a89e001a004c15302ee07bc13e8009043d013e27b8665026a0f9a024c0ff02160b3a023c0ff05d100ee001809d04a100ce000820305aa000c3348017001a07bc2b68057044a034404e80330c7e0f6c2634035a62a002c3348001006200340328019006a00ec0f780d10f3e00ce112803303c500ee8d1801502d210240e0403587ae46f200cc1f7043a58440e8400b9f260f1c005839b00f9002e0008065001a19a400c830b006a05ac068879f0016081436a863f052e07a43a482a9054a44c41a18b52806b19a43cf830b01a213941e380330462586c1b382f080671d3431f803522621e3200cc669043e09f404080570ada09fc3a684e30daa18fc26383e1196e00ca006c003001a001c032800100620064119803b002a0a8201dc007003208cc1e4800d0ada019401d82eb00f2170431d8127032e0e5c11c926104ba44b401a403b800e006401d4041a8c24de43f08b1d01c500ee119817902aa173c65880730a1e165417493e9032d006e01880148033006400d800d00ca000442384f108ba0f248e9803b00620054172403b85c207bc6a991a310b2070433495e9081209f200cc01b0032211c1704019801a006c00c8397108e02b201ac63f00810066278856d00c2583433880190ec2069200dc035049a003403286270c7617041e484f108ba474c0008031003600ec6a9801510b201540e0401b849a006a01dc1ef02364884120850f03da042c0c64035801a019431383c908ba00042b6809504fa0a1c01487e10faa48b40d985db024500a616b91d503da066c11d40159aa64b4c93a400d802a001c014803b09e200d4006403b85d605e419e825e8053005400380650b82000c01d825f056614ec12e81a90c7a00a201dc00109e200d48de800303a213c4018839703ee49d43e992650236185460f8070806b19bc1ce960a802b001c000800f0cde00540018031010200d4b06839b012a080c8449275050e1f4c93291d503da585c11d4035812a065a00ac00f002a065c017c017000500562788003079211748e98017067a0b8a007c30b0005003642380c6800f01940018023000e0034017800f0752025400a402f8002000c018800d02ee508c3f088690d8e1b0c0328023012a044c16d803b053d0036006800f0002000c011809500ca00c43748069005e48f40e08169046e09f42a6806f08b249440ed81ee805f0194000800d001e000c01894230fc644843f087d5021a008c04a86e90ada176c01a828702a208ec033804f245a492c18d81b3037600bc0b39677059900d60328001001a003c001803128461f7442b8d530fc221a401186e90ada00d401584190077000427580d12aa6112a01ac0010062508c3f191210fc21f5408681ad0532053c1208067009e48b4925854d063606ec0179677057d003e00180350002000c0118007008e012401d800f03ae13d404a81d52c160e5c58581f6801f000c0118007008e01240298095001d014e0008003004614ec04a803b046213d4b05839b1616080a024c191043a14ec04a820e808f01940118001000600c431e92f3006a508c08687e50fc6135c890912b27be0ff42878095008e0754a4883a0808f011c143839d06e9011e29d81cb29d608ea01ac1c103a214ec040400d80ca008c00183a900190086a4980a0801b000c01180650c4e008c03a800700460004001803100ca00d4a1187e509ae008400680cd0a22008401a803128461f8c89087e10faa04342758067245a492c02780c5211e0c6c0da81b7008e115c412402185e605040a682b302a100360008003000e00d40118065009e000c2e081eb006200d4a1187e509ae0084409800d04d209940da815f068e45cc0be400d800600d4086800d0636019a01dc6710cde075a010c7110a3617b2006c03128461f8c8f687e10faa1f94409810d03d60084006805d036e0d1c42288430fea13ac0ab80af00761c2422b8ada807701a4a1187dd2baa04340f5803b0b461cb201dc1eb00d20e8c22a87c102c205c443a87112bf1))) (q (ReplayFast.packedGroup 5 0x3400c8015000a08ac7c982d4800b0f2c00880190b92009400a856d000602240148033059a09f4118823b063e13bc1a1800101a20574404926501ba0012019c3cb0022193c2e4948b003200ae29e92210a56093493792c280530f2c008864f0b92522c27b83610e62573c11782190f7e18c4357850114aa528494384110275005600a8019002202241e585c9004a193c001802900925452014c01101120f2c2e48025000601bc11b8105034e0ccc0e04019801a019400c80290056007e00082d70022000c1e5864f0b92522c13e84eb284a1f843f187d5109e448406a828725f252b40ff8705003e2c24166402b805600a4008864f079600642b68003080646ec42a87e70066000406782370402025c46340338022000c20191bb10a244843278032805700a4008864f0006100c8dd8851224200ac140803389d60434026848b03ca1c14a1f402b8022000c20191bb10aa1f9c1e5864f0b92522ca12923d25f252b40ff850f0e0a007c03780a1034500a600c8197000208cc014802782aa0f2c008864f0b92522c00192f9295a07fc287801f008e4de200cc01500320a840089629035214f40aa83cb0c9e1724a4580ed021203ec1cb800305ba15d41558309023e23a40f382191511006600880150b920f2c016840100060004018864f291600fc00c837700be0ff426d84f9017609347b7871f016d0066008839701bd0056032800d8ada00442ed8605002a00640118605002205e40aa82a101da0f1c01583970d161a240068288803300543028003003205e40aa8131032e08cc068800d04121394b0d82e9004e00a60d490e1037256aa013c0110cd20034001803d03fe01ac02084a1061100663028006802b1814008800b0c0a004e0088003006a00ca008c027000600447c9953f237a00040188013001a019401480390032034400a863b00ba08941548ca909ca551405c812500a100e601480270022004c032800d000246f4a9f8f9303de074410f80390c76032c089855308a209fc25384f70ce20f5c0524039804e0044009806500521704001800d000254fc034840b24a20872014c0270022000c0098065000200c4a9f8f93018e0b9400a82e08027009c008953f016a0242008c01102620044175815502f2000c01380450542004c0f681eb0556076c0d44013802200a401c80450542000c1758247004e00fc1cb83790a1e08ccaa88415081a1704104815523aa1f943ee84d7002654dc174825f0a4e0612022c01105d600e412385c1000600a4104817900d2009caad80c310b20ba49328061287607b40d4854d055500e600882330796004401482090006009c01f96110542) (q (ReplayFast.packedGroup 4 0x4413e8847000e002c00980050006083cb0880008027004401a80028017001c00883cb0b92522c0158011000a0dfc00584db073e098a005c3cb0022001c2e48025059a002c0d7820e80170014001841d25da09f2003c00b001a001c009801f032d004e00280030002004c01682092c2208ca009c3cb00221724a45824d002a00641008013221d0066008816f07961724a458595002217241e5800506fe486c2fd806325a9005600a80110006000401885c90796100400e82010032486c2fd83fd0e0a0c2424440198022007410083cb0b920934002948b06fe49cc05880190eaa016a00cc0110a56093400c93ce803b09341e580110b92522c002837f287e443c03192730ab214ac05893cf281e0066952808d01250056126801107961724a4581e5221e0074009c5950021001e006800b00260014008800702f20554123813123460cc40d44013800e065a006c6690021002e001825f000a028c00040058022000c002800b0796193c0068013028600540ea803f1f260e5c07d96292aa20de412f84db07420ff40588037056a571c891941e802b004c002800f86ca003a009c00d0022002c2e4807f26710036008800503ee4c5401782028017002c0028003001a005c00893150bb6008c0cb400d8022176c011825e8017004c0058010800b) (ReplayFast.packedGroup 3 0xe15b400280010022000c98a80092c220202004c0070ada00440018017262a0bfc19e820e800f001c007800b00060024119800d004e004c83981a88027002c119800706ca00141bf801100060c2407f820105d20a3c0214009800a001c005836506fe000c452939f00120084184400d801e002c0028003048e006c098400b800e0d94002837f073e0034003800506fe0044001804f001e002c032803b0aa618fc5b68a570ac6534433d86e1159d002e0038011000600341e585c904c600946c6800b26f2143c0e2400f801e001a005c00300921ec411b4007802219a4003800b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38462 : (runProg 6 (evenMask 217) (s38462,get4 s38462 0) p38462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h85 h88 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7457 u80 80),(R u1 Z3 1)⟩,⟨(R u88 Z1136 88),Z4672,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2119 44),(R Z6026 u68 68),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2804 u102 102),(R Z6803 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z326,Z3747,Z7724,Z326⟩,⟨(R u91 Z1389 91),(R Z5078 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,(R Z6164 u71 71),Z2348,Z2348⟩,⟨(R u121 Z2935 121),(R (R Z6940 u70 70) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,Z4104,Z674,Z674⟩,⟨Z1542,(R Z5466 u36 36),Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z6378,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3150 121),(R (R Z7072 u71 71) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z908,Z4420,Z908,Z908⟩,⟨(R Z1786 u36 36),Z5799,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z6681,Z2665,Z2665⟩,⟨Z3274,Z7310,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3528,(R Z7487 u80 80),(R u65 Z25 65)⟩,⟨(R u88 Z1234 88),Z4728,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u44 Z2179 44),(R Z6061 u70 70),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2839,(R Z6846 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z507 74),Z3792,Z7756,(R u74 Z507 74)⟩,⟨(R u91 Z1423 91),Z5178,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),Z6274,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2951 57),(R Z6983 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4180,Z724,Z724⟩,⟨(R u27 Z1565 27),Z5591,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2563,Z6497,Z2563,Z2563⟩,⟨Z3187,(R Z7094 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z941 27),Z4488,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z5858,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2684,(R (R Z6720 u68 68) u70 70),Z2684,Z2684⟩,⟨Z3295,Z7357,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7533,(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5005,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),(R Z6096 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2870,(R Z6878 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z555 91),Z3830,Z7789,(R u91 Z555 91)⟩,⟨(R u85 Z1493 85),Z5307,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2412,(R Z6311 u80 80),Z2412,Z2412⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7005 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4268,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1618,(R Z5709 u36 36),Z1618,Z1618⟩,⟨Z2586,Z6546,Z2586,Z2586⟩,⟨Z3206,(R Z7139 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R Z1014 u24 24),Z4552,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1972 37),(R Z5968 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2703 37),(R (R Z6743 u68 68) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3651,Z7691,(R (R Z164 u8 8) u36 36)⟩,⟨Z1355,Z5040,Z1355,Z1355⟩,⟨(R u101 Z2310 101),(R Z6132 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u104 Z2897 104),(R (R Z6900 u70 70) u71 71),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z631,Z3875,Z631,Z631⟩,⟨Z1514,Z5404,Z1514,Z1514⟩,⟨Z2439,(R Z6337 u80 80),Z2439,Z2439⟩,⟨(R Z3099 u108 108),(R Z7034 u70 70),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4332 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5769 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,Z6586,Z2632,Z2632⟩,⟨Z3257,(R Z7168 u71 71),Z3257,Z3257⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4616,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5993 u68 68),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2766,(R (R Z6779 u68 68) u80 80),Z2766,Z2766⟩,⟨Z3375,(R Z7435 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3470,(R Z7474 u80 80),(R u1 Z8 1)⟩,⟨Z1168,Z4688,Z1168,Z1168⟩,⟨Z2148,(R (R Z6030 u70 70) u71 71),Z2148,Z2148⟩,⟨Z2811,(R Z6830 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3753,Z7728,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1393 91),(R Z5092 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),(R Z6168 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z6944 u70 70) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,⟨Z1546,(R Z5472 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6385,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3166,(R (R Z7078 u71 71) u80 80),Z3166,Z3166⟩⟩,⟨⟨Z920,Z4440,Z920,Z920⟩,⟨Z1799,Z5839,Z1799,Z1799⟩,⟨(R Z2672 u36 36),Z6694,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3278,Z7316,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7517,(R u65 Z32 65)⟩,⟨(R u88 Z1238 88),Z4928,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2214,(R Z6066 u70 70),Z2214,Z2214⟩,⟨Z2850,(R Z6852 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z511 74),Z3811,Z7760,(R u74 Z511 74)⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2386,Z6285,Z2386,Z2386⟩,⟨(R u57 Z2955 57),(R Z6989 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z731,Z4212,Z731,Z731⟩,⟨(R u27 Z1572 27),Z5607,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,Z6516,Z2571,Z2571⟩,⟨Z3194,(R Z7123 u71 71),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5869,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2689,(R (R Z6726 u68 68) u70 70),Z2689,Z2689⟩,⟨Z3302,Z7361,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7538,(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5018 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6106 u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6882 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z570,Z3837,Z7835,Z570⟩,⟨Z1502,Z5366,Z1502,Z1502⟩,⟨Z2418,(R Z6316 u80 80),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7022 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z781,Z4284,Z781,Z781⟩,⟨Z1629,Z5732,Z1629,Z1629⟩,⟨Z2590,Z6552,Z2590,Z2590⟩,⟨Z3210,(R Z7143 u71 71),Z3210,Z3210⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4568 u36 36),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5973 u68 68),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 Z2729 101),(R (R Z6747 u68 68) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3666,Z7695,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1371 27),Z5053,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),(R Z6136 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6922 u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z642,Z3881,Z642,Z642⟩,⟨Z1518,Z5412,Z1518,Z1518⟩,⟨(R u44 Z2447 44),(R Z6341 u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3103 u108 108),(R Z7054 u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4356,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5775 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,Z6600,Z2645,Z2645⟩,⟨Z3262,(R Z7172 u71 71),Z3262,Z3262⟩⟩,⟨⟨Z1113,Z4632,Z1113,Z1113⟩,⟨Z2064,(R Z6008 u68 68),Z2064,Z2064⟩,⟨(R Z2776 u38 38),(R (R Z6787 u68 68) u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3382,(R Z7441 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7478 u80 80),(R u1 Z15 1)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z4700,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u74 Z2161 74),(R Z6040 u70 70),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2821,(R Z6836 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z447 65),Z3763,Z7735,(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R Z5155 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,Z6239,Z2365,Z2365⟩,⟨(R u121 Z2943 121),(R Z6950 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z4148,Z691,Z691⟩,⟨Z1550,Z5491,Z1550,Z1550⟩,⟨Z2548,Z6389,Z2548,Z2548⟩,⟨Z3175,(R Z7084 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z927,Z4456,Z927,Z927⟩,⟨Z1813,Z5848,Z1813,Z1813⟩,⟨Z2676,Z6702,Z2676,Z2676⟩,⟨Z3282,Z7347,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7521,(R u1 Z36 1)⟩,⟨(R u88 Z1242 88),Z4945,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2221 u108 108),(R Z6080 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2855,(R Z6869 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u27 Z531 27),Z3817,Z7765,(R u27 Z531 27)⟩,⟨(R Z1469 u21 21),(R Z5270 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2398,(R Z6295 u80 80),Z2398,Z2398⟩,⟨(R u121 Z2975 121),(R Z6995 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R u91 Z1586 91),Z5636,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,Z6524,Z2578,Z2578⟩,⟨Z3198,(R Z7127 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z985,Z4520,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z5882 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2693,(R (R Z6730 u68 68) u70 70),Z2693,Z2693⟩,⟨Z3308,Z7367,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z7555,(R u1 Z101 1)⟩,⟨Z1329,Z5022,Z1329,Z1329⟩,⟨Z2276,(R (R Z6112 u71 71) u80 80),Z2276,Z2276⟩,⟨(R u88 Z2889 88),(R (R Z6890 u70 70) u71 71),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u44 Z583 44),Z3859,Z7840,(R u44 Z583 44)⟩,⟨Z1506,(R Z5377 u36 36),Z1506,Z1506⟩,⟨Z2430,(R Z6329 u80 80),Z2430,Z2430⟩,⟨Z3052,(R Z7026 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z789,Z4300,Z789,Z789⟩,⟨(R u88 Z1647 88),Z5737,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2594,Z6560,Z2594,Z2594⟩,⟨Z3233,(R Z7160 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4580 u36 36),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1998 101),(R Z5985 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2738 101),(R Z6769 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3351,(R Z7402 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3726,Z7702,(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z5062,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R Z6149 u71 71),Z2329,Z2329⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6928 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z654,Z3891,Z654,Z654⟩,⟨Z1530,(R Z5433 u36 36),Z1530,Z1530⟩,⟨(R u104 Z2463 104),(R Z6346 u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u121 Z3132 121),(R Z7062 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z887,Z4372,Z887,Z887⟩,⟨Z1752,(R Z5783 u36 36),Z1752,Z1752⟩,⟨Z2649,Z6661,Z2649,Z2649⟩,⟨Z3266,(R Z7298 u80 80),Z3266,Z3266⟩⟩,⟨⟨(R u88 (R u85 Z1122 85) 88),Z4644,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u121 Z2096 121),(R Z6017 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2780,(R (R Z6791 u68 68) u80 80),Z2780,Z2780⟩,⟨Z3388,(R Z7447 u80 80),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R Z7483 u80 80),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4712,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2170,(R (R Z6044 u70 70) u80 80),Z2170,Z2170⟩,⟨Z2830,(R Z6842 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z498 74),Z3780,Z7739,(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),Z5172,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6255,Z2374,Z2374⟩,⟨(R u57 Z2947 57),(R Z6956 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4164,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1558 27),Z5501,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2557,Z6394,Z2557,Z2557⟩,⟨Z3179,(R Z7090 u71 71),Z3179,Z3179⟩⟩,⟨⟨Z932,Z4472,Z932,Z932⟩,⟨Z1847,Z5852,Z1847,Z1847⟩,⟨Z2680,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2680,Z2680⟩,⟨Z3290,Z7351,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7527,(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4959,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u44 Z2227 44),(R Z6090 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2859,(R Z6874 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z546 91),Z3824,Z7782,(R u91 Z546 91)⟩,⟨(R u85 Z1481 85),Z5294,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,(R Z6307 u80 80),Z2406,Z2406⟩,⟨(R u121 Z2979 121),(R Z6999 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4252,Z766,Z766⟩,⟨(R u91 Z1596 91),Z5659,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2582,Z6532,Z2582,Z2582⟩,⟨Z3202,(R Z7133 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z1005,Z4536,Z1005,Z1005⟩,⟨Z1958,(R (R Z5956 u68 68) u70 70),Z1958,Z1958⟩,⟨Z2697,(R (R Z6737 u68 68) u71 71),Z2697,Z2697⟩,⟨Z3313,Z7385,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7562,(R u65 Z130 65)⟩,⟨(R u74 Z1347 74),Z5036,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2285 37),(R Z6128 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u104 Z2893 104),(R (R Z6896 u70 70) u71 71),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z618,Z3864,Z7850,Z618⟩,⟨Z1510,Z5399,Z1510,Z1510⟩,⟨Z2434,(R Z6333 u80 80),Z2434,Z2434⟩,⟨Z3074,(R Z7030 u70 70),Z3074,Z3074⟩⟩,⟨⟨(R Z801 u8 8),Z4316,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5750,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2616,Z6566,Z2616,Z2616⟩,⟨Z3245,(R Z7164 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u85 Z1086 85),Z4596,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 Z2045 104),(R Z5989 u68 68),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6775 u68 68),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3357,(R Z7408 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3742,Z7720,(R Z321 u8 8)⟩,⟨(R u91 Z1384 91),Z5067,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z6154 u71 71),Z2339,Z2339⟩,⟨(R u121 Z2931 121),(R (R Z6932 u70 70) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4088,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,Z5447,Z1536,Z1536⟩,⟨(R (R Z2484 u80 80) u108 108),Z6362,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R u121 Z3142 121),(R Z7066 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z898,Z4404,Z898,Z898⟩,⟨(R Z1761 u102 102),(R Z5787 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2656,Z6666,Z2656,Z2656⟩,⟨Z3270,(R Z7304 u80 80),Z3270,Z3270⟩⟩,⟨⟨(R u85 Z1128 85),Z4659,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2109 121),(R Z6021 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2797,(R Z6797 u68 68),Z2797,Z2797⟩,⟨Z3441,(R Z7451 u80 80),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z7458 u80 80),(R u1 Z5 1)⟩,⟨Z1139,Z4676,Z1139,Z1139⟩,⟨(R u44 Z2128 44),(R Z6027 u68 68),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2805 u102 102),(R Z6804 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z406,Z3749,Z7725,Z406⟩,⟨(R u91 Z1390 91),Z5082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),(R Z6165 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z6941 u70 70) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z4108,Z675,Z675⟩,⟨Z1543,(R Z5469 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2519 121),Z6379,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3155,(R (R Z7073 u71 71) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z911,Z4424,Z911,Z911⟩,⟨(R Z1787 u36 36),Z5819,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6689,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3275,Z7311,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,Z7512,(R u65 Z26 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4732,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2181,(R Z6062 u70 70),Z2181,Z2181⟩,⟨Z2840,(R Z6847 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z508 74),Z3794,Z7757,(R u74 Z508 74)⟩,⟨(R u91 Z1424 91),Z5179,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),Z6278,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2952 57),(R Z6986 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z726,Z4184,Z726,Z726⟩,⟨(R u27 Z1566 27),Z5595,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2565,Z6509,Z2565,Z2565⟩,⟨Z3188,(R Z7118 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R u27 Z945 27),Z4492,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z5863,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2685,(R (R Z6721 u68 68) u70 70),Z2685,Z2685⟩,⟨Z3296,Z7358,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7535,Z88⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5014 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2236 44),(R Z6098 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2881 u24 24),(R Z6879 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z557 91),Z3832,Z7794,(R u91 Z557 91)⟩,⟨Z1496,Z5320,Z1496,Z1496⟩,⟨Z2414,(R Z6312 u80 80),Z2414,Z2414⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7006 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4272,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1622,(R Z5713 u36 36),Z1622,Z1622⟩,⟨Z2587,Z6547,Z2587,Z2587⟩,⟨Z3207,(R Z7140 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4556 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1973 37),(R (R Z5969 u68 68) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2706 37),(R (R Z6744 u68 68) u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3661,Z7692,(R Z165 u36 36)⟩,⟨(R u27 Z1362 27),Z5044,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2311 101),(R Z6133 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u88 Z2898 88),(R (R Z6917 u70 70) u80 80),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z637,Z3876,Z637,Z637⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨(R u44 Z2441 44),(R Z6338 u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3100,(R Z7035 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z859 65),Z4344,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5771 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,Z6592,Z2641,Z2641⟩,⟨Z3258,(R Z7169 u71 71),Z3258,Z3258⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4620,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5996 u68 68),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2768,(R (R Z6782 u68 68) u80 80),Z2768,Z2768⟩,⟨Z3376,(R Z7438 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R Z7475 u80 80),(R u1 Z9 1)⟩,⟨(R (R Z1170 u21 21) u24 24),Z4692,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u74 Z2150 74),(R (R Z6031 u70 70) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2813,(R Z6833 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3754,Z7729,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1395 27),Z5147,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),(R Z6234 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z6945 u70 70) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z685,Z4128,Z685,Z685⟩,⟨Z1547,Z5474,Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z6386,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3172,(R (R Z7079 u71 71) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z922,Z4444,Z922,Z922⟩,⟨Z1801,Z5843,Z1801,Z1801⟩,⟨(R Z2673 u36 36),Z6696,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3279,Z7317,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7518,(R u65 Z33 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4929,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2217 u108 108),(R Z6077 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2852,(R Z6853 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u27 Z518 27),Z3813,Z7761,(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),Z5186,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6290,Z2388,Z2388⟩,⟨(R u57 Z2956 57),(R Z6990 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,(R Z4215 u36 36),Z732,Z732⟩,⟨(R u91 Z1580 91),(R Z5613 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z6517,Z2573,Z2573⟩,⟨Z3195,(R Z7124 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z977 91),Z4508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),Z5870,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2690,(R (R Z6727 u68 68) u70 70),Z2690,Z2690⟩,⟨Z3303,Z7364,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z7552,(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5019 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6109 u71 71) u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2886,(R (R Z6885 u70 70) u71 71),Z2886,Z2886⟩⟩,⟨⟨(R u44 Z572 44),Z3841,Z7836,(R u44 Z572 44)⟩,⟨Z1503,Z5370,Z1503,Z1503⟩,⟨Z2420,(R Z6325 u80 80),Z2420,Z2420⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7023 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z783,Z4288,Z783,Z783⟩,⟨(R Z1631 u24 24),Z5734,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2591,Z6554,Z2591,Z2591⟩,⟨Z3211,(R Z7144 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4572 u36 36),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5974 u68 68),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 Z2732 101),(R (R Z6764 u68 68) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3327,Z7397,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3668,Z7696,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1377 27),Z5055,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R Z6145 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u104 Z2902 104),(R Z6923 u70 70),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z643,Z3882,Z643,Z643⟩,⟨Z1524,Z5415,Z1524,Z1524⟩,⟨(R u44 Z2448 44),(R Z6342 u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3105,(R Z7057 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4360,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5776 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2646,Z6654,Z2646,Z2646⟩,⟨Z3263,(R Z7293 u80 80),Z3263,Z3263⟩⟩,⟨⟨Z1114,Z4633,Z1114,Z1114⟩,⟨(R u57 Z2067 57),(R Z6010 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2777 u38 38),(R (R Z6788 u68 68) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3384,(R Z7442 u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7479 u80 80),(R u1 Z16 1)⟩,⟨(R u88 Z1181 88),Z4704,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u74 Z2162 74),(R (R Z6041 u70 70) u80 80),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2824,(R Z6837 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z450 65),Z3767,Z7736,(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z5158,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z6249,Z2367,Z2367⟩,⟨(R u121 Z2944 121),(R Z6953 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4152 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1551,Z5492,Z1551,Z1551⟩,⟨Z2551,Z6390,Z2551,Z2551⟩,⟨Z3176,(R Z7085 u71 71),Z3176,Z3176⟩⟩,⟨⟨Z929,Z4460,Z929,Z929⟩,⟨Z1814,Z5849,Z1814,Z1814⟩,⟨Z2677,Z6704,Z2677,Z2677⟩,⟨Z3283,Z7348,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7522,(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4946,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2222,(R Z6082 u70 70),Z2222,Z2222⟩,⟨Z2856,(R Z6870 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z534,Z3818,Z7766,Z534⟩,⟨Z1470,(R Z5272 u36 36),Z1470,Z1470⟩,⟨Z2401,(R Z6296 u80 80),Z2401,Z2401⟩,⟨(R u121 Z2976 121),(R Z6996 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z739,Z4240,Z739,Z739⟩,⟨(R u91 Z1590 91),Z5647,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,Z6525,Z2579,Z2579⟩,⟨Z3199,(R Z7128 u71 71),Z3199,Z3199⟩⟩,⟨⟨Z989,Z4524,Z989,Z989⟩,⟨(R u101 Z1899 101),Z5910,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2694,(R (R Z6732 u68 68) u71 71),Z2694,Z2694⟩,⟨Z3309,Z7368,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7557,(R u1 Z103 1)⟩,⟨(R Z1330 u10 10),Z5026,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2278 37),(R Z6114 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2890,(R (R Z6891 u70 70) u71 71),Z2890,Z2890⟩⟩,⟨⟨(R u44 Z584 44),Z3860,Z7843,(R u44 Z584 44)⟩,⟨Z1507,(R Z5378 u36 36),Z1507,Z1507⟩,⟨Z2431,(R Z6330 u80 80),Z2431,Z2431⟩,⟨(R u44 Z3066 44),(R Z7027 u70 70),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z793,Z4304,Z793,Z793⟩,⟨(R Z1655 u80 80),Z5747,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2600,Z6561,Z2600,Z2600⟩,⟨Z3234,(R Z7161 u71 71),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1070 85),(R Z4584 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 Z2042 104),(R Z5986 u68 68),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u101 Z2740 101),(R Z6770 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3352,(R Z7405 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3727,Z7704,(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R Z5063 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,(R Z6151 u71 71),Z2332,Z2332⟩,⟨(R u57 Z2916 57),(R Z6929 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1531,Z5436,Z1531,Z1531⟩,⟨Z2464,(R Z6347 u80 80),Z2464,Z2464⟩,⟨(R u121 Z3136 121),(R Z7063 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z890,Z4380,Z890,Z890⟩,⟨Z1754,(R Z5784 u36 36),Z1754,Z1754⟩,⟨Z2651,Z6662,Z2651,Z2651⟩,⟨Z3267,(R Z7301 u80 80),Z3267,Z3267⟩⟩,⟨⟨(R u88 (R u85 Z1123 85) 88),Z4648,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u121 Z2100 121),(R Z6018 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2784,(R (R Z6792 u68 68) u80 80),Z2784,Z2784⟩,⟨Z3390,(R Z7448 u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R Z7484 u80 80),(R u65 Z21 65)⟩,⟨(R u88 Z1231 88),Z4716,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 Z2172 44),(R Z6046 u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2832,(R Z6843 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u74 Z501 74),Z3784,Z7740,(R u74 Z501 74)⟩,⟨(R u27 Z1404 27),Z5174,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u102 102),Z6256,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2948 57),(R Z6957 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z707,Z4168,Z707,Z707⟩,⟨(R u27 Z1559 27),Z5505,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2559,Z6398,Z2559,Z2559⟩,⟨Z3180,(R Z7091 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z933,(R Z4476 u36 36),Z933,Z933⟩,⟨(R u104 Z1850 104),Z5853,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2681,(R (R Z6715 u68 68) u70 70),Z2681,Z2681⟩,⟨Z3291,Z7352,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,Z7528,(R u1 Z45 1)⟩,⟨(R u88 Z1249 88),(R Z4969 u36 36),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u44 Z2229 44),(R Z6092 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2860,(R Z6875 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z548 91),Z3827,Z7784,(R u91 Z548 91)⟩,⟨(R u85 Z1482 85),Z5295,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2407,(R Z6308 u80 80),Z2407,Z2407⟩,⟨(R u121 Z2980 121),(R Z7000 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4256,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),Z5660,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2583,Z6534,Z2583,Z2583⟩,⟨Z3203,(R Z7134 u71 71),Z3203,Z3203⟩⟩,⟨⟨Z1009,Z4540,Z1009,Z1009⟩,⟨(R u37 Z1969 37),(R (R Z5958 u68 68) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2698,(R (R Z6738 u68 68) u71 71),Z2698,Z2698⟩,⟨Z3314,Z7386,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3645,Z7564,(R (R Z139 u68 68) u71 71)⟩,⟨(R u74 Z1350 74),Z5037,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2291 37),(R Z6129 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u88 Z2894 88),(R (R Z6897 u70 70) u71 71),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z619,Z3866,Z7852,Z619⟩,⟨Z1511,Z5400,Z1511,Z1511⟩,⟨Z2435,(R Z6334 u80 80),Z2435,Z2435⟩,⟨Z3089,(R Z7031 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R Z802 u8 8),Z4320,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5751,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2623,Z6568,Z2623,Z2623⟩,⟨Z3246,(R Z7165 u71 71),Z3246,Z3246⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4600,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5990 u68 68),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2753,(R Z6776 u68 68),Z2753,Z2753⟩,⟨Z3359,(R Z7409 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3743,Z7721,(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),Z5069,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,(R Z6155 u71 71),Z2341,Z2341⟩,⟨(R u121 Z2932 121),(R (R Z6935 u70 70) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1538,Z5451,Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6364,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3143 121),(R Z7067 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z901,Z4408,Z901,Z901⟩,⟨Z1762,Z5789,Z1762,Z1762⟩,⟨Z2658,Z6674,Z2658,Z2658⟩,⟨Z3271,(R Z7305 u80 80),Z3271,Z3271⟩⟩,⟨⟨(R u85 Z1130 85),Z4660,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2112,(R Z6022 u68 68),Z2112,Z2112⟩,⟨(R Z2800 u102 102),(R Z6800 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3443,(R Z7452 u80 80),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R Z7459 u80 80),(R u1 Z6 1)⟩,⟨Z1148,Z4680,Z1148,Z1148⟩,⟨(R u44 Z2129 44),(R Z6028 u68 68),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2806,(R Z6805 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),Z3750,Z7726,(R u1 Z417 1)⟩,⟨(R u91 Z1391 91),Z5083,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2351 u38 38),(R Z6166 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z6942 u70 70) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z679,Z4112,Z679,Z679⟩,⟨Z1544,(R Z5470 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z6380,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3158,(R (R Z7076 u71 71) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z913,Z4428,Z913,Z913⟩,⟨(R Z1788 u36 36),Z5820,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6690,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3276,Z7314,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7513,(R u65 Z27 65)⟩,⟨(R u88 Z1236 88),(R Z4911 u36 36),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2207,(R Z6063 u70 70),Z2207,Z2207⟩,⟨Z2841,(R Z6850 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z509 74),Z3799,Z7758,(R u74 Z509 74)⟩,⟨(R u91 Z1426 91),Z5180,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,Z6280,Z2382,Z2382⟩,⟨(R u57 Z2953 57),(R Z6987 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z728,Z4188,Z728,Z728⟩,⟨(R u27 Z1570 27),Z5601,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z6512,Z2568,Z2568⟩,⟨Z3192,(R Z7119 u71 71),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),Z4496,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),Z5864,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2687,(R (R Z6722 u68 68) u70 70),Z2687,Z2687⟩,⟨Z3300,Z7359,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z7536,(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5015 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2239 44),(R Z6100 u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6880 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u91 Z558 91),Z3833,Z7795,(R u91 Z558 91)⟩,⟨Z1500,Z5324,Z1500,Z1500⟩,⟨Z2415,(R Z6313 u80 80),Z2415,Z2415⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7007 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z778,(R Z4276 u36 36),Z778,Z778⟩,⟨(R Z1627 u24 24),(R Z5714 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2588,Z6548,Z2588,Z2588⟩,⟨Z3208,(R Z7141 u71 71),Z3208,Z3208⟩⟩,⟨⟨Z1019,(R Z4560 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1974 37),(R (R Z5970 u68 68) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2708 37),(R (R Z6745 u68 68) u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3321,Z7391,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3663,Z7693,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1364 27),Z5051,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2313 101),(R Z6134 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u104 Z2899 104),(R Z6918 u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z639,Z3879,Z639,Z639⟩,⟨Z1516,Z5408,Z1516,Z1516⟩,⟨(R u44 Z2442 44),(R Z6339 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3101 u108 108),(R Z7036 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4348,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1712,(R Z5772 u36 36),Z1712,Z1712⟩,⟨Z2642,Z6593,Z2642,Z2642⟩,⟨Z3259,(R Z7170 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z1095,Z4624,Z1095,Z1095⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z6005 u68 68),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2771,(R (R Z6783 u68 68) u80 80),Z2771,Z2771⟩,⟨Z3378,(R Z7439 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R Z7476 u80 80),(R u1 Z10 1)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z4693,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u74 Z2152 74),(R (R Z6032 u70 70) u71 71),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2815,(R Z6834 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3756,Z7731,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1396 27),(R Z5152 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,(R Z6236 u80 80),Z2356,Z2356⟩,⟨(R u121 Z2941 121),(R Z6948 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,⟨Z1548,Z5488,Z1548,Z1548⟩,⟨Z2537,Z6387,Z2537,Z2537⟩,⟨Z3173,(R (R Z7080 u71 71) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z924,Z4448,Z924,Z924⟩,⟨Z1811,Z5844,Z1811,Z1811⟩,⟨Z2674,Z6698,Z2674,Z2674⟩,⟨Z3280,Z7318,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,Z7519,(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1240 88),Z4934,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2219 u108 108),(R Z6078 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2853,(R Z6854 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z522 27),Z3814,Z7762,(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),Z5236,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R Z6293 u80 80),Z2389,Z2389⟩,⟨(R u121 Z2973 121),(R Z6991 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,(R Z4216 u36 36),Z733,Z733⟩,⟨(R u91 Z1584 91),Z5634,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,Z6519,Z2574,Z2574⟩,⟨Z3196,(R Z7125 u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z979 91),Z4512,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z5871,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2691,(R (R Z6728 u68 68) u70 70),Z2691,Z2691⟩,⟨Z3305,Z7365,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z7553,(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5020 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6110 u71 71) u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2887,(R (R (R Z6886 u70 70) u71 71) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u44 Z574 44),Z3854,Z7837,(R u44 Z574 44)⟩,⟨Z1504,Z5372,Z1504,Z1504⟩,⟨Z2427,(R Z6326 u80 80),Z2427,Z2427⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7024 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z784,Z4292,Z784,Z784⟩,⟨(R u88 Z1634 88),Z5735,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2592,Z6556,Z2592,Z2592⟩,⟨Z3219,(R Z7158 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z1030,(R Z4575 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1995 101),(R Z5975 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2734 101),(R Z6765 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3339,(R Z7400 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,Z7699,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1378 91),Z5058,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R Z6146 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u88 Z2903 88),(R Z6926 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z644,Z3884,Z644,Z644⟩,⟨Z1525,Z5417,Z1525,Z1525⟩,⟨Z2451,(R Z6344 u80 80),Z2451,Z2451⟩,⟨(R u57 Z3106 57),(R Z7058 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4364,Z883,Z883⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5779 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6657,Z2647,Z2647⟩,⟨Z3264,(R Z7296 u80 80),Z3264,Z3264⟩⟩,⟨⟨Z1115,Z4636,Z1115,Z1115⟩,⟨Z2086,(R Z6014 u68 68),Z2086,Z2086⟩,⟨(R Z2778 u38 38),(R (R Z6789 u68 68) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3385,(R Z7443 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3496,(R Z7480 u80 80),(R u1 Z17 1)⟩,⟨(R u88 Z1183 88),Z4707,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u74 Z2163 74),(R (R Z6042 u70 70) u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2827,(R Z6838 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z491 74),Z3775,Z7737,(R u74 Z491 74)⟩,⟨(R u27 Z1401 27),Z5165,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6253,Z2368,Z2368⟩,⟨(R u121 Z2945 121),(R Z6954 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z696 u10 10),Z4156,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1552,Z5493,Z1552,Z1552⟩,⟨Z2553,Z6391,Z2553,Z2553⟩,⟨Z3177,(R Z7086 u71 71),Z3177,Z3177⟩⟩,⟨⟨Z930,Z4464,Z930,Z930⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨Z2678,Z6710,Z2678,Z2678⟩,⟨Z3284,Z7349,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7525,(R u1 Z39 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4949,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u44 Z2224 44),(R Z6084 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2857,(R Z6871 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z541 91),Z3820,Z7767,(R u91 Z541 91)⟩,⟨(R u85 Z1475 85),(R Z5273 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2403,(R Z6305 u80 80),Z2403,Z2403⟩,⟨(R u121 Z2977 121),(R Z6997 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z740,Z4244,Z740,Z740⟩,⟨(R u91 Z1591 91),Z5649,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2580,Z6528,Z2580,Z2580⟩,⟨Z3200,(R Z7131 u71 71),Z3200,Z3200⟩⟩,⟨⟨Z992,Z4528,Z992,Z992⟩,⟨(R u101 Z1901 101),Z5946,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2695,(R (R (R Z6733 u68 68) u71 71) u80 80),Z2695,Z2695⟩,⟨Z3311,Z7383,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7559,(R u1 Z104 1)⟩,⟨(R Z1331 u10 10),Z5029,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2281 37),(R Z6125 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u104 Z2891 104),(R (R Z6892 u70 70) u71 71),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u44 Z585 44),Z3861,Z7846,(R u44 Z585 44)⟩,⟨Z1508,(R Z5379 u36 36),Z1508,Z1508⟩,⟨Z2432,(R Z6331 u80 80),Z2432,Z2432⟩,⟨(R u44 Z3069 44),(R Z7028 u70 70),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z796,Z4308,Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5748,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2604,Z6562,Z2604,Z2604⟩,⟨Z3239,(R Z7162 u71 71),Z3239,Z3239⟩⟩,⟨⟨(R u85 Z1073 85),(R Z4588 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 Z2043 104),(R Z5987 u68 68),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6773 u68 68),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3353,(R Z7406 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3729,Z7718,(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z5065,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,(R Z6152 u71 71),Z2335,Z2335⟩,⟨(R u57 Z2929 57),(R Z6930 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4080,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1532,Z5440,Z1532,Z1532⟩,⟨(R u104 Z2469 104),(R Z6348 u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u121 Z3137 121),(R Z7064 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z894,(R Z4384 u36 36),Z894,Z894⟩,⟨(R Z1759 u102 102),(R Z5785 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2652,Z6664,Z2652,Z2652⟩,⟨Z3268,(R Z7302 u80 80),Z3268,Z3268⟩⟩,⟨⟨(R u88 (R u85 Z1125 85) 88),Z4652,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u121 Z2102 121),(R Z6019 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2790,(R Z6795 u68 68),Z2790,Z2790⟩,⟨Z3410,(R Z7449 u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R Z7485 u80 80),(R u65 Z22 65)⟩,⟨(R u88 Z1232 88),Z4720,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 Z2175 44),(R Z6048 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2834,(R Z6844 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z504 74),Z3786,Z7754,(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),Z5175,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),Z6270,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2949 57),(R Z6958 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4172,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1560 27),(R Z5547 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2560,Z6494,Z2560,Z2560⟩,⟨Z3181,(R Z7092 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z934,Z4480,Z934,Z934⟩,⟨(R u104 Z1856 104),Z5854,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2682,(R (R (R Z6716 u68 68) u70 70) u80 80),Z2682,Z2682⟩,⟨Z3293,Z7353,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3604,Z7529,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1254,Z4972,Z1254,Z1254⟩,⟨(R u44 Z2230 44),(R Z6093 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2861,(R Z6876 u68 68),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z550 91),Z3828,Z7785,(R u91 Z550 91)⟩,⟨Z1483,Z5299,Z1483,Z1483⟩,⟨Z2409,(R Z6309 u80 80),Z2409,Z2409⟩,⟨(R u121 Z2981 121),(R Z7003 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4260,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),Z5704,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,Z6536,Z2584,Z2584⟩,⟨Z3204,(R Z7135 u71 71),Z3204,Z3204⟩⟩,⟨⟨(R Z1010 u24 24),Z4544,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1970 37),(R (R Z5960 u68 68) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2699,(R (R Z6739 u68 68) u71 71),Z2699,Z2699⟩,⟨Z3315,Z7387,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3647,Z7565,(R Z162 u8 8)⟩,⟨(R u74 Z1352 74),Z5038,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2304 101),(R Z6130 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6898 u70 70) u71 71),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z621,Z3868,Z621,Z621⟩,⟨Z1512,Z5401,Z1512,Z1512⟩,⟨(R u44 Z2436 44),(R Z6335 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3093,(R Z7032 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R Z803 u8 8),Z4324,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5752,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2626,Z6580,Z2626,Z2626⟩,⟨Z3247,(R Z7166 u71 71),Z3247,Z3247⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4608,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5991 u68 68),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2755,(R Z6777 u68 68),Z2755,Z2755⟩,⟨Z3372,(R Z7410 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3745,Z7722,(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),Z5070,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z6156 u71 71),Z2342,Z2342⟩,⟨(R u121 Z2933 121),(R (R Z6936 u70 70) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,⟨Z1539,Z5457,Z1539,Z1539⟩,⟨(R u57 Z2499 57),Z6365,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u121 Z3144 121),(R (R Z7068 u71 71) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z904,Z4412,Z904,Z904⟩,⟨(R Z1763 u102 102),Z5793,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2660,Z6677,Z2660,Z2660⟩,⟨Z3272,(R Z7306 u80 80),Z3272,Z3272⟩⟩,⟨⟨(R u88 Z1132 88),Z4664,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2117,(R Z6024 u68 68),Z2117,Z2117⟩,⟨(R Z2802 u102 102),(R Z6801 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3446,(R Z7455 u80 80),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R Z7460 u80 80),(R u1 Z7 1)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨(R u44 Z2131 44),(R (R Z6029 u70 70) u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2810,(R Z6829 u68 68),Z2810,Z2810⟩⟩,⟨⟨(R Z429 u10 10),Z3752,Z7727,(R Z429 u10 10)⟩,⟨(R u91 Z1392 91),Z5085,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2353 u38 38),(R Z6167 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2938 121),(R (R Z6943 u70 70) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,⟨Z1545,(R Z5471 u36 36),Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z6382,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3160,(R (R Z7077 u71 71) u80 80),Z3160,Z3160⟩⟩,⟨⟨Z918,(R Z4432 u36 36),Z918,Z918⟩,⟨Z1791,Z5828,Z1791,Z1791⟩,⟨(R Z2671 u36 36),Z6691,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3277,Z7315,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7516,(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R Z4927 u36 36),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2209,(R Z6064 u70 70),Z2209,Z2209⟩,⟨Z2847,(R Z6851 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z510 74),Z3810,Z7759,(R u74 Z510 74)⟩,⟨(R u91 Z1427 91),Z5183,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2385,Z6282,Z2385,Z2385⟩,⟨(R u57 Z2954 57),(R Z6988 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z729,Z4192,Z729,Z729⟩,⟨(R u27 Z1571 27),Z5605,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2570,Z6514,Z2570,Z2570⟩,⟨Z3193,(R Z7122 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z971 91),Z4500,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z5865,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R (R Z6725 u68 68) u70 70),Z2688,Z2688⟩,⟨Z3301,Z7360,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7537,(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5017 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),(R Z6105 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6881 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z565,Z3835,Z7834,Z565⟩,⟨Z1501,Z5326,Z1501,Z1501⟩,⟨Z2416,(R Z6314 u80 80),Z2416,Z2416⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7008 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z780,Z4280,Z780,Z780⟩,⟨(R Z1628 u24 24),Z5718,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2589,Z6550,Z2589,Z2589⟩,⟨Z3209,(R Z7142 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4564 u36 36),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z5972 u68 68) u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u37 Z2714 37),(R (R Z6746 u68 68) u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3322,Z7392,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3665,Z7694,(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1368 27),Z5052,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2316 101),(R Z6135 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u88 Z2900 88),(R Z6921 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z640,Z3880,Z640,Z640⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2445,(R Z6340 u80 80),Z2445,Z2445⟩,⟨(R Z3102 u108 108),(R (R Z7053 u71 71) u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4352,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1732,(R Z5774 u36 36),Z1732,Z1732⟩,⟨Z2644,Z6598,Z2644,Z2644⟩,⟨Z3260,(R Z7171 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z1112,Z4628,Z1112,Z1112⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6006 u68 68),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R Z2774 u38 38),(R (R Z6784 u68 68) u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3380,(R Z7440 u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R Z7477 u80 80),(R u1 Z11 1)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z4696,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨Z2160,(R Z6038 u70 70),Z2160,Z2160⟩,⟨Z2819,(R Z6835 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z443 65),Z3757,Z7732,(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R Z5153 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6237,Z2358,Z2358⟩,⟨(R u121 Z2942 121),(R Z6949 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z687,Z4144,Z687,Z687⟩,⟨Z1549,Z5490,Z1549,Z1549⟩,⟨Z2541,Z6388,Z2541,Z2541⟩,⟨Z3174,(R (R Z7081 u71 71) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z925,Z4452,Z925,Z925⟩,⟨Z1812,Z5847,Z1812,Z1812⟩,⟨Z2675,Z6701,Z2675,Z2675⟩,⟨Z3281,Z7343,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7520,Z35⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4942 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2220 u108 108),(R Z6079 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2854,(R Z6855 u68 68),Z2854,Z2854⟩⟩,⟨⟨(R u27 Z524 27),Z3816,Z7763,(R u27 Z524 27)⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨Z2392,(R Z6294 u80 80),Z2392,Z2392⟩,⟨(R u121 Z2974 121),(R Z6992 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z734,Z4224,Z734,Z734⟩,⟨(R u91 Z1585 91),Z5635,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,Z6520,Z2577,Z2577⟩,⟨Z3197,(R Z7126 u71 71),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z980 91),(R Z4516 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5872,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2692,(R (R Z6729 u68 68) u70 70),Z2692,Z2692⟩,⟨Z3306,Z7366,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7554,(R u1 Z100 1)⟩,⟨Z1307,Z5021,Z1307,Z1307⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6111 u71 71) u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u104 Z2888 104),(R (R Z6887 u70 70) u71 71),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z582,Z3858,Z7838,Z582⟩,⟨Z1505,(R Z5376 u36 36),Z1505,Z1505⟩,⟨Z2429,(R Z6328 u80 80),Z2429,Z2429⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7025 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z787,Z4296,Z787,Z787⟩,⟨(R u88 Z1641 88),Z5736,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2593,Z6558,Z2593,Z2593⟩,⟨Z3231,(R Z7159 u71 71),Z3231,Z3231⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4576 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1996 101),(R Z5976 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6768 u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3341,(R Z7401 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z264,Z3697,Z7700,Z264⟩,⟨(R u91 Z1379 91),Z5061,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R Z6148 u71 71),Z2325,Z2325⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6927 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z647,Z3886,Z647,Z647⟩,⟨Z1526,(R Z5421 u36 36),Z1526,Z1526⟩,⟨(R u44 Z2454 44),(R Z6345 u80 80),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u57 Z3112 57),(R Z7059 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z884,Z4368,Z884,Z884⟩,⟨(R Z1737 u38 38),(R Z5780 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2648,Z6658,Z2648,Z2648⟩,⟨Z3265,(R Z7297 u80 80),Z3265,Z3265⟩⟩,⟨⟨(R (R Z1117 u21 21) u24 24),Z4640,(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨(R u121 Z2093 121),(R Z6016 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2779 u38 38),(R (R Z6790 u68 68) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3386,(R Z7444 u80 80),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R Z7481 u80 80),(R u1 Z18 1)⟩,⟨(R u88 Z1228 88),Z4708,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2164 u108 108),(R (R Z6043 u70 70) u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2829,(R Z6839 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z497 74),Z3778,Z7738,(R u74 Z497 74)⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z6254,Z2371,Z2371⟩,⟨Z2946,(R Z6955 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z703 74),Z4160,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1554 27),Z5499,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,Z6393,Z2554,Z2554⟩,⟨Z3178,(R Z7089 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z931,Z4468,Z931,Z931⟩,⟨(R u104 Z1845 104),Z5851,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2679,Z6712,Z2679,Z2679⟩,⟨Z3285,Z7350,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,Z7526,(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4950,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u44 Z2226 44),(R Z6086 u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2858,(R Z6872 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z3823,Z7768,(R u91 Z544 91)⟩,⟨Z1477,(R Z5276 u36 36),Z1477,Z1477⟩,⟨Z2404,(R Z6306 u80 80),Z2404,Z2404⟩,⟨(R u121 Z2978 121),(R Z6998 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z747,Z4248,Z747,Z747⟩,⟨(R u91 Z1592 91),Z5656,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,Z6530,Z2581,Z2581⟩,⟨Z3201,(R Z7132 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z1003,Z4532,Z1003,Z1003⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z5954 u68 68) u70 70),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2696,(R (R Z6734 u68 68) u71 71),Z2696,Z2696⟩,⟨Z3312,Z7384,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7561,(R u65 Z129 65)⟩,⟨Z1344,Z5033,Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R Z6126 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u88 Z2892 88),(R (R Z6895 u70 70) u71 71),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3862,Z7849,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1509,Z5387,Z1509,Z1509⟩,⟨Z2433,(R Z6332 u80 80),Z2433,Z2433⟩,⟨(R u44 Z3072 44),(R Z7029 u70 70),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z799 u8 8),Z4312,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5749,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,Z6564,Z2606,Z2606⟩,⟨Z3240,(R Z7163 u71 71),Z3240,Z3240⟩⟩,⟨⟨(R u85 Z1075 85),Z4592,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5988 u68 68),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6774 u68 68),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3355,(R Z7407 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3732,Z7719,(R Z272 u38 38)⟩,⟨(R u91 Z1383 91),Z5066,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2336,(R Z6153 u71 71),Z2336,Z2336⟩,⟨(R u121 Z2930 121),(R Z6931 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4084 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1533,Z5443,Z1533,Z1533⟩,⟨(R u104 Z2475 104),Z6357,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u121 Z3138 121),(R Z7065 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z896,Z4400,Z896,Z896⟩,⟨(R Z1760 u102 102),(R Z5786 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2654,Z6665,Z2654,Z2654⟩,⟨Z3269,(R Z7303 u80 80),Z3269,Z3269⟩⟩,⟨⟨(R u85 Z1126 85),Z4656,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u121 Z2106 121),(R Z6020 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2792,(R Z6796 u68 68),Z2792,Z2792⟩,⟨Z3427,(R Z7450 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R Z7486 u80 80),(R u65 Z23 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4724,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u44 Z2177 44),(R Z6060 u70 70),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2837,(R Z6845 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z506 74),Z3787,Z7755,(R u74 Z506 74)⟩,⟨(R u91 Z1422 91),Z5177,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),Z6272,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2950 57),(R Z6982 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4176,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1564 27),Z5587,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2562,Z6496,Z2562,Z2562⟩,⟨Z3186,(R Z7093 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z935,Z4484,Z935,Z935⟩,⟨(R (R Z1868 u68 68) u108 108),Z5857,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2683,(R (R Z6717 u68 68) u70 70),Z2683,Z2683⟩,⟨Z3294,Z7356,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3613,Z7530,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4984,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),(R Z6094 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2864,(R Z6877 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z554 91),Z3829,Z7788,(R u91 Z554 91)⟩,⟨(R u85 Z1487 85),Z5303,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2411,(R Z6310 u80 80),Z2411,Z2411⟩,⟨(R u121 Z2982 121),(R Z7004 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4264,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z5708 u36 36),Z1606,Z1606⟩,⟨Z2585,Z6545,Z2585,Z2585⟩,⟨Z3205,(R Z7136 u71 71),Z3205,Z3205⟩⟩,⟨⟨(R Z1011 u24 24),Z4548,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1971 37),(R Z5966 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2700,(R (R Z6742 u68 68) u71 71),Z2700,Z2700⟩,⟨Z3316,Z7388,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3649,Z7688,(R (R Z163 u8 8) u36 36)⟩,⟨(R u74 Z1353 74),Z5039,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2307 101),(R Z6131 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2896,(R (R Z6899 u70 70) u71 71),Z2896,Z2896⟩⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨Z2438,(R Z6336 u80 80),Z2438,Z2438⟩,⟨Z3096,(R Z7033 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z833 1),Z4328,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5761 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,Z6584,Z2630,Z2630⟩,⟨Z3251,(R Z7167 u71 71),Z3251,Z3251⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4612,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z2054 104),(R Z5992 u68 68),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2764,(R Z6778 u68 68),Z2764,Z2764⟩,⟨Z3373,(R Z7434 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3746,Z7723,(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),Z5072,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R Z6158 u71 71),Z2345,Z2345⟩,⟨(R u121 Z2934 121),(R (R Z6937 u70 70) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,Z4100,Z673,Z673⟩,⟨Z1541,Z5463,Z1541,Z1541⟩,⟨Z2511,Z6377,Z2511,Z2511⟩,⟨(R u121 Z3149 121),(R (R Z7071 u71 71) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z906,Z4416,Z906,Z906⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨Z2662,Z6678,Z2662,Z2662⟩,⟨Z3273,Z7309,Z3273,Z3273⟩⟩,⟨⟨(R u88 Z1134 88),Z4668,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2118 44),(R Z6025 u68 68),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2803 u102 102),(R Z6802 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3452,(R Z7456 u80 80),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38462 ok38462)
