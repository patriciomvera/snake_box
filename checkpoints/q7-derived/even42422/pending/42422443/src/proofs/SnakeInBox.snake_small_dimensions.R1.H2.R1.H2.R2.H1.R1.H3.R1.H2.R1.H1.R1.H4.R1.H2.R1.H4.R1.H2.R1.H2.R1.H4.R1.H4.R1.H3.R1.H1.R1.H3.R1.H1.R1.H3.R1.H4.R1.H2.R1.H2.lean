import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 9445777885523826507802) (lf 57349)) (node (lf 8412526040113757855906) (lf 1117019160754192486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697964) (lf 1135009369001164858) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 6051198663690790535176) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 3482023) (lf 9445795912016963928112) (lf 92919001325701)) (node (lf 33538124898317) (lf 8264916049926136627228) (lf 33538124898317) (lf 33538124898317)) (node (lf 8486466154191170060422) (lf 1144052858045317244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007667) (lf 5682263784414951669772) (lf 1007667) (lf 1007667))) (node (node (lf 99516339658901) (lf 1144021518340046878) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645491191848) (lf 756691606333358110) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8043744303020015894674) (lf 98415820488718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816731) (lf 666610812995141646) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186389) (lf 116561320296506) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 1099008067021611234) (lf 129754385449002) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9482770506747171569856) (lf 9445426601454356086804) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1204363) (lf 3473729) (lf 8707709969688055742500) (lf 1204363)) (node (lf 15503581351) (lf 7379400274593406222360) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 1026926275673751616) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 8781343808202534502408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3359103) (lf 8707908146763358076998) (lf 1155085)) (node (lf 130304007577765) (lf 7379535384781250838556) (lf 130304007577765) (lf 130304007577765)) (node (lf 127556839325832) (lf 9298276031209849946212) (lf 127556839325832) (lf 127556839325832)) (node (lf 1728691) (lf 8559982881516640485388) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 1135014319756378152) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 8486276985408123666472) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 16577101844) (lf 6510272537) (lf 6510272537)) (node (lf 1153060609606975676) (lf 9445426598155821203470) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 855771350710796430) (lf 107215269527616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1126004373065261234) (lf 9371846803936382615596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143297191) (lf 1112516663926652988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 8781442893991406600212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3244363) (lf 1062946276330831914) (lf 172037)) (node (lf 97318121824393) (lf 9298023787849274884120) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575613) (lf 9371954905720602493000) (lf 12953575613) (lf 12953575613)) (node (lf 9298226494919463764140) (lf 1071931485487185928) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113811198828687) (lf 756690508633669660) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026184060971) (lf 900805694897848348) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925315) (lf 1044933528968298504) (lf 1925315) (lf 1925315)) (node (lf 16443547861) (lf 1044912086343565324) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 1144021519279570988) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002839869819446395028) (lf 954868685393625128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389353501) (lf 16577151002) (lf 8389353501) (lf 8389353501)) (node (lf 70927023841401) (lf 1152999578522697742) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1335331) (lf 123159530987616) (lf 1335331) (lf 1335331)) (node (lf 35738221977629) (lf 1144008871808729132) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731273269289) (lf 1112519965414375528) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277077) (lf 9445777882225291624468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3424613) (lf 1071986461069115434) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 8412426952121298173980) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1859779) (lf 117661972168790) (lf 1859779) (lf 1859779)) (node (lf 62129856946281) (lf 127552476479496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 1134992877333479452) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664227982) (lf 1026906484464451612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 1112492471449255948) (lf 13893165199) (lf 13893165199)) (node (lf 141303956185273) (lf 108861046964236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 1144021519413788718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 1117009267095699496) (lf 1368215) (lf 1368215)) (node (lf 8634112179769926238370) (lf 1062947929356861476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089889) (lf 8781541969884674048014) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 99517145063587) (lf 123158389456992) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 864790092018352180) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608659657) (lf 8559919828922833928200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424553) (lf 8781442897289941483546) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 891802890870800420) (lf 286727)) (node (lf 8412526040113757855876) (lf 136348770959472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 9298059838636526469184) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235))) (node (node (lf 756688309476966532) (lf 3252619) (lf 8781541995173441486908) (lf 756688309476966532)) (node (lf 26941055082509) (lf 8264925057125391384604) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 1035951067114553440) (lf 7047028807) (lf 7047028807)) (node (lf 2007267) (lf 6936642381429482881036) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 878304193193394216) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 774706004842872862) (lf 106114751766697) (lf 106114751766697)) (node (lf 134154714497172) (lf 1112492471583473678) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372081034554964132026) (lf 8559955861018387841038) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684861581) (lf 102263910432826) (lf 12684861581) (lf 12684861581)) (node (lf 16711688377) (lf 9371756731943835041836) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 135805658841130) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162371) (lf 8707601874500905631764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3178821) (lf 129753378816036) (lf 1597587)) (node (lf 22542605918217) (lf 9297870665461944008728) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 9298276011418640646208) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 7305649318299359805448) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918820095354028164) (lf 3539327) (lf 9445795924111591833670) (lf 918820095354028164)) (node (lf 103915460010125) (lf 837755300114546716) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 1144052852273938544) (lf 876635) (lf 876635)) (node (lf 8121131109) (lf 6493992581253686394892) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 864785695783780396) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 6641611585233067819048) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 1112518860265586708) (lf 8120967241) (lf 8120967241)) (node (lf 2089087) (lf 90169483231246) (lf 2089087) (lf 2089087))) (node (node (lf 12953313433) (lf 1135014321366990912) (lf 12953313433) (lf 12953313433)) (node (lf 1548349) (lf 116559776186412) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 1044943977214443590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 8707709960891962720276) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 1062952873400696874) (lf 11074084997)) (node (lf 97318121808009) (lf 963886878691082264) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 9371972920119112007752) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856897071) (lf 8781442887394336833544) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 927837191354310794) (lf 837755301926486044) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 963886878959517724) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478226382986) (lf 1071955126732570632) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 991351) (lf 6936768482219049484300) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 116559910625326) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 9298023796645367906344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489042972) (lf 1112518860668239898) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70927023808625) (lf 8560081961807954444302) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15235063971) (lf 14228217968) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311901) (lf 8412526041208705155118) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500738633) (lf 1153051258992459884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244315) (lf 90170288537626) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355901063) (lf 3424615) (lf 108863462883376) (lf 13355901063)) (node (lf 90067113590792198824411146) (lf 7084306414808068325404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 178127595175940) (lf 1035951073825439840) (lf 178127595175940) (lf 178127595175940)) (node (lf 62129856913457) (lf 8707908112678497615880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 837756401438113822) (lf 14161207443) (lf 14161207443)) (node (lf 3288719401) (lf 9150620974244193681436) (lf 3288719401) (lf 3288719401)) (node (lf 123159128408264) (lf 12013633548) (lf 123159128408264) (lf 123159128408264)) (node (lf 1121531563521933496) (lf 9445624755439914237964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025429) (lf 900827139937992756) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 1026913081534218280) (lf 1515577) (lf 1515577)) (node (lf 59930430971941) (lf 1153019921904435236) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002361) (lf 130851414065166) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229436579) (lf 1035953267949748324) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021037) (lf 1135006070466281524) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608430249) (lf 5682236760618164142088) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195179) (lf 8707709964190497603610) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1071946878649974820) (lf 1138821)) (node (lf 6912598055) (lf 139647305891952) (lf 6912598055) (lf 6912598055)) (node (lf 4362592287) (lf 1117009268706312256) (lf 4362592287) (lf 4362592287)) (node (lf 16846282987) (lf 9445399573259522048008) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502148) (lf 3449251) (lf 140750105870396) (lf 900812294652502148)) (node (lf 59926672416781) (lf 9297942725255005323292) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 8707529812508821061644) (lf 2023651) (lf 2023651))) (node (node (lf 7822122132367603810436) (lf 1026913083346157608) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995961004) (lf 864777997390446622) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839151175) (lf 1044933529370951694) (lf 5839151175) (lf 5839151175)) (node (lf 8658067517) (lf 6051225688587089690638) (lf 8658067517) (lf 8658067517))) (node (node (lf 10551816850382935736334) (lf 1135009370007896122) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9150449853405299277976) (lf 954868685662060588) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 61029942616135) (lf 1112497971423395888) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 891794094777778196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8781695104366632828964) (lf 872488965)) (node (lf 57727649128457) (lf 9297933715856727310360) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 1008922878186094664) (lf 1581121) (lf 1581121)) (node (lf 130307900350637) (lf 8781388844198808289288) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171471) (lf 116561320017944) (lf 140753058660456) (lf 1171471)) (node (lf 846773498580074636) (lf 954868684588318748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794253) (lf 806225706286743560) (lf 1794253) (lf 1794253)) (node (lf 7852564533) (lf 8560027917512914272268) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 1026915282369413164) (lf 1253401) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 783718701655769128) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1549304248956157976) (lf 806234503587856410) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 141304358887615) (lf 9445471634152094990350) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100780697) (lf 1035937878545055816) (lf 15100780697) (lf 15100780697)) (node (lf 68723839311931) (lf 9371909854331165917228) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500755045) (lf 15839158380) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 8707754996888236507156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 738671712145571973) (lf 3178845) (lf 1153030364848504874) (lf 738671712145571973)) (node (lf 128104447385737) (lf 116558434009112) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559293) (lf 1117002666804641864) (lf 17248559293) (lf 17248559293)) (node (lf 110621361578709332567638062) (lf 8707709954294892953608) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288457225) (lf 116558702665756) (lf 3288457225) (lf 3288457225)) (node (lf 131403519221903) (lf 116558702444572) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 806229005090111500) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 8707655913298387664908) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 1035923581135798318) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 8486403086197690269736) (lf 1515671) (lf 1515671)) (node (lf 1056865) (lf 1153019921233346586) (lf 1056865) (lf 1056865)) (node (lf 70927023743041) (lf 103363622961166) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528357437477) (lf 138552693317756) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570745373) (lf 9371846805035894243374) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642281) (lf 5460866824533992112136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 10335109146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899020807) (lf 3260781) (lf 127555160834096) (lf 4899020807)) (node (lf 1417261) (lf 8486258964412544385052) (lf 1417261) (lf 1417261)) (node (lf 12027664488512367419398) (lf 1117018066141511780) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 70926084186161) (lf 9445804897225986129928) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182728842672787832836) (lf 1035935127282958366) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7583703087) (lf 1134992876326748188) (lf 7583703087) (lf 7583703087)) (node (lf 15034056904) (lf 1112516660705427468) (lf 15034056904) (lf 15034056904)) (node (lf 8389615675) (lf 140746884644876) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1035935128759353396) (lf 4093878299) (lf 4093878299)) (node (lf 8120639541) (lf 1035920280788975656) (lf 8120639541) (lf 8120639541)) (node (lf 107598678076773038304280612) (lf 103366105989162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969537) (lf 9445777878926756741134) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517145063557) (lf 1117018061242564708) (lf 99517145063557) (lf 99517145063557)) (node (lf 139101174472885) (lf 9371846811632964010042) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904835670185) (lf 6936615357632695353352) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326251) (lf 8781541976481743814682) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8707655926492527198244) (lf 1138823)) (node (lf 15503532199) (lf 1144050654123114616) (lf 15503532199) (lf 15503532199)) (node (lf 8523341883) (lf 1008911877164236864) (lf 8523341883) (lf 8523341883)) (node (lf 59930565189677) (lf 6936669400828223897608) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 352267) (lf 3219847) (lf 127556637229126) (lf 352267)) (node (lf 59927477723149) (lf 954862087518453788) (lf 59927477723149) (lf 59927477723149)) (node (lf 15638012103) (lf 9150621013826612281444) (lf 15638012103) (lf 15638012103)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309060) (lf 92368305782824) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 6641602578033813061672) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 806234503185203220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067180221) (lf 7305604285601620901902) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546511) (lf 1026926277485690944) (lf 10671546511) (lf 10671546511)) (node (lf 94905178124558541550665754) (lf 954873083708637228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777095) (lf 1071953475719815216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 1071938082556952596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 846773490995822634) (lf 1409392645)) (node (lf 89464347826477860678565896) (lf 9297969744653746339864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806492703664705601592) (lf 1135023667752697928) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135037413930598604) (lf 891787497708011528) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301854223) (lf 1116999920173121560) (lf 9445795942803289505896) (lf 5301854223)) (node (lf 1062952877763625100) (lf 9371810766343270563868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794255) (lf 1112485874110955528) (lf 1794255) (lf 1794255)) (node (lf 16712114357) (lf 792710503452721164) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 1116999921515298860) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322458773) (lf 9297969753449839362088) (lf 134702322458773) (lf 134702322458773)) (node (lf 745499) (lf 1112492472388780058) (lf 745499) (lf 745499)) (node (lf 1153061709118619838) (lf 9529802766) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 123155906789528) (lf 1144024265844047944) (lf 123155906789528) (lf 123155906789528)) (node (lf 33539064438813) (lf 1035922479812231212) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454243913) (lf 17181892736) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522833) (lf 130851816718356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 17180917802) (lf 4764852231)) (node (lf 128105521160329) (lf 1116976278525575192) (lf 128105521160329) (lf 128105521160329)) (node (lf 17248559281) (lf 9372062992111659581512) (lf 17248559281) (lf 17248559281)) (node (lf 1144045712696983726) (lf 8560181037701221892104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 149536802701320) (lf 85771236016156) (lf 149536802701320) (lf 149536802701320)) (node (lf 1071961176731410598) (lf 1008892085954936860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695943) (lf 98415686270988) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 103363488743436) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 1116988374428614702) (lf 120407060603027) (lf 120407060603027)) (node (lf 1466519) (lf 963886879764824104) (lf 1466519) (lf 1466519)) (node (lf 15369789603) (lf 891811143516471332) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590849) (lf 9445579720543152078862) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714830349899516968988) (lf 7379535397975390371892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 108807751456828358694338600) (lf 6493884492663606050824) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 1153006175592464410) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3309935) (lf 8707908134668730171440) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 6641602571436743295004) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023044231) (lf 138552693194864) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323209264) (lf 6936615359831718608908) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10182836931263069331460) (lf 1116999920575774750) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4362477609) (lf 9372080982320913285148) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 1112519959240359948) (lf 14295916691) (lf 14295916691)) (node (lf 16980599019) (lf 9445795892225754628108) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 1135014320561684532) (lf 4093878285) (lf 4093878285)) (node (lf 8120639529) (lf 7379481350381815316524) (lf 8120639529) (lf 8120639529)) (node (lf 134706081112293) (lf 1466410) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 7305604288900155785236) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229502117) (lf 1144039659006836836) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971885) (lf 9150611983537613340730) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150634525732254580904) (lf 8707502788712033533960) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309873) (lf 130852219371546) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 8781713113267584204826) (lf 155653)) (node (lf 8412490009117514285188) (lf 1117019164512288870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 954873085050814528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8255283307) (lf 666607514460258312) (lf 8255283307) (lf 8255283307))) (node (node (lf 110511187370117) (lf 3539313) (lf 108864268189756) (lf 110511187370117)) (node (lf 59927477723179) (lf 6641611578635998052380) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486466157489704943750) (lf 1117010363386036310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525703317) (lf 878296496611885096) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 9297915704756752678942) (lf 97318524526761) (lf 97318524526761)) (node (lf 16376307922) (lf 135799215833102) (lf 16376307922) (lf 16376307922)) (node (lf 17114816699) (lf 6493920524759159963662) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 1026922978950807610) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 954862088592195628) (lf 16711622837) (lf 16711622837)) (node (lf 9003074085041039229092) (lf 135805524607018) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157564759124213952) (lf 738671705568083988) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1335435) (lf 3506497) (lf 108862657576996) (lf 1335435)) (node (lf 15503515783) (lf 954848893110288408) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 1116998268758130752) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 9445426594857286320136) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020136461) (lf 3383707) (lf 8781695123058330501190) (lf 3020136461)) (node (lf 103915728511117) (lf 954865386053386268) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 1117019159479058534) (lf 745551) (lf 745551)) (node (lf 9224480056518695862450) (lf 8781343810401557757964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 774711502401011752) (lf 1532083) (lf 1532083)) (node (lf 8120885321) (lf 1044933529773604884) (lf 8120885321) (lf 8120885321)) (node (lf 1153060609606910140) (lf 738668407033200654) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10671595673) (lf 1116998270033264704) (lf 10671595673) (lf 10671595673)) (node (lf 9224227824150620029082) (lf 963886880033259564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394310) (lf 1071960072789655603) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3260747) (lf 891816085010481194) (lf 303109)) (node (lf 128104984289447) (lf 954873082366459928) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575601) (lf 8486529204579442917448) (lf 12953575601) (lf 12953575601)) (node (lf 1135037413527748780) (lf 1152996279987814408) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206178758790) (lf 878294296783290396) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 9150485866255372320796) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 1112516660436992008) (lf 1925339) (lf 1925339)) (node (lf 16443547829) (lf 1062926485121482764) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393353) (lf 878300895061114926) (lf 12416393353) (lf 12416393353)) (node (lf 9002857884217955877012) (lf 8412580081105698816040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402653) (lf 1044933530176258074) (lf 8389402653) (lf 8389402653)) (node (lf 70927023841393) (lf 6936768483318561112078) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 2885984291) (lf 125358553784420) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311925) (lf 9372062976718496792620) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642341) (lf 1153049059969204328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 8781713109969049321492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3457381) (lf 1153052355081388074) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 9150296715071022415900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 21744091208) (lf 1117010369560117334) (lf 21744091208) (lf 21744091208)) (node (lf 70926084202605) (lf 129751499767816) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 891811141905858572) (lf 16040714383) (lf 16040714383)) (node (lf 1153058410315284712) (lf 8560181039900245147660) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618172539877081226) (lf 837768496066019380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 1135023665605214248) (lf 2023591) (lf 2023591)) (node (lf 1876069) (lf 1112518861339328548) (lf 1876069) (lf 1876069)) (node (lf 70926621089857) (lf 9445624756539425865742) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125905424130211) (lf 1117015865977405536) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 9298023803242437673012) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108608659625) (lf 8707493781512778776584) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457321) (lf 7305757414586021543962) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 11006197796) (lf 286739)) (node (lf 1368103) (lf 136352529055856) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 15906726115) (lf 8559955857719852957704) (lf 15906726115) (lf 15906726115))) (node (node (lf 900803497552822404) (lf 3375481) (lf 127555966140476) (lf 900803497552822404)) (node (lf 59926672416805) (lf 8412499009715336232988) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 1117015860944175200) (lf 4899528713) (lf 4899528713)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 878307491728326696) (lf 99516339626117) (lf 99516339626117)) (node (lf 864788446912544936) (lf 9371720695450234617886) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134154714497172) (lf 12013649934) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 8707529813608332689422) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 107214866874426) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416524441) (lf 7084387488397454164012) (lf 12416524441) (lf 12416524441)) (node (lf 1099008067021611172) (lf 140749501890602) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227907) (lf 8781388850795878055956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3195205) (lf 130852890460196) (lf 1597603)) (node (lf 26940786647049) (lf 954855490180153368) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 9372062987713613070400) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 90169080578056) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828891447050372) (lf 878288798956634136) (lf 9445804931310846591046) (lf 918828891447050372)) (node (lf 130304812884133) (lf 9150422815860589019164) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486246157188972554) (lf 9372081032898448162936) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 8121131061) (lf 6936714439023520940044) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 900827139401121836) (lf 10671546503) (lf 10671546503)) (node (lf 33538661720085) (lf 7084333443002902364200) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510157849) (lf 1071938082557026324) (lf 6510157849) (lf 6510157849)) (node (lf 14093889002893577470062) (lf 8560027918612425900046) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 15100797081) (lf 1144021520621748288) (lf 15100797081) (lf 15100797081)) (node (lf 35738222026805) (lf 1117009267364134956) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870067985174806694) (lf 1071965570347876403) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 8781496937186935144468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 1071960072789655594) (lf 10000375941)) (node (lf 128104984289445) (lf 1008922874964869144) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953559225) (lf 1035937872975020104) (lf 12953559225) (lf 12953559225)) (node (lf 69826572574767) (lf 7305757404690416893960) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574514024582) (lf 864776899690758172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 1008922875233304604) (lf 131403519221927) (lf 131403519221927)) (node (lf 1941709) (lf 1112519958971924488) (lf 1941709) (lf 1941709)) (node (lf 1040503) (lf 7305703363693911605260) (lf 1040503) (lf 1040503))) (node (node (lf 32437673615379) (lf 116561320198190) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515699) (lf 9371810772940340330536) (lf 1515699) (lf 1515699)) (node (lf 191323345469468) (lf 1071941381091909658) (lf 191323345469468) (lf 191323345469468)) (node (lf 70927023808609) (lf 8707655914397899292686) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1017911383462019235) (lf 14228676720) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 33538661785629) (lf 810743597954924590) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500738601) (lf 1153052358504087662) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277083) (lf 8707601877799440515098) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 8560181059691454447664) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 7379454319987958022172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 21744091140) (lf 1117015867118256224) (lf 21744091140) (lf 21744091140)) (node (lf 70926084202545) (lf 8781695088973470040072) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7748434236364146507923) (lf 116561320067102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 9298194926834138529820) (lf 62125695688745) (lf 62125695688745)) (node (lf 13826097352) (lf 9396215820) (lf 13826097352) (lf 13826097352)) (node (lf 1153058410315186360) (lf 127552744914956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378261) (lf 116561320247348) (lf 1946378261) (lf 1946378261)) (node (lf 4362543157) (lf 9150611973642008690728) (lf 4362543157) (lf 4362543157)) (node (lf 7047258149) (lf 1153057305299779620) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002337) (lf 140747018862606) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413531813) (lf 1035953271707844708) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899593) (lf 6051171642093026263048) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 8781496940485470027802) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1153011673150603300) (lf 1204357)) (node (lf 11342766243) (lf 139651063988336) (lf 11342766243) (lf 11342766243)) (node (lf 8523358271) (lf 1135023667215827008) (lf 8523358271) (lf 8523358271)) (node (lf 1126030764565946594) (lf 6051225685288554807304) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 106507) (lf 3473785) (lf 8707908141265799938108) (lf 106507)) (node (lf 33538124849165) (lf 6862999529118679597084) (lf 33538124849165) (lf 33538124849165)) (node (lf 860233) (lf 9372063005305799114848) (lf 860233) (lf 860233)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309074) (lf 1026927928699289640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105564995961000) (lf 954873082769113118) (lf 105564995961000) (lf 105564995961000)) (node (lf 118211661586583) (lf 1112516660839645198) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389500989) (lf 693632410759413774) (lf 8389500989) (lf 8389500989))) (node (node (lf 10671579287) (lf 1135014320964337722) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 864785693971841068) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 12013928496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326211) (lf 9932455956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 9445777891021384646692) (lf 1409359877)) (node (lf 89464347826477860678582308) (lf 9371720692151699734552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 70922862567473) (lf 1026937276695609416) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127639725) (lf 9445471630853560107016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080497671) (lf 1008913529116033048) (lf 140753327095916) (lf 2080497671)) (node (lf 1062952877965025444) (lf 8412580074508629049372) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925325) (lf 806229004821676040) (lf 1925325) (lf 1925325)) (node (lf 16980582645) (lf 8707601870102859120652) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677893641) (lf 1026927928967725100) (lf 1677893641) (lf 1677893641)) (node (lf 103916265447573) (lf 9297942731852075089960) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1112479278249050138) (lf 1794139) (lf 1794139)) (node (lf 140204578824383) (lf 792711602964348942) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15101075613) (lf 109964249923656) (lf 15101075613) (lf 15101075613)) (node (lf 33539064504365) (lf 8486529189186280128556) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273498697) (lf 16577822828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440913) (lf 8781541973183208931348) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3195229) (lf 15570108458) (lf 1105927)) (node (lf 101716705222793) (lf 1117009266021957656) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953526449) (lf 1135017065582559304) (lf 12953526449) (lf 12953526449)) (node (lf 131407411994799) (lf 8781496930589865377800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288440841) (lf 116561320050716) (lf 3288440841) (lf 3288440841)) (node (lf 131403384938639) (lf 1117009266290393116) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 1112473779751305228) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 8781442889593360089100) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957988797898440714) (lf 1035935128356700206) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 900812291967615016) (lf 2023609) (lf 2023609)) (node (lf 2105569) (lf 98417296883748) (lf 2105569) (lf 2105569)) (node (lf 70927023611969) (lf 8560136005003482988558) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 138552693776508) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 1008922876441264174) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129453998121) (lf 5682227753418909384712) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 1044919782924959770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751668233) (lf 3309933) (lf 129754184122416) (lf 2751668233)) (node (lf 26941055131685) (lf 756690506821730332) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736546106405347334) (lf 1135032464651026532) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 70926084153393) (lf 5460875833932270125068) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10182836931263069331474) (lf 86870747643934) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703017) (lf 1144000075715706908) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519826) (lf 1062947927746248716) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8523833451) (lf 8707908114877520871436) (lf 8523833451) (lf 8523833451))) (node (node (lf 33537050976269) (lf 107214464221236) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 9150620980841263448104) (lf 4362543145) (lf 4362543145)) (node (lf 130307766132963) (lf 135802302988330) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358772929) (lf 9445804900524521013262) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229469349) (lf 1117018065000661092) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557073053) (lf 1008922877246570554) (lf 106115557073053) (lf 106115557073053)) (node (lf 1117020816129425608) (lf 7305550239107557474312) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457325) (lf 9445624763136495632410) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8781442902787499622436) (lf 1204359)) (node (lf 11745419427) (lf 1144050657881211000) (lf 11745419427) (lf 11745419427)) (node (lf 8523341871) (lf 9150593972437638709312) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478765) (lf 84671522357256) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155211) (lf 3391869) (lf 129755660517446) (lf 1155211)) (node (lf 90673421238059478307602444) (lf 810733702350274588) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 1117018059967430756) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 6936669403027247153164) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 107213658914856) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 7379472340983537303592) (lf 483379) (lf 483379)) (node (lf 135254360244374) (lf 98416223141908) (lf 135254360244374) (lf 135254360244374)) (node (lf 141304224653501) (lf 84671925010446) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819095695) (lf 1026927930309902400) (lf 12819095695) (lf 12819095695)) (node (lf 105016045559963) (lf 8412616112101741101100) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 12617932860) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211529) (lf 1153002877057581076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 891809487940616234) (lf 2483134469)) (node (lf 97318121824421) (lf 954868684319883288) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806492703664705601584) (lf 1144030867007455304) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1135037413930598572) (lf 9127149576) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5301985295) (lf 1134990678310223896) (lf 9445804950002544263272) (lf 5301985295)) (node (lf 8707709976289488437388) (lf 954873082634895388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925327) (lf 846775145363636232) (lf 1925327) (lf 1925327)) (node (lf 16980549861) (lf 846753699786473484) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 1135001673426501676) (lf 10268893321) (lf 10268893321)) (node (lf 6936804533563976614036) (lf 8486340035802906968104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569883) (lf 891811142845382682) (lf 14698569883) (lf 14698569883)) (node (lf 1153061708850118846) (lf 1044913185855193102) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 123158188507292) (lf 1144024269602144328) (lf 123158188507292) (lf 123158188507292)) (node (lf 68723570860077) (lf 9150620983040286703660) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243881) (lf 1062977067421630568) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178773) (lf 140747421515796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 1062977062656868394) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 6198817663272125448220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 9372081006510169096264) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1076488969238724782) (lf 8707754990291166740488) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 107212853608476) (lf 1204243) (lf 1204243)) (node (lf 1071953480082833550) (lf 9298167905236374257692) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1958095) (lf 135799081615372) (lf 1958095) (lf 1958095)) (node (lf 8658034793) (lf 8560136003903971360780) (lf 8658034793) (lf 8658034793))) (node (node (lf 6862900449933387776138) (lf 1116999921649516590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 1008922876038610984) (lf 1564839) (lf 1564839)) (node (lf 15772475619) (lf 12013830180) (lf 15772475619) (lf 15772475619)) (node (lf 70926889525345) (lf 108861181181966) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88255274414894044026257412) (lf 1026938372113596502) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187765) (lf 837768494254080052) (lf 106115557187765) (lf 106115557187765)) (node (lf 108807751488355205487591464) (lf 6936606350433440595976) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 6936768489915630878746) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001325703) (lf 3342703) (lf 8781695110963702595632) (lf 92919001325703)) (node (lf 33538124898341) (lf 6862963500321660567580) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486466157489772093634) (lf 139652204839024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132188991536) (lf 7305550241306580729868) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 99516071190675) (lf 1134993976845107230) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 6420223629252828135454) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 1153057303689166860) (lf 14698602707) (lf 14698602707)) (node (lf 16980599003) (lf 9445804899425009385484) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 1144021519816441908) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 954858790057263148) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132901) (lf 2023466) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956119745) (lf 84672327663636) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125905692565637) (lf 1144039662764933220) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100905971869) (lf 1035930176393625658) (lf 139100905971869) (lf 139100905971869)) (node (lf 1117020816129196200) (lf 8781289765007005958152) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375413) (lf 140747824168986) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 792723697592254500) (lf 286725)) (node (lf 8412526037914533249156) (lf 1135033563021803622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 900825486107148352) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315742763) (lf 6493920521460625080328) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261111941) (lf 3391859) (lf 8560181066288524214332) (lf 110512261111941)) (node (lf 59926403964941) (lf 7084333436405832597532) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 666609713483513868) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 878297596123529256) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 7084324430306089467934) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295908500) (lf 1112485874513608718) (lf 14295908500) (lf 14295908500)) (node (lf 16846250171) (lf 6936642382528994508814) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312397) (lf 1026927929907249210) (lf 10537312397) (lf 10537312397)) (node (lf 12953526441) (lf 810742498443296812) (lf 12953526441) (lf 12953526441)) (node (lf 1062977070778040484) (lf 130849266098218) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157564758855778496) (lf 7305649324896429572116) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597579) (lf 3522881) (lf 8707755005684329529380) (lf 1597579)) (node (lf 8486285992611741450374) (lf 6641539518842936737816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325103) (lf 1135012667536048192) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 738665108498317320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 9445777909713082318918) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 8264979100320919928860) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 1135043453861691504) (lf 876623) (lf 876623)) (node (lf 2007157) (lf 9445426597056309575692) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 878297596391964716) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 9150359772062875484200) (lf 1466531) (lf 1466531)) (node (lf 5839069209) (lf 1112516661242298388) (lf 5839069209) (lf 5839069209)) (node (lf 1139548161054703804) (lf 6493992582353198022670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12953313437) (lf 1116999922857476160) (lf 12953313437) (lf 12953313437)) (node (lf 1126003273486450842) (lf 1008922876307046444) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076870068535266394278) (lf 1071960077420576828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 103364025614356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 12616957994) (lf 9463472261)) (node (lf 128104447402121) (lf 900803495874592792) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744817) (lf 1026930673720262728) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 96766150443016) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 878297595318222876) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026049810447) (lf 9298059818845317169180) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794187) (lf 1062947927477813256) (lf 1794187) (lf 1794187)) (node (lf 16443416757) (lf 1071933684510441484) (lf 16443416757) (lf 16443416757))) (node (node (lf 828746454143238280) (lf 878304193596047406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 8486367057400671240232) (lf 516153) (lf 516153)) (node (lf 191323345518682) (lf 1112516661644951578) (lf 191323345518682) (lf 191323345518682)) (node (lf 70927023841377) (lf 7305703364793423233038) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2886000675) (lf 125358554243172) (lf 2886000675) (lf 2886000675)) (node (lf 35738221912093) (lf 7084360467899201519662) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454227529) (lf 1153057309863182440) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490073) (lf 9445804903823055896596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3359079) (lf 103365904662576) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 9297870667660967264284) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 21743861764) (lf 1135024768069632086) (lf 21743861764) (lf 21743861764)) (node (lf 62129856946225) (lf 130851011411976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 9371972895929856196636) (lf 3288719405) (lf 3288719405)) (node (lf 15101190345) (lf 1112497969007476748) (lf 15101190345) (lf 15101190345)) (node (lf 9445854497302812360888) (lf 8707754992490189996044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 878304193998700596) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 8412724196293774934056) (lf 2023575) (lf 2023575)) (node (lf 7315693667) (lf 1071946878650048548) (lf 7315693667) (lf 7315693667)) (node (lf 70926620958785) (lf 127552879132686) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413499043) (lf 1135030264486920288) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 9298059832039456702516) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835915977) (lf 9445363544462503018504) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522857) (lf 103364428267546) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9518673074317735018500) (lf 3391803) (lf 1044925280483098660) (lf 9518673074317735018500)) (node (lf 3154452519) (lf 138547794247792) (lf 3154452519) (lf 3154452519)) (node (lf 4362592315) (lf 1026937276158738496) (lf 4362592315) (lf 4362592315)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3408249) (lf 129754989428796) (lf 900812293645844612)) (node (lf 33538393350157) (lf 783712104586002460) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 1135030259722092640) (lf 7047028807) (lf 7047028807)) (node (lf 2007219) (lf 81373255860236) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 900827139132686376) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544936) (lf 7084333437505344225310) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16376307860) (lf 9530433550) (lf 16376307860) (lf 16376307860)) (node (lf 8658067565) (lf 8781316789903305113614) (lf 8658067565) (lf 8658067565))) (node (node (lf 846763051944411276) (lf 1116994971498381370) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622825) (lf 9297996777246626889772) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 140754065293354) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 9445471637450629873684) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 140748495257636) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 6641602569237720039448) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325167) (lf 9372081002112122585152) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 8560027915313891016712) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 918828892453707914) (lf 878296495538143256) (lf 129757942218856) (lf 918828892453707914)) (node (lf 130303739076749) (lf 9297996768450533867548) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695949) (lf 135805658841139) (lf 1695949) (lf 1695949)) (node (lf 8389566565) (lf 7305649320498383061004) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 116561320181804) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 8264925063722461151272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 1071955127537877012) (lf 8120967193) (lf 8120967193)) (node (lf 115457138711704186634747966) (lf 8707601871202370748430) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15101075615) (lf 116561655914568) (lf 15101075615) (lf 15101075615)) (node (lf 35738222026797) (lf 1135023665873649708) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908841) (lf 15570722920) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 108861583835156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 13288128554) (lf 11074117765)) (node (lf 101716168319113) (lf 1026937273474383896) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559217) (lf 9150620998433449492552) (lf 12953559217) (lf 12953559217)) (node (lf 69826438291503) (lf 103363220307976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1006739465) (lf 900805696709787676) (lf 1006739465) (lf 1006739465)) (node (lf 105015240155279) (lf 1026937273742819356) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679501) (lf 806222408020246540) (lf 1679501) (lf 1679501)) (node (lf 974951) (lf 96766418878476) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 1026916381881040942) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 954873083440201768) (lf 1564857) (lf 1564857)) (node (lf 191323345518620) (lf 1071955127940530202) (lf 191323345518620) (lf 191323345518620)) (node (lf 70927023808577) (lf 8781442890692871716878) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 136353670062200) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 954873083842854958) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139051561) (lf 1153057310265835630) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293467) (lf 8781388854094412939290) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 8707755012281399296048) (lf 7305658333200028598407)) (node (lf 90068884532267570048622602) (lf 954855490448588828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1630279) (lf 1135030265627770976) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 9445777875628221857800) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 9371981903129110954012) (lf 4362477615) (lf 4362477615)) (node (lf 15034073292) (lf 16577036300) (lf 15034073292) (lf 15034073292)) (node (lf 2056315) (lf 129751768203276) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 1026919680415924276) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 9298185926231953539112) (lf 3825639465) (lf 3825639465)) (node (lf 7852630117) (lf 98418102239274) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002305) (lf 8707908115977032499214) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95119098552453) (lf 125353654616164) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557138605) (lf 900822187572265018) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899561) (lf 639585916695986184) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260715) (lf 108861986488346) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 6936768495413189017636) (lf 1335429)) (node (lf 11745435815) (lf 1135043454868357240) (lf 11745435815) (lf 11745435815)) (node (lf 4228341807) (lf 1144030866470584384) (lf 4228341807) (lf 4228341807)) (node (lf 1941613) (lf 693629112224530440) (lf 1941613) (lf 1941613))) (node (node (lf 122891) (lf 3539321) (lf 9445777904215524180028) (lf 122891)) (node (lf 59927477723173) (lf 7084360458003596869660) (lf 59927477723173) (lf 59927477723173)) (node (lf 598025) (lf 9372081019704308629600) (lf 598025) (lf 598025)) (node (lf 2023603) (lf 9445399575458545303564) (lf 2023603) (lf 2023603))) (node (node (lf 7822230218758660702340) (lf 1035920282600914984) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995944616) (lf 9371846796239801221150) (lf 105564995944616) (lf 105564995944616)) (node (lf 135254360342726) (lf 1071934784022142990) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672658419772) (lf 6493947546356924235790) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10671579279) (lf 116561118584896) (lf 10671579279) (lf 10671579279)) (node (lf 33539064422427) (lf 9150449846254446313516) (lf 33539064422427) (lf 33539064422427)) (node (lf 131407277777123) (lf 16577331248) (lf 131407277777123) (lf 131407277777123)) (node (lf 3514795) (lf 1044916484390076436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 8781713118765142343716) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 954862087250018328) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 11806208975238779568176) (lf 116561655234632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104127590605) (lf 792708304429465608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 1026904287253135384) (lf 140753461313646) (lf 3154239495)) (node (lf 1062946280693858444) (lf 864776897878818844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679499) (lf 806234502379896840) (lf 1679499) (lf 1679499)) (node (lf 16712114405) (lf 8781388846397831544844) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 107213927350316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 8412526037910170271784) (lf 101716973625493) (lf 101716973625493)) (node (lf 745555) (lf 135800021139482) (lf 745555) (lf 745555)) (node (lf 1153061709118619886) (lf 846754799298101262) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 15101075609) (lf 1117002671837872200) (lf 15101075609) (lf 15101075609)) (node (lf 33539064504349) (lf 1026915280557473836) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273498665) (lf 15973376110) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457297) (lf 127553281785876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 15838576682) (lf 1006706695)) (node (lf 128105521225897) (lf 1135023664531472408) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 1144024264971518024) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773452463) (lf 9445579717244617195528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 149536802717708) (lf 1026906486276390940) (lf 149536802717708) (lf 149536802717708)) (node (lf 131404458745999) (lf 1135023664799907868) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 806234502648332300) (lf 5302181903) (lf 5302181903)) (node (lf 2023655) (lf 9445525676248111906828) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 95666840666158) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 9150485872852442087464) (lf 1564851) (lf 1564851)) (node (lf 6913040483) (lf 135800692228132) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 8707709957593427836942) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894341157) (lf 139652204945534) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 9150611976940543574062) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500509225) (lf 6051162634893771505672) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 1062934181702877210) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899151881) (lf 3342701) (lf 130853695766576) (lf 4899151881)) (node (lf 33538393350187) (lf 9150341751067296202780) (lf 33538393350187) (lf 33538393350187)) (node (lf 127008023060679) (lf 1144039663905783908) (lf 127008023060679) (lf 127008023060679)) (node (lf 111225898279995991999184944) (lf 5682236762817187397644) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10182836929063844724740) (lf 107212987826206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362477613) (lf 9298275991627431346204) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 1112518859728715788) (lf 14430150867) (lf 14430150867)) (node (lf 8523833403) (lf 8781695091172493295628) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 1116999922052169780) (lf 1946329101) (lf 1946329101)) (node (lf 4362543129) (lf 1116985074618597416) (lf 4362543129) (lf 4362543129)) (node (lf 128108474425509) (lf 108863664209962) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751841) (lf 6493947549655459119124) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905424130181) (lf 1135032459752079460) (lf 125905424130181) (lf 125905424130181)) (node (lf 139101174472877) (lf 1135023666813173818) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117020816129425576) (lf 78074452492296) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440943) (lf 127553684439066) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 103365099356196) (lf 1335431)) (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 8559982879317617229832) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171595) (lf 3416479) (lf 130855172161606) (lf 1171595)) (node (lf 103915728511141) (lf 9297969746852769595420) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 1135032458745348196) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 7305604284502109274124) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 1116985075893731368) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 8264916056523206393896) (lf 417827) (lf 417827)) (node (lf 6510272585) (lf 846775146168942612) (lf 6510272585) (lf 6510272585)) (node (lf 139104664527037) (lf 8559982882616152113166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 1035935129564659776) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 900814490990870572) (lf 138001394393243) (lf 138001394393243)) (node (lf 128108608413863) (lf 16577429564) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3342663) (lf 11811553322) (lf 106501)) (node (lf 92919941079177) (lf 8412580072309605793816) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806492703664705568816) (lf 963880278936961096) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1067481769849749676) (lf 1044909887320309768) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370723245044522893318) (lf 1135014318682636312) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 8412616103305648078876) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 12013600776) (lf 1695883) (lf 1695883)) (node (lf 16980549845) (lf 891789696731267084) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 1135014320024813612) (lf 10268876937) (lf 10268876937)) (node (lf 9002857885867424759972) (lf 837761897184313384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 1112497969947000858) (lf 16846119067) (lf 16846119067)) (node (lf 1148555360443678910) (lf 1062927584633110542) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123158188507288) (lf 117661972848726) (lf 123158188507288) (lf 123158188507288)) (node (lf 68723570860061) (lf 1116987273641852972) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500755017) (lf 1071984262045827123) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195157) (lf 8707908119275567382548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1071984262045827114) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 6346391615862070296604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 1008923978503028822) (lf 1630403) (lf 1630403)) (node (lf 1144045712696787118) (lf 8781541966586139164680) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1543675923) (lf 1116978478823964700) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176731410574) (lf 9371954881531346681884) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695887) (lf 1112485874379390988) (lf 1695887) (lf 1695887)) (node (lf 113643749955258445950943288) (lf 8707709956493916209164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043492070650799079562) (lf 1135002772938129454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 1026937274548125736) (lf 1564823) (lf 1564823)) (node (lf 15504007331) (lf 16577232932) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525313) (lf 8560181040999756775438) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88255274414894044227608580) (lf 1135024766928781398) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557187757) (lf 9297996781644673400884) (lf 106115557187757) (lf 106115557187757)) (node (lf 108807751488355205353373736) (lf 7305541231908302716936) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375401) (lf 96767358402586) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110511187370119) (lf 3441009) (lf 9445777897618454413360) (lf 110511187370119)) (node (lf 24741897609229) (lf 7084324429206577840156) (lf 24741897609229) (lf 24741897609229)) (node (lf 7896134315035445444742) (lf 1135043459767304312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007733) (lf 78074720927756) (lf 1007733) (lf 1007733))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703081) (lf 6641584558137745408030) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 1112470481350590478) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 5682263785514463297550) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361549) (lf 864793392365174842) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 134705812644005) (lf 127555362160682) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410592) (lf 8707556838504631844884) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436549) (lf 126453166243942) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 9150620990736868098106) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117020815994978472) (lf 9445372551661757775880) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391797) (lf 8707908122574102265882) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 846766893926006820) (lf 155655)) (node (lf 8412526040113556504708) (lf 1144040762276560998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 9150485886046581620800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7449960491) (lf 6936642379230459625480) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261243017) (lf 3424627) (lf 8707755018878469062716) (lf 110512261243017)) (node (lf 33538393350181) (lf 954858788983521308) (lf 33538393350181) (lf 33538393350181)) (node (lf 598087) (lf 1026943867859796064) (lf 598087) (lf 598087)) (node (lf 2056437) (lf 6493920523659648335884) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 878300894658461736) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783081) (lf 954857689606094878) (lf 106114751783081) (lf 106114751783081)) (node (lf 134154714497172) (lf 846775145766289422) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846119099) (lf 81373390077966) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 1035935129162006586) (lf 12684861589) (lf 12684861589)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 1099005867797004452) (lf 130853897093162) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 1157563659344150720) (lf 90169885884436) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1335443) (lf 3547567) (lf 127554355527716) (lf 1335443)) (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 1144019866925006912) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 6493992579054663139336) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907278172292) (lf 3473791) (lf 8781713137456840015942) (lf 774704907278172292)) (node (lf 130304007577741) (lf 8486340029205837201436) (lf 130304007577741) (lf 130304007577741)) (node (lf 647179) (lf 1144050653250650224) (lf 647179) (lf 647179)) (node (lf 8389599349) (lf 738667307521572876) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 9297933724652820332584) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 1062947928283119636) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609204256956) (lf 6936714440123032567822) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 15100797085) (lf 1135012668542779456) (lf 15100797085) (lf 15100797085)) (node (lf 1126004372998078618) (lf 1026937274816561196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076843046387410583718) (lf 1112519962461585468) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244301) (lf 8560136008302017871892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 1044938474622779434) (lf 10000343173)) (node (lf 101716705222821) (lf 9371846792941266337816) (lf 101716705222821) (lf 101716705222821)) (node (lf 17248559295) (lf 9150611991234194735176) (lf 17248559295) (lf 17248559295)) (node (lf 69826572574823) (lf 8707655911099364409352) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 927837190347636870) (lf 810733704162213916) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 9371846795140289593372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925259) (lf 1071931485487259656) (lf 1925259) (lf 1925259)) (node (lf 9298276040562678857908) (lf 1152998479011069964) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 466983) (lf 864783494948585512) (lf 466983) (lf 466983)) (node (lf 191321466421276) (lf 1062947928685772826) (lf 191321466421276) (lf 191321466421276)) (node (lf 70927023841345) (lf 96766553096206) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11208532131) (lf 126458065870950) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 954862088726413358) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129454227497) (lf 1071986461069115443) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162395) (lf 738675004102967322) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3408231) (lf 8707709976285125509168) (lf 13355835527)) (node (lf 32438747504683) (lf 6420223628153316507676) (lf 32438747504683) (lf 32438747504683)) (node (lf 178127595175940) (lf 1026943874570682464) (lf 178127595175940) (lf 178127595175940)) (node (lf 70926084202601) (lf 140746616209416) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10403111059) (lf 878297595452440606) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 1035913683719208988) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101173961) (lf 9395658764) (lf 15101173961) (lf 15101173961)) (node (lf 1153058410315284664) (lf 8781541968785162420236) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944730714125) (lf 878307492533633076) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 8486529186987256873000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7315726437) (lf 1071955128611618852) (lf 7315726437) (lf 7315726437)) (node (lf 70926084087873) (lf 129751902421006) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 125905692565667) (lf 1144037463741677664) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399599773) (lf 9371846808334429126708) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835915945) (lf 5460875831733246869512) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 8560136011600552755226) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1062939679261016100) (lf 1106053)) (node (lf 6912548903) (lf 138551552344176) (lf 6912548903) (lf 6912548903)) (node (lf 4362592303) (lf 116561118363712) (lf 4362592303) (lf 4362592303)) (node (lf 16040943843) (lf 8781316786604770230280) (lf 16040943843) (lf 16040943843))) (node (node (lf 900812294652502150) (lf 3424633) (lf 130854501072956) (lf 900812294652502150)) (node (lf 59927477755949) (lf 9150368772665060474908) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528713) (lf 1144037459111051360) (lf 4899528713) (lf 4899528713)) (node (lf 2056439) (lf 8559955859918876213260) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 116561320149032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318457409704) (lf 783713204097630238) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 16577052686) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 9445399576558056931342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1302559) (lf 1116999922454822970) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 7379562415175108132908) (lf 16711622809) (lf 16711622809)) (node (lf 57731273482311) (lf 891811144321777712) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293443) (lf 846758097832984596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3260741) (lf 8707908128071660404772) (lf 1089541)) (node (lf 57727112224777) (lf 954857689203441688) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325151) (lf 963886881912307784) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639781) (lf 8707601867903835865096) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7527046286980775231620) (lf 878297595049787416) (lf 130857453863016) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 9371783744745506291740) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679555) (lf 806221308240166920) (lf 1679555) (lf 1679555)) (node (lf 8389566517) (lf 90169349013516) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 1008913530458210348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 8412499016312405999656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120770585) (lf 1153019920830693396) (lf 8120770585) (lf 8120770585)) (node (lf 141304358985967) (lf 8781388847497343172622) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12953297049) (lf 1026930679290298440) (lf 12953297049) (lf 12953297049)) (node (lf 35738222026781) (lf 1144030865128407084) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454243941) (lf 16577790056) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162383) (lf 8560181044298291658772) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 1062958370958917674) (lf 11074183301)) (node (lf 128105521160357) (lf 1035944472729141272) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728433) (lf 9371981927318366765128) (lf 141300197728433) (lf 141300197728433)) (node (lf 110620845065368920025317422) (lf 8560136001704948105224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288457229) (lf 900827138327379996) (lf 3288457229) (lf 3288457229)) (node (lf 131404458762415) (lf 1035944472997576732) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480269) (lf 806225706555179020) (lf 15906480269) (lf 15906480269)) (node (lf 974935) (lf 8560081960708442816524) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 1026927929101942830) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 8412616109902717845544) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 1112519960179884058) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 7305757407988951777294) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 29140078370853) (lf 136353670520952) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 900815590502498350) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 5239505895649074839560) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326235) (lf 9445471640749164757018) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3244397) (lf 8781541988576371720240) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 8412471988117571960860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12027736550504854519879) (lf 125358553563236) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129722695729) (lf 8781713103371979554824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 29139004497941) (lf 1026907585788018718) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 1116978477548830748) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034073288) (lf 1044933529236733964) (lf 15034073288) (lf 15034073288)) (node (lf 8523849851) (lf 130851279847436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 1026927929504596020) (lf 1946378253) (lf 1946378253)) (node (lf 3825639449) (lf 9371972902526925963304) (lf 3825639449) (lf 3825639449)) (node (lf 7315693605) (lf 135801497583658) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 8781695092272004923406) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905692598437) (lf 125357412712548) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 9298059835337991585850) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474212521) (lf 6493893499862860808200) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309867) (lf 8707755000186771390490) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 96768029491236) (lf 1597573)) (node (lf 11342766215) (lf 1135043458626453624) (lf 11342766215) (lf 11342766215)) (node (lf 4228341791) (lf 9371909865326282195008) (lf 4228341791) (lf 4228341791)) (node (lf 68726792478821) (lf 6493947543058389352456) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 221195) (lf 3187075) (lf 8781713131959281877052) (lf 221195)) (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 1035953266137808996) (lf 7047028745) (lf 7047028745)) (node (lf 2056419) (lf 6051225687487578062860) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957683957892) (lf 1035935127954047016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1135023664934125598) (lf 1466419) (lf 1466419)) (node (lf 135254360342678) (lf 806229005626982420) (lf 135254360342678) (lf 135254360342678)) (node (lf 141304224768189) (lf 6936669404126758780942) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12819095707) (lf 116561320345664) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665770) (lf 9298023798844391161900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608643271) (lf 1112518862144634928) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 1062930883167993876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 3211591) (lf 9445804912619148918820) (lf 73733)) (node (lf 89464347826477860678582280) (lf 8412526029114077249560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268288241712) (lf 1117009269243183176) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127590573) (lf 846751500763217928) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154370575) (lf 107212585173016) (lf 8781713156148537688168) (lf 3154370575)) (node (lf 1062952877965025420) (lf 9298023790048298139676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695939) (lf 98415417835528) (lf 1695939) (lf 1695939)) (node (lf 16712114389) (lf 9445471633052583362572) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 1116987274916986924) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 810740299420041256) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007707) (lf 846775146571595802) (lf 1007707) (lf 1007707)) (node (lf 9445881521099734106302) (lf 891790796242894862) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105563720745112) (lf 1135017070347386952) (lf 105563720745112) (lf 105563720745112)) (node (lf 68723570860085) (lf 9150611975841031946284) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 17181335680) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 129752305074196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 15972810794) (lf 4764803079)) (node (lf 128104984289417) (lf 963853890657894424) (lf 128104984289417) (lf 128104984289417)) (node (lf 17248559289) (lf 9298276015816687157320) (lf 17248559289) (lf 17248559289)) (node (lf 1144045712696983758) (lf 108860778528776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 149536802717704) (lf 1026927927893983260) (lf 149536802717704) (lf 149536802717704)) (node (lf 855780697969049742) (lf 1144030864054665244) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731087) (lf 1112479277309526028) (lf 7449731087) (lf 7449731087)) (node (lf 2023639) (lf 7305757406889440149516) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 107214061568046) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 9371846801737359360040) (lf 1466535) (lf 1466535)) (node (lf 15504023779) (lf 846775147242684452) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 8781496933888400261134) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88253503491431971867082756) (lf 139652205404286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714816837451367415836) (lf 7084387492795500675124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108807456308923179341512744) (lf 630578717441228808) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 1071941381091835930) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3285391) (lf 140749300564016) (lf 4899282953)) (node (lf 26941055131661) (lf 9297915703657241051164) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007083520135) (lf 136353669906544) (lf 127007083520135) (lf 127007083520135)) (node (lf 13577380161132323242032) (lf 6493893502061884063756) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182836931262867980292) (lf 1116979578335592478) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7583703085) (lf 9372062967922403770396) (lf 7583703085) (lf 7583703085)) (node (lf 14698586323) (lf 1071933684510515212) (lf 14698586323) (lf 14698586323)) (node (lf 17114833147) (lf 9445777877827245113356) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878293) (lf 1135006071473012788) (lf 4093878293) (lf 4093878293)) (node (lf 8120705081) (lf 1134999473396514856) (lf 8120705081) (lf 8120705081)) (node (lf 130307497681061) (lf 135802974158890) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 6936669407425293664276) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413499013) (lf 1135032463510175844) (lf 99517413499013) (lf 99517413499013)) (node (lf 103915996946589) (lf 1026922977138868282) (lf 103915996946589) (lf 103915996946589)) (node (lf 1049465172316979368) (lf 8559928836122088685576) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522863) (lf 129752707727386) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8560136017098110894116) (lf 1597575)) (node (lf 11745419399) (lf 6198808653873847435288) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 8707556831907562078216) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1269899) (lf 3539325) (lf 140750776959046) (lf 1269899)) (node (lf 97318390243469) (lf 7084387479601361141788) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 1144039658134306916) (lf 15638012041) (lf 15638012041)) (node (lf 1859763) (lf 84671790792716) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 1116999921246863400) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 8412490009113151242280) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 12013699092) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606975724) (lf 8781343811501069385742) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014032031887) (lf 105562445316160) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221082) (lf 9150485875051465343020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143526599) (lf 1044938479656304700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 1044931877552914474) (lf 2483200005)) (node (lf 128104447402149) (lf 864774698855563288) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806492703664571351088) (lf 9371909869724328706120) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1135037413930401964) (lf 1062924286098227208) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189349391) (lf 8486403079600620503068) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794243) (lf 16577003528) (lf 1794243) (lf 1794243)) (node (lf 16980549813) (lf 9395585036) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 1144008872681259052) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 9297996775047603634216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453652033690) (lf 12013748250) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105473) (lf 1071934784022069262) (lf 2105473) (lf 2105473))) (node (node (lf 123158188490904) (lf 123159530528864) (lf 123158188490904) (lf 123158188490904)) (node (lf 35738221977645) (lf 1135001672419770412) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500754985) (lf 1071984266676387944) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227925) (lf 8781695095570539806740) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3391845) (lf 1153049056546455594) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 8264852999531353325596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 1026938377012543574) (lf 1728707) (lf 1728707)) (node (lf 1144045712428351662) (lf 9445624753240890982408) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 8486529180390187106332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 846775145632071692) (lf 16040714439) (lf 16040714439)) (node (lf 141303956283625) (lf 9445579719443640451084) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618172539944263818) (lf 1135014320159031342) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 116559507750952) (lf 2023615) (lf 2023615)) (node (lf 15772442787) (lf 1112516662316040228) (lf 15772442787) (lf 15772442787)) (node (lf 70926889394241) (lf 8707754993589701623822) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 95119098552483) (lf 1026943873429831776) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 8412580087702768582708) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835916005) (lf 76974940848136) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408169) (lf 8560081968405024210970) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 8781713125362212110384) (lf 110512261111943)) (node (lf 59926403964965) (lf 954857689471877148) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 1144050659022061688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958563) (lf 9445372553860781031436) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 1144001176099864606) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583834161) (lf 7084306415907579953182) (lf 7583834161) (lf 7583834161)) (node (lf 14698569875) (lf 806234502782550030) (lf 14698569875) (lf 14698569875)) (node (lf 17114816747) (lf 6051198666989325418510) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861595) (lf 878307492936286266) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 6862999537914772619308) (lf 12416622761) (lf 12416622761)) (node (lf 134706081079461) (lf 135805256138794) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410560) (lf 8781343814799604269076) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 6641602578041397330052) (lf 126456924340326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 1116994970223247418) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1925227) (lf 5682263782215928414216) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 8781695098869074690074) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc12e836106b60682423c847095525564aa809b12b10e7e213839e92b305c40b78ec892ab027c04d8fda9277108c22d46e78da21b9a47bc3ed021d23ce04e91b491771b4489846eb896a12f437584ec8f3b22243ce46eb91f622ec8e79077098e12d404f809d036623cc6828f150e221c340b78f431e96257446e844b0c721bac2bc86e691e7473c45d88fb036606d40d684bd096a13ac83b809f0022006404e80cd127623dc3aa8a1112ba23cc8ce8423016e26244bb895491ef027c0088019013a286446e88f7233a108c05b898d12b225de0a491ad0112385a49dd077098e12d436883890dd6127c2f586390e1a391a45dc8bb11f7026c76648bba3a6027c0088021237e06cc0da81ad11c222ec47d80a312760f741f6899112ee043c0a480ef1ee9475636886eaa3a712d425e84ed2312264404f809b036606b447088fb02923f6e7ed81791d3147462a984eca39f154c8df51cd836613b24d3c2d70442195a450c9a7114143de36890f6a3970e3c87b51c9896a13b28e3c6390569471624284ea94231d043aa8a10943328643a18a0887330c6c0a48398a3870c6c1cc48ff8be213aa474c40d082623a48ce88fea383228c450482b913220aa8dfc4b5097a13b28dec14f21b21e8a898c5f1226146ee27a8518913f1eb440c8832904b2094413889e8fff22443ff480b9146202a49fc21505ae0d3412e493788560b5a494c929127d0f961f2915c925324a43a68936a37308642d351b78146052474051b5883e46b28d9c64b0c8e25428d8c5730d4546be446832ea2f71b441c6917aa35b085418382d68dcb1b442f686e4a357085417051a98d321c828d3c42d0cb5469635f8340a34715f410251a182f23e9a8cec42923390cbe18c832e93ab1b4c37b8734932b27543a68994a33f232c3b188d8941b0c841f8837d0d7e0cfa4d3c8a31115267e4d387590eaa267a4d3ca0d0ec6269a3f1c8810fc5467604f919b86461c0c1d3495d91c21d5446c495592aa1d544ae5199903e223e448888e931326443aa8988a32f1aec3905195840a0ae21a1c3210685462604f83232311464e3f1888111254646190837d067d22363fe888ca31f1a5c38f4f7782de3dda8c6c6bf0e411e5e3cb8824a317155c2c047c391221f0a8c4c41d073d461e04f809b1c3a05bc6f05185825a06828c1c6d10d720e0c37251818aae169a8bfc81d0ffb22743fe48058e061ce23ccc799100a0d228bec81f0fc322443f04865914621928bdc6b30dc921fe440887ea2f31a6c1b351778d860d028bac6d3085a1ce439d869b22e70b2c1b351718dee1c7c15287208f8b04bc1b347958f2a1f128b7c3230da61c0c351433d86420cf21a0c321068145b604d80230022081410183f9056d459e04d916722d745a482082971d7145a613e827f1da140e614c9038872f0c6c1cb51678136459680c8ea9200b0a1480242dd85ba45946f1827f1bad459616e829722c709f471f42dd8136375471282851c5d0b6e16d835b05b945863e080f0a2bf071c11247c1905e1c9e43b87c086770c8419d47238e4e1a1c391515d86461bf41d2515b8dae049427a8516a2b31b4435a912aa2a70c8c1cf4a3f8da2454a51eca3f147a187452051578d7a1c92893c6d1224d455636a821d0aba16922c5c6870d32141a2c2c5850d12162a8a9c38d0d6e1ba28a8cc1f191e1d8c649514f869a0d6c130514d984632943a38ca6a29739f40bc8f50a2931b042c051478ee6108c39c51458716098a8a1c04d21a945060a2913f830a21ae04d804b0151111622a844506cd175e41885d70f231e44435513d81360ab4267804d015544ee437882d911220b289cc35b08b544de1c486eaa26b0b1c1a487f51122202223fc45d08fd44ce3689131871a1baa286c5670cda326a132c26506ba1cea282c5050d161432897c6870d32140a896c29f0155099636985170d321cd212fc25f069e0992895c38d0dd1292e5258a52a2530e3c3755127871e1ba25accb6116b6147c5ac4a4b9496292628f8a48a24b027406351238442155c2d251218d6a1b8a88fc09d018a031c046808b025a10ac1c590d0a23b19bc88a50d581364352135c09904d5446e44b87e6a233069c27651178ace00dc23351158ace189a889c7a9222321dc42b510f8ade119a886c56f0086119a3f7c7910fdd442e265802b0046136c884c6090991441e2a79105899613b2881c04308ce076c880c8310fb7216c3ed50ff89b6137417047e98c1218f23d8c7b10fd143f626e84eaa1f71c4c31550f98c0e0b0413550f78d661b9a87ac01d002a43ce12b808ca1e30e3412d4835912e20d2877c01d002a0232876c6050c4d43ae1a487fb11462012874c4cd09d5439e124808ca1cb094404650e38996438626d84eaa1bf10bc869c6f721a54376150863c8f5f225c3d750db82760d9a86cc8970f8d1ec644c87b0a1af21cc42d87aaa1ab133405547d791121f5a278c4dd018d13be27784ad09e1434e369876b0e71434636a821906cd433e2148703074543363698655219708842d550c9a192328c2e38b72a19316bc2da8b74a18f16bc2d98c50a18b08642d250c3843217a423a85a6991316bc2aa8570990f0dac18c81d5077e0cb2642cc89190a16dc6434c898b8616c464450c1824a145a85fc25504860d9a85ec36b075610da0f6c5550b25077e0ef81ed0059) (ReplayFast.packedGroup 6 0x477413552678082499a93dc4f901d549e606f816b029d04ae093812b00591ec605e87b104d5186e38686710c59185e30b854a8c33010430d86190a96215c23552778f8e11aa93ac1c304d549ce34e858888f7166423d5271a49220a2937c70d0ce218a2936c00f018949ae932826aa4d348ac04452678c4e44ec23552658fe2211a931c2b90629498622c81bc909b2134433525f82f6480a92ec2570625496e162826aa4b312e438380c924af0b341d05255838e00b2929c53902a1494622c8312a49f05d401c80a4943305ec50c524d8aae160a925c13b114548ee027923aa49314e440352478a72037c0a952458b2211ca921c4732463193c42d883aa40b0124902521584920c52902c2490111480e071815ca3cb02248dec443246145a609e9204a25b0b44892511fa462022287cc137027e0d9a863c2cb062542f61688a4989c6032250cc0e3022108962cd8224942309c418a499f8b3211fa451c24104a60d9a44ec4e100ce031244dc05b223d226601c91bc912f0a3c90a489189b64742444c4e32405221e5088a18910b1b344cf488184e645a2132c6d304c921de04d912c90c714b45244269813209a2137c09904dd07b636681ec8b271b342c9426d813209b2430c09921f11b7636486dc8e571b2c395472d8d961cb20a6c0970299054e04b815282a3025c0a8485f8b62431a0a7c097029d0cb618c832c86630c6419840bd812a02f242ec40d2179029604980a4904f0c8c8f247f7904e1fda3f2c8270fc91ee641387b88d072244341434991220d2240cc89110c11e4e40c87928fe320643f847cf90321f3a279c89909e51ede42e87b6909f220443147f391021fca3dac8810f69213644e88849093227444d4845913a217a406c89d10191f4645187d0908721dc427478b91121e2a420c889109920e64448838900f225c4034789912e1e22341c8870d0513ce42484f28957210c255483f908212aa404c8450955201e41f84aa869320241a4478d900e0d22006c78d00191e4e3c9800c8f1f1e3c006478b8f1600323c4c7890019490624b8567006e475a91fc17d015212c40ae51cb8da2472a4c4c41b131146e636a91b8931b13f44c646e5871a1b928c0c6d52301451e3699146a2431b4489051378da244da895c6d12255448e36a912282bf027c0af415b813e056a0b0c09f02c1058e04f8162a22f125c88b448388ba120a23dc45d08f5030e04e80c28197027406547358da61cd21d3c323074d0e9619183a48e7b1b4c39e47378da61cda0aec09f02b9140622f8500815b026c05640af813602ba053c09b014d1ba636886e88dc71b44371473b8da61cea075c32701d50cfe190833e8b4f1b542d350cb8daa432a2d5c6d50b55168e36a85a2990f1ac464350c58daa43122d2c6d50b4916a636a85a888fb117423e456188c215820e5c3250395430e36b90c2818b027406244f1813a13c2055c09b015502a604d80a8a1831b5c86045158dae145228bc6d70a2d146e36b851a818f138c06351318d2a44c291ec4dd23a523a620888e8a2b317b48ac51bd8126059c06f91bd014948ee1b3813f066a043a91cc82b0f3548de26f84c8a46704f490382530482285491981b690f30b241b3485b90b621e291ac2d10cb548ce50a809d08860c1c1b380630185489e09e9226a463114c915522f809e080a915c05d245548b622182cf062548ae02f8366a44f489c08852298c021942913c01b0111475e233913b0c4d1e862b38eda894f20643d0409184ae023e047800f0121082625384a323ad080610480150401031e04e806505a6031a912c6bb0e49488e1be8387021d488627b853ea43f09641b3521d8fde1f328f3c78323ce1e1290dc027022948662fe85fb0aae16aa90ac29124291e9644c87a4a42f07bc12f521584f23aea867c323219d484e02084a30a96119442bc85710ee20ba908c0d31bf9483e0bc81711d3d48363808738a4171c4c31451f381a63bc23f3d1f30fcd48262b18204a40f016c902c0470111480e39882d50cb90e8e1918427074544a63689128a403133427651ff86460e8a1d0c3230741146636b851890d3224443451fd8dc20d9a442c8850d0547ee00e8202a3f300740ff47d390ba1f4a8fbc22121ad1ef644c87bca3eb085416c47bf91121efa3e3c7c723e7225c41451f1808a02328ddc6d72375032604e80c8a3af475c1ca87ed0f9605428f7d0d706ce1b843c351ed8aa215128f5c0490286093404851e98d121a5c39251e78d661c928f2c6fd0741478e23086a2a3c31f9c44b8812a3af129c25291d6a3bf10b416c51dda23621b28edc13d011547662a784ec902f21dc40b47ad90321eb2429c89910a5475e1ca826ca3a7027402d80c4a35b159c2b59034a2630d5c34f85a48baf175c23347cb90ee1f2a185c29d0615435e223845706cd3f6e25784b51e870c9c192802c9a0b435c31447f990b61fe2240c45d21a20d9c23f8481042612f401684fd0a2d28560cc819b06cd267e10781ec90e7216c439498d8252145a402c6d30852201239cc6d30e71262637786cb0e86192c3964977864204041c0833e873f0c8c1cf46eb8dd605bc47d495d933e268c50a875d141125662a9878692ab027c04e8351069a0682375c09b013e3a6404e8f1512aa05943758011003200840ba8f75019a385c09e808b036e043c044849f0666)) (q (ReplayFast.packedGroup 6 0x2e025aac299172d2d469e08b550b6e2d429edc2a1269d424e849905b0532411a849c2850502424a5c5c517090529ee53d8b7f07822e2a820c281051a40e48204eb1a7ca4f6c75853e5a7ca3b2681c8ec905063ae29f2d3c91da14f8e14b8285200d2e365c38b8d172e3acc13d8ec2972f0a04149900e971b2e1c14a828305323a9a5c3d3e3172e2e1c1d58b8ca7c74f8c5c583b717014f8e1d883c316fd4f8661a8c390c422e629efc28f04f20a2c8035039850a40e29e7c109279d4f760c781ba8247048c08f802ca7b70a449e453d9845a0cac0ee510fa21e4f5e44f80a4a7ab1f6c0eb53d3a20207729aac05500b237728ffd35523fe06f29e8c59f09054f3e3628340a02b0a6414b9014a7934f24833829320314f26146828920413ac69e48edd050e3aca3ccc12700591b2e758856f1de51a068e086cb08364dac3408798a79b0d2c37453cb80b2135405e53b1879e0ed45f753afa7624eba9e4c29105160a3c75553c7898612c431c53078d564c1a9e2c88f10f94f0e2df8ae6a78317442dd8c4ca77f16e42e785d316e54ef636a86d30cad4eee034847ea773013c08753b781c2043a525ca4b10c64ed6631852118d5218e431852718b94ece2f09180a63f013c089811106424c7a9d8d3b12766174c2e28b6aa7674ec45ba85cd19354ec62e785d50b922da29d7d3af276231142e58c50a763171c2e88c46a75f2d4c5aa85c3169d4eb6030847ca757016423953a9899a02a29d3d1110a994e9602292fea7471374276534182c24d040ae53a1854602b23e6c7cd0fde09b29cfc38b04c1341668280a4a73b1134188539b899618f2238c05908e14e660d584eea72f491c07b83b70a9549e629c9278a72b215c2a54209893613a205dc0bb017208229c9c4cd227d4e463e78858a71f132c15c538d8f4602929c5c4652713215c2a35387832e064c9bed37d24564a7a9c2c13d008e110c2268453258a48ac070929ea70713740ca80c4a7030d3c0a2537f832a48f29bec14126f70ccc08753798c0a09ba30bc61708d54dde01b849508c94bfe26792fea6eb016c89653738e761cd41a686870dcd190e2f8912a8c7718ec2598642a6e308842d2536f805a3d0c10d8366a2fb45f421e536d8df21bec264536b88361cb29b4c5b103d94d9e007801d040d0b5616a9365833603229b1c2c104d94d8624e8061133d4d7e3c287830d6644aa8ffc41d23fd4a8e03392a2a6bb1bbc396535b8e8e104c21c5359882210e29abc3fb12ed4d560ab83a2a6a74d4c5aa8b510b622d3a9a9d3530b9616fc6215353989a16d46235351a33210e29a7c6090c7d4d3637b8738a5934b24403534b885e1cf29a4c501258d4d1e0ca9202a59317fc385863e90ef1404964426b809a21da0e2c1c5042209aa9a2c6090c714d0e3f18800a6074c0c9015341884e209a99fc4c30c794cf636e9199086d4cee0b785390a8d4ce68888544a66f1b442fa52c78c8618f437c92c6a66b092c1508314a667024c13e81c3014a1e2c3d3533188e21484078532f8d3a184a996c2bd01914cae09980f0a653116418a41d983860762993cedb050a411a992c0430fce443a991c5670cde475a990c6090cb94c463619310a63f03841b3531d8cde490298dd10103b1447613c911ca26b105489a53198036045298bc0430ade11aa98ac605100d4c4e89783a0907320e441f531183f20cf2987c2bf04d14c36302827904d54c2e15f93098c0a09aa44dc4e100c2226a983c3710db94c162188312a607109c0b053018082119297fc2a701551ec616287b0801b1f2c00652fb80b621e445192faa5fb1eb405252fb8282481a97cc12d0a35487e122921ea23b181488e489b88fa226c23f4879818a21e489252f78a021a8a97ac381067d4bce96580a4a5e310941d052ef80b6481243cc42b10f14bb6024805b21cd4bae26481610e0a0e82974c1e900594b9e303826aa5cb138c062524589a64912971c4290e060e82970c01d040948de22e9236a5bf01ac1b352dd8c021924313499f89be267a96dc04501511e3e3f7878e8bef16642fb52d9899e0ab402680aea46f182491b52d7899e0a9c05652d58f7e1f22958c6b925614b4e1c2825ca5a305d455d52cf821e1b1408851d389c6031c50a91d2a59b0dfc19e512d89c644b2237c4d30b2211ba965c89f08cd4b2630692c78c161a8a962c10f02221b1419e52c38c7e132438585330a954b063618342a57f07fc101857f067d4af613e925aa5771e442ee525b8c0e070c92d52b98042044295bc5c914e94ad62d292b38d3a145a942c4d325094ac61c186e6a55f0394280522f804e080a08cd22f067d044e08c801302254ab60ca80caa55714ec35152a9a17a0b44063819b03322854433d0bf08a60c4a2b8c867108a15c2953c19524bd4a962128826a1bb182486e52a389c24492950c48925394a7e4518088a53b15ac233511f8542447a94dc73d0f054a6621881bca52f1c2c31c52958f0e1e14949c6f70e794a4621487030e7946c62bc91b0a51f12b425d863ca51b285406280c900c60b341b3528b818a018c1b3528989ea145a3c9c05709161e4c4198464a23f0124124830f245a0c54165911f21b7050c86d52858ad612249425287906a20a2942c4670b2220a441a8472a50715ec31e52818d7a1c8293bd27724f149fe026829f014d49f62b781c30c56) (q (ReplayFast.packedGroup 6 0xc242219195129a2444044873b256202dc03988871bf9046e25a84bd09da035c04e811b05b60e5c00880190aa623a445a82dd0606244404489ed00e623cc33e89f126e627e43a88e6691e7102c209873b13f10b7645a809d096a12f416e821509d60b8445d835d13e2149c4e1928913b50b7649888b50136008c00880191222080c044807305b923a62a980d7013a046c16d8397086206ac0d888e911aa23cc49880a3096a12f42759489291523ce218809f0136008c0088303122227b433e89f12562472c1c782050dce0ae434387b588061bae21283a68cfb0dcc3b185d1087a207c44793070dba25b435389f507f21c8a08dc0d7072e12d404f84bd013a2534207867d09da13ac4f68553117627c41bb8763087a206c41087b5023622d4a3781ab11aa23bc05b80d50d0305bc790411b929a149c4e189db09ea1454132851708ea27e408d91b313d20844340467d929a4c1420780d7072e008c00888f30cfa1bac101467d81ae0e5c8e790770cfa4ac44f887590e9a27d44ea89f88cfb23cc0e6809b004600444b6836b0cfa081c15b83a9086a45fc19648f38136459c15a89308cfb1a9435589f1071a1b9a1cbc09d05c60bb416d894c81af035c4f6814b85e20bfc17e88f281af523425a88910c8a12f427684eb13da45b433e89f523122354a3781b3034e22d44cc88ef11d20dd43ae843d103e206c41087ff101647043da935d13f246744c183b10de2470c1cb814b21220fdc4b686af065a0cbc01f813301b2035c0599332a31319144f6867d13ea027c04e9493256227c4a4a8999035a0c141f6918911de25344c180b702920ef478b54958d4e1d541e48377087e207c40d8821111e202c3da86dd0b5a17442db891113d20c0c0f5837f28ea08644a683e104c2103c4c1806f0de203640b791c2a92727d44f6896d079e46544cc836b292a45fca4951958136008c0088309089a4652a4ac75d087d524e4fa896d079e1abc0b284c7013e026c25e832d065e073407682b9138611342c58403233a0e9ca48c4250cb919f6a43941d0e46260c4cc83a907f210344b6836b086a207c40d87ff23825244197867d0d4a45c44fc87510e59524607689c3291f162c9f2516da0ee1bac45d89f10ec61d544cc941d13e91bae04d82b5056e008c008820522da0fdc37588d491e725344cc88f31221523649884b51122191425e84ed09d627b417b88fb1332522483b8315117627c41bb948b014623540d881a7116a23a4293843d1386276c41084f510fe145433c84750b6e27a2a45c09b1de123ee17b809b0366235405188fb089a1c8c4fa862107a23b72a44c93113da0bdc0118011133252243b1916713e24ac4103548993da266418a8763117627c2a43c09f07d245724c8c6b5224d25f62f2865692c725f44b183c31321521688d90d904da09a4254800b02a5230646085d111b9520e1bf86c303e60d02a40c499133d51f635c947ca2fb0dcc8be8232a8ff0e0c19f547d87061ba2a3dc3830d720cf2a3cc1c303ad467e8cf88dca8ef1ce432b5475898e12d404d837f03d60ae419e86c30d7e18e2a35c2bd062546261ed9188937f51ac4df54738e3618faa38c27f0c0e0b1493e546f836246faa36c285014951ae468854313a151a6416883ea7e3117422f93f0a8cf0e243b8893aa47f06540be923f0152006c25680c4a8cb1adc8935363a25244cc047521d8a720e54a1a921d26c5518e1b082d8a8c322ec8948088a8bf0114a18486183862182a2ec067005902be02680aea8b7013415480aaa8b301349d441518a720e54a1a800b02a102be15480ae87ab10cc1ea53638c0e4d8aa2bc381067551560e5802ca8a70184046545180b24912924c0970c0e4922a27c2d12545513614980a4a897038c92f853b28934b3c2818110a3f7003c8fd5447803a455423f523189a648c4239487b8c9e1fc443d544589b2126c030847ea88704c42a781bca883003c86a543f80b613c2a1ec04521a950ee02d82530482285406143d58e220f52a1cc197036d4c4e0cb9312a86f1fbc1375435872a05c40a940e781ce064c0ae543386fe0ceaa18c189014d50be19b81fea85b019c4cf542b830e11442045429847a071c0ff54278afe15dc3515425834e227299fc4b1267d0cc61b88330a847136425054218e261804682541f870204240a2541d87ea1c8aa0dc4e32469506626584eaa82f181498e4809812e18141418395095620243e587ef02a6002c9bc532d899e0abc056426b899a09aa0a8d0d922360544134818f2659505601e8464838b07140f6447380ae11caa09c49b09d55046232940f90ae1512a06c41f05b1502e05287a7105a11aaa04c4f5280f04b428b450b8d12142aa02c57b0c75500e0ca889ca803126c2774209899a08229ffc85527fb20b423153fb8892091c18a5135a26a09ba9fcc4cd25b54b7e03492dea7ef1b6c2498c36a7eb009c00a8114a437013c90d8206a7e7019c270847c88f7137c23d53f1824a1462970c00f25c12cd6195856b045e2cd29f7c02704094fb69708088a633011c98c8088a7d7135423853e98d1a1a1450a923ca7cf136427553e58d7a1c7a9e0c42f0e7529f653e8f2b0ace3cb253ec56b0ade3db2083c6c906f604741a440fd820e03f40164a7b8a2e292a1e5c3c507960ee45eb4a7994f62e5c53c83ab14f92e5e53d83af076a) (ReplayFast.packedGroup 6 0x127ca0c5417866e08027acc0431eb1052e3a3814aa7b305eca25527d8532508293bc03f27b11e4e01b8792a43b010493b49d584fe49f24ccc9d51331235617d88d4972f09d490e46778eb219da1e5c3cb172d4a1602192848c3312a430c50f3893e43ca238c4d508e122361b8888ca82713348e853e38a7250d29e8c165137d20963aa8824a77f09e4a0b50418752410280ac291202940e6148903896a34efc5a848638262218a9e7c29927c54a0e1509282a75701042355387893e43d29b9c4cf26e507b62d781ec91f70dc447d5379809250a29abc4d52755082626c820886631aac198533389be4f42987c4cd01590b5627182d4a48f05ac92348858b6a22126fec3f11bf94a863ba91caa3cb0e049e751bb8d7e4d5a68ac1252375263636b898c8dcb1ad437240b5816a34528f0c4bb0c7d469e303826e9b8f113418a4119823208026dec489248936ae030849b21cd368e3d58607286d361624c8d849b331364a094d8589b250626b2c49f09dd34ae29d850299ef09440474cc789b2126ca0c478f809e1e3a656c27105b92866243941491d31b0c2c043d7808e476c09e817b249646f4a1c4319808e04f450c4317a34e195a05ac0b507ae33dc0668cc7019e366416e8dbd012a00f418b805300b236ac26c849b288e476c695817506321c9c417846b0ac615ac6b287bb809223a218bc03d05ba36f418f831d0f121eec18b8dab093601848ed8d2b02ea0c6216ec49f0122095c16e84ee862f00f418f831d0f1220a465683171b0a122495093011aca34ac90a8249027a47926c2c31f063a00bc02487891aca20a49504d4b832e110c0dd47cb809e50ba3c7c33713b643e49dc43d7816a0254a1e84cd198e43540568055005e012c1eb8d2a86330c7c18c80f687af0c7c18e878b0f920c6c0b2817d28dd02d605a8cc700aa1f2c6cc809507ae09c418f831b063a0a7c1538d651b8e361401a878f26f10f5e0668cf6816b1f2c6cc930f19ee32b418b83d71aca02d40b2817902ea05bc6d18d2b1a96113409e804701c64e1c0db43d784e20c6c18e829d054236146d18dc726f247841eb40b58f9636649878cf704e20c7c18d831d007602943d587ef1b0a09a405a9332a61f09c418d831d06324e9414f8dc71aca36149bc856f0fd61f5c02181da87af0c6c18c81790e260f5a3e5c2711b0a4c3c3f687cb063603440678cc719ee4fe49c9817d02ca34aca37d2471a954c3e18d831d261d50760bf839b032e056a925d41d0116492c046541d80be017486d88a3011d4dce15780aaa6b7182432d53478b22193a995c82d2829476e02391daa637063c15e80bca60b04f490250e78092439a936d23d287e495e21582d8a1cb01248725255913e493a8f1c5910bad473e26c847ca367057425c80c4a33b1f5c3f55195806e4caa8c4c195268e197c4f8853d24ad45fe07d802ca2db42fc18a516788be478a8aec6b70dc5425632d8659085e184439c4f59a636119a238c48b08e13b7e0d5808a9cab06c4277465f89ba03221f4c3e92549196632f84bb0cb1223647d888d260d27e69d484dd24d927c6071815a93db05ec09b81932895276e22e806b24a9266639d8805084610120a5c6ef02964d6a4c1c6ad0de2187438a496d8d8a042497a41ed842219240f6494d8d52172c488c3790db9131e26384bd013a269c16d48f39eea05bc74348d586e617443558763267922d621282d68c871adc32148258d4e174436e467d8d5e0cba33bc3770d4e0ec437884390297209438a40d781ae052c4f88677098e12d431c8775237d19de0a589f1116a19dc06b84c7096a026c0118011256218e431e90f705620e34102414b81ae131c25a8639116a19dc04f915d130602744f6814b11aa41dc8df87790ed626644fc8377081a1bd421e881b238219f4396894d0c8a0b6a46ac73f0ec61d244ed8998916b19dc06b84c7096a23cc45a89f111aa27b431c814b07ea41dc3b1899891ab131c25a88d4916b035c26384b5116a235638d8638916b035c26384b50c724ac44b688f30cee004400c802107fa0fd487b91cb13da23540878999071a22d404482ff01de24440398e04938702dc799467781ae131c25a86770c7923ee355832c8cef035c26384b50c72035c15082a50cee2444a43898311f626644f489f1138637f44b683b511aa06cc8df4dfd86fa27d635f833c93d31ddc1c490f6938727b42e889ed096a12f427684eb0ef2270c3a489db93f2108c9a649c38136027484a8f591dbe127c0668e5491f7521c4c180d713da0a84152867712220b8c30a8373081a23ec4e189f10ec6174433d84370f2e220a4e1c6b30cee10c418984c7096a12f404e84ed09d61dd487b86e3069e0d342f282e1126345c432b48fb875625b435f83ab075e25b446a8343021a270a33bc2e301ae131c25a809f11e60c2418182a5133225344f6863928ea4574207896d13060dac1d58435103620848e0887f0cfa27e426380d7096a18e44f68615097a13b42758553117627544f886450ec619da479c0d7098e12d431e48ef850a3c8a474c2490405221e35986e28cfb192c3a886f526d50e5e04f809b1ba6375c1ca8dda85bb06d418a411b885a1cea06bc11b133246fc2a980d7126223ec4f640d7823626648df81ad11de06d445a855301ae12d40088019097a0274a0e89f509d627b40a5916d060a)))) (q (q (ReplayFast.packedGroup 6 0x4d5c9e582bd25ba0c4c6648ccb0be242fc21787849c7300f488688330f5a0294414856f0126126472e860109ae54142a088068e631cc4714c297050a3892398d5552aa6154c22c803d1c5238ac2b7910d106220a441987db0fde1ebc41a87ad2ab64d5c052858d02ca06fc0dd818f02424f2c15e92510cb2090c12a86d30e6232dc1b34e29807a38a42b7910d10621f6c3f7955b093238e2aadc60524ea076415e822724a138a624c8e28aab325f46fa4e4baaaa392aaabc56308d5555624295538aa613ba413c82725c61e0a725c24b08b22844aa9824b12fa11642a984ef062a0c4c24c849f053a0af42a9803d08ca20a441987af0f5a02940b281790376392c0c793ca893b1274a295553849625f422c855309de0c5424c849f04e20a746f98df12aa300f450c93d782f24f5aaa7d0db24d155360bc94b2aa970a7418a527d82f249f2684c16502f205bc6f88f051a12341c78b8049027a4f640718193247555262fe85fb0aae1622aa1c56f0c55002600494f0a71b0e540b69485271951ae113946a92fb1164066954912f9431e0df878702621b64298497daa8611642a984ef09b62244259897d0e624ef4066848526ee00f441987ad014a342c0b29255037606fc783812121f242fc863497d92fa1e12aa1c0cd08b2550caa4c271052e0c541258f28aa87550c9bb5547843e4dbaaa2c4b7095e13b2aa1c55309de12647ad855308b200f441987ad014a05940df8131094e13bc242805700f2089caa18f290ade3da42a984ef090a5502aa1c459062a028414e914a8aeb15f42ba86a2aa8300f441987ad014a20a4049860129fa1504a824617807a05d49338617249d54fe033847caa7b121c72b461789521ea488887a7105a185aa9dc493214554e62498e6a83030cdc0c052cb814a158c965550d80b65264024845d29725334a865309857a4c22a9bc3952909474e02d949923a544563008661222954d62b39534a86b00f42b39434aa6b00f4330848923c554ce0ba870d1a0954c602d90e4aa5f11840e4802caa5b0c8408a552b8b962b82450c8a10e593ff67de81671ff954a61be8366a00b0a5c80255278ad63d62a92c82d2539548e1448277201d487629c921c85530134154552180ce138423f923fa546088492b51b3a36648faa8fd39526ed54764149376aa2f4ddc29c9516aa3704cc0b580f0aa3303942815517a9fa20a2a8ac6650c024c0489d828ea723151c9c8927890af4c0442b8546a367003c009819502fa46caa89c0c50036043c1be81b68a8f14e40b58546a8630cd408942a9855250c244dc56b04e6226aa88d21f21b6023a98ac0992629543e15a8408aa1b027422e84e1254622740cd8a1526de0884a85c98d0905526602481432931542620f845aaa0f33b46748a14aa0b119ca81d13b0c555406070802ca9ff20b42324009801201e2a7ec60109a6201a0a8c17102a14fd69fa81fea74f4e9c41754fb8e0a0e92a7cc5a1090553de1fc8112a9eb180431445718aaa15c42c950eda1da20c2992d32523b953862b790ec800b19bc002414182825382a79c3f70409518e1ae9462a9e315bc7ac54ef8d3a16023e6c56f23ad05363e6814ca9db464c36e54eb86420c9410254e983d60dfc1fb833a8c9f1644327529d80864a72a73c321064a1a3434f85810409539607093b8909b093411e83668acb159442654e382420d9aa70c3352771537e2138402a9bb20d492251dd8c0a09fc93a40058ace181413c91dd000a475a986c60123ad202629c81711011477688e91dd2619536621282d88c9f181c32754b989c252e2876c28b10e61814a6c90ec851f0a3c90554db931a00b2876c27921d953663f787db03b20bac93a54d385161814a6954d7848a166c2fd54d3a9a6533aa6ac59b22bd534e8ee9274a9a321cc31551c3a38620343c6418181c606049dc54cf8ade0a2c3135257913a495c951464f8582193aa66c09d00b601247a154cb80b6019c25054c9859a03242108310a5d307f497454c78402283418a522f802648baa62d0cb093216922a4c03d02de152488980a48a9314e40b78548a9870cdc0c394c1889a1022a5fc4b1098618fa946c04f251a08049b382070476091ca58832525154a361908335251a0d84a5ec06510f152ee033889d033221e2a5cc6d50dae019c24154b782f205bc7f554a5854215ec125933704020c84a5254b589ea140aa59c0a5113e11926d1c03d02da0e546d180a4a9630b340cd80c2a95f1e6404754ad8a72386a3e3d3010f8e49e2a55d0c10d42436aa54c44d08b24242a52d28f294a0b24166928b294f114c12a8314a94b4494064830f00c6066c85f54a3827a481a92ad255260152862b5889b83863d623ccd2a3059a2274270937500b6095c1298799010a11fc23e9131025a43423ccc25304ae4a8c16682c9113a138422e937500b602747a1889b2896120c36a91550f314b9e0e192e6a3c312b48f0549f9c7a0a04727549d80ae36f2a4dc32706460582a4cc24d0111525e071804f066e045a955c53d2555525602d91daa9271b6c298548d8996438c2f787e8a91716449185489802e00ac0ff54878d860cf2a3ac40102fe0e9aa37c6870d2e161a945ca152515512e36b812d06cd50e638d934ca66f1b5499b54358912119a3ccc05b013a228c0428798a85f1aec2c3444988920c52a14c4dd2843) (ReplayFast.packedGroup 6 0x23bc30a8009007a29f4233883110e61f6c3f78e2d089a505c914930d267251ae92a8f0ea673185453e866d267148a67169417007a18544778a7d08ce20c4439858500120a5c9148f2b1e623bfc0b2866d0e1a186630c86249c5b00f430a88ef14fa119c41987ad106221cc0048e2d014a51aca7a954b82f24242a7ac03d08ce20cc3d680a50cda05e47a9546b8c5a519638687132121505e01e861511de29f423388310fde1f6c4398585001211340c39229261a4ce43368f311f463d0299ccf2b1f463cea986c6270c5a18143868f40a4530a5c7958f310cda028c5704e2d852e0a6479348ef801223bc716827105ba4c3414b803d019a028c9148e32a61b0a641258731212200f405192298aa21c34904d3a708c9468e190832307fd38b64778009007a38b490491a3261a48a42b7910d019a3324738530d84ae127c277808f027a06d492e82bd282a20c43f792dd23ba3e6e92a8f9aa5bb49547c65229819a38ca904c03d23464824914856f221a20bc888870d0aa254142a2c4a90a8948a601e92290cc618043868465227618a2914c0cd1c6148268d18257093e13bc047813d036a497415e9415106221cc42d87ef245248248ee92551f31490625c84b109d548a6331860109ae48a460287470c51482692a8f8aa393100c15c51a38c2a00f466591a30ade4434066883110661f6c3f787ad014a05e4726844d1f4638ea8d1c6151996431e0668e2a9997136c12b849f09de023c870813b028606d4259925d277a332c34686e72a9138b6004824b0e6238b471445f7893217da716c24b0e6223bc0048e2d218e45ce125849f270e01246d590e509de47ac047805f036a0c4c170835f24324ac48d186e69c5b38b41258731218f319c7c8c0cd1c9938b626d824b245a127c87284ef09d647ac047805f00ba12cc09e81b5277a141418990db22ea1a343738c3b186a1d2461b48ef9c5a23bc7168f91007a1c3479490858ade4434a82882f095244448f64fbf8ade443441887db0fde3e8e8ee946b03b13e460048f6a9c7320bc25493389c5b092c3988e2d050a0a6479a4e2d84961cc47168e3918ce37c271cc49f1c723e1609e80909c73095c01e846510661eb405287311c71392e33194f49c7305e492a8f049c5b092c3988f51007a4f5c9bb4e29807a3426aa6909099fb198c9864991853a505a398c44d2a950026aaa80090e62116401e85532aa6126c4c88cfd04e20a5c1429215062a0c4404382bd24c2063c813856708ce20a43d793cb201133f622c85532aa6126c01e8cfd1a12159c2338831105220cc3f787af0f5a02940b28e15037e06ec09e814300fa021c041818f062638a415e93cb24aa3e147d9925b1f21342667e95530936154c684813b027a050c03e8087010638a481392550ade44347d795411f7d38a622c83130aa6352c4488fdb1995352e36886d30f09342622c803d037e059405287a7105a44348134cfdaaa6126c2a98459007a092490a8313053a0af492a8cfd0ace119c41488330f5e1eb4052816502f206fc0dd813d031e4f2c7d14cfda4aa319c6d08fa719fa04f4215926099fb49541248049007a319c8428fa7208e367c26a813d0c0a286490292690a82007419a92089323002422c899104e20a5c14292151e452646aa980090aa6551439884590c2a00f4684858514fa035c2338831106621cc3ed87ef0f5a02940b28e15037e04f40a1807d010e020c7a18313057a49544c88e4b1dfe33f4316866123ba332c79f4d098012554c24d806f0e62116401e8249242a0c4c14e8c671ea63cd47a785670c0a50d48eb88330cc21eb47ab80a5059e0b2c0ba8d0898cf00f4aa6478fa4aa3c22004c73100121e3caaa80cd1c52154c30a858508b200f46a5856708ce20cc3d680a502ca06fc63395050c0a38ea6a5c6150b0a116401e8e2d0ade443441987ad014a05940df8c672a0a181471e478faaaa1cc40048d4b0ace1e3c06682851c75385671c81be8f1f154c01e846710661eb422c80cd014a493c0b2816f02f206fc4c895050c0a1e3c3008e408f1f154caa984db112246fc25993bd196e38dc7018e1501c650743c784a093231c2c63389910f0d352e6a582851e3b033471e4d4baaaa154caa980cd2846472492a8e0b1982330c01e84a108ca20cc3d680a502ca05bc0bc8e1d1c9e038c6a5878e999748b48b94009999623bc3989555199600f430a8a7d08ce20cc25388310fb61fbc3d68e4b014a11640b28553037e04c478e803d1e4600246f64f1d88b205940df861514fa1614302950518cf1c2c2a1878728ca319a725cf2b052e556c79d4009845e002271cc1210375332e66582851e7137de30086612481332eaaa873108b200f46fb856708ce20bc41988430f5a02940b28e392a0a18146818d010aa646fcaa981bf0376048492a817902de3c0479a8f13009e04fc071941d1996128271cc70b02ca150c2a98459218d37de22c8553237e554c92a8f09009e344c6fb8d11007a4ddc25088330f5a02940b2817902de06fc7a98f1d026e04fc071941d1997276c1b348ef852e23ba398c97d0e61332630084d70a8125f624f95528e63392c4be95591c5255543984541812620c4414883310e6201c3d6862b0a820292398d5530e62116401e8e2b0ade44344188829106621cc3d788350f5a02940b28553037e06ec71c818f0242)) (q (ReplayFast.packedGroup 6 0x185427792410a9e3e6c12587310e463e8c26d90e1245a12cc9de847b092a1c342a4953d009202447c2924b03621414a4d8d1715aa05cc69b4fa383ba00247cd824b0e6245cc24a90129f37077424280090c2a38f47cd84db21c2332c259953d08f7166423d93bb0cae0c5c28b86990e713e6e71e861501423e6c7d190129a9f18048fc4d4d9a9a353c1b351f98e1a198c93e95331eee3412809ce65007a198c93e8e4c9f470ae416e4f9b83ba1214277854f1f3612a4300860520221c34a0793169f37113471e81dd090a23bc01e8f9b1f461c348098f8524ba0af44ea902b1f0e198ca9950138e1a38aca388e649f4738f46fa925d057a1c344ea8f289f3738f40ee848511de38ec7c2905720163e4c331856f24cd3e3e20291a507fd38f624a81dc9c5b20bc39380f891df077424988ee802b007400a48ef85320a1414b827103ba18544778495204e424c71e8d0384921cc200ac015011523be477849505ba38da477c44d092a0b7418a824b1c491e3e0668f52895712ac313d1110a95186634c871e8bbb033471241dd801200f430c81dd0bba159c23388330f5a0294aa5803d184117760ee86190c4e23bc92a803d234252ca0eec6190c4e0774004803d089a0a743c7856708ce20c443987911a06033490a8731044e177433692551c2117762b391d70c5a2e4c2ee86050eb2390a681c03d0f1e159c233883110e618643138009261a19b4a35478f83ba0a7422692150c321e3c066862711de340a3c7c6190c4e23bc3c74d03a4aa382a30cc62711de002401e82850532340c8488f9b0ace19b4233883110e618647c74d03801207743138d031c5a00f42b38467106221cc2268271019a48542b382851c86380c33686189c5b0a1447781dd1a0611341388e2c9f0749c49804f1d998633041b34d03850a00247a0803d1a06159c233883110e60a14313866d1e02186638681750c3135ae09880f89a070a144778f3a8c4f07744778009007a340c3138d6b0ace119c06688330f5a02940b28fa32a96113414e83371e3a0ffc7ca870b07263e0c7214fa3807a35ac610c56718413c7614e8337298135ae01e8d6b02ca52ca6b5cfa31e3a013c0668d6b027a092498292270036017c02e93b9259e0c84916923b200f1a4c2814d6b807a35aca594fcf849247ec9824fa39e3a38a438690af1c9700f472594ff10dd3c7630a844d053a061c19b94c107fe1bf47d1803d053a061c19b94c10e1611341ff83931f063c742b19505019a18047ca8e6a9e3b26441248f1c8c4f340c004803d1f9e401c2b38467106220cc43987ad014a552c33686270c5a18143878f34a00f23bc6818fcf18ce3d4a7e7cd0303ba23bc004803d089a0a740c3833729820ffc38583931f063cec2b38467106221cc316866d1e813e0e02786052a0a158c10381c104de53fc3f54d0383ba09c414282991a063e0c6b98d71019a38dc90a813d237a48127cdc61521253e0e681827103ba002430a844d030e0cdca6083ff0dfa3e0c7cd8fa386220b3c38f83a70d7a525a7cdc56704e20cdc0c394c10e1600f4233883110e6327c14280cd1c823e56027813d049247e49024f83889a340c142827103ba23bc716d2151e3935a630086630c49340e14c82851e6a00f447781dd050a3cec2b38467106221cc138804f001218542268187066e53041ff870b0dfa0c8c64f8f3f1a061cc49fd831104760b3c38f836721f203849674c9f8c02198431243a3a1f253941b341dd91de002401e81dd1ad2505c23388330f5a029471683a3089a552c01e8c2188ce20c443994f4874738b401e8d69282e119c41987ad014a20c43c888730c2a16140508c9f24c6089caa5866d0c5a0e8c6104c9f9ad2505c716803d08ce20cc3d680a502ca20c43f787db10e618542c28f831f463e6c286c66d0c5a308438587590e8e143464f9183100a100a7c1c03d08ce20c443994f525b938b601e8d69282e119c41987ad014a38b42269255234138b66b49417204e00f423388310fde1f6c7d192551f2935a66b48d8d889a4f3a6b4d3cf24520a1414b86150b0a409c80980a3007a119c4188791050a0a5c138866d15c205fc18a8c21044e17747c18fc70eca215a4f6c2852025077600488ef1c5a00f480389ed282e119c41987ad014a552c00488ef1c5a35a401e900713da505c23388330f5a02944188873019a0774a7a8453088605946b5813d008e4b1400d832701c202249c290d1060e362e369865883bb00244778e2d007a401c4f6941708ce20c43c888730c2a161405081dd0cda18b49318c21044e0e8e3ac85dc83bb00244778e2d007a401c4f6941708ce20cc3d680a502ca20c43f787db019a185405090271f46498c113872303ba0ca46b5813d008e06dc089810f225e038c1d182b9171a411a6b5c1791c9d35a601e900713da505c23388330f5a0294aa5803d08ce20c44398cfd2a9927b6803803d089a061ca0b8467106220cc06687db0fde1eb405295551ad23e8c6c68d8b1c8604f4023816f13da3f626b4c1871ad235ac719813d008e05bc7e789ed81c650744f6937caaab00f4a0b8467106221cc80394f5007a119c41887ef0fb611348138fa320a5553685794f58cda1c3431654178ade4ce62b39026a00f0a5c1428299200e0a1414b86150b0a48a405190272026061c3368ae0a453159c14b90269c5b) (q (ReplayFast.packedGroup 6 0x143401e94a9034a0f5c0bc910f25b9350e01e85971f5e143400482bd05920b346a184dd18423424aa984a10aa61164004803d113a06547d9873120a6422c9c68ff49f674a549af912b0d0e1cf2684c03d1b86371494582470e623422610c03d1f5e409c61090529f5f18042b3866123ad38a629f84c89a87002416682c90c2a350c12584dd0e6238a47c6c4590aa6352c94a86e125161a6c39e91e69c53350c12587310b2e14347144e6d8742056a72fd55120a135de24c889d09de06aca128179144329ac0398a209a87002416682c9057a18042cb850d0c2a00f40508cfd1aee15bc8868c212a0a20cc38587ad014a05946e084590aa6352c3c1878703761b846a18a149b8355048284d778142137416682c9205a11642a98d550572356c38bcd4b25160d4437091ef0f0a1c5c39e4d5588b2154c6a5955309ba0b341648315294e17c494587851a871a6c39e4cfd8932554c6e04c21a21a22663f392e68b2f143413882850b2e22644ea906291330a64142827100120b241668d4f1b12361c82584dd1841165e14c82710a1a165c44c49d588b20c4244cd4a90621165e3008299050a0a5c1388009007a028415e82c9059a165c44c89d519fa159c33084671062216c6a184d3268d350e26e8d77208635d46104cfd89ba09c49938d7d1afe30869fd928a93ab18048068e2520121984a45489980120a64142829704e2402ca5c84dd1af241149fd94ba8b2f002416682c905320a1414b82710a1a52a426e8315294e092c6a98d552515143600485970a1a2754168937511312756004850d090a165c610805b287e4bb48ed8e5d057a397c67e8f9b13aa122444f8fb293ab40c482e86050e1a275267ec0091842143424292ed1cbe165c72e805b23b633f42b38489113e3eb267ec00918424dfc286848525da397c02d859723b600f43868e6c9843002428685971132002428684850b2e36fc16484dd113a019ca9f847f03324ad244cd2a31b7d1436004803d1842016c9ba923d26fe50fca58818f03320b242869499260a33f46a18faf1a9a159c33691d70952181444c8f9899fb3084004850d25de48f40d48249142114360048c21287e0af49ba85970c2a00f42c28e5f19fa3e6c2338831106621cc3f787ad014a05947c6866d23ae18b4302850c9f1b40c48ee905c9843002426e85970e7e308416880c705aa4a8c69b84b30cb619742d386970e7134de25090e0984300f469b8f8d18423ebe2cb90ae9f47091c22983149f1b34dc6a14e6d8cc618046828fb502ce3fd269bc28520ae0a142cb90530ace1c3469b450d8e1e417439f904b089a143267ec03d282e33f272fc285052e402a72ec05b29624dd427094b9254652bc23f82c92262436a71ed0092a6a40326a7c297050a40422cbc73f0012185401e80a10e1a38f424284dd0c2e0774277854f1c9652e444e92a30b2e54fca128195033606640d682c90496263428b83150e621a84138923b0a92353c24a8e209cb312542438e5c9c971254a9e4e3d8e1a1cfc004861509ba077471e824b0e621c8c6b98e4b1cb24274aa8908e9cb3126444e84ef032a5094a5b8ac49c97002426e824b0e62350c6b9c271050a0a64a6494a7061e35cc6b882c9251538f6004873f03ba38f472541dd89ba0772725cd430e1a00f4842902a9c7b137413882972992529c6c682431c73356c6ae928a9b1b09c46c683149b8312642cb4d438e1a392a69bc03d08ce44ec6b448ef8ade54122cbc4ef09ba13ac2578617013a52e444e92a300ce54fc23f9425033606640d582c9131a145c94485970d161a840e58589217e00b42fe80512562044a185c44d0615077616890bd03ba12cc87084ed035a42542f4831283bb0b4416a93bd03ba197230bc49f247a4e6404843d7889a114c0d492c483bb4aa434d8738801300240ee88ef07ae185c68b889f0ace42c268bc493199612147e0848723b601848524ccb892612547364cc98ade159c819461787ae23bc0ee84850012185427792410a9e185c26d90e109664ef423d8b7705ba332c12490e701220a74024922d003606ac0d890912496057438985491aa12dde24a84871cbd185e0ee83d70012125430b91731ccd185e00481dd11de0f5c24284ef092a00f473380911f0a095c0a181b10a0a185c5bb889f1f1a3c3c98b8cc91f89227e927889f27552dde24285630ade18742fe8f8d21ee05d456a461796ee185c7dd4b778ade3e340ba8ad087af23bc0ee84851a2e0f5c26d90e109de4904259854f277a34dc386854916ee19b46e0824921ce023c916801b00be06ac0d890db02ba350a5bbc1dd090a13bc00486151b8209249b18731011e1c8c09e81b1194a2bc45bb81750baa46826e0c493092a398269bc1dd090a13bc2a78d1711de505c38691f90cda409c69b93171c7218aa1ebcd1703ba0f5c24a8dc10cc619b424395391b56428a6e0c1dd11de345c1eb8495090a3e8c1248dab011e04f401e8493090e428c7d786012a6536fe2498495090e39621ebcd1711de077424280090c2a161471e84ef0a9e1c342a48fa326c6404c331866d090e3e6c6df90a31b823ffc26c806108fa0f5c132850518eb31d43a48c70a027345c477870d202618047cd91f99a6e18b2809c70d1a6e18a27d1c4931cc13e6e2b78567206134de01e886f105a4c5c99c846a9a2f23bc0ee84850012) (ReplayFast.packedGroup 6 0x95c1528dc69b47070c6d14dcd9b9a3d9271ed42309dd38be0c3844d037d37366e083a3007a37342b1846710661eb405281791ea20a942268dc70bde17b4aa98b9d171e2e7c3b18f6a9b9b132c38b8f5b1b9655447a84dcb89961c5c1528187089a371c8d1933f0c761fa418882430e3a0b841ae835f084a10ac28d92c707fe06dc07281090a01371630492969b870c0c2fa4dc19b1200246d290ac9b4f10741894da5893e3e126cfc46527ae3d526c4c0091a26359e0668e629a2700247b345658386371c22682270622075c15e832904d20e4c1ff43a384e20e8c14085651a26013c6b38249142235fc2ee4d678aca0e8c1d48d67019a527a6b3c56507460a0479d4d138aca0e8c14990268acb09c416e85648bbb011c09e8d728acb15941388d130aca09c41d18281052617747918d13809e092c2bd8203038e15ec26590dd04964cd4187844305c115961d183a9212609c416e83a30502002479e8009019a38fa1d1c3a30aca011c138813d05ba36846cf8d730492407c13e90468f1f038c0bd810e8acb0e8c2b2878f049635522b2c3a30f1e09c4a53830f062a110c22c8d550aca132c2bd8d129aab3e446614d138fd218ec17090f7044217d2661cf2704fa3cd22b2c0091eaa033472843a3874632b46b382490482061c138813d089a06dc0df856509960c4421590ff05c213ac30487e9269e126c8c090df0cad330628181128acb0024817827d20b50e8e0c3856504e235546898d67019a330c660844d1b120c4419b824704760ffc21283a29b13113418882150996453c130838b0666044ca6086bd0a061a7417085870fd1344e1388d111a2611346e38311042a362419b94c307fe1c6421283a721f206026c4cf2b04fa3cea6aacd550acb061c2b282710146359c121824b099636226c6c6471ce115962b280091ace092c0668d83a2c638ba6b1cd8304fa358a2b2c1871ace028c0048565099609c412582431b13113438b948d23460c44170835d06be10ac212806d036e10141ff81050e321c7408480fb0a36459c6c485730bde072c466802c9b134cfc9a44d6784e2371a2b2cd670ac9361e827827d204935de7ea827d1f9535ce04491bd06291e3e3c78e4e9acf092c3984d55801239a40668f6c9a9f05bc70f45659e5a09f479e41c58aca07126a6d4dd1051350e95886e70d6a0812696c36710ce0c4c68bc4230cb9342612b849c99fb127c87048678596219a665c3272a59264614e803d004e26440b292ca99931a343734c218daa1b442fd4aaf889e0c52508c321064a07fa4f6c49b28a5219e16783668f97136c32e4597a66e165a3ccc4b109d91c5e24c93e68b2f0774102450d8a9e13ba0eec3212a51009e027833713221f2c01381c92292045a0cdc06529a9002600481dd287e00240ee92a303361214286955316ed07760cd84850a1a00240ee859725da554c6648541113e345a2cbc1dd03361214286955319950776004861703361214aa981dd0496002415e819b0a1a00f426e873116ee35cc848889d032a165c9c68ffa8b2f125472143d78ade47748ce81d883bb066c24295530012066c2868615014233f45bb419b8012066ca1f81dd0012066c02d94b126ea143401e82bd0592165c12492ef2932137491e93e9035206ac3748a110e624a541eb8faf1a11165e00482c9057a07740cd805b29624dd42cb8c210e2d165e0ee800903364dd414b82851b1a353c11387991c79150614b89ec861706540b1426d82fe06da0eec0090c2e066e004819b05a2138c06382d52546077469b84b30cb619742d386970a821ce20eec00903360b440ee9553112249442f484b32835066e2868009061609b4951819b216a1506250955283371374064819b09e2018c0328dc11b963734433928a84db002426e830b0b2e185415e82c9059a150438b826d08b2154c6a58aaf048e0c0c945868d0d3e160492a928d1a592abeaa98731094200f444e8195296e52ca554d32b0f4d09b62cb830b057a002416482cd0a821c5c26e850d007a372c6e690bb1ce2418c9458567222e18141238831106654143f787ad04da029439883bd21211c5e00484dd0a1a00f47cd8467106220cc3f787ad014a059438b84590aa6352c0df9295071e449c346928a8e2f40dc8ee90628a83002416682c909ba0c2c2cb850d0c2a150412587311f1a39c48488d772aa242aa2a0c00909ba0c2c2cb850d0c2a00f405085410e2e0ae46aa47178012137401e850d0b2e0c2c2a0855308b20b341648aa91f7e359c38b4aa988b20b341648d870e2d150616682c91b96373481b90632516114c7df43d7832a06646a683d7271a369c6d28a1487af36246c38a148617165c28680090c2a00f47d78d430616137427880c900ca066c5548541155e091c1eb89d50aa60a746a5928b0d364d2c8f34aaf8012143426e80c909e2019455483128a830024286803d0b2e3ebc1858d4309ba032427880651552066c951831304c20e342a085532529150601e8faf0c023324852846709a61502554c45908a60f5e6e18dc514290c2e0048d432546165c286803d09ba03240ca819b1b821cec1eb824b06160c4c8a99091034a397c7fd938d02da0e54554864b155d370622c95530aa60c4c2f8929487af350c00484f1001e006c26e80c92546165c28683d70626089c816856f221a53c40e18dc087af))))) (q (q (q (ReplayFast.packedGroup 6 0x3026c1d2551b59357e91e84dd220a069c0d68617287e0b245a982a51b8e468c11382531b0652846af4d33814a3ddc8144d31a87e0b3426e8d331a624bea6bbc53927112d56004803d16aa4034226817504da3ffc6bb4f778f4e54948564f3d80b652c497780491422436a796d2551f853cae01e94b28acb05d42b24f0b8a923512136c19504d9397619591029ca31a2c8d44dad82f23dda6cfcd8104fa35826c4c4b7251e478435d85870d221564a8083669b0f521c4fa863a8183030471c4d839af628526afc1991abd35fe0b1815d02fe0e826afc05b018236b46d788789a9f35fc13e8d5e9a57226494e4d13890e4282681cd87052e0a148044c678d1e45e25cfc6890c252d569e78b5496a7121402d91db00124bb491e84dd28324dfc30b818f1cba42b424490251f623fbc2b5921c9567061c19b83fe93232d446288c4b0b7e2d4a0a9c6c10a061a742c340279322009c0a98cad001200f46338ab304920124004803d260a006ca59813d02ca26645cf92269567002401e8ab318cf119441987ad014a49542b24ab3827a002401e8c67253a15ac41888330fb61eb4052816515664152633cdcd2042554481249919322009c0a98009019a319c7284cc3a4aa3e224ccc17902de3fa24c8c02702a6002401e8d9e804f2664681815324aa32b42d681531332344c01380091e15009e226829d001200f40c383372986013c4c891a3019a0ffc11d80270dfa34ac0718d4e9333344c4cc8cad0b5a16140a980092052330c01e929d105220d441887db0ad600242828c33093635ac0ec92551f624d5c2dd8c6e9ad749547cb4cc3807a15ac94e88310fb620cc3d680a502ca04f4559800920a92ace02381c303b2440c11383290112006c08749999332054c65685ad001237e47968a7d045e3d640e18f3c82a732b40a980a31b12360c6898cc31b5609241388049142216b42829215061e116489b8d6b15660b2c8c09011036606bc52586d71ae535ae004803d1566158c2338829106a35ac140904f28a241826b5d09728a2421a559c271001200f47958ab3105e1c9c6b54b5596aa412413e9020998700246614ab380124a749808ab29b0736240048d13019a360a7cac55129253c2e70680cd1e153626051815304e232b42268d89242a3e52808ca6d159e16fc5694f95a02200242268f9502fe35dc01e8ffe9f2b16b42c28f950ad640a2808c44d04e24854004900d9f1209f47cb4fcf80b24a127d4c0091cc535ae12491fb040248141948d6a9f2b14145664f2b9f520a047cb4ab39f1209247cb82810e623ea22eec24704760d9a0a9cab3009e344c1388cad0b5a0334051815304923f3c7ca8a110672160434885dc82a709c42d68009007a360c013ccc5009e061c22694c3066e009c1ff823b07261bf469580db01c6119470f88290a7243640a94d839ca20a0471f4d2b821e045c35e85030e3e1a4c2a989d521f210ac0dd4ab380122acc661ccc304fa0a4c8244cc3801240a2559c0a31a2632b42d6858504e200240c3844d198604f47178dcd1b8e154c8999029253a15ac4148ab315c620d457087630b6e4d5c8544cc39a2603340048d82995b0e8c6568cc324aa3ed2661ccad1986403413883a301463ed46959301105e44447958fd32022409c1248049242a15fc1878a11088646449bc82e121fe18249de911ea02309f414990469fa718ec947870b220a153c2a64f2b874632b4661900d04e2028c01e8fb51a5614142659301105e44446e3844d0492094c1208fff204e09f47e994831fea027c0bf8f2b11a6182426d92c29fa718ec3f491a51e563f4a806ccad1ec93ffe980882f22221c9c3e380df0a8e063ca2180f09fab4a1c9804f8d80c2126c8e74cc3995a00248564cad995a330c12b84cb093e1c5ca0c90e309de023c25d8fc10ae615e44be8143036a1b9c7c6925c9f83132c31c92a10bf93e3686585fa9aab3da49b08f5a998732b41d18cc3019a35547c64e71a6de087c1b34d559ce232b41d18cc3019a028c138803d0ac6119c41791110af63f046e38d55052638aa7e0c5ef283213bc8f0854f1f7f1c2c2a64e71874632b466180cd1ce23e3692a8e089ce332b4265803d04e2028c947863b09da1c2c2a7920899873c1c92a8cc30af63ca413e8f389b8304cc5214cc39e0e49542658271251e18ec3f48dc109da153ca538e71234a090c7c68cc31e5711340bf83111e560ffa7c6cf8d04fa215c7884f8d90ae3c4a795c39b05c139c62658717171d330e661828105263c8a6e0c24b0af6531ca024d8d869e39c2656c3a30012362465692551f6d26660048d668acb05e47d443a3874637044cc8d8d007a04f4232883110661f6c3f787ad014a05940bc816f20a6422c7fa82a5030215948134dcd80c2126c8ed4dcb872a12926c6c9991b9a34ae0668e60933336944cc4b9f973e4b3c6954b9f863205ec92f931302c12e3e31d863d0fd20c54187860b13d2432c2fa49999b8237341d18f2b099600f438b8fbf08ce20a441988350f5a02940b28dcb1cae4d5c7c682a5089a371c2f785ed291a554c5ce8b8f173e26643b18d8d1741372e26587171b953efe26587170ac6372e6e58f8d1cad3e6e41b882b14313e36aa88e4c9eab472c4f481be9e5703346e64e71869a0b8272fc6b30e41393e071817b02c1129625184a504df054c005826e9c87) (ReplayFast.packedGroup 6 0x39c857944504421b5424d836721b6023c12982d6960b42bc6e68505093612b4030847d160a2c1c584c34d088210947c74b05a15e37342829445093612b4030847d160a0b7458482cf160f46145834b0984420b842d2835d25652c16a228dcd0936088416d82d7126e19541a6841f084a2c24582955316160cec1e58751212142bea2282210daa126c256806108fa373426584cd26fe48f406090510332145ca86868b0d321a841b390db011e487c1c2838d06fe554c277871f284a0ad41d38b8d080642ae848850527ee422a852c03d28151b2e36585670ad63aca851c4cf2025428602393d8a12f43e450a844b037d38e632982211c714256a378638a1270edc446418b831621aa843c06529b20322842c6010cca0a3a82ec1892741401e38d934e9b0f01149b94183830602ba5d8c395290a204c1e94a33843a15742d3433186622f0c8ae8bae8663148c2978bb1175e456c519418181de0cc20a0c5d1260d04e628280e30282027c74d8f77225e01249158181021204e41b3884d038e081401686c122cd060628280e3225e4b3c0c0850309ee361a74dc685200d2a7e0b78d3894f32bcc577874b15b10f2e53c83cb153e2a4c1d68a94953f0efc1d98a9e99273a6c82e8c1b0ea2324a831c287170d41763a7876718553a6e3b187610e92307a5bec3cb165b3a240b58e9a8ac3158458e82e51659158617482f316f905563058560824f0d849c040ff824e055407f927aa0a3449421580c4830b061496d44fd89c252ea094c4fd025203aa598c6b70dcd2cae25092408fe31fc417f82f116551fc659882ed168d09be3e787f104dd413e38f84009adb019c270847e996f35b49d28cb6a08f0c8c193819502f6056a821c187206d00360e18395007e037c00692469a371a343508321064e140c08b4325864a0c841388d57040e013c68e82811a3540de1918321089a0a941ff5033906a4d5a818c2a1049615ec100489b845a226a817c4cf227d40860c4932ca03f0274192832708ba51725bfc39516fd4046191832105464042809c17d25b5404622683fea01b0c8c193819502fe056a804c71b05613ff639e877c9fd3020403d802c97b70f0c1d88bda9a631f5c0eb429f853e34c243cc1c3007e21e26b8c2a11a6309246984d579ae2354c1408d569ae309f41498d709f2f0b44271935a9eef1a343508502956f2adc1db8a9e9e7b04441c081169e5b0144a2a4f0b80ce138422e809d2a7e511ca6d4dcba1b20a0c6e592489d2f145c34c932e9c73156c2d24e2da6860cb26cfd1130a9900067d79115000253744364d8984f649d26c3c3a102c12e3e125857b171d28e67168464946f28e430e8a369b0709ec1ca8b529aef445c943949c9ad31c346b44d6b8546060c9874d6386f208ca6afc1770e2615326a7c6bf0685352626e90e88bb71e442ed4d358fde1eac9274d2980765132693c7b71045335e075869d0b4521ee303887b25cd2a6e5708a7303a62a6a493c92703a624ca092c1250a352d4e0e191a690f30cac0ed4449854a1122090c27f03b1030643c805b01820484a4c943f247a0b24a834121824203047574121824221e6022805b287a4fe4a1f923d0606068c04446179a52349c1b3424185460c3a090c241287e185c15e812119ae2d4a120c241018250fc15e887899af121406094af011e089c1eb8ec109123af21ebc04304fe0f5a090c485287e0b2426e923d26ea048466b9445256a54fa66bc0c119ab121c2498ee296a7090406084931de521e677693251d7d0906060805b013a4e94a5888791a6a4c14a518cd719aa094c1208b529a6b21e49d280c1247a13748829419031e06ac24292ef1d061f1c9bf8e9690f34e94060943f247a0b2443c8d35294521e626e9419090a48f40c7937f274a03049ba88791d261f1c751487989ba5064242923d220a06b4a1f82c9057a4e940608879062a34d6129950690f309c443c8ebe96a750ec5a9928a99a7334c668836699b73bac36d8ef099b3336c66c83669a67118425784c10c7e50bc31e4d3180922842661c48528312d562b591e296a7011c25b8f430492094c12b83031b11226624284dd283121e644c804308c91596a2b808e8183016c004943f247a0b340cc80c10aca21e498294a31b3e358c45148798aca09c4060937f247a063ca1f82c916a6002443c82491e7a34a43e38d4890f31594060943f059a0b245a9800916aa367c6b190da8acb030491e81990c2e4dfca1f82cd05922d4c004803d00b6159409e93052946094c183830318ce4fa41d38d3302ca26640df84050aa61c7a2b2c0c10c2e4dfca1f82bd16a600249ba8d6b1e5a21e466182491e561cc42b24879a5ce00f43f587ef105a1eac94e8ffd0149030691e943f059a0b2426e9105035606b497780c104e20c541298e390c2e0304a1f923d09ba44140d592ef00b606b4138831504a606640d3855305924fa41668c670996330439091a310f2353c9bf854f16a609f494e8d3502de35da660c63f0c76182c2c340c1a47a137488281ab25de069c0d6854f0332185c9bf943f059a0b245a9803d0182011ca51822704a60c0c63393e9074e33048d183ff080a48cc194870b1e16357c2a48d309abf4a742b593d299834b146c380e5198103069bf8b53007a03046c194b2818348f426e910503564bbca1f82cd05920a946e38d5f04a6)) (q (ReplayFast.packedGroup 6 0x43c89781b3030e05ec9f283a5148a0924128820705b6460418b899e948b2e3476b8edd1d763aac243932491ef4ac41c68b3102291fe6915841f085606da366c32106fe2852341c2cb09ce04f48ed80471a361a0c047801b022210ac0878e9b06fe48aa341c2cb09ce154c09e91db008e06dc5e0801b11ed19be91e805b1dbd19462828ba687ff1094584840507fe094435f918f237114d609e8187036d149609e85350a4a148c2938a448c072b4461a8c7703623e3a29ad1db00ba146c09e852514ae14bc61e452598a204f48ed8a5900ba149428d8c8289e705e469443018db631da165c2cb09de127c12984cb060213cc29485348b1f0a34aa84535a0e6033c7b344f386020b2c12984cb095a4dfc91e909b031e066402d9051018200f450c88330f5a41cc29a8db31b6230c4052813d240e0a24426902886030b2c277848504a612b4180937f247a016c82884f3001200f450c88330f5a14d4a3680a5052240f229ac16502f205bc0ba8fe51a7e350429a8f7a89e712b402d9051001200f4a0a88330f5a13cc0b2817902de05d469e8fe31ef234ec29ad097027a08549034301859613bc24f82530602002424282bd20d2033c7ae80051e6d143e302903a89e751b4052829120750c062778485093e0b2c01e8a19105220cc3d687af00120af418093cb031e033c279946d207913ce0b28175037204f47ce430180123d1c7b280051e710b2e277849f090a094c26584cd057a0b2c279850f0b0a1b2c231883110521fe43d785350a0a04f42c78ecd1cfa3abc7768eeb279608b4145866f031e4a64180458f899a132c277849f04a60b2c28785850d9614d4282813d225e4dfc903821504ba0e141bf81bf030e47fc15d8ed922ae3abc8318ecc8a6b31bc7668eed0cde3baa287c4cd0996094c277849f0596143c1a7834d21825262287c4cb09de127c2c784ad099a094c24282cb0a1e04f429a883110e63bac7668eed223a3afa29ad30108c63a442b38e8e8a1f14d4287458f80923f6c03f94e68a1f09940249269042a4a2c16b44f3857a3b8c7728ecb000a3af2165c485057a03042798ee31dca39ec2b38463106221cc42d82cb1dce198430084d71ad2327c3288ee90e161ca422c87828597338c67282bd05960b3c86d8ebd264a1814756804904921cc46b98ed704e243ea279c4f3018239f2279c485096213cc29c850f1dd914d61b286930da23a6c53d450f89aa0254775856708c620a440386051d7d13ce776853509e6135404a850f0c06201c41484630ace3baa279c51127d620dc41584f30006119229ac5350a6e143e77582e3057a01bc2b3846310521ebc41a93cb28a24d5c9f5818f01b21b342c7850f0f663bbc6768e9f19d2339c16582cf24be1a0c86d85050d4a292c93086e2a183016c16b50afa9e6080a827d0791f7a344c144925498c71414583c5850d9633546194529804e00242498d128a3b2c1c28e8c2f0a52318a28ec51d0a3e30da80ac6bb231e162262ec0130036023261cd015279130c684d8fb71fee121c3e34b0798ba30c42918c6a9573414416c499f9d363ddc4264265883e10ac0de4253893613bc12990af288a088436a849b095a018423e8dcd0996133425885531572022c02482650366107c4cf4265a88a126c256806108fa154c13284b1099a132c6e686d50442094c55c808b0092023c8578505160e439c2c29363218230e4827910f222a172463751158a0a30d2887c5050b86173c619504f8a0a413c63b50c18a0a43048878c7722271d44608510f8a0a31fa860d0c10e9a1d8c63d50c1982a1d2460750b98a0a413e61b85050b8a31c261cd0271dee0a5c85c414b86ee09c42828c3b18724f841e386a702953e3e2978a509477443c2828a3b18052df66548cab22992c1e030849b01160124129827106ba0d3421584251f1e06da55cc98d04e2050c0d881b5035652ac860815d085a109434586990dce1c7c202833f079642442408b7d19562c1c55c4cab995232aa5bec27115e62c1e0518b7c89030cc48a68ca9209d0cc63a487510e8630a2129d4450daa126c256806108fa132c25784b504a6439402491eb011602347ed813b0902107c216842509de154c0d89363131a43040ef802d0d161a640f0871f08120f2c198909116162c1a582c69d2181094e12984cd0996126c5829112933f06b44cf5113811e0c0c15a4cab8eba32aa654c7630e9a32a251dc5050a5e28ea887c5051821413e3a48741184932a63ac8ca89cab10aca254b0584a6511411086d5093612b4030847d1b9a132c26681431caa13bc2a981b529564304212868b0d320d0438f91c884a7126c1298b0506ba0d3420f842b084a39547c7c49b095a018423e8dcd09961334258808b037a004c2a981630a2e063434586990682413a582c253215e3734282849b288a2c1404784ef0aa6439c9b18f8e84cb195413250e78442095c2cc82de9f1f2eac517852f17310cc61988ba0972b0d643508516960b126c72a4253a15e511411086d5093612b4030847d1b9a094c582818f172a52ac4cfc061011e06dc183838505be267c12e4bc1811e06dc1838bbf870a54225cac50509960d3420f842d084a2c2419d81bb036e0f2c2a990c121221c8c34586e717272c1c5d78b0b8e921d445ca4b0797262efc3a38bc084a712c4129842b084a057a129c4b12936) (q (ReplayFast.packedGroup 6 0x20cc14492fc81670ffc09080cf01a23b6472693f92726404c0b28fa51fca010406f8547106e0cc498088570f8e20bc2a780b301721c9c104933121050cc609080cf1db2034472693f90d0606c410483308d07121409080cf1db2034472680450116018419845478242033c76c93931f4a0ffc0688e4d20263f9406f804127f2059442987bd1056151c078852b26011a062c882c1246118b624f84ea8c07195c18b920c8a5f44bc940450b897618e21ffc121099a3b640698e4d002a50fc1ff412182424192198c4872105094e26d84ec82430cc47a8809504a63b649c98fa504d6407401f8121211a0a9c96b816502fa3f949d280df1c9a411402a81c30f161e2442a88292aae3f4a090c2531db24e4c7d2826b203a00fc98b883110e61f6c3f790450ade181413f812123ba18ac11382bd24a25192198c2531db209ac80e93931f4a13748d980c11fca3934822809701be070c3c99083113a063c3e3921d090a15bca0c908c84a7142c845833101823934018800926ee423441994a50f5a407412980a504fa4112285c33109ba030472685ad00124ddc846882f220a5064888854f094222740ca933b1fc90e8e34e850a86630cc47d28f5100124234265852f220a50642a984850746505441488350c06420c6e68f908c0716b42428d9d1b3611b4a2893570942423c2c6911f0c12195c18b934d212a1ce2297cf5109b61364847908300b2121c50c83a30a1f20a441a8dbc866314bc01c81751ea20cc48418f91093636aca0c9553203a423484882970e1a15446cf80a48663121c7a880cd1c9a0164236852f02ea143c50c833124aa423c41784cb220a09c4888854f0bf73efc9a7452f9ea21364841805909b6423c287c4872602353465643018cce0c021ffc0cf1ea10f2e242854f09d10e1e0dc81bb070e0512129c0a102ca39340b781751fca3e9406680d322964624832414b80823ffa00ac4cb04a600540a583318182002401382cb890e426a0a5c3310a0a005416584e70aa6094c26584cd095a052c91e805b20a206640d581ad25f2023c10a83cb07fe427c9fb850f0a5e41ac6c78d91243d14be338909a8a1f30d4528852f18ed0ffe1c693e90dcd0f2e0478487180630d429282ff0da24d8c6c9921e829712cc25884af096a12b41e5850f042a0ffc0a5834d05ad052e10a814b06ba0b5a0a5d1b50295149661b8a430a4e30ba0a5c2150bf6059410a862d0a36052c12e88f70a4915062a08603182a1d7464046038e861d44609454198f2303c3a38c7a8a4b0854316851b0a0a14942a08603090e340c5d78b0b1751180e5cc86030ca30a44a914603a00a41ca2a0d09f090e2e642a09523210114960b2803d04e20ff405286030a4a2aa20a5c21504a24d8c3fc803d2372460434486970e3e180c84f84871552029451d814b05ea314485c907c8c071a0c52b45fb926e06da1ffc2150276050c0d881b5035601ec31682d7084a057c301825105b6195c1ff91b903be1a74075450f8a0a12c40478c5d036206d40d5815d0a1e17ec95092b12a1d17ee34082210bf616149d79027209e0a5ca0b82b50ca11a0616b8603856a2c22287c08f024a06c40a1813b21de01246a1808d00be180c287862d885a319c39c4603807a427c2438a45155209c40529077019e1a02287c1b5036204c42a78a59090e1a0c01e860307f2143caab82048c0706d40d8862d160e2ea405186028c5b2ebc0518ad68a1f20cc3d6883110e61c2c13883f9014a08142b18b130c5a18ac338850e96273ec40b58fee960f1d248894a59807a295c52283f9040a158c233882f108630ec61a87490a6129165cc80a315750f2e282872314b2023c8778143036206d409283cb160e01246a18b8d14892c1e15d8c3917522e645d78b910ea214921e5c143027610b439d88050e721a1c63392f50dce0adca6b83cb2155296610a8a59177e1c8c583805d0276022c0248b13057630e45c98a4594ae29125c9c72317261492522d54b14892c1e28d8bbf042a1c8c5898b8d160e295caa54b8d8e461a0c2924b13a6c623de2f387f98cae0b6a341c48116251496243909e8663005416584e70aa6153c12984cb027a476c023808f0036016c02f805d11ee146c29287f902ca06cc0c3817b0e462c1c2438b8d14b20cc484890a91fe61c4c341854886630cc45894b8d9f0a14a2589cb7d1856148c60b4b078e46009c5228a5714b310b416b4a45804e00f455480a50d0642423fcc01b008e04f4087811106fe1fe2341c299051a420200ac2cb09ce154c12984cb099a0054522813d0d06023c0c38303056d295e2408b7d18152916282899f186a29141818a5726c6318c61b81ef1866170c77b8ecf0ce23bca52bc30304a20ad2522c06f011e2d3409d8143036a06ac17e8c03162603641b984111d9a1edc8ba882318761d4421e499f890e3b8200ac2cb09ce154c12984cb099a0054282899f14ae121c66a8ecb1dca29145d4828b05e63ab41288b5e94af30d45cc82f71d99267e16e8c63049248541d2c1b5011d005616584e70aa6094c26584cd096612b409e91db008e0054047801b00b6017c02e88f70a4a0e941bf87f90222061c391899f160e0b7452284871d622e62522cecb1dd219c4772499f849209444cf8ef31df219cc768499f99aa4f823fcc321027a3a6c08687f8874b011c09e82bd022a) (ReplayFast.packedGroup 6 0x29c42db8a72964717449e14b2194ea2bbc2dd8ae890ef18fca5f887695c32b842de85d514e12b8653585bf157d292628087090d452806369842303b924566228b6715c2280448a830f03f225b45ae85d118dd27f607d952f1dba11742d3491980fa11dc0368a490b5124565008ae1188a0b241c08305083e282464a86c3067e25dc07d927f122a087c0ee89190ba216fc5fd8bb918962b9a48cc9190b6e29c45908c4b167524665398b3d18962c8a48ac9fd122a16dc48c891b25d1245648b89151dbd27f62e885bf13fe27f476f4a0195c22ed45048c950d8625dc5004a09883e1b5411081dc9403311493f8bb5083e0c1457085ad059225b41c083210d860cfc07d8bd51402087c0ee81b514122eec59285bb1779282636b8b59141216ec5748c4b17f928265778c4b17fd28065008a090b76247448f92e89413282450592e89403280450192e897ab1b54433912296eb26445a88ca30b822dd25dacae1035e2ed41874bb7958629d42e08ae8976b2b845b38c450b5a0e0419081e503f2035c4f98ae3275e325436a8bb51f0a3b7403e84770b4e16a4036860f09c634b25dacb6705922fe45068ca117670ef40594ae196ce31141648307061207cc5708bf917aa2edc13381af24fe2b8c1dc80a31d752b86622823b03e60c245b382c907020c840da8443035e11648688b1324fe321457085b70ec22ecc56f80a319f52b865da8bf715c2312e05183b919c12d9e62285ad07020c845b38249036a110c0d790d110be1284242927f09fa13648828c9e90bf217c7c88c4d0b86312a64fc0270ace3bb25b3cc970ac631141648443035206bc64f84ad095e12c40af8fa516ce1eea7e9cfd302ee05c47404fd382e636b27d2cc45070207940fb8c950daa07741118f85193200b23ddc38106420cfc0a2868521b6071c3dd4f9794d6172c5614b67a3f616b4082813d0406071c0ee86d70daa120c5b384a126a5327e0d781a90886325c2b18c4505920e0464a86d503ba08840e38223061e07dc62384b709723e14016815f19330cfc34580ea988b311464bc4b5097a311e0da84ec988b0e0419e8685193e2dce22181dc96cf2d9c2d985cd0b922dca5b3cb670b7a17045b54b6796ce175464c4c439886311464b85cf193131162de85b91935310e6238c430b6e31127c8c5c50b92328a64fc38128ae03ec082947b290e327c6988f8519293e3e57485b514e93e1610e8f84993f06d4aa24c95992a432464d8c9f19313e161118edc9ea3034476642c9835206bc7a8841d0592480c8a9472f819a3912164c4b9097e12c439740c380ca0b240614f518702107419f868707413cde03280c29df311d428c45718c9215c2773c71302ee2b5276fd2e9290d049e1c0832106ce228c093821704263b76082917e9a63085c6984ed98066546a76bd37109053ac62b58079247211a2756c56f113d3aae09e90a09cf7182406382d11f2e4ecc064865d21be18e272ac6e322421acc31c4e4d89ba441271ec1eb172134c6109802c97631aa42e186dc902b070c1ca8bb107a60ba469888148dff1bfc39a4e298c0a50da6d3c55127152efe2b78bbe9b3b00f40bc92f285bf085416f4d9b813a138c8844d91a5fe133c15380ad001e13748828d8f834e03120a5c16b029535ce44e80c500c6146a6a6d12f24411ec630387b09a7b117425045598ab2072a69dc69d0d2e14fa438c62710e1340e9ff854c99cf38f427648ef808623ba63dc68718f5157e01581cb0d3a1a5c2af8e2899531a743448502968716ec2d78b42993f16ec5b54c8188ba320264acc95193e2da42d88b70993f172c2df8c9697332e6436e4c958ba216dc2e18b6699071374062801f26d9320626c84c898f71a5c2c44c638bce46e2453c6470e5921f6325872d8e5a19e443f88a68cff192433c887d10d2223c2c9867f0db930f68489001072a417a61cd153084a369a2aec21d0aba072a397d1530742038c29e872e8d03181c340487584de21d2340c6690d0130de14090909863197432b82210b4d30be24c90e0982f09bc4234a5394a228ac2e88a52982b09fc92d416781be01040b3916128292f7606f885700b213549984bc18996094a5dfc29721492ebe0c482b2975321a443e4b99a78a19e25c9c20d05d201dc11b4b9186fe27d25c6c2151ca92c4e190837f06cd2c2e2169292887f0fe421dc1eb28f50d1621f834508752c263a88c94960f0f341dd8bd695531aac8d7930694b345ac8b24a57875a0f1c1df8bdc907708fc8a68ca9184d176e2ed883a890308ac118902682ab41040aa423f8e521202000c4890001066e11f819a948b0a749fd4a3b8442531227ed4b909f919de206867690c7218c9da486184e6218205cc577017123de0c49010904b133487047f981c64c0a3c9c49f2a611e2e1bc88248e5f027c9754683813249aa316c6ff0991151e9e0811b019112760be93a887ff1364266862c86631cbc32b4209893213ba0e4c4e3018e0b549454155a072412413b90668243094424e40b98392167c0aa40b381663d440908e4d247a063c02d83ff09ba02e424284e90a9e4dfc8ed8fe527223e92090c495017302cc7a884dd07fe048405c8e4d01a63b649c991b31f4a3f948ec8856817302cc7a8943f247a10ac0c781211b3a366c9bf81991fca1f1c7d293931b9a528c76c9083109a00f450c816f203a)))) (q (q (ReplayFast.packedGroup 6 0x233c0164a718b962b322dfc5bf1f1e2b8a2dfc5bf14de16c453845bf8b7e172c56f4adb8d862b6ca434ae98df616b45918ae928ad2c8e22381af0df62c842d6838116460cfc34485a7028a01244f64b2396461bea574c1b515d127f637d85ad122a06bc43584470dae280408c896d07021afc4fa8a0d020a2b6c4fe8b21275e2cec25684b5096619742d285a908ee54ba4fec1050b5a07848a2807b010e217c46889fc96771bec5068b23836a16b4574c13d19cd2b6e2d681f3164246042ab85a51646462a37dc38115d21afc56d86fa95ef192c178872c95b71ddc37346fb888a0d7c19090d715d206d4506838113ea2b6c0d78447088a10844b6813d11a21c8c8c684cb0d2e1bec37c8c831902094c2d5816d0af618f471e85f495e717aca3e4adb95d246ec1c089f525b22b6c3914ae9888e1b5c500811912da2b6c0da81af15962a1c56a8ad70e8a41dc1788ad095c3192c175872c95b70c84222835f21ad2b665708bb68b9b2b642e692b695b32b8c2ea8a6e959301340544915888a10841648915096206bc0af4abd81663b4413a8ec2922b06bc48a4a499f2e2af248ac2c9088a10840af84b9188d111e0da844690bf217c62148a9899e18e219cc33901f604141908edd2a5e12fc26093f11491111e22284210dae0464164844711520594a2b945902ca25b4596815b02be006c25c92ad122a2a7e0bc80b2922b245454f8e7302ee39e254fcac91d2a3a142a88a9e959305dc0594a9f857e2f4a48ac0b302ee3a1a454c44502ca108436b8119059227c432fc13d27261fd4454865f02de034c70c465f9bb6034432f8e78915305e40b88dd301a2197c73a47f5816605e40b88e988f77483c059444587020774342833f059206a40d789f112da111236bc2c912da0e0420f81dd035206bc342833f13e211163fa939308890b1e6768cbf01a6365210bc2d725ca0b620b6cb711dd5049e20f821f03b9046616384af096a24541c086d70886046410b81270d0a2d64125833c82332cf40d782c70dae0e0403e84592562110c3dd810502da21ac25784b502322454164896d11522a7c9888bb90feb2a8c05987f51a812a7e54f8bbb03b922a61909487067a1a140ee92df044629e236bc7bb167a05b443582c7096612bc25a84ad07023b7c76e88a9067a2cec0f281c714020c3c20f8a0917aa195c36b933705c2120c555c0c1094122a60d78b750f760ce434282c7096a12bc0b6886b020a110c9c78bb890d70e0407d8c988feb0e546bd42c788b20b1a2cbc06b09be53e2163c119035e165ca3d8dfd058e2cf455588a90fea02c44358485122a2afe6568ef095570e042cb833d0d0e2626211873891532b6c3fbc7550e822bca3fac2c7167a0e042cb833d0d0a37f4a3d81af10d60464242891516e606a406181b50fea1fdc56c875715e11fde3aa8abe8feb32b473f42c783520e042cb833d0d0a37f4a3d94870f7606bc08c82e30592237c46e8aab14c62bbc5718af517aa105c54780b70fea1fdc1058f85058e192457447f78b2e0e0419e868516e51fd646e88df0fea1fdc43488a903da26245748af71f0a28022cbc96d059204640d78459256206d455187bb11a623445698acb0a3e2b2436b8ad10ec205b448a8bd50b2e092c61e4bd581f60414182841f1771165e958810502da2cf448a8381061e30f498881e5093e110c54f859697774cdc6d74b3b8496021c0f08d3d1db92a7e07d810513b63e1453cc5f50941164e43485928f770e040a2816d07020cfc34580eb0d862cf40d79457023225b4041807d08861eec0f288d311a200b20b6c16d059206bc43584b10352057a0b6c2c914f204040b64a7987020cfc36186b90d0e1a14506945702322cf424282c9064206d422181a9035e11642ee8739167609c453c87999de249547dd411985920e0419081650f32046454f9457067e06a434286c30886177459d4a9f82320594164816d835227c208cc79902ca2a7c08c8799192e2cf448a8443165a041407d813d1a7a2ee46d08d4502da33c25dcc38103ba049caa3830e976b3a840b88eda967727c40ad922f28ad2a7e93f80a7020a515a4ccc1c7040511165da8179153d0466222816505920e0408c86c3290e15ec19f8b3b035227c493f8bb5001226625dac36306be334c0b88ce096770e0422281190d860cfca4381e90f32325c187841f03ba087c0da95451db911161c0832104960cf43428443217d04663cc838106424cdc59d85f50d7251ec08c92b1038e111259dcb3b0f3305943cc8b75899a21aa3ccc38126220b2448a81b5088606a422c87990612325c59692b116ea2ee40b883811d422ed46694bb9922a338476d81dd176b17d4aa28f8496eb0b240da844303521e64596813d02f205bc69c8e1903ba030c0668f16965b2cb40ba8dac965b3f4c596479982ca057c25c879890d749fc435945696e339845b3c0cd1ec92d666d781dc96a33e9c0ba8eda951729fc55183bb15a9298653080b715152cf60da84ee967728241874ae78da21b4c3be4add8af617f256dcaf115ea1d2457c4a7994f22afc3ad874315b92afe57a876115b511e623c8a48922b16b4a3e89148b8317045608a6b119e16ec7c28abe8b832cec46d8a731f0a17045734b3b8ba616e44618f8514e126465ba899116a216f42ea8b709647168430484df14021972590cb211646) (ReplayFast.packedGroup 6 0x318214fc9111b6a364c14f8ce892232e547c6869f0d1a0d5c4888485093e169c08285871b6a364c060868d09b624548828609099618e431e8553126124560138d929223364c6da90e1002a2442082cd931ae209240824911a1c212cc26d84ef0d3e1a6c1aa865b0cba1ce43b98313172a095c9d691b8853f35e414f93a5287a4e4c4128d5b1b6209c41518d1f090a15bc0e18e5d0165235e29985391a7e0c2e1918327061523362f484ea90ef08fc5be8c2c8daf1a349e645d58ad62c7a2e4c1ad018916fe24b80268ae309ac6b04479807a3eba223c68d06961b9a12dd3f9175e50f2093c95112a63d0a082c04929cd03ee217812d0e721a6428c40a78cb61cda040d1e1220901ee040807b07da0fbc1c080fb0552029c082917681f701ec2268479036a020436183ed07de0fc41c08321283e051408280fb066e26fc093825b06c616fc698412788f201ec22682c700f60fb41c08479028a03ec08283db08820774226845107de06d41f8941f035217542b085c905e641dc2b880a3088e26fc4698551024e3cdc43b89c31199175603d83f107de0fb40da844d08f2507c1c08145066e26fc07d810508a2020436183db064215842e482f320ee33742a885bf024e3ae45f9826717a5111e5328a6314be296c2238a5c88f304f4282838100f60fbc09e808122ee15c40da844d08a20fb4a2f83f111ae175483b85610aa22b2c051847918da1b6c36b857b1d9d235e03d83ef027a02040da948307e217222eac07b07da06d41f783f105e615822e9c5d514ea2b0c2e98aee8bab175453585cf14e517562ea85d11581233e3618586919b2a245488757151d21de5408aa504ce2a223ccc49f0b0916fe9f885be824f107c093936e8b7f118425788770b11020604085bf283d1bee7768e6301a641ca36bced50e1a3b422dfc07b07da02048f285bf02121b1436b867f03b91b5e220807a8cff1a4c28345bf809216fa32fc16b1d31194652c828b0ca117360ba8bbe810306d404084ee8ae31ae403d83810ae1020603d838101021ae42b8c4510dcd0b260e89026810f505c80c4081810201ec1f683ef07e206d42b04081859201ec1f683ef0702021ca2f8081014d021e03d844d0ae21734043808314b2110422683ed133207746cb8cdd050a35ba2e6c07b089a0e040a2833714b10b2603d83ed07de0fc41c082e3036a0b240a2810501f60cdc2b082f705ca0bcc2e4825b237e08544ab8d308ac329fc5d6854317490b2603d8441035206d417183ed07de0fc4043808300fa0b244cc82170ac10b2603d83ed28be04f40438441035206d432f83ef07b60fc41c083410d0a1a2c16482f30b932d8c5ad854314d90b2609e807d0106021c17184850b9229fc075815f241a1e64164867f175915862e682e505e615845338543166519fe3ab87451785173653f85cd0ac1197e228807a8ca309e475345c994fe4f442e485cd8a862eb22e4c561125e4dba262c4c5097e00b22e0c65114b116fe11e89988ae301ec1f883ed0c7512d61b194bc88f331ac2a18c7c888f1d5c1799076888b05bc0b58e9486bf15447784339895e130432042c996b62e94179821f81463b3208cc06501890206082814480f70e04164811900f606a40d78081043e515c11e8144843f25b410a810501f627c432f88d111a634c2040c381023201ec16480810672283408280fb06b606a40d789f108b61db40da835b06c6197c10f84c72a8a4dba19cc0810702046403d81af03520b244b6835f0d7251eca33833f13e2197c0e3835b06c6087c26383388733105c1cc441580de05121afc0810702046403d835b08b61cfc10582c912da105463e8bf516c60de405983b9175a4c4463985cb129a224c3f1887f18f20bf4119867b039a18541af9456882b06d44b68081059210545d98bf2882b150c040435fa7260aea040c381023201ec1ad845b0e7e06bc164896d01020d7c20a870b15a629b43538911112621fc56882fd016619ec545861d26222b3220ac1af12da2b441af80810702046403d835b035e116c1b1896d082a111c23c89f5141a1db40e3844511a63b740938a8688f325b456a444780f606bc4b68a09088e2a4220ac1af12da105456a8447835e283446888d31f0910561c0835b057a116c39f81af041610543b68659088e0bc483a44478c961924576441595ea29dc575837905d219fa1afc0810702046403d835b08b61cfc0d781a904160d8c164896d0d7251eca338777067e07340e3835f088a0ce409380652aa62bcc5438447155a2be453b8af10dea105457044478cb22b44178844715ca29843258f4c888f187435682f10ae22a9c57686f1082a21f2222c35b0032131c8af435fa8fa1794aa940818b5a51f404081af12da2b4c5388a6c81030e0403d81af12da1b0c19f813d11a216b4a3e85c1164234f47c2407b8df616b4a3e86fb0b5a24540d7886b088e1b5c5008119070201ec57484ad096a12bc25980811dbe16fc32e83810b4a45543448edd067d02061c0896d05922804222835f088e245443581af0df627f408c807b15d212d425784b1096602042d684210dae11e42df8919149111e61c08447035e1bec36b8ada810316b419084850b9a2b643618edf2302155c23c407b8b5a0e0412e9145010201ec04381f303c2233446785c911be237401648cf91ae035c01648cd919a)) (q (ReplayFast.packedGroup 6 0x3152575c6b903d60cf2574c377087a46645d84ae594022b865f883e917a12b7e32481ed175219e256dd2df09052b660108011021d2b3e1b7867c95970df41f6845a958704dc03d4ac18cae088432e4aa7980a314c1d88bec954b0a8ca1e4a339466169c230802c9523182432b4a8f812e545a545c057026601e20ecc04303b12a26a1f821524d9220629c8fdc8ca309c4a1e85c18ca2170476188811d652a06540856b019e41e2540c0cf203119462e0865094ff033c8394a77892a32b2538cb6902a62d7a536c71b066e0aaca1544bd842a12f2535cc8b191a1d6460c4a65890e4c02531c4b909d929861168b5494bf160464a4a5d8c5e18d42644a5b8a76509a52cc4af002e02aa2bec6c3022d0cc6260846108be12dc2be85e106621a8a529c6bd0a05293606f8539260220a441790d90e4e44449cb4a4986b60d341314a358c0a09e49914a098202515a500c20d05ce08ca4fec609099639524e1c0df1db126fea328c728ae31c5c2b849998de20e622fdc4cb0af217ec31f4951979e046c62a491989961fa223fc2bf000901ae03585a108fd21ee2c882c110f5244638993a726ed0486024812091ef127c41248d78c0a0a0c905484f8db64aec4184847826600d49808a39105e20cc0e78727094e03c4400c00700f11c9626d84cb1c9a43f416892a31cf51a7e01e816f0c2f14e49c545fb8e321a8a2b8c2a1171d149629282fd05f22ad2292ca7305fe29a228cc769269912f621594e2888f0fec8c6439f88621dfc5be9090864f1ae4a3f415782ae0e7a192c6b907060d02130c84f1001049e24290e080db01b402f805d2a2101b6045808d048a436a000c0011b26049c0368325198a32bc13082a725ae09ac65b88f702fa32d465d851919650c966c9812700021a341ab835506961a841ac8321064a4e4c26688f72282142419385710c2e02cc099832b14690c9e34686a11b260c949c98509099a0d2c1ac800122821254193844709de441453d85eb053d0c9e6c9939325ae0a9c5ca868d0d421424266834b06b200048a088f704d61a6c2a981b30dce1c8418a8525198217bc31d432580da33a2130c06d000232c49c98cae80db17ec3928d93064a132c13080a100021a7c1ab835906420c9c24284eb096e12f426c806d1b7e40c479645fb84c21c946c9832509961a3435085090696000401e80a1195a50542d6882f10661ba467391110f5a153c2a98847014a09c42fd85ad06ae0d541709131062206cc5688ad30b6e2b3a423cd930d3e1a6c3468165206e1c84596949b098652fc31c82a10b0d1c966c983250996098401e8e4d21fa153c24288d7271605940ba8179206e3472192c1271b61098609380011b2609846628495004e03b401e868d06960c8c19090471a8e4ddc0b785391066547c6d3938b0f5a1c2c6e4854f014a116413884010f0e0c5419285ed0dd109861308725009e003c6c9868d0d420c8428181132086211c26e8e4d03560312423cd57108e24440bc80cd1a0d244601e885f814a1e9c4169376908f000465e42618996098487e8001197a033468546d7891632b2130c725009e1b5c00784e51b1e121426580011b261a7c34d868d06ae0d2c65685ad0dd209842c38c95226218243f48639054a224439046d78996000436b8d928e4b132c0008d931a363ddc66581b10daf13bc7268ce7090a16b46564473891611ca34ac0990c0e134c423451986460c8413d832b16fd111e6c9812700021a7c346835706aa0d2c1ac8321272609ac26688f70b0e0984276829f1b7615c430b8b3501650a7e153928e824f364c09393930002111c1a5835706b20d5414f8f1d04d60984a0b869f0d1a18542c484cd0d421ba48a08509275e325477c8a5318be149c638444780020d5c6c9812704d60d2c14f8261282e1a7c34686150b124e4c26686a106b2450428484471a4604cc52644478d1a0d2c37483d71a3204cc52943d7845e2d7214fcd93024e133438b835900021a7c346861504d616249c9834b0d42450428484cd11ee0d6435085190c2a1a6c34683550e4a0a7c48883d70aa61164448929a87af1a341a586e728ca149c63e429f8c2a1a6c3468725149a294430e8a54824f364c0048ce8820b0a0c0e1856f0c0a4434477910310620edc714407f858a4c92000c29f0c8a111c898869f0d1a04142c38d9301821a5411380010dae217c688902700fe35f416283d7123101fe0608645226251146d48487137d000634a822706aa0a7c32283571b260304170844722625114082848500fe02140008951137e049c6ba8fcf1aa5049e16281270b222664671827d1ab126fe6568cee933316446958d5892a333346808cff1a2224c613e94a080031a8414f8645088e44c4a228695010a01fc1aa83571b260304170869f0d1a04142c3809b274a50f49c98f4304e214244a58001058a29f44e240019aea36040008d7c8d2b0a7c322844722621a7c34681050b0e364c060834b0d2a12143748c951a22409c6be8cad058a33bc9928919a74a36ea34acd9306aa0a7c322835701820b8418983a509dd111e0828d93053e19141ab83550d2a127c12b891909de506426c90ff088e4862082cd93053e1914060835706aa1a546d58249020a127c90c82e109de111e189877b088d24663468d93093e095caa484ef0aa6111a48ac48719c5244662f8c650c3a) (q (ReplayFast.packedGroup 6 0x18bc0b6854f002e004427284c90a6605b4242802f0e1650420b6c4ef0aa607d40b680110aee15ec317863521c6490464085a31caa26421f1cac12302195a0b6c049009a15ec31a84eb09ba05b21dfcee11dde514473e43af9c16033478443ad995a3d221cfc0cf24210e2e26d84c887030d6c2d38316867f161c1508580865f151493742f589a6490a14dc38b097909860ba865e83fb106c57b41f3a9da08e20f8d3fd107d0786360815789ee140a091c37906e22ce2086c421083e0322084c32d04c23222081c75d05f610da080cc5918160ddc081810917ce04340808c5b15da315498388950f2e0bfc42e8af115c10406086810917ce04040818c5918160ddc3ac9307112a1e5c0f08bf107ce055c09141e18eb24c1c44a879706ee103421c410d98b20cbc2e88c54821304041fb810318b2302c1cf91bb0a0e291a080c10318b2302c1bb810918b61a9c3ac810117ce31541cf83e117e2103408693510db904362d685d10b8616dc5ab8c49189e0dfc0f986c30432155c12e82a50b05040662c810302023154605810d162a104446a832e821b043461d41478d1653ba086d409187e149c0d58a4682132b1c081810118b2302c1bb8c550ec6042461d810d17ce2aa498380ef112a291c3cb81ab02474d6458a410d8ec60ddc59983f912da2d5c52382fb068a207c4478527176230fc624928906a24c42084c5c302121aec62441098b5a17442e185b716ae312462781ef0c6e4932081c101181631640848ac70206316c1d78bf107d22f441e08be716662d5c173840f0dfa0ea4576810d18aa2ba4624410998b2302c080810318b60ea4576810923762f9c1d58bf107d21bf45e8840f021a312462a82ef15d1043631b9224821331646058101148e040c62d8c3b0a4e1af4a5a8c3e82070ea43ac83c907860ec45638be717e206c4523810316ae043457941038752040c62486c303f204341a1410387520ddc4a6888b112a1f443cb8103069e0d340848bd103fa2c548a98411023a051c21e819105c602c416b4103929a22543cb837702062f44084c40f05ce10f2081c3a9084a0e8434381e082033164605837702062f9c08488930fc6048c1c081f117420a6c1d4931118920bd462d83c907622b1c5f8810112ee53a4504868716ae07342e58a0125e22f4217ac38107524c44624837723762ccc4fa8ac716ae07341d785cb15c90a6e0f88ba102062f9c091829b07f225b461d429b83e22e8462c810317ce302c620876518b61e0484883f70a862b1a0f8c12318b2040c5f38109112a1e5c6058c410eca07c41e383c518b646ec56341fd87d22c8462d83c9158d07c617a834483c3043419f41239882291c2968c58821331041d68c0b18821d9461d89bb13720e048f2810903c22d5c4a68c4903d207f409181f0820731646208c0b0eca040c14d832f83c22d5a14dcc5902823152081cc59181631040818765112a1e5c59a834482070f041e18ac718b614b45238c3b0a3e040c35e84f483e3147c0a28c3f011a018468a41e1966a302c4dd89b9087e2e842868c59053631041978be707c606fc61d91e5021207840f8851f15d6263461f432f8eca0ddc35583bf068a207c3ff8c87065e31240768c3b0a3e1b0427a43e38a1a3164605829b18821d9421f8ba107ca46ec0808c5b0f02520c1e38c492122188c1f1867717e10f962868c59053631041d6c52d148d0a6e2868c59087e2e8459a8c0b0bce312414d81b1034e291c58a86e507520efc1d683c717ce2fc462d837f0d7e0cfc0bd83e48dcb10441bb8435103e1ffc6438be70a0f043461d86c50a0d04360868c3a853720642f38c0b0a1a316421f8ba1166a2b1c1e280a30dca0f140e68c4910421fcc14d861f18a9206640c8be711f61b1461d48fb90322f9c1bf833d0682061c28688fb18b120662f38c491816143462c843f17422cd41df8c870ffa207437245e7981620645f3850d18b21aac1bb8b35087e2e842f386e5103e1ffc1978c3b01da1412575c38b02463fa40a248198a1a3164605843f1742179c59a86e5103e1ffc40c837f290e520c0c388fb9876479452381b70a4e502461f4819839a07cc47d8be68dcb2bb41a245e7878e1b9462d450d887e2cd4605850d0bce2e8440c8c5b078e0e343118c3b166228fc39f85ad068a3154410898390fe19ea40cc38d0eea43da286c50d18811b961d483bf17ce07cc5c845e7a2b2312221fcb351816315457c8c5909de0e3421f873f0eba43dc62d443f887e316c3728345103e179c57a46e5871a0ea41e18aeb17cd179e2f68c490c3a1ab42f38c4f0b5a21a440c81ed19122f440e6821506061b941a283a9078651ec5f346e58c3a208440e887f109219d432294d917e20ec44c1443f887e4a843ba8be7148e41dc8bd86e506de0c0c2f38c4916462f44627881f10d207b257ccc55166a302c1bb876315f22ccc5918be7103e1aac4478bb10dba31242d685b703de1aec31b924d189d2be66058c550ec60ddc36c8c5b0efe1a9c83b830317a2103c57c8ae9103e312444781ef0dba16b42db8c4f0aae08642d2918109be4c842c186c118752c8e57c8b2315c12cd660582ff18a92cce1fc8e3c9647103421c83a907560ec45f38e3d18b52c861f3815695f30bb4207843c95eb28fc61d4af383d650ca283c52709eb141c27a8c3e95e3103c21b4aed8ec6) (ReplayFast.packedGroup 6 0x64610387fb0eaa06444c5423981460b9473b41918052059425f816104ce0ef418d87fb0d92274c103801f06921d140d681b5120222fc20b814913320dec08e8811101a1e343e9820b032202dc11c89608693081c3fd875508462b2c1a4881881f711740d480fb1166149c4ec4349895e005c0b280a908be00a422e81ad036a172408784070692203c45585270a2a23b2407c149016e39d40ba8efc880f059400b8029021e007c8da808912e623d445b891b01de05240398dfe8693059400b8029021e239c4578943029203bc7408efd019e3dd2133c3bd0636081c3fd87570d92274c00f8267125e25040d681b5084623944568417029226641bd811d101e20441a487d30416064410b80b71249099e0148165097e058425780170152081c3fd875513a6007c05182671272108c52c881912ae101c0d68977042d24e6257801702ca02a40518267003e1d144b081ad036a17248da8901117e248c044893894b30df419084af002e059405480a304ce20645238957035a06d42e486d3236a23d445b891b24d224e60a482f300e6385a3fdc9d3064e130425789a51436108c3fd837d15e62b2c22d893914b20fbc46f80a3141618fc31082f71da1099e17282671d712bce19389a5040e2bc419389a5089a274c50d88df158e433c5d9898e95e306cc40c47fb92ea0c9c4d289d31436081c3fd881895db108c8cd47fb835a06cc0da88f911be22e41e7836f01de19f43fd880b133220144c749d3840e1ca44e98a4715d71d243a18a1693a7081c35b89d30e86272a193c32715d61adc4e94aeb864e081c3ae89cb0d6f117c35b4ae587ce4b8a570c42f0e7114362868d3c864f081c2188758864b25ac07788b0815f0c940578326958f12fc014880502c12ade35e845f0a0523a623088e8955b117c22e851495531d6410341cf88c2073c0e8897913ee1b0c2c446b78d6e140a531c4610d6a1622526c4610b0216242f694888a13043c2844a479416284c3a08a0e94131d2c5054a01895e12dc8e649e5883e345a4ddc98f0eaa264a499c61d126525be2578017003e11740da80891a6d188e4f78623141d1d163a2896f13ce1d044f2496f8e961d5c50e4745942e286c3a289e28b93007c25b85c8868f1c248d84239883e085a11ac239068e08d2493c927039e07444b749b994a6272a4d6c6fd1cbd26ae4a382ff12ad25fe2f784ea92ef0d3c89c496d88c211744f591b9122523ee50185c313d516d62d785b51235235636986f722cd222e35a85868fe71304257863f060a1d663f98a0f14161d644d048199032278c4f2875513c1208647188db0eaa237a40cc819141e1d8450b48198eb61d5c5054815902a1d443b18a1a902b26ac3a489a48fe71fcc4d4875513491fce3b1875d142d1f463e887550eba237c0d989a48fa3238c50b81b30ec626a23e5d34d245a17a418b479787fa1304257802b002e17a42f090af238d1e0625784b709d51b9610c85aa8cbf0acc05546358d8a0d0a2f3c967076e25fa1f9c4af002e02ac1f980a88b07002c0eb45458606196a0f9c37903e514b61ca81c3102a0be417681d7290a1f5227bc9a912f20eac4c94207aa8a13dc733845d09ee14b45bb845f0a2a081c2c181ab137a26b445880730a8a243a2c1c01f096e031477880cd1ed514b610384f7002e4e4c9d4849d081206c40d381b3212211745bb89ad0a5a22c44758997094201cc20889cb121e0bfc45d85ef139e2ba44e245438c02505c8eb452d9c220ce4711440983124ea219cc1690a590a660699076840f150c778801708be00a428285030d821af43628299259e117427b8b77003e12dc1039545035606d40628409073e41dc1528026840f13dc8488179040d0a6627b8165030e081e848802b002e117401e8b7708ca20cc3d68d29014a09c414c8281040e0ce480744f789ee160c2a18ef08b0713dc00b858327523bc22c1c45f08ba551428a8017003e06c44de808b011222c42a2c8bb0a4e273a2a1d3930a0914b60208a4c8a1b005c00f94608a0f1aec2c044f789ee12bc00f84b70a0e44640624507895e12dc27684f70a0e05fc00b801f0a9e06c40458089090a127c2869077019e1a7c790450d804e09241528d328a0f00f427b8165002e007c25b95450362069c0458089018a121424f850d0e46141c1248d3304e252ca286c017003e022c24284c1095e141c01386390c7e158c13890a48a0f424422e9077019e163c7b144f789ee028425f84af096e00a4aa284eb093e141c22285050a1a06ac0ae851f82ea3e02286c45d08c2005c00f8089117646e44e589cf138e16dc8584507802e117c014850689ef005c22f802909ee141e09e944889ef141446944f5a16207de002905883cb07940fb802c897b047409a443f956e10e61d583c315590fde30487ca87cb132c150863e8717044ca8c810e84a7154c72641f589ba47420b6c04d0af6094c775816d04a601242bd8e6082db094c0b68017005e00442bd862f0c6a18dc2b181f5090a119c41780d3019a44441d684dd258507d602781f50af605d48d0873101a63e7a129c16d090a012401786350ac60f941c58467105220d4276825309ba13641fb80cd1eb652747b443f79bea395c73283bf80b236f21c5c3e50c6a298c0b68485009a005c01780110c5e18d42b184c90716320426e8467105220d41df43e58c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d422181ad036a14543e245ab895e12dc27581410bc617c43ac8959040d10ee0a085e30486130425780a705c6005c25b80ab06120c0c21d844f941e27dc4d4895f064e1cfc2278adf1409113e193873f08c211740c885ab142e19143548377173110ee21d88cd0cb510ee0a08017095e02ac15183090606029c059843b01de1cfc2f1824305c6118422e85ab089e26844ce8adf1335113e22e84610282178c12185ab002e12bc05582a306120c0c05380b3087603bc39f80a905c60ec4227877f15ca262c4c28adf130d113e25784b711fd10ee077894707860ec44a189450876113a2f1c141014e080c2f1461f8c3e24f449989348c3f188c310861f13ed178e22e8461237213042578639096e0c9c0778a0f135227dc5028309060e24f44af865b0c3e192485b40a7828213042578461096e1174369873f064e03bc4e989a9143a0c2418384230c7e029c8dc85810cb61a1c39b40a7898212dc12585e318f6029a369c2070282456436986ed06122562376d159098212bc22e863f0b0a23a40e682491b7e34f44db89b5125625a41e6888c8da7050425784b712fd1b3e32286748d5b118435286ad0d4e16244f945cb8ef655121bcc3790b951ae61e183b112c9172e11b91930f15115644787e10f1608dc1078a02889f4b8c3bf43e1920e0f0c48541418282083607782038aa655120e8c46111150506490820d13ee080c0e88141204e171c507414183a208344fb8141142e24840e9947d12f10746101820d13ee248426084af002e007c25b83e1127a02ac32081d10f02121450783150c3e3acc01380c5035a55121f0c203041a27dc0a08a170da2248426084bf08c2117c22781d312f20c8435c947b25621a8c1f087090ede5512227c5ad040608344fb8141142e248417187810bca2814107845512f251ec958844f07c21cfc4d486cf13251156171836d07321f743ef87e110ca211440f86b105c6118422f85e5141e28140f68c89110a257c3318647060a081c50e89a90dbe45bc42e8992873316b41198235041e01dc50285e5136d080e0a08a170056083400b82050d720e0c49081cd040653ac14e83990dce1cfc2d686d108c2117c35186ed05c6283c22a89a906261b4c2e58a1c8da71cfc230845d219a4b8c5028993041e1b3e206917c8b97118422e84130e5a229c32290cb1409115639f82e3060a1dc44af8a1d0773106c43e43998282285c015820d002e51f4102420d8282285c26084af08c21ad4106833f059318fc2c0420d895e050450b81cf896e17ac275414192420b8c1bc82c9039e1cfc1cc895f041a283c189830f0ba2113c22a931112f2050444987e310fe08dc5c9806f136e34f42f08a050c9219e21ccc1cf0db20e6418287870aa6073a1ccd329039d07563b99544839f0b2449086d905c6118422f845d040e0c9c4e980011352287436981d5060a433440c8a0f0fe624f450285d1041e073c6b187dd1016172ca4486c303661a8c8b788e30dda264c1dc8399035a23f22e5cc7b228d073e0e681ce85930b242e581d5864e07544e989a9143a108c39d45cba4a20b2649089f70b961b64171846108ba0b2439f894d112621fc367820b041e28142d590cd0c8a283c3bf8675060a187c49e46cf93ee248436c85cb05921cfc4a688930fc60de4171846108ba358c11b81d100de01dc49e89b7060a1dfc8668a78859327dc49084610056005c22e832713a626a450e8305219a17d449e820305910f6e0b883da88731ad452643c1878210e2364c0c115111a06152947289231244340466f8cde13ba1e3c3c7160d17263a88caa85a700f4233411f823e21aa0cdc2d3033511ee27d940680d7137c03540ef8e1603ba20bc4df08f5101e09f951282a343640a843dd808228e21edd11b1b950f4601c95328713308490c437b8502368a1b7c4951b810d261439276863735c488f41d581de0c9c4d484b7095e13acaa28aad13ba130432d81d50bca285c172c52704cf06d445e41d581de0c9c4d4896f2a890646230845d18c504d64938913120e075448141099426248c50389fb12f618741b681d302110476106820f12a503be08e832701de1adc4cb411d81de0e24aa286b7026a0644664811c83231adc4e989d6823b11041d481b300521adc0da84bf035a05741c486d1003e2ab409783670416466c0c892b10239064635b8980823b25ac18d88d3064a22c447589bd06de047456784170d9e43aa09ac1b30052005c0da8111095e02a425f81ad02ba03ee59688d281df081c3fd8aa901de20641038755036a22da077c20701de2aa417180010ff61d5407d8191026a047447a41918052007c098844308a6082c52386d306ce2ab409741358ff60dec0778aa9089a081c3aa86c901f6206452388f503662b1c86788211316052418d86f1077a105c8e140fb835a2062077c2070eb2081c0778819040e06cc41040ef840e1fec3ab89d3097e00a40b2819101de1d1407d815d15d903be20e8165097e00a40d6815d04ce06d40b2801700520b9408781ad0b9212bc0548805128222fc4bd80a301de39cc4808941117e0f44051837b023a04d2172c41d06fa0f6c22d4135917e12bc00b8165015200a4087897b01de2b3c743880301a21e5409a423982ca00a425f815d083a12bc00b80a905ca0e9c38189411202258405b823885cb1074133c3dd22a5) (ReplayFast.packedGroup 6 0x13042578639020d07f60158017040a130425791c6832306440f5c20d03a702d449082fd141d074617e82f11209073e46182fd11b506460539071039e0644012820d142d073e1068a0e832302d42e8820d124104d61da90cf137504261f0892082071dfc572819109ed021e1038af10485009605a8025010e1ad400b801f011a02242f59126810f12bc01284b709d617ac69e4025804a0ea405a80a7098212bc01580170c72081404381030576041e30f81352031040e05380b50056005c10284c1095e18e401283a90cbd021e05a80250752029c11b9467020d009605a80a7098212bc25b80250c7e522421c861f2a8a13ac09a9019046e1dec07781fd0a19009605a80a7098212bc25b81cf09d6074431c80251242283c4bc89f703fa0bf40e98086804b130425781cf096e13ac0e886392a8a153c36880b5014e118422f845d01de1dbc3bd82371b2602cc16481eb0d461a9436f8d3d00de00942d181090206244c48b85b50c3a41e2081c103133a259c5a1821082071bbc077873f06e6104c081881b103a4704424935d0e2a191c30e89ea804b130400b8025003e12dc014845d158228cc32b41eb814e130425f84af002e07ac38441d18bd60742164c0ef0e7e246c4b98a1313420db435786ef082610dc40f881d0ffe2124196871503a6185453189ee846f08dc48d82f9134108de17e82ff1215084610886af06da03bc4f589df041e1dbc3bd82370212266c3f08413103e040a108c1d30c3a40620fec0b51242283c4bc89f705fa0db435881d31c5a0e620e7c0b50056005c10286b5095e007c25b81cf09d634f48938088839f02d40158017040a12bc0e741ed926a0f344b941eb87ce02a415a41918d72179a05ac20d016a130425b8a0f03224ef40fe82ff1352107c0f69545155a1dcc0f5869b228d07b605a84b70982064410a84af0cae07b427541fd814e364c25b84c103224ef405a8215095e551427581ed062e2ab410181ea83db118422e854483d7085400f802904860e140da81ad0f89064625b801f014e02d4230845d2196281450781910c8e287421682df018a55142a993c0832302d4230845d2196281450780a7095e12dc0c882c9142e16dc2d88191141e02d410a80a7095e12dc17b82ff127a26a40f7838512fe09720c8ca0f016a0854053819105fe50344d44191816a118422e90cb140a283c4fb85af098212bc31c8215014e41bc83f907b0c3e15bca6c901b132609440f58e4912f2122c4db85f1142e06448ef8a1c83232bac20c86f511424c1a05ac4c1096e064432e85ab02821cfc05a82c90836130425780b5059218e425b81910cba16ac05381070a2a07f45098a0712c207b44fd41fd832212dc260865d0b5602d416481070a2a12bc31c81410e7e029c37781fd077227fc4f782110c9a0c9c2aa907f114a159c2c943b9814e12dc26081910cba16ac05a82c9095e18e4083851503fa1bbc0a0873f0c9641fc30e83b90b5a28fc4e241fd92ae254c4a7864703f9041e2e58140816b06440a084b7098219742d580a7095e1dfc3be80b50c7216cc0838a13140e25844fd82f103db19240fe41078e7e041c37781ed13fe27ac178864b03fb187483f41ed8422193419388a510d207b4505936913dd07b619388a510d207b44f985b703f916ce0a0873f0837283c4af8a0513ee0bc42d78ade816b12dc26081910cba16ac05380b5141e257c50285b3142d02d60c8877d014e1cfc05a8107897e12bc00b802908a206cc0d680a9118a05743dd40b5896e130432e85ab003e44942dc89ff1416284c10886ef0c9a106c19380b5114a06d40d688b7020e23d22dcc5ab05e216e432485b31e9a02dc0d688f88b730bc4503864b1e9a02dc0d688f08b670bc425784b70c9216dc2d8c97f20f50b262f682c88323064421182388b57118422e86e48a8b17a42d3451593560bb417889a0832308340c882398406090a0c8c1d5096e007c89280a7098208e450b81910cb61cea11cc20712be283c17887290db220640d981ad0fa22b1c47e8239016e264c0a48f14889f0f0c33e440f8d5e1a9c4ba437780de1282193c64d26d50c2655c912484870c9c07789a8828303bc4e98a1c814f0504230845d014e16b48dc840f04860c24124844f06ee23ea227c5ad08c216dc2d789f30b0e1b044e743098b5a10ec18485b71a7a26d221dc4af096e4712121c40f08ba11840a080a70b5a46e425784b70592090c12491c50b5a0c242d78d3d135d0c2669e89b08487050405385ad0592103c2d6845d08c246e411383090486190c4e285af138d103e22e84610282029c2d691b9098212bc00b84b713fe103c50582c90c7227bc2d985670ad626cc69e82490182409401385911d6646b42a280aa85931304257846103a21ad40f782c8881f11742308141014e16b48dc89ff0b7a16c44d989ef1a7a09242c386c113950dde2c386c1138d0c262d685b90b9e171450181d112d9090e2d689b10b6e16bc4da81d1135d029e25b8141014e10ec30f83030612178c121824b098212bc31c82e3089e03bc39f84eb0be217a43bf86ad0cb64a44207861d1336253c4f989eb06ee19245cc440f81de1cfc4d089571416262c207837707624cf221dc1410bc6095412184c1095e029c31c801f096e10ec2d58307224a0b8c00084af08be007c25b802908ba55142758485195a)) (q (ReplayFast.packedGroup 6 0x74616881d1255108162c8820485cb17bc99442df9c02030477f42c9867252a40a542bb850e02ca137d431263d074e0b881d284cf3cec7a488611edd090e3cd87bd000508e61be833a830302640a08180846f0cac0014233850e0cac38883d8840b01641024225854a1c649a741e5841a14fa00bc01703c9088e00b8a5c8257005c095421f802e39c210ec0171a61085e00b8d9a8423005ca6640fd802e03f2107c0171e85083600b936c8417005c26441df802e077a016c0170059081e9158224840b0b1430382f4840709ec92d41fda86615920f9d29d2a4e20a42dd903283db14e40058682829b0e5406f814c83d700fc195852c83ab010c53041d38c0e14e41ca826f0d29074636a8d8a839f09ec43c419188461db49a64181838609fc302913523b90586345853e829305ec4f84141863a0c7c3c4413587f227d207cc6c5232103ce0798aff161a0bac58840f381e62bec1778b0081e70b9c17d8b0e800703e400180f28247005c10e8223005904262ef9180820f005c906862d0e71040e9d79181132103ee2409071046208bc80b40ef86d6113a05ac03d00823a0a043cf7d02e202ca014d0711eca033c7754025869e0dfc1c4401fa62e44eca674017802e007c0838996803f040c1018207004a1d8c17f8001003e235408386b3139d007e10182070ea2005c40a86b713ad005e05a801f140200a425f841d02c212bc00b80a9004a55140da801700522adc46981111659007e05a8421083a007c25b9051010e12bc00b8a010152009422f83f107ea03ea05ac02501de0fd41ef83f1095e005c50080a9016a551207dca53005212fc0b0801711a623ac08b8981125a203c0a480a312963a648da82f3121d02d601484bf02c2005c0da81ad016a043c46988eb130224b419291b681df021c2578017140202a401284bf005255143bc845b035a0df4077815d016a03ea077c0170052488a05ac6bd002e117c01481b50a11021e012808701de081c08480b502461d3c3a489e2824728244f0410981de0b8c000802502121af446a820713ce284c3b089e91435042607782e30002081c01289c113961d3c3b089d7139e1acc46a40ef895e005c50080a9004a00a4084810713ae234c56380ef022e11345964109840e040c3a4844d095e005c50080a9004a12fc0148107139e234c95089ad022205845964107956e0092081c02508be26e2077ca0d002e00a40d981b5022102d64f48024814f0a0405940878ef25512015c56b0ade41e2012c23903d60094053802b07e60fbc1f69545010e1dcc07788e3043e24f2043c203028100ae012837d014e080c49d8140804b02d405384c1003e12dc015823703a6042401283a9079e0edc0e7810305fa0ba40f6898b010e255a081c0b50056074c0848025079e073c1db83cd075208dc05384c1003e12dc48d890312120744043c41d010d009605a802b03a606442d68025020608dc053810707e602ca083c0ef0e7e042444681cd020e048c48d82f3056224d2091c0ef0e7e22340e682f705fa0ac44814109920e0bf44b9410788a203ba081c91f05fa282a043d2e31642031410b8ac105b500ae01581cd020e06442d68025016a021c490891b120e247c207875506e21b74449887f08c219ec30a85890d82243a043c025010e285c0778959004a021c0c88107087626d42f08a03142e03bc39f897506da282c2d681030efa286c377864702121154452872a821301cc0da88b8820700940438a1703aa03ba043c025010e55142a98206810f1cfc3ac881901de2ab417289dc8057041c0c885ad004a02d40158921141e25e450b843b136e1784502820f1ac61f7c3f287fd112a4c1c3ac8819036a1f440c088bc8057041c0c885ad004a02d4077840f0e7e00ac4838975020607ca015c0ef0e7e00ac0c885ad004a02d4043891b123e4c1c4c18892810f03bc39f8025081e00ac08381910b5a02d422e843b010e4c1c44987e310fe358c105820f021226cc3678388821316b42f0867b13fd021e1b680ef0e7e16b450589b50bc2280c10782330fbe1f943fe8883065a19d41d483b70c8e263c9718a1a805700ac1018086820716b4483897312f225d403b878b12d2224c2f087e312e2083c6b14087804a02d410380ef04862064490807304cd00ae05a8025032216b40158103041a24844bc8a17024608d43558e2c805710ec0838563032202d400b801f010e02cc015849f011900ae05a80a7095e00ac00b8e2703fe516c13882108207040c084840f079e241c0f98974821324844bc8a170d5607ca081c16507521cfc3878141158e283c09a8978810f00940818207010e2082081c615032216b401280b5002e007c39f81fd040a040c0448109046a1f9444a82bb12f24c1c50b42bb881e07cc4ba88df078606bc4d24109821206bc46141038c2a040a108cdd9023b00f49794103816a00ac00b81ff0752009405384af056e02a408e8102840b24344db89b5081e07ca08ec0a7197238d40838d930322007c25b83310bc2392408e82db034a031208ec1910b5a009405a80a7003e12dc8928def058a24144ab895f12b604741bc41fd820e02d40538017003e389c3cc808c820f02d405384c1095e00ac00b8639040a041c15981fd014e02d40838025032217d42fe81890f2d07f605380b5020e12bc00b80a903f9041e0158017040a) (q (ReplayFast.packedGroup 6 0x1f0c1ba45d78ad608b42eb476181a237523aed46f28320a7c15391e10d764084aa987208eb752e467240f9950603e45434759839600b21b5c4592652352c1b5475381661c4483b474d85462aba36ec2bd0db91d2e14a81770d4d1d1e1938eea8e8b228c18947418d96161437245898d0a1a442c493368e6f0e44934472baa6e20a2101c7790629073e8488ec71d2a080c8ce81ce8e2b3d1c80b8c1520791c16302926e83db09d40f64405869e1012381c13302cd101e062800f080d1bfe0678df487370e6c0a446f5830e04fc199940902251bc67d48dde84cb0b841ae814504c91bbe1669364894b0e5414184a48d5704cc1ee445d8c0e1174376913d1fee14547db445d83861aac7fb8f7b07e2117405946ab8c0e14543558fb707e202ca376cf870a2a3f22372c505186517d6302851486870d0c36185f48dbf00d40198f888dbb3abc8ee8ebe8da73f740e9903c84c3098447946cfa8c6138403394b9013a0b641a782210906263410f46c7832a4a9c92c83f28d7305bc29c80930d711b1671580b31c761aac70d46b98c0e0a041ca8c168d6f02cc7318e1b101238ea358c0b3040638ea20ec4bb08391aa638286a88b9f0e8438285ce8d5f453c8d546ad803635fa355c5390c0e02649328d8287370e6c87c46a98e0e082a353c7130ade4c5c353883109525342353d395262d1a9624384648d0701244268088863b047c18e467f8a723a7a33ed2cf02ae044233dc597131a276a0eac48903a919d602c800c8cbf1c6431f423d847a0b9a327d129256244cc89093ec8c4f1b6c2b48c9a87a305d4386924f07a21ea425486268c9b06cc609443f88fa511c21f461f8086187a295c7bf0a5603c2325c04109264c8a324c487067106ee0bf81ba8c87124c2b3811c83db181c16081ed172d18b629c8fd08c4714e47f6462181be2e5a202c403080a0aac1a0442388463ff207ac00b01e90c9e24983268c3f15bc8769316803f180400f44238f0e108c3be461d80ce138492b923f2a16276a301c6850cfd137e26f84608bfb4be46b943c38786270a2fdc98d0bf6045a0afc1970736057a2fdd15b021d17c6811832b1f590f161e280b2897b12f45848c1c8bdb1bfc39a8701041507ae70d8e3b1c1207ac71544bf992612fc2f687650ea6329a2f6c4bf1926309c3a58c2282bf05fc0af45e7980a31443a68c548bc7314462a874118a5174604f818c8b9f12bc8a9809f0415142e256850a8aab53ec2aa45cb8972180a1ccc17507311726334864e820716b40814025870600922e2c2730b89145604b8f828403448410044bd8eba14521bcc57b06f10dd61ba84bc8b87123c2e144b586ae12d2108c21123a515ce2b985fa8abf2b9c8f7452d84ea14b2011c0230abd171e24a88468b8b19a443d45c380662a2a2dec76315d112d61b084b48b73135c3d841a18362023a095c12b034108f611e816f02ea3de22dbc6890d2e1c822dac18d076116ce18e86c72a5e4bda262c4c50a0116c618e93b8847b3a2c0b58e9c80f701241b0834f047a4de403d92688b5f13fc35145ab86c2145c2cb450d93ca1432100d18322660802177c75b05dd147e01b8041007a3742222c4450a3d164e0ca815c8a3f147c7524439991e32343a38c188853113420084290e06113421c45839fa20ce47c94565863a056a1e3c3c721210cb65a8832d02ee3a3a21fc12900590bee21f93b117b20ef45f242ef8ec21d9c61442e785de2ad453982e715190bbe17d82ef05d629a217dca6705f62a122aad2e32922454a2a2ca6b0a8a32443b18c1c8a8b1d743ad8755183514563a1875b183d10fe5628aa1076e2a5a1d8c43f15262a741d88a94885f10bc08344c981c61322286cac105ae1972284cbdb17d20eac60044f7976a05e40b78fe6885710bc215865c896f42440bc84b689934aac0ae44c19182236225fcc9322a2322c3a68c18896f05c475243b9877212dc2e8952a896f2bbc2e38ae2878f05e40bb8e94876712dc5c383c717c60ecc5f5423f847e21dc41d85c90eaa30aa186c2cf061912de2188a57170d0c3699084230619076613981d8869315ac1a444af8e0e0e82231c0b302ee3812230d2e329220e8222fc1770875117613d8412883310bc9a6434986924eaa1f0c04707c105ce195817308310f561ca83d488ab013c19b8187026e4eda227c2cf08860c4221dc04127150f5613a817107aa54dc40941eb82d207aa21cd475298110de0bc816f1e2d1086a37839d0e720f8a10ed269043a097220ec4ad09724d0431c4413806a0cac209441b995a373a209c1770825003604c800c83d709cc0f544198b0603da09cc049027a0c640bd93d9032e04e2209d30107ba20c403993d4840f095c87a8091245a308409d814321b6219c1034349a2020d22207c563252d0fce0ca814887e3062496b43efa8de34ec29f868b0b0d0fb607280e30a7d0f9e37b876b0e410f8604f80e300590f7e32d831705ad05860b08720879b08bc80c43c3a5aa49e21dcca7314de170c53a43b58d7a0834390426386960d5c1318a10873b0d6c8c08316873305e4703437985561fa21b9c16f1c35029e1b980a71c690dce14682771c6d0dc60dd829b037d0dae0dd81bf05360c42198c337030e4ee2196c17523410c9e2b38462864b497c74f431f82fe0e740af431d80264fba17bc0df02d203da17ac2a52739) (ReplayFast.packedGroup 6 0xa409281a100520494132cf511bbd0686067872e824b02c401a8125001200a430084d7012a1bc402a9377106220a441787ef0f5e201c39391110a6614e474f81a11d1a497c0c780bd058a3afa0d0c24b0e6202cc6af8177232a0d7c005932908b209c418993091d7d049605880090052180401a86451dd61d1c2b38661106221cc6b486251de21c4c13280b2805302c401a80490f0200a44be849f0242094467b91eb21de04f40928d430a0a14740d081b50a0a143c06790691f3a121c968450f9d9a267c3b88b4c8053191403080290a1d1e16249848720d500a606780b100520d148348837105650d23c0c0b1006a19146d580090712143e7708eeb0e8e0164287477981a241ca3b6c1890e8b0a8c9874265853a0b8c000855313aa0c7c398818704c91ca624f8cf680c3126c0308f8d288a27b43bc808a871309246d5804912fa127c879938723d6017c6a183888957135c04a86010e2612aa2d9c7230b65086e10d82e08d57421438988708b67505c4df4293a9d616ca0b9c29302e51a9e24a86aa8cd70a54353464f8092193a119c4330465189e894878a8b97130c2e5430d89b60c322e4c4d30b91176e265900686f3132c1bc4225899608922ebc4db152112d61a784b48b9b132c9ed457389964d3a280c4cb21b912362659236842f132c10b4181a23606020b9c03902e511ae2b9939a846705dc11941d58cd2075220fc16f1e550816334820484cb08ec13243bf89261db21b5c20d0e3d09966c68264868f154c22c807f13a908162468204863f154c1b542978a7a0c7a09dc4d7012a18043ca406d8b22176a01ac035052e033c09d8eaf00da03446ef406d8586007c4be849f0c8a33a46768ef11dda19ac6c2899f12a230d45e787290a0a011c036834d083e2cc42f34297806a3b34397813b1d9a405c14b8dcd1b0a0b767ce85cd20e50a5e8348a1910621fbc95e903c82770a5c16e8297019e3abc0218eeb027619a424994450b1a175a14bc2970e5e3b3214bcecd202e0a5c2658d99068e20a441a8344868f00f450c846b0ad641aa1a2d071077e41a214bd0170b0a0a5c015849b1b9a1414619849320e10b76067825f0ec203446f0822d0cd215ac53840358c8a0b8c0008035068a16b40048a770a8632b424280911f523614725409189de024412b81b52136497400a8d9884af36146d29421093e0b744be8e4304ae024462e8505097212ec27781a1184206d40d58fc1024a49740ae86370a02046c61c8346868b0d1431387810f321d143c0856b0926033416988310fde4af471d8dcd20991e068138493007a11944148835077e408c6e690c68dfb154caa994232209189e004877f14ee1e046e68e68868b0d1431387990dfa1d1665684852832136484c46fd8ad6124c06682d310621fbc95e84cb209a366471d46278996409c2499415105220d41df80cd1c56366481143458dfa00241a245698e1a189c2b4888719391bf63bf9026868b1dfc7de878d20b5073e2428026810300543a2407f8f0a2c2c3c3403585c6000475780350f52073c03f84d91b0a4414a0c8553090a377c7788eeb26ee15ac117834480ff3abc3d481cf0ede01fc3e184cb09ae02546ef8ef10f62010c9bb85511052020437e92c928211bf667685330a723a7c0bd925f0ff2039c0d6916c81034414277808109724a3c38585630bde340c6e387bb232e1bf472747c38aa6554c88282e50f63377c3d887e726ed0b96172928e8f533abc3d48ddf1dda4ddc41887ef182a3afa3d4ceaf039f36946e6807f82763baa01aceaf00fe073c3d480351b0a3baa01ac76f26aa377c746803526ee04cc418882f10661fbc88884a700f2089c3d88dc7265202cc778871102ee15442a647b184e2496c75f47a984863aba1a2c667109d090e2498ddf0f623a320f8c24300f1073e03f84cb1d5e191428281f1068a3baca10849f05ba390c12b84bb012213bc7e081b50ac618dc92e81cf023615021a2c97d1dd507c66cc813b9f9e3b8203fc07f02763bac0f884992aa63bb46ef8495068a3bc20f8ceed0a0a3abc0f88ef10cc61c3463c90150ade31ba0f8c6010ede135c04a86450aa61164746856f03e214543a585331d3e02cc0af817f252a06fc70a86e102890d16331870d186a523c629413b9d5e01bc2828345093e25f412b84ef2482024462e81a1036a06ac09d814324ba05748ba80151b323b842438c351576300c61d875108890d161718ef31d1e1614365803f0e9611ac76d883101b2113443987b7181a35a4411834480ff3abc03f850509261ea46f18e910f63015401a822f02663ac23d4c5ad0b0a15a43308c6e80ff16b47578fcf00fe126c249874080ff16b466a807e8f33016494285428f2f135c04a8839077d1e56a3493168f1b09f469a92bc8f13033c7234297a0e20a5c3c4478ba30645740894543890e32b214bc2970a851e267e7906c8f03002468980268eff124c01345c589a617122a1c6610086124c2a1477da60237423bdc23f076642423bccb05218901fe75e807f1dc91dce9fc849f04ae0684277477185f2300a00fc665003d076e26c849921d103d614a832b01ea076a3b7c495090e37723b6c4951bc11d863b08ea88ed708b42b58b2e887f133404d84d9008a018424d9013087d1d9e13592d7220a0a9c0d986af862a1abc1884763899a36621bac0d90f66)))) (q (q (ReplayFast.packedGroup 6 0x8d60678784840f4d840e3c0cf001241c203dc00900f6042409c815501b31eec795407ba82a20cc3d680cf001240f47ce8285249d0176776805d00f61dbc04083be80f7121c16293611dc1017603d805d1bbe373409e81390212071c39480d8838f3ae47658e99016613544044109827a013c0c38455066e0cc468d81130716006c74d86bd0d061104a6f853480bb01ec02e86f08103126438b95530966105a02ec2e3000236941249305027a48b40e3801b237a01741808081112101ee03d8ddf0a0a042424f8251186a2d3417e8ecc82133b3406ccebf05863baa03dc2e301b2189417180290f661ee43f0888300f6375c3be851f1ba202cc3028283106220bc0bb87132a0a21cc888854d0c52159c2a8867880f70b8c000807b00fb127c103407b849248b431282e30002071c03d816502120104980807d105e04c48889205237a0174040889128ca0d7c2a641099d0a3a2474786050506198203ec62500f6063404f81650492071c6d5850508ca20bc059872700fa3a14141865e80fb0924916804905c600040e6807d07ba48145288a2b065246f402f82350b761cdc9708109149d01ee12481c7245a189428282e30002136c03d8131240a00648de805d037e02042a981070c9e1c8ca32823f078e2b520e3c6d50d0a1a443688a5f19e101ee124922d00920b8c00081c704e24854229807b2a9d071e31281c700823a147448e8f0c0a198638985672a060c9a0e3c6250a0a119441787270166197c0e3817711a1197e7428e8f0c0a1c4c2b39504838f01f40bb8a2280fb0b8c0008249245a012492590db00fa071c01680db02ee03c2312c44d053a48543784623830e4dea2f8c77f14ed15b681c8d9d0165088e2658c2e80c3027c0308222838b15b40e245b98e1a19b43124241844e090219fc6c326220cfc1a8869d0a2e4cca263c4c707ed16ce15885728b07132c304891907fa18e22b4c4db0c12117421082ab0ae5142e35d85570b0d135e2f090e289570ec484841e583ca082a23fc311062a0b3c2ee445d87c60e749a6441393120c141fb430d89b618242f785e1061a51da200c499082d0f9626d84cb0c120f94210863887ff262428643b7805241d2192c0291ddd0c0602394e724560cd41c8912922ba0452162c4931dd50b0e249847e84cb045c79e89f4846712542498e5903b639aa10dc4872a7508160148fb883e7289451483b7144d07b63028567008609fc0e181f323ad03e6336856881ef3b3c6c28eca817b0a9432f40618a7614f4a13933e806b214c7df8400805302f40668645016200a407b80bd014200d407c84ab00c204ec09c80cf01ee40f48348fdd20e2181c29c879681f302c405e80a101ee00d401486450956018409d821a81ef02f406680f7005202c405e80a1006a0a843228125068a1bf41008e611cce124c2a886670db61a7c5de8e1b0147028c0bd8aee81ef02f40668645005202f405880a1006a14141508125068a1bf41008e610602399a05ec02901f244f407b806f017a099207cc0b1006a4e4c05e8029204203dc26580b301f205f4056827101a240f480b8f9d092a070c20940f9805202c401a902101664e4c07b80bd00aa034481e90171f3a00347ee40f7805203dc89e8ddf01ee00a489e80bd0c8a018409d8ecd1dc23bac1028ebe81ef00a4058803520424e4c05e864501660b6c0f68e2b1c12391471d86b1038600fc195817705860a1c3f587ed0f7e205c17b80f70466386c0038e6702fa16e42a980f927b907b632280bd01620b6c0148035204202cc9c984d7287a0ffc85182710a0a0b1416181ed093e07f45e68bc7090e17c20f6c32503da3f247f681d51fe90c96805904d03aa414a162c6d320d102f6014850b00de015422e826b068a125437e9377105220b43d7858309ae025475f8607058a20fc05e85330a72063c1924583a6ee20bc421834504d63bac7468ef102663e5222ec0290a16185426b80b1006a4e4c1f892d702fa1254059845d0b0515c613d8b828a1700a405886450a1609ac0928dde8a1700a426b80b1006a4e941f892d702fa1b1214fd3a50ece0a7ca11875c89571bfc7224345899615c210dc0cf1f3a1e147ea8344824b0a841248dc7242a0c3c2298443024a4c1402f82e0827725f424f857b04a250648f58add21ee142a092c2490542012410d92be805300a4092813b095609ac287c7791cc512ae09d812500524e4c2668e631f6e40a49bb8831105e1fbc39389c31fee05f4056827124b6415209dc1250052135c09d804d28b209ac154849d02ca02cc35b84ab01a2220209dc1250276034400f8e2a8277049401493930162141409d850f09b213340ed941320ba14762c285b282770494058813b0a1f39149bb88310fde1c5209dc1251c96180401493930a0a133426b8095027612740be8013005e02b42328271054620a405988070e2614cc4779341087f3b9c7c3413b9c96180426b86ed0ade4c5c09d8831106614e4a56862310e6129c7bd85c31ad21d2c1138ffb0e9a02ca092c029272613340229013081204941c480b287ff0ffc21f43899f6e3fdc19c8493090e42b41ff909a824b4fe40b28645016619ac25585391f923dec13580611fba188c243951480530e240148d670052049453f838880c301240908060871300a47764125805202c401a86451b560e242948eec8053) (ReplayFast.packedGroup 6 0x541fb81ff1232182426d8ac10996366404a80b104c7160c1fa829c83ff03a400a860909b6195c56083f70996366404a93bd016218dc285816d04c601840ff818d0a1a0a720ffc0e9002a02540a084db0c1202c438c81ff07fe0b0a0ffc0150c12136c9de80e90cae142c31b8095099636640b682630e32509c2b1870b15820fdc0a089fd0a0a02c40b283fb05ae0d741a68a49028a00760ff801d221613ec525847d0a9e121468142c38c12136c2658d9915820fdc14ec93705ae092e1ae834d028a06da123c51f271503a600a84cb0c1218e426d86570b3e02c40a089fd012a03a42c3868b15820fdc28682d7047e0d7483b85171f1a05661cf80d11bc903a626586090c7215cc26d8ac107ee4ef40e6857f03f207bc1558235116a143416b820b047e0d5495583c70b6a424204ac015028227f46638247012a1bdc39c844f054201ea04ac015028227f4123870b09b644142a78cc70996438430483f70cae11dc07489190a0209c41528305060601442ae81591a9e14140588095065a0f1c36d8225982231fc3a88c76812b0ee48138a9b044a02541d742258a0a3bdc558875115ad03a6265859f05c60004282860909b64ef431b86bb0a1605b403080e9232e063459688d1041903a630484db277a08940744247998e132c87084db0c1215cc31c85cd054a0144a3792c100f6137c2098739047e2b0432b83c72122156423b81590761090e2b5822d16b905660c6809f04160564016417189b618241f2842112320a940b841418282005211dc09f041a4634230856483c7136c3048657062e50e2074c2e30e620004522844f03c6177435192df01d2144c2624235813e06342aa8b2d11c2236446488dd118e13043aa9092843b082c05d853d0e0e1c040c68b2d0a1a071611f84aa82e316dc618838126990506265889081774ef4105867b07be11dc016820f0b5d005600a80bb0282071405981710a1d07160a0801503124fe405d850e82830054266889109b64e4c05d8825090a13b42a781411f6e215c7fb4141a72614140a090b282e3133480993930711050626684ed013612740be8d6b0282004c39185cf020e15040d6815a817700542668891038a1c8c05d84db043a23dc87084ed090a153ca328235008605c414a80b2846b4e4c28280b3046a05944888e2a846b4e4c21f421d802a133444880bb2726141428e81c5802a02ec266889109b6062420493f9015a00bc13881c521c213b4242854f08ca20c4439821d02e2187c3869058843b034471287051c65071600a84cd031202b41518271081200bc05d889120ee1c342a890e1090a405c0b8c56f2a0a12a4a084141899a404c0be835d069a110c0cb9141036d02ee00a814101a20054154945902ca450c13880b30e2605c405d81c511ee38ea0e2c5390a962154416832720a505c600a9393099a0aa4026849d028202cc26d817111ee438427694ad1bfe12142a7845e82e33f441618ff482831334154889128b205941359077016605042a8891082834e4c28284cd11220aa4391945902ca09ac26d80a120ee1d4c2a8854d18da21540d881b3034e20b452a8c13162e0dd48e2930081f314e40b8951e817702ec404409582ea367c927407d8d16186203dd14f24590176226829d08aa11fa00ac015019a0054068805d002a1254776807b26ee20bc888807d1d5e3bc438681ed09523afc13f88ee80fb4ddc414883510621fbc26d889109663b8426a84730b1a1b7432d407b80f63b342d68037092a0154014809504961cc49bb883110521fbc41a81411dc233ac75f80b309aa11c42398605262a0a0c38985110a6e0714a82407b80de1284aa98eeb222e159c418887300f50176776801501a2020402e80150d9616147668eeb00fa3abc07c8ef080fb00dc24a84671066129c02a806f0aa611647578243045e01e409881bf1c5e059433580b280bb3bb4040801501a200547668001006e125402a8eeb222e159c02e8831106609c443984a700f6113c26d855308b24ca44ea8d4b044e091c11d935f0caa01e456d8131289606f202ed1170ace20c4439805d00f73bc475f86050b7101762b38037092a154c22c8ebf0c0a541438587130f061e1c059947d053a10a200ac05d002a01ec03e82ca838f1a2c939406b893201ac2cc85f721e217ca03ec05d00f6002400a80cf1c8901ee02e8ddf002b01ec00a81c7043a033c000807d20e50876058852914fd071e00a807b1b9a4d8424d85050b0a071c103c4932159071e0588027150230ca00ac07b038e00542438206802b136c03d81c7043a33f425980150cb616340678009046a15bc80b423580120b4c414883526ae41a210ec009046a505c06780010b0a035c0048d95202e15b45df82dd02de04f40238fdd27b21e3c071819706660872103c0cf001241a20e3c07b1b9a4d8424d8585282e1b9424981c680f701ec77641ed8e1a47b203dc07b133e081c0f6849f19fa00541718651056a2e741788b7883db01ec0f642c5802a196a103c07b00023b3403e8cd503db3b847578ebf03da3baa03dcdcd26c2126c162874080bb017403d8207059702c418082cb1cb50c060588487019e009c72342cb8f121dfc0408e6884931c342a8832e840f01ec02e80cf0012391203dc05d00f6081c16580b1004e29fa103cdab14fd01ee03d84870926002410380cf20d1)) (q (ReplayFast.packedGroup 6 0x1fc406880cf05d2461c3b58dd482e307a40b8415f802a007409a813d026e097c87184a108da06ac2658609016202e431c870b123209c42a784db07ee2b0432b83e90b3e11dc0a480f70562072c0af80fd01ae07a43b081710ad603448c341e9819a0dca0b8cecf0ad63aa20afc01d002a132c304863907ee438c25084db0cae11dc23a859f15821214385854f277a02c438c871d05ae0d54351814181ca4abc2628533005f00bca0840f7877214947ef854901ed04de00a90e3003a04f425081ab0996182405880b90c72246409a855309b60aac72885ab07be451423b823b063a14bc0278117002e234425b84f70db624744d182f90fe904ae26d84cb009e15fc1c5833703f215cc8cb912f2572083205cc1350aa6182426d93bd21c6050425080b9036e10ac095946f02a62b8456086570b3e02da095c4db0c1210ac2a993bd009e15fc68d838b03f207a42b98061269a131c09540b9a1c6050425081350aa6136c30481ab017251bc0a98137100a1ce40a4831707de167c2468587004200442be41378c12136c1fb8ac10cae167c28585870ae61b0c45a8403056102e60d590e30282128409a85530c12136c9de84cb009e02e42bf8d1b099204dc402815f07ce15cc90b81f903ce17ec2cb90f90e6602ec4ae9077096e149209bc04f1a3606ac05c860909b64ef42bf84c90aa6132c1fb8ac1116a057c0b88637232e083409b84b709ee24a436d83c5134505c62b9823f03f2424425b83b082bf0aac55941418aa6136c26586091b9a04f4210856907c60e7422e81b702722b84083895d096e04de89788d0826b154c26d84cb0c12438404a84a1026e06dc0a089190c721404152813515b20ed40894135a31a04d44aa820c8283132c87080950942154c02e8ae108321734a37413785c6000430484db277a04dc09f88670cb60c4418985a105424e7a02ec2e30002154c30484db277a0fdc5608657059e43e42cf80b7225e1b040a986a30b9a017472840b784de233c08940958aa6182426d93bd1b9a0c6c0b8401d802a007404a80b5a1c6136c26586090bca17ac2eb83170a3218e204ac01521c6050404a8015003a02c405a8bc1036602c400a8141003a025405a8165090a132c67e860909b6153c05b81590b06063404f820b0a66091a0acc0b10bc2172c18b820b269a2574080c15920ed02de26d84cb0c1202dc3e58638816f136c26586090bc217bc2e5831504160a942e840b58c12141426d84cb016a06444f28107013e234422289d113921d544e640b5900a132c67e84db0c1202d407985730c7215ec2bc85e1016e196c18b82b1080a0b5a079d34d0832092a05bc4db099618242f085ef0b960c5c18a820b269a0a944ae83c6816b1824200850509b6132c30a80b50b3619549d985e905ce18e49a68acd15622b4c568840b0b7902d640285cb062e082c9a688e11192237433b88ca812b005430484db01620fdc04a8919016a0c1428640b5802a438c00a84cb0c12136c058801d07ee2b0404a80b7016a063404f820b0a66059467e84851782153c12340b5816a0054304801d099602c41fb84db158233f414e40e98202179c3a88749180d02d60588015003a0fdc30484db1582025405b84cb0c721c2c8709105250612142a780e9165a027c05a40e9802a136c882854f099643842428609003a4a0c04a86390e16141446880b5816a082a05bc4cb0c1218e448c8cfd054a098a04ac01d002a135c2eb401d802a132c304814113fa007404a863903fe4d341a6835b1232136c18b85a70d1245c42db82ab04ba160c216819108321c2c13890e3178212142a780e9016a141400a84db09961824105815f04c203cc05b894883ff00540a089fd003a132c30480950c721c2c48c84db186216dc15283f507ee2b0405882d7055624fc2c1827121c62f04242854f01d207fc05ac5332822010c05a41ff8a0a082c0af844502db265411240e9877214947958ece812b136c2658609084215a41f1839d08ba0734083857303f207bc11a401d802a05044fe850509b6132c3048d9901d2007431c934d06ba0d340a2809502ca160c728818d14f6027c2a7820b21c614cc1694095802a182407481410996007431c934d06ba36641a68145032210640db401d81d200542658d99012a05044fe85050c12136c9de856303fe15cc38586f7269a10640c886bb06ba0d541a68317149205142cf850b0d4605b40db8165088e00720ffc0e9002a132c6cc8095028227f428284db0c1202c490b821d03fe0594161818d013e082c08385330a760d741a68517028a292c2a782d321c50b0e05880150282025407484cb1b32485c4fe821d03fe059431b850509b61824155817f28de0fbc39c848d06ba0d3418b801912ba05142cf90770b0e1a2c28b8a7b08fa153c242824701a252b210ec63709b6132c304898913ca51bc0838acb039a0aac11a41ff93fa07fc15886370c12136c26581cd017215fc0fc81e703f608d410e90e283ff18dc40282ab080651bc3618341069a1ce2074c095002a07fc48c82c305620b0c0748141002a136c26582cb031a027c106918d0c12082c29981651ca207fc56083f71b3202544fe850501620b5c1ae834d1492145c0a292e114f611f42a782d3890a091a165c015012a136c30480b10a1a005430484db15820fdc2658d99012a02c414e42c381d2) (q (ReplayFast.packedGroup 6 0x1ee005807b002a00a42498487213a1d8c6c28ef480f701540058015005201ec7498f8b1f42428c6c393f9287a010c7bf8f991f5605941388465057e1caa03dc00b198e02449fc81650016361c851801500524c04414882f106a1c9c04a83391ff10156005801500520b8c66393a50002095c19280b9043600a400a9255205609f482b4019802a00a4732800b227a0054058812500f5002e00c801500520154005907f016e034473740b7a7263f0c26680450ec6404c20490a720061924059400b80aa006400a80290016133405b848527ce396205bc00b016e005401480bb01a241d205dce491c82187c71840b7a7260054014804d055212747dc8015005202cc19c8fe101a23882005c01500521d8c00584872139002e02290d504e24ea40b2876327261274204800a812b010400a802921122f747f5400b802a00a47dc8015005201049808831105220bc3f788350e4e444404a87130672357c9098fe11fe23f5c02c930b00164cc204ac015005242247f5904b09aa17d202ac019002a00a402a84cd272609ac3b68fc3206a02cc0bb832b0d4e39bc3b19013214e418433a900280ab006400a8029012a08cc9c98505012a006400a802904d61db405a8055006e02e49bb8133016e20cc39184a708b201e41138313057a40ac99290568173005410240b7806e1db4135801500524ddc0998831105e1f6c39380b70ade03d405940b781660ce4773817d1f9902d67078e310e96394a04ac0192726006400a8029012a1d8c3b9821a812b141400c8aa5008a0054014826b0ee6127428e873f040a0b247fc402f827a1ca200cc09500320244a008015005202c401781a08033006404ac09100d2005401480b100121dfc2a190a6812300541924019803201ee00a80291dde01a60678021802a0eda00cc029002a02c400c84e700423bbc017c0090be239ba010c46d1dde0b8c00080090efe024485b401989b2005401480b109d6073c7774015802a136c26586090162006400ec09b04162f0400e8639004200ba00ed02109b6504c9c9809b099618241068e51232e11840f28919093a05f485182a7002600740ad80f3085603f2017c4cb0c12136c04d820b2826172c8108bc121c644f49c993bd0ae618e415392c10aae17842c3946f08420fbc345868d07fe137c3b185ab093a05f490b801302b610ac0d5819307220d9a00cc019002a2f0426586090aa602d472a4021899618242a98e550bbe172a00cc01500322f0200ec1910a190066034870b002a154c00c802f013e004401084cb19fa0074871848500f6061c0d881b30a5e045422386f70bae178448c827101b2025203dc01521c601a42a9802f0032007405b89190af617840f1807a816f005400e8019005e154c03490e3016e1214385854f013e132c67e8271017244bc9408379017607a479540bb8ec2010c33f941081731c2c04f80110042045c08886bf15860fe41f388d103d2025205bc4cb0c124a0c03d82a5017a0c3448c407b80220084297826480d3006400a84cb0c1218e42bd85730aa600bc00880210b5a007426d80b121c612142f085d7062e1ce48978069030e06cc158895d157d01a626586090c72438c2f085d70af615cc67e84db022e3cf40888ac3290e0a940ac402f802a2f0400a84db099601a41068609041600742a9802f02f6061c0b0402f802a007403485530996182426d820b01ee00642e5859b21c617a42f0891900f608341f6802f231a045c02782b0805f005400e80690aa6132c30484db041603dc00c85cb21c6178448c8485041a0fb42a7870b0a660fe4017811680f7136c265820d0c124ef417182a5245a0004728918d21f207940bd811280d300545e08019002a132c304863909b6082c2a984d70b95006600a8bc1003a005426d84cb0c12153c2a980b702f6061c0d881b300d2246431c82710e16394429781e50042004408a844700f6006459986f722d2025406780cd0a92385a04ac16d2122379407c8ea480f701a400a86090996136c00e80b702f618e42a981871ca2079406b852f123209c487184850366059404a850100f64d34795816d1dee15ac75b4069816e06cc0d381b1003a061c0bd80150aa601a405c946f232e16ca05cc015016e158c871848502ca153c05c870b1a0502e600a84db003a02dc0bd8187099615542bb857f0362069c0d9806921c6154c30480b10ae607e40f381ef01720784105801912ba45a483b909112c60e7c068839681730e4402793bd01624c64665811509420084070867b01760d9c399823f020101a6871855305c6025400084a100d251bc0a983ef232e12342b980210032004419f811480d3438c30484db277a15fc2bb82a10b9a0f9c18a847f0cae430c0708069025d02de00a8553003a136c2658609017227940da805d016e246431c8acb07ea14bc08940b789b618244f293bd025651bc0a989891582195c2ab80b680bb132c304805d123218e4182819107ed01768718095094206d42a9812b00ba51bc4c440f78d7a055a05cc01509961824058801d017218e409a855309b603dc0db842b083203f64d383f681ef0054871848509961824058801d017218e4385891904e204d42a9854f09b64ef409e81ab094211b409b825f02be20149a686f7085a05241aa835b062e03dc158859f08ea11dc38e81cb0d46050407e80d702e2) (ReplayFast.packedGroup 6 0xa9c96b8137043a09ec0a4822700e60c540d78a2c8293050413d8b1904660c1c5c08b85042a0af40a083b505c21abc3ea840b085a16b488d8b891b121d44379872c826f00a496b8165054e44f40a0804b065600fc1bc803306220c3c10e8431044e09ec1da87d90fb6205c41883d90e1618ec2b193aa81a300a489e814100960cac01f837900660b8c115821d076a1f6c3cf80d104be36142e1832481a300a489e814100960cac171803f06f208ac16d8b2905e22cda01fc04b005250f49fc93a504e20ab41578165003a08cc10e82db02820c7401f832b038605240b0813701a20e4c0ac822d03ae1f543ec911b102e09a417683d282c300a4025943d055a0abc00e93a504660c740a093f9069205640d98d64829305049fc943d01da4b0431a94e903fa127c1218158826f03440ac81370ad62f241768bde826f18dc19782ff0a1103466b2832f0866154c112404b805200749c98246805300a496b93a5272609ac1538645009603440be8505053e076c19d80b3025e04dc7258338826f0cac2b8830480970fc4014d021026e05c4014804b03d2133c056816502fa062c0a481f9050e0b040b041f983f20cac3534161805204dc32282db02c1062e32282db053a0b3c13982c102c105c6014914282d3026c04e823a809700a402581e9005250f4266816d00824084161913d015a09940af816502fa0cac29682f482c314145bd41378052012e02590d4805307a4156812f272600a424281e710c21fac4169301067500a60f38137055e21843f5882d0fae4e4c26684ef09d6153c25d81612752004c014841d0ac607649d5822b02d900a6430911b00520cec16b816901650586282854f02ca06c40b08861223600a6014833a82c3057c1b781f8826f4e4c32282db055a0abc9fc90a3026e127c6b2897d03fa06cc0a483b902e20b3c219816082e30b0419681fd05fe2f2a0a4c171053904de8518763055a0abc0a4813702e30afc1db862105b904de15782ad0ec60524851939302e2554c09b81e503160b042e283d505d105c63228485040a099c3f38170840b226c0c5c34903f105c60c580430d4904de09b81608293081414e4137826e05242e28170840b0b3c10285c504350ee6197832d865a02ca197cbe105e22f12196c32b06750c361a0826b04c9098e131849d009a0c343b6832d025e1d2c059432da7260cea186c263093a0134180c1e9003e04ba131c3b904c60c041868713065a03e41a0432d84c60ee4180830d0e2609ac19680f904c90cb613183b906020c343899393065a03e40b6432d84c60c043a5830d87724e4c186832d05850c369c9876d068202f4197430186020efc135876d05ba1d2c18643bfa7260cc2131c3bf07724e4c1e2801f04c50f1600f8265017a0b721dfc2a907720efc161830d27260cb619680bd817a4dda1dfc3b9210a21b4437882d077e0f6c9bb82f4877f4ddc0af43b9a7261d8c0228601093a07bc26984870676145416b43b7a726098a0ffc291050a07fa1dac27b28f10ebe01d946c875b181446b853910e9002e0058d54873f002c21b439d8016106a16fc00b05bd0606005818084cf002c133439b80160eb21cbc00b14f90e260058d0a8703002c790437d801637e21bcc00b1bf50dd60058d0c81ab002c06a435f80163d7a1aec00b1e950d060058dee867f002c787433b80163c1a198c00b1df90cbe0058f02865b002c782432580163d8218ec00b1ead0c360058f16860b002c789430380163c7a180c00b1e290bd60058de885d3002c78c42dd80163c4216bc00b1e350b4e0058f48859f002c79a42cb801637ca162c00b1e490b0e0058df0857f002c791429d80163c9a132c00b1bd5098e0058efe84af002c6e7424b80163c22123c00b1e1908ee0058e7c846b002c7b4423380163d32112c00b1ee508760058f3e8437002c7a7420580163d4a0ffc00b1e6507e60058f0083df002c7ad41e980163d1a0f3c00b1e7107960058f6483c3002c6fa41cf80163d9a0d0c00b1ed506460058f448317002c7ae417180163d8a0b6c00b1bcd05860058f4082bf002c6f6415980163dba0a4c00b1ee105060058f2e826f002c798413580163db2097c00b1e5104ae0058d0e822b2e8c51785271755044621280c8821f006c007810e8203030409240fda5ae4bfc0078d8e81ef48f402d93f9008a068c364808881eb124c23c40f389ba4802070c56f2a064c5a06cc8971d91035e1b5820d173d0346a19833b06fa0c52067c56f2755033614a9542807300e40ba80f08187125438140bd8f82270a05dc19501861b1c0bd844d073606da05cc09328d24dda05bc5c724a902c627080672546227469d847b1dad0176882805d0269025626586090ad2246431c858329ed02460b78bbe80f71294404406b899a062a034c5952555007626584db0c12007202cc50b0ae50156242854f10ad00a641488512756103c2a6401585220052010c4db058a224200cc56300d6505a00ac67107a1002e00c80cd0032034401080150052002c9c98eee8017002c00c9377105e1c9c00a8029012202e496b89c302fa3fe200cc07b012a01a402a8019012a36940058dcd002a00a410d9415105220cc3d787ad0162135402c902b09e602cc22682f5263614d2058c0150052427204ac0552726024202ac01900aa01ee00a80291cc9015603d805500d1))))) (q (q (q (ReplayFast.packedGroup 6 0x33c1be861f02bd033e9c984cd03d613748d980cf1c1a387c059818913f2063c3e383cb2721033e05991b309ba4e4c2048189001e27e4892856f031e0af406794131c46487470840cf8ade0a2c338861b29a621bc701882d019d05b69c981eb039a0df43a5816c839b133417183a903d6073415980ad21aa003c26e80c5034e03ca0f5c1cd014205cc00e84cf236644fc0f54211807a0cc419f853902de369a09ac77f0269081600481fd8b7e04d20fcc2210bf107c659f8b3907562d220ecc481079906861c28b13076502de17c82fd181d025e359871e8127024c0ba8fba8067013481680b91cce024c7dd81a1012e427c247803320ee0b247fd91b31de205d405b4033812e427c026902d0172399c0498fbb0456170c3cd882b012e427c0498fbb0172399c01986a4812f02e40f8404d8342025c0ec804d1de202e473380931f76030ca018ffa83b307e477881d920ee0814858834503f908160ec9077213e07e47788097216a02e473380931f76527441b883d0f4a129c2e1822720b21cc461b924e83b307e40ec8ef083f3025c85a80931f760684266826b227a3524a2d907721661214a8a9090809b013413581f7813a187204bc0b91cce06840fb8ef1099a2b240799425012d07de0fb81f9216609ac0048ef083f3068489e8ef10e4a07de83b81d9843602e60d08db903b240b405c8211216902e60d080b9216650a485881f7213e12240ec902d227a3bc4a0a883110b6030483b85c920b107660d080931f7602e48599429216207dc84f84890082030483b856b045a11a441887db03b241620fbc1a1017242cca14943f247a126c7c6944521c64dc434e940681730684060907701263eec05c909f09361d8c3378ef100920a44756902c81730684060907701263eec05c90b1093e1e4c337902d008a15bc145889f1de102e60d0943f057a030483b848903ed024e0d08093216602e473380c1287e525483b82bd090a127c27a40b9a7263bc404990b30172002483b40b9a72647ca049c4cb03f2427c0d084dd013a4e4c77890fd274612142a782051cce024c1058533043a41dc39290b520b2134c30380b8843b4e4c77884cb034243f424293a30a9e081410dc0d31ccd08160d0937f0d3e3fea0fccdcd03e3399c0f1c1a100ce13749c1889d1ff6063c29c83c31f764e4c778803102de12540fc938b220e42ca049c09303c641dc8f980978342427c24791b327263fec7dd89c30e4e20bc98040938342024c04b8ef123663fea0f1d09f0bfe06846db93771052078c29c880709a642d40e8820483c7130c0d08ffb03c646cc7dd8ef102ea07c2102c4bb096a0b5416886110c1e1ce42d386588407130c25d9383032a006c0648163084a35fa0f8c06f16ee07c4101860d098612ec79580d304e241dc7fd9383032a532435641f183e2080e069907703fb002485941f980120a620f8c06f03e22ddc34f41f18976441a0f1d2a71ff50616242869f10ae08ec19f84cd0309076e0ed826306f1076e006837c83af162c910418ba83a0b62087c44b030e43e40878553037d043e22584dd030e43e4199826d0226043c897912527ca1ed20bec36100c60c220b9c00d04ad01a638e806903c505c62ed8569123105869e3821682b30034069823a81eb136c26e8551034208d40a4823b01ea554c242802709ba15440d080f508b2136c11a8149047612ec25c84ad09a2153c34081e701660a0435c82d702b20a8409784f30f561e9c3ed87ef0f7e4b9c5a982bd07260c4c727822702e60cea0acc4db08b2554c1a391e126520b943b4935e81eb137426d8235029208ec2a881a109b207a407a81cf02b209c414691e10e3602ca0acc1e9029208ec0f7815901a607820acc149047625f40f284872aa2075492a80b3025e29b419d40f589ba136c11a8149047615440d0829101a607844be80f503c905260068263039d050606981e8826f0e541d640f7806604cc0f840cb81be01049f192d505ed026e2168106803b0034267809b003a183426e820d1152003400e80cb227a51bc26e94190bd603cc30684cf0136082c380820d04a6424411f81b3035a27e2065c60d0d361a6434784cf055e1c64320913d08d651ba038c6eb074e109c065401d801a007425d90210c120344817807081a34d2c39e842d019101c600684bb0a0a03cc03881a70366094c0629091001e4354319854080e3003425d850501e6133c05480ad001e18cc0628253035a1504848401d801a137489e801d0d161a74810807101a2161c45494131ca1034600680c7099e1374275809b0416361407b8e510b964ecc31c4071899e003426e809b0416007481080d109d603cc27d80710052128409b800f2752504c72890910e6a06cc31c85eb047d04de34584dd20a20314184873d069e094c0d68e5121221b9c11f402980ce00a2068c4cf0136003426e820b01824b5c88280d1284a2caa07bc00d09ba504a068c00d01e61374a0c84cf054e4e6c31f85ef0406465a038c0f70019012e7cf87c71fbd00a691f8482803b0034267809b09ba082c29f91b3001b0074014800d227a0502006c0d1005200fc1bc804b204205f410e831d06060ce4038800c81a30344014803f06f2012c07692d925ae0504119822b20420b6c11c94330fe1034601480d120420c72068c029227a0504025803f06f200cc19580d10466) (ReplayFast.packedGroup 6 0x12140448683008a08ec19d925504e204bc187803f851207a2008c09309de00440b293f9047605d419d40118022020c09180db0936121409880a706c200fc066823b099a12744488cd6807f0d3c05391d50022020c09180db06c2126c28d8485026202a410c822100be0d8c066823b007e133496d8409093a06bc391811f01d61a2c34c84ff23160a4c189825a819b00f4a0a882f0e4e03c419d40938262029c10c82210a9e154c0da81ab03624fe411d80cd03ca0c4c088848501260b9c0f44093a82a20bc42185310db6024a088cc5d24820572066c1b127f208ec2a980a7225206d400880a90432088418980cd0222174c9fb844482230b4c12581750a4903362a99129036a153c110835b06c2126c04184e709ca0444091810701d608fc34e807d07ee168a008c0a70432017c008809f02d203340468485237e153c2a981b5036244a4088919f02ea0842088c1850701033600880cc820b1acc37440cd86b60d3c1ab836324d102a610c805f22d21412053c0a7093e08641108d65074a0c4a053c05f0432127c8f8859d0442476c0478c5d014d02960528234814f08ec27792410362153c0da81ab02ba029c11e8190814f121c34f82d6814b0c040e7403b8076028c052823b001207a2051c0a7014a08ec00a80a30b5a02a436b81408153028c6c281ee8147029411d8235002a028c0f781e51f365272051c0a5047600540a080a504760054051812f05c602a411784951262079a051c2e309b2029411d8235002a0a840549377105e444437e910503c608042a786670db64cec63b8bbd05ae028c28240a9892a0e6a053c03b06ba029411d801503fa08ec2d68a768077029401d823a814b052411a407ba72608ea01dc0d3002b07840888015007632fc026c4dd02e6411c0ca817b080e072201dccbf1c760134731803b020a0dcc08b8e650c0a00540af80a702220134054803d014a1eac3d188730fde4364059871300f618ac0668cb30ace384c0cd8e1c822f04140af803d02da029201dc10506e6013473181171c560ebc01d87aa822f386c65e8015030e52b4082837309ba029c088804f066e045c089801b01b604fc82880c509e207240c786cf1cca053c0938e5680770444722804d1cc6041401d94e08337066c02781cd05aa072415b90f9049e0cd49fa4015809a398c0828e0902be495424295530222391400a8e66837706540dd41cd83920b54063810e82db04443d588731c8a421405940a7814e39940268e630152377c0e6816d0cca180401e82911e563414242870d2aa6399a0e6c0a7022202a42828ddf03c20dcc0b9c4dd07e64e0c0ca908682db044472240a783c20b540638105009a05b474d8f77225e14140e4810f07420fcc0538485090e50b472b416d83c2138c082815f1d363ddc28281c906a205b494493f31b7e3cac0b28373032a101a0b6c48529963cac9c1837282bf0444026815f1c7e0a4471a415f8222013414282771c8d029e08880a706e63caa0a6c687173d04de24c9520822301340888e62824f1f3c34a4111815200246ef40fd8d520e9a070c5dd062901360f08253009a03f40ca80e1113a04141cc80b31cce395c3888551274e2862082c0a91bbd03f60548ddf04a6399c70d8551020a1a7a070c4dd099601340ca817b016a27c2026c0e10152377c0f08e2b197a32fc07e82ab009a044470483370aa2041434f8e1b032a4e0c14b92a714b64d9a088c0e11c5607840548ddf02ea03f402684cb0aa2041442b843b1c3614cc0ca82970406032a082c89903c103f626580e10e36094c2a982650556478427640e181fa16b400780e102e636142a182ca81c303f4265800f21fa038408282a5273617bc6e3410584a6132c04e80e109ba082c29990fd090a39342a780431cce02cc388941081c302a46ef8105099643f42428e4d0a9e1834021820301c1041625d80fd001e16b40548cc3073903f60548ddf03c2132c87e84851c9a153c01d80cf270603861b994ad2715033ea6590fc801f361400740cb813a1374105400f9c8a07840548ddf09964e8c2a790fd090a137404e8cbd197e395c2c7869f0166386c0bf8195270638ec064801b001e018c13b941d043e49542038e08816b173c0cf81108153033c05480b51c8e38d4065902f1c09032e06780b5020a02a4723913d1c4e007419580cb02bd02d608284dd016a02a473140b581fa3932054c0cf1c8a02a43b680b2815309ac9c9810509ba02a41d480b501c2504c09340e18c021c4c14a80e0824f041471282df1c660a0c0bb8663026e46cc70940a9820a138c0678127015244b489280c5057a05b40678e350c0a04140598283031e03b4231814d02bf46cc70b40a9819e041400780a9099a049c05984e321c21214276815f02db4e4c702415f8a9e4c0441791111abd02a626681050152138c88c90bc824f0414067812702be38d2093c4cd020a033ca2d81271c4e057e89682a32881049e266810509c610240079125057a049c9924105819e00341be834103b6133418690e102be121413f81c30ade04149928f5901660af412040cf819e05b489e8e2a82db398c0e684cd02da2244a2d872315924e4ca3284db0a0a31e417f864d09d907360678e2a82db033c71581db23664e4c26682a9159205940b680b3295a1aac732416d9c1a02cc71f8e1f0c4239ba067c1eb02da)) (q (ReplayFast.packedGroup 6 0x1fc6a591fc8147002c26e80a28023002c26e801101470b440ca80c880f7002c0338e970905004600880930e76028c05280330016137403180c100f612c40059383032a4a9c00d815d028a06bc0d8838f097d01ee005800d09ba018c03d809321fa13b40da9383032a06c400d80c902ba056c25780af217e22ec342836b004102be00584b5062a1cc41f48589047e0e3c94540a5801600cc052835300f6024c39d80a308a602ec136850501531c8c2a040a7a366002a052c0330016137403184b500f6024c39d80a306ce1b44349868518ce4e0c0ca871f0a06006c11f8a7b089a06cc73640638016018c0ce80c481470b8c00040118016137404e80c501261cec067800b09ba031404f80c90036024c258816302ba35fc00881b30d0e1b8c11f8032813f002ca6584ee813b0654005407b8016065400584dd012601ec44e809595565062049c00b09ba0b340cf80c880f7002c9c182e30126000403d409380161a3c00d84dd283206546bf8093054a371c2f7933e8127002c34784dd032a094c36886850036393426580b50e42056c0d98021006501ee00580630036137472684cb096a0d9c85f8449016a094c0ca845302c6056c261853b0a7a06c48d88639231a1c84359839080c303cc005405fa46a002a02ac4eb00aa13b201dc00d015e100c1068096807314241e08a36804f055406c8abc80230fac952400d813a002e01384cb0016004467e800d007608d2006c00b0b5a00e4013800d0a8608ea01dc1e90022002c013813b004e00e4006823b025e286441887ef10c2079a008c00b0b5a00e400a8027001a08ec36b801501b607a2005c03903ca1224013800d0476024c097856b00c2024c03d805f007211b4013800d047600ec00885a9001604f402381e501c605ec18c878f0cfa1fe40738e9b28fa2c4c64a409380be009c006823b007600e4052812503d2163c059407b8ac6009c006823b00be00ec005803903ca122409781530632018604980a90239017e01c846d004e438c2508bc109b618249de800d0476132c448801100be0c5c32b83df21a61ce418d909480bf00e4236802721c61284006823b0022132c448800b027a18249d985a70c7232a404a85b6807307bc005806100be00e4013800d16ce08ea02fc1ef004e088c0f780270c2a02e40514039814e00e411a405d9b32005201cc09f019a01bc2498027001a08ec01e860909b6132c02f805d0e1600e4a08405d80de124c013860909b616b4006823b0996002c31c863f02a609c40698f2b00f6059472a805d04be0b1483b822f0db62d82066c015019a002a04fc00b0926027c0668014813f009c30484cb09b6017c006823b007a0374385863f04e20aac04f40dd804e003411d803d0016547ca0881790aa202cc0f78a6d03c500e62a7803881b7056401340a78016029c066cdcd03dd029e322803a80f7224401d402f89360052013c00b00f600bc004802f001604d401385f1090e00541af80471a1100be0e7802f014e07fc008812f03d2002c09e80470ade4c5c5df883102ca05e404988731a36038c75583190f1e186c0cb81931d3607745899269037e188c2a9909081733734005402f805e0294053c14100290296084800a805f073c0ff802f039e07fc00a803d013f2a7c42f402f801604e401781e5073e190a030cdcd0029017e29985390416027c16b400b8676002c030823b0b5a13340068149039e08d447b8015017a0b5c02f8177016635ac0c181e703d2187c097405fa6ee20cc253882f2222210c393800d039e20a40998495029208d426d8375008213343539195000e037403c84ed06da153c2a689110a621c3444681e7045608a40c0400b80c208ec282833b0082017c052800b002a4ddc24a8133105e20cc39384a703ca465411888008017018411d800d067601040e78263014a07940058a3503cd0296282806104760cec02f800d014a00540f4826b154a02cc0e7866b025d0296266806f26ee1254099803b105e210c0f28f95112200ca02fc16502ee017c00a803b26ee125409984db105e210c052941302ca029c3a280b2814f029c16940a5802a003417194590b0a0e5c12f848116b901860528015007602e419d849502ea030c92a82d701a6171c1c4812b03d2018409740b9814a00542d68a770281029619d8505014a02e40f2849324aa09dc0f340b983d204ac0f284930efe4954054812f06360402054c27d03cd02960ba80a9090e02940f481ef198e36ac0e78bbf025d02961718487001607bc32281211b0a0292054c49f0b5a495465681e905e60a245a68251025d018626d8205054215cc0308918814f3e5483b405f82ca05d49fc823a807f12142a780f509d100e65e0803a8017121c249800b03c9008611f895d020d004602f835b06ae0d8c1b08011008e476c09e9169253e1214341821307c2024c79581e9051204ba008c011288a017c01081e5093e439419d81ef025e05d42438543007e3caa010c505002251140f78493282a20bc88888430b5a0044a2283610a360d6c1a7833b02ea00848ea80b927ee1b6c7ca8551139a2b4c431854d09ce13940d9870b020e1502010c493282a20bc3938829106a154c01082350b2211bc9228c69000e148401c4021912212cc010409382de0b5a008c01100be08648b4401180220864110805f06b60d5c1b18361011e) (q (ReplayFast.packedGroup 6 0xd94945407180e2004c776407589ba0252038c00b00e233b4171800109961c5c26e84b5002e4a2ca538271054a02cc77080111d3e3bbc0e98ebe80e3002c26e94190182128400584dd2832393425a801105c6019ca5c889d2546414401c8001090604b44c692892896501c229868b04a65094371807105420382038c00d0016393426e80110356094c34e868b096a0b8c00090512896114c26580c10046161c01680510dea044c72886cd004201c2031cd91001500e626580e2804b07d400540138026005e00584dd0ddd004e006800b0c2a017c171800109ba004400993a309d6005c1a8835308a603f403a90bf004a0c4c9c9826b0eda038c03b803900c606c44fc407787060d0a031c00d0016004c9d185530c2a1374275801706a201d4012876d00f6424400893930e46017c22982e300020d4c85f831301c603f41b485470182005401c839101aa17ac3d987b70ffe208c0318077147a01cc0998b45168e2d2c3238fc480f7002c30a80132746154c26e84eb002e0d4403a80250eda1c8c9c9850500be114c2a3854080ef104421e406383e601cc0998b0315fa03bc57f4039801618549d185530e46141422984dd09d60d4403a805f0a8e030400a81ab034e0e442f580772122018c0f88073007101de30a80a880eb002c02f84dd00220304a6584a109e202c4071807b01950096005801309ba005c22993a30aa6185402f854700221c5c05d8075004a1a2c34e807d0c26032c0ab854080eb003400584dd225e08342a04025801a002c9d1855309ba14fc065814d01ae140c2a040178016185402f82e30002137425a801125161a3c34886930a7e184c06540138016017c171800109ba12d4266801325160d94078401380be114c00980170aa64a54370809e802f002c0608015099a0094009806701661dbc229861500be0044391873b002e0c5415c915300ea02ec11f92b125c217ac38780b517de0eac5f240758016185439184cd00ce03043b7805f00220054a6580b3154e040433680a2802f002c03380c10ede017c00a8255071a532c06680ce8027009426680750016004426e915300ee031427884530c2a017c00981a7031a042c02782b9062a0e347d980168027002c008915300ee13c4229835306a2185402f82e30002030400982b900a20c5418f862706fe005e391811b0ef5004e00680130022454c17180010bba013c18a8b2d0a0a005c0fd8acd15322a8c55883ab0f4101de006801308a60da430a801105c6529c15c8017009e2cb40c6850515322a8c558840d075610d469380d480eb002c008802509ba454c062835306a2133425984b10c2a017c1718001096a030400a80930aa606ac0d3854709ce1c8c38480a5294e42fc15c8075165a48ec03b80e50ae902960058353099a017c26e84b500220304785876f01660bec08083830d9a040a049c00b09ba0314278802508a60d4c1a884cd00be0b8c00084b5018213bc04980b92782029425040b98016133430a805f09ba13c4012845306a20b8c00084b5017e029439180bb0aa202e205fc00b155613ba049c00d0016185402f82e30002137425a80110412024c24191550b4a00b434e86890d2e47a465480eb01a21e0c87c86e31495024e006800b041213bc26e861500be0b8c00084b5131a11d428b802d0d161a6434e80d10b02072c8f385dd0dc612fc038cc951ded0096005800d08a60d4c1a884cd0c2a017c171800109ba12d400880c1002a291408780510126031407380d100e203a4016855d03961a7434483a3004a2e2c05f40258016133430a8553034e139ca03871f004903a6005809309ba004425a8351148a18541a982e30002043c06084cd00a2039c038805f01a203142298015025203ac27c80e90aa6069c273807d004b4fcc2018541004a033a074c00b06a218541a984dd096a0b8c000810f002203ac34e8129012613c402f84ef017e28ec24140e7801a1a6434b80eb0eb102fe0058453099a017c0608015017e0c54a53838d252a039a05fc00b099a024c278800b09de18541a984dd096a0b8c000810f08a60d4402f80c10a0a1284052811b017612fc2a083fd1ea902ee02f80f48127002c30a835309ba12d41718001021e114c1a884cd00be004406080670126371c1898107017e0e3c3b7850501d20e1c94a83fd017603d2074c00b099a13742a981b10a8e139c55d80e90889041e0058067099a030400a8313017e06f4273876f0a0a290c0398b4c8127002c033861506a6137425a82e30002043c52284cd018209542c286cb0126027a073c73b097e033e0518ef681271334273876f0dc9017e005912d05c6000416a81d1289e137425a80cf0966017c07385a70d2e024c39c41019dea3b047508ee30506074a07ac00b0022030400a8ea51dd22a3c77d40f180160b8c00084dd096a0044060801506ce334c3ad8a8f19f1039e00582d10cb900e601c8a4081c7002c51d855b01bb34ec06540db913a002a06cd2a3001503362f180cd18b61d2462b40cd8e861d5462c40bb8a8a0bbc05d875f0eae308a05dc2ef184a1d9465240b9897a10e203bc5dd066a16c203aca2100ea01dc50f40b5969201dc60440a39dd235dc77d40938aa6027a031c3b107920f3c1de8bd68023002c051801109ba018c04984b505c600049c181950aa6116406480a5013d02be6d98366814b) (ReplayFast.packedGroup 6 0x400384b30ca613b4241944b025a2634944804b009e069c79e404b8016036c0c780278016014c0918024800f01a424a84cd0016000c06380db031e014c03181090206000408b812300ee0094027815d009643e40599153016a009c061800721ae0ecc8f48507243644bc8ab40078166000c063800b00a6018c0848103023a1c8c0a882010342001c0398a308187139c2a980ed0e460bea034c00b0006036c0c780d90206014c0318001023e13b423d84830caa224409180ed035a0474012815d0c4e1c8c11f402980420472012c0c107860352001c00b00a6048c0058101069e041c242805300c6042406c8135004a050401480db031e000428b814f0d16051c02786e9192a000a005c00b272601a2005c00b00e901a603480c0801701a4060809f018a002c06a816f02320334062800b01aa05bc2458001151e3cac061815d02710466062800b01aa14e42458037025e369c08e4069892a4c0441490d900c6000403480d5018a49e419c814b031e02cc220844b023203da034c0a700d205d403a406980c6027403e80a7260220cc3d6806f00ea049492a8271024e01a40598281014501a60918065003600040bf8161027605c403494be824f029c03a803700de049ca3680a2809b018c090815e809704440a4833501c1000e001804a804f000c013400b8016000c02640fd8376002a014c0030052002a006c00d01f904de001813700150586001818a82bf000c184800a8197032c005410f821e002a0aec1cd0015056e101800a82b33524005400f8006003a0abce4d001505562fe800a816302c40054153800615b200cc003003105460018752829f000c367800a829b000c1304149801a19ea0a2c00325a50506001923f001504fe005800303ed04ee2c9800a8273000c81c40fb800603ea015c003005504d600191f4825f094c005412b80061702086c10d001504a6185800a82330464005412780061bea092c003058d048e9c1800a8243085c005411f801a320208ec00320ed046e366800a822f072400541139ada002a088d01f0015042e806800a821341440054107800654840054103a972002a080c00324ae002a07bd28b001503d6a14800a81e727e400540f1a87e002a077c151001503b6a12800a81d3003410740e785aa002a063c0c700150396444800a81c3285400540dda24a002a06bc00320fd03560018fdc80cb019400540d189c6002a067c00320f1033600190728193000c83840c580063652061c00320e903060018f9c817f000c16c40bb8006116a05cc00d03bd02d600182b6815f000c15840a980060aca052c0030569028e001903c8143000c81f409f800641a204dc00304b9016e02d800a812b000c12f409380064062043c003202d00b6006802c80fb0324005407b818a002a03bc199001501d60018ecc80e3000c75c406d80063b4a033c4e10015018e26e800a80a7019c00540518016000c82891f503f20c2201ccefb1dd21244763403580da5272018c0030902076483c40258016000c0be40238016019410a84f0802f0034005842f01360322009c00b0006246480481608023002c30780dc8013246430483f50c71001e58e8b270eae2c92001c00d0016137400880090996005c07e8013004605d40769419090a44142a780c1002a00c40508133000606340d381b3054a03146e38053044e01e407b879b065200d2001c00b0046030400a8133002e0b8c000801302ea03b400484dd2832121425a9105006201448ca800700061e7403c8227004a21643d6924f04e20c5422981b52516180c5114025801a002c00484dd2832121401180c1002a04cc882854f0006210429884cb0e4a00942f6801302ea00e42a640038016008c06080150266004c0ba805100060ca400484cb004a1374882854f0f4e2154927854d04e200cc3858711298202ca028c00d0016008c06080150266002426584dd0e4a00942f6801302ea506424291050a9e1efc3de88551096153429880398fee00ca011c00b05c6000426e84b50012005c0118039054a529c945800b00121374a0c8485220a153c00980110d3e350201cc0230072529c1388013014200443dd800b00121374a0c84851e56004a01cc00d0016008c00484cb09ba1c9401285ed0022005c07e806305c6000425a910525161b54342868f0d261b4474d8721067a14fc1058d2100a2044c0d381b300710146006800b09ba004400484cb002e03f40129105036a06ac01cc77b019218c46e1402380160b8c0008063004601d400440238016003426e84b50012132c0088023004a005ca0c91050e4a004c05080c100ce1c5c27e942525462274058835108a600e40d5820b0906182c306898d2512145c016868b00a2161c37186f502261c849668021192a42ec848902720be0dec800406380160b8c00080090542018c7d184fc80c7002c004834500e9017e87e800a8013017c004801280bf002c031805f0886114c171800100ed018e0088ff680bf002c009816f00be018c29c82e30002030400a803109ba005c25a8db31f6e4ddc9c5951f251643e44148f2b0a9e043c86c81bd0166063c1dd925280c7002c06084950029017e00580130182030c00a401380be002c03880f3001601c46a484850a9e0044009939300c61db403d80c1002a09ac36f86171fed01ee0598177010d01de26e84b5015e)))) (q (q (ReplayFast.packedGroup 6 0x12c02d807b01d23ddc00081a7034a13bc05b808116be0bfc5a0405580620d5c1aa806300c2002c0d3805500fa048405f40558d361a84053853e806300c49c98d1b008e012e0138ce880630d2c1ac80630062105402d80e900f601fc9cc40319eee1a341a5804b0dd21b9caa98553025e00c403981bf004e11443bb8cdf199e3b9c679404b9eee1a841ac804b0216015453d869b0d42042c29f868d06460c842a981ad2346100c38f84cb0c66032a02ac06301b603cc03d81b900b6153c0138ccf19a2245442b404b86aa0d2c02b8553009602ec0db404b8d361a341aa809d0aa606b402587390e422cb411f84cd1aa2015469740579eee1a841ac8a7a80971a6c346835506460c842a981ad0e721c840e24043821a115c07b40259d1e052c750401f8092023403c400b804a0284005804b0086011402584cd227e029c00f4043899a010a00fc00326ee20c441788732222092400f80bd1f25007e7e38fd9003e22447eb404b899a029c56482a900ae059401894650c5a547a021c0ab081202a2005c0250c0a1334050808b0086017c02e84850096002c8138ac901da0182045c0250c0a133489f80a70142022c04f8fad1fda192c30f80bd2132020c811408b814614e404c84cd227e018c243800b011620a441780ef29fa444405981ed055200cc448902a81471814266913f014e03547bd861f0c9629947e48ff5106220cc154808310e6129c05985c305fa0a3a045d377064e29947c380831f6901ae09a81a30025015e2668ac900c6016c02b807a804b415401284cd227e029c03580b300c602840458f7d01de5472045c025014e01ac0598ff7092a0ce203cc08b002501ae031805b00f601149d48057834e0182012c025008a1022012c06b004a04cc7db402580d6141400182a900ae010c06d8025090228ac0d5806080af01ac15480370006062405380f3031e028c115849526ee20cc253807900ae3ec41e18fee81473e241e18fca814301c413884cd21aa450c0568045000602840c493de814301c413890d5008a000c26680ad014209d40c480b2814301c413890d5008a000c26680ad2286403c0c482ba80e301c40508291050a028a050c071019a09dc82a40719dda01c413c807480e301c404bc2791d7d003604e84b109660394006812902c6435c4134095869e0d3405f40838092020c03980188127018c02d80dc80df016c023807b01ba006414d8014804b01bc04a4015804a005200cc0190029004e0098014811f023c00a408d82860052045c24d0029022612c8014810b091400a408384a20052040c085002901fe041801480e7127c00a406d827a0052022c0450029011e02380148093012400a405b80b60052034c353021d008639f802080a3014406e40398072000a02ac06300a9019e088814e806b002401a405981a230c2025d31d0005010e040813680771244001403180c6504a015c063283100a69df8002804f034c001402580b6022a00cc05b0119004e02d8088801f03d4007400d81a24ef2005d32504fe15bc0e18f59008618143e682eb0006005415e80f0801308c4001400780a6019c24140038012000c005805300c6042406c80db00de048c00684cb1b0a04bc02f84ed01c602540588007004e047c3178c95019100360058009001a04dc064400d800616b4009802b0019004e2d6800301f5003600185ad0b0a01bc04a84970016036c03b80530246002406c803700c62d3c23388310f22003400986d90bb2163424185170d161a6437186e92696154c22b878280272db45b485ad192a2dac07193710eaa139c34b84230239003601b84970b5a00240378003012a16145b4846710621e445a7800b00a6048c05880db00ee063c031810901b2040c0008b0b16de003408f84cd09ce00945b2874f023a004c64a91f700fd004e2d680010db204142ec834f0c8e043c06b815300d900362d68063096638e437c84ed192a1dd404b40098016036415e800300a652040048113090a036c031848308f604840069027019e4c94050400d80c6002c0298009090601bca4080db025a145c001847b024200340e39409012a0f5c0018086801b002c029948100de0062004c06f0006002c0299481012a036c08180010062003405280af09962f040149345002600241fc89fd022e06ac1c840298062000c005800d014a2f04029859f2902018c08480db0b0e18dc35a80278996018c09781ad0051003600580d90ca6133408f800300a65204006812307dd0036266800d268a1c2c00580d90ca6133408f853300c2153c0258485006e5042006c00b00a65204001806f001a006600c8026801b000c0059393006202a402994810b0a036432984cd023e1954031810901b60184266805300c6048c2a980ed035a00340eb811d007631d463740318016036432980532902000c06d80590062133403081a70159016626580590c7900c6005806f0006014ca4080950b0a04ac018941701f62c7a018c58500de0254067809300621752025c06f0006002c0299481012a438c0ac8585014a04ac24a8b9b16360064018402ba82e009e01580928007000c0ab80030016036c0c7805300c60424081804b018e048409180ed0356009c6a6826e8097002c09f804f0095001e8ea89fd069e0402001c00b00a6000ca4081368007000c063800b00a6018c08480d901b6) (ReplayFast.packedGroup 5 0x133489f856f243a030200ac007000a000c02d812301aa024404340078c2a002c0388007000a000c0418049003e1854005805b0246024c0108505029a00a479584850031001e0028615001601d2002c02b00c6185400a800b000e016c03d807701260af408480830092007c000802500da00340098485004603dc66c800519e1009601580630c2a0054005800700b6042400f8001004a008c67680f6804b00ac30a80150016001c04982bd00b6048c031807b0106012400980190352121401280051d7d00ae30a80150016001c02d81230106012400f80930522008428280290032121492a8f2b02de3dea014c06300f601dc09181090c2a00040118b8d01ee1a1434886930da2160407580b9174e2e8c08a8bab0ace04c42918d2502ce3512010c05b0246018c084800100da0034009848500463cac07b816f1a81006e044808501c1005630a800100c6006c2b7861f05164c5c418882910e6436430d80330aa6008400a805b012601ec0c7800b00523e4c023806d001a004c2428073005e089c011809b028a53c40aa8353071a0dc40e08a4b01fe00b2014d279113e3a7a00ac61501a60052010c0a70246001c02d401b80363f2405381231d5e034c02d401b80c6006c02d807b031e00847c3804102d649e49c887c701be14ac3e440219aba0004031939300de3abc2428291083d006e05e8f872726001e0698006802b002c003400d808e01b400a4009804e001e001800d1dd6001c00d8037092e00240508faf1dca00ec7614009803619a424b8645000e04bc01c8ee10db600d2003c0071dda006c0068eeb012e37da003c4cb001a017c09780530246018c08480d901b6006c32280e3000e502404a813523aa3bac0048cdb16c1006e006801b00a6036c091818f00423bd475184970f8e3a4c031805302120364762889b00ce013c75a402180a6048c031810901b600dc03184950052132c097860902422f044fe85330a9e06b4a08938b0e1618e42b9802107de0aac25b40299dd63afc0148eec803700349bb8eef06ee20c441790e310e644440259553006500360068ee100a6361424c81231dda554c74f80330a721c3401b84950aa25042006c0370002018c245803101ce031c676811706a24ddc418882f10e64444015804b0066154c2af80430e16003474f80bd01f23a3403480b2801b22442a980c7024603f400d800c80973bb404b82488057132c097812100562f0429985cb0a9e50442f08dc480633bbc0188eed00c64ddc54788311d3e21cc091809d210a006c032807d02c202ca018c4d309963afc9bb80990c0e20b441f85330a72032c74f860d02b50006031803100aa)) (q (ReplayFast.packedGroup 3 0x19f41f6868f0d0e046c1c5400180da011c00980231dc2018c02d8109000201d46768eef01ee075400f8eae8013002c9c9800880170024001812f014e007489e800b01f21c44019400b9ef64ddc4178727026605dc11b8fc88007002c0018eed0006000403180150ac6009c02d807b1b660064041807300360034aa9808f0a0a02340d181ab022e028405280512396158200cc05b0246000c0508ff702de081c7954015802a009c001805b02463fda00ac16f01424292008c06300b601ec0848093008a01ac9d440078f8e00fc9c8400589961824008805880070014003801500c6000c02d807b031e048c03a80d5010e) (q (ReplayFast.packedGroup 2 0x18c265812f002e0174002801100f6063c04982bd006600040058e8d000e3a7a005c551092600f4a0a869f1062216c005938b01aa3fb47fc84a3095219cc9a3400b82ea3dea000c003025e002402d81230996003c02e806300f6005c002801100661544249804700da004c011804d0a66000401e938b02ca) (ReplayFast.packedGroup 1 0x630006132c09780170012016c007812300ba001400880011dd600cc7fa90990aa2121c34f40018006002402d8123001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35098 : (runProg 6 (evenMask 217) (s35098,get4 s35098 0) p35098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h44 h46 h47 h80 h85 h98 h104 h108 h111 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7394,(R u1 Z3 1)⟩,⟨Z931,Z4698,Z931,Z931⟩,⟨Z1548,(R Z5703 u120 120),Z1548,Z1548⟩,⟨(R u37 Z2703 37),Z6750,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z181,Z3830,Z7686,Z181⟩,⟨Z1103,Z5095,Z1103,Z1103⟩,⟨Z1815,(R Z5816 u42 42),Z1815,Z1815⟩,⟨(R u57 Z2925 57),Z6901,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z497,Z4252,Z497,Z497⟩,⟨Z1223,(R Z5204 u120 120),Z1223,Z1223⟩,⟨Z2112,(R Z6118 u85 85),Z2112,Z2112⟩,⟨(R u121 Z3143 121),(R Z7040 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z703,(R Z4480 u42 42),Z703,Z703⟩,⟨(R u91 Z1423 91),Z5432,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2588 u98 98),(R Z6438 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3313,Z7187,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7519,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4911,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),(R Z5739 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,Z6777,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3880,Z7791,Z247⟩,⟨Z1134,Z5128,Z1134,Z1134⟩,⟨(R (R Z1868 u98 98) u108 108),Z5860,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z6928,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4308,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5322,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z6216 u47 47) u111 111),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3207 u110 110),Z7067,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4540 u120 120),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1495 u85 85),Z5472,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2639,Z6520,Z2639,Z2639⟩,⟨Z3359,Z7236,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3665,(R Z7575 u85 85),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1021,Z5010,Z1021,Z1021⟩,⟨(R u80 Z1635 80),Z5773,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2804,(R Z6816 u85 85),Z2804,Z2804⟩⟩,⟨⟨Z346,Z4126,Z346,Z346⟩,⟨Z1152,(R Z5153 u120 120),Z1152,Z1152⟩,⟨(R u101 Z1899 101),Z6014,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2980 121),(R Z6967 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z605,Z4368,Z605,Z605⟩,⟨Z1357,(R Z5364 u42 42),Z1357,Z1357⟩,⟨(R u46 Z2339 46),(R (R Z6276 u47 47) u111 111),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3265,(R Z7106 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z830,(R Z4596 u42 42),Z830,Z830⟩,⟨Z1512,(R Z5505 u120 120),Z1512,Z1512⟩,⟨Z2657,Z6696,Z2657,Z2657⟩,⟨Z3417,Z7289,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3778,(R Z7630 u85 85),(R u65 Z118 65)⟩,⟨Z1039,Z5067,Z1039,Z1039⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5792 u42 42) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2860,(R (R Z6874 u47 47) u111 111),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z4182,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),(R Z5179 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1997 101),Z6060,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3096,(R (R Z7004 u47 47) u111 111),Z3096,Z3096⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨(R u91 Z1390 91),(R Z5387 u42 42),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2537,Z6390,Z2537,Z2537⟩,⟨Z3281,Z7143,Z3281,Z3281⟩⟩,⟨⟨Z911,(R Z4660 u120 120),Z911,Z911⟩,⟨Z1531,(R Z5604 u120 120),Z1531,Z1531⟩,⟨Z2676,Z6727,Z2676,Z2676⟩,⟨Z3510,Z7341,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R Z7492 u85 85),(R u1 Z10 1)⟩,⟨Z935,(R Z4710 u120 120),Z935,Z935⟩,⟨Z1552,Z5715,Z1552,Z1552⟩,⟨(R u101 Z2729 101),(R (R Z6759 u47 47) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z188 u72 72),Z3854,Z7703,(R Z188 u72 72)⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨(R u34 Z1821 34),(R Z5843 u120 120),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u121 Z2932 121),Z6906,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z501,Z4268,Z501,Z501⟩,⟨Z1238,(R Z5218 u120 120),Z1238,Z1238⟩,⟨(R (R Z2167 u98 98) u108 108),Z6128,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3155,Z7049,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z711 80),(R Z4498 u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1427 91),Z5442,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2592 u98 98),(R Z6444 u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3317,Z7212,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z7558 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z992,Z4935,Z992,Z992⟩,⟨(R u91 Z1592 91),Z5750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),Z6797,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z295 u72 72),Z3886,Z7795,(R Z295 u72 72)⟩,⟨Z1138,(R Z5134 u120 120),Z1138,Z1138⟩,⟨(R u37 Z1885 37),(R Z5871 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2948 57),Z6947,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4326,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z5327,Z1307,Z1307⟩,⟨(R u44 Z2240 44),Z6224,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨Z3211,(R (R Z7090 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z809 80),Z4548,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1500,(R (R Z5477 u42 42) u120 120),Z1500,Z1500⟩,⟨Z2645,Z6586,Z2645,Z2645⟩,⟨Z3376,Z7245,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R Z7585 u85 85),(R u65 Z64 65)⟩,⟨Z1027,(R Z5021 u42 42),Z1027,Z1027⟩,⟨Z1643,Z5778,Z1643,Z1643⟩,⟨Z2813,Z6827,Z2813,Z2813⟩⟩,⟨⟨(R Z350 u72 72),Z4142,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,(R Z5157 u42 42),Z1180,Z1180⟩,⟨(R u101 Z1904 101),Z6022,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6971,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,(R Z4386 u42 42),Z621,Z621⟩,⟨(R u27 Z1377 27),Z5371,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6284,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3269,Z7114,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4606 u42 42) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1516,Z5515,Z1516,Z1516⟩,⟨Z2661,Z6706,Z2661,Z2661⟩,⟨Z3445,(R (R Z7315 u47 47) u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R (R Z7655 u47 47) u111 111),(R u65 Z129 65)⟩,⟨Z1063,Z5077,Z1063,Z1063⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z5797 u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2866,Z6878,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1207 8),Z5184,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6082 u47 47) u111 111),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R Z3102 u108 108),Z7008,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z677,Z4432,Z677,Z677⟩,⟨Z1394,(R Z5404 u120 120),Z1394,Z1394⟩,⟨Z2554,Z6398,Z2554,Z2554⟩,⟨Z3291,(R (R Z7165 u47 47) u111 111),Z3291,Z3291⟩⟩,⟨⟨Z918,Z4674,Z918,Z918⟩,⟨Z1535,(R Z5648 u120 120),Z1535,Z1535⟩,⟨Z2683,Z6732,Z2683,Z2683⟩,⟨Z3519,Z7350,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7499 u85 85),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),(R Z4718 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1559 27),(R Z5722 u42 42),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2740 101),Z6763,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z193 u72 72),Z3861,(R (R Z7726 u47 47) u111 111),(R Z193 u72 72)⟩,⟨Z1111,Z5113,Z1111,Z1111⟩,⟨Z1828,Z5850,Z1828,Z1828⟩,⟨(R u121 Z2936 121),Z6914,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z507,Z4290,Z507,Z507⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5264 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2172 44),Z6154,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u46 Z3174 46),Z7054,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z745 u16 16),Z4506,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1446,(R Z5455 u42 42),Z1446,Z1446⟩,⟨Z2600,Z6460,Z2600,Z2600⟩,⟨Z3326,(R Z7218 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7562,(R u1 Z36 1)⟩,⟨Z1008,Z4964,Z1008,Z1008⟩,⟨Z1606,(R Z5754 u42 42),Z1606,Z1606⟩,⟨Z2786,Z6804,Z2786,Z2786⟩⟩,⟨⟨Z300,(R Z4088 u42 42),(R (R Z7845 u47 47) u111 111),Z300⟩,⟨(R Z1142 u85 85),(R Z5139 u42 42),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1891 101),Z5962,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2955 57),Z6955,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z565,Z4346,Z565,Z565⟩,⟨Z1331,(R Z5336 u120 120),Z1331,Z1331⟩,⟨(R u44 (R Z2249 u42 42) 44),Z6238,(R u44 (R Z2249 u42 42) 44),(R u44 (R Z2249 u42 42) 44)⟩,⟨Z3246,Z7094,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z816 80),Z4572,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1504,Z5487,Z1504,Z1504⟩,⟨Z2649,(R (R Z6678 u47 47) u111 111),Z2649,Z2649⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3742,(R Z7604 u85 85),(R Z87 u98 98)⟩,⟨Z1031,(R (R Z5025 u42 42) u120 120),Z1031,Z1031⟩,⟨(R u80 Z1648 80),(R Z5783 u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2830,Z6836,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z359 8),(R Z4154 u42 42),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1184,(R (R Z5161 u42 42) u120 120),Z1184,Z1184⟩,⟨Z1958,Z6038,Z1958,Z1958⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6979,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z642,Z4402,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5377,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6290,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3273,(R (R Z7123 u47 47) u111 111),Z3273,Z3273⟩⟩,⟨⟨Z896,(R Z4614 u42 42),Z896,Z896⟩,⟨Z1520,Z5550,Z1520,Z1520⟩,⟨Z2665,Z6714,Z2665,Z2665⟩,⟨Z3460,(R (R (R Z7327 u47 47) u85 85) u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3814,(R (R Z7678 u47 47) u111 111),(R u8 Z148 8)⟩,⟨Z1095,Z5083,Z1095,Z1095⟩,⟨(R Z1787 u33 33),(R Z5804 u42 42),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2874,Z6883,Z2874,Z2874⟩⟩,⟨⟨(R Z481 u42 42),Z4236,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u8 Z1211 8),(R Z5188 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z6088,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u57 Z3112 57),(R (R Z7030 u47 47) u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4452,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1398 27),(R Z5408 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2563,(R Z6406 u85 85),Z2563,Z2563⟩,⟨Z3297,Z7169,Z3297,Z3297⟩⟩,⟨⟨Z923,Z4682,Z923,Z923⟩,⟨Z1539,Z5671,Z1539,Z1539⟩,⟨Z2693,Z6737,Z2693,Z2693⟩,⟨Z3525,Z7368,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7509,(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4726,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1566 27),(R Z5734 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2760,Z6768,Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3868,(R (R Z7787 u47 47) u111 111),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1115,(R Z5118 u42 42),Z1115,Z1115⟩,⟨(R u104 Z1850 104),Z5854,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2940 121),Z6920,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z511,(R Z4298 u120 120),Z511,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5314,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z6178,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3193,Z7059,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z755 80),Z4530,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1470,(R Z5464 u42 42),Z1470,Z1470⟩,⟨Z2626,Z6485,Z2626,Z2626⟩,⟨Z3341,(R Z7225 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7567 u85 85),(R u1 Z40 1)⟩,⟨Z1015,Z4989,Z1015,Z1015⟩,⟨(R Z1629 u16 16),(R Z5759 u42 42),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2800 u120 120),(R Z6809 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u8 Z309 8),Z4112,Z7850,(R u8 Z309 8)⟩,⟨(R Z1146 u85 85),Z5147,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1895 101),Z5984,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2976 121),(R Z6959 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z593,Z4360,Z593,Z593⟩,⟨Z1353,Z5350,Z1353,Z1353⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6252,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3260 u111 111),(R (R (R Z7102 u47 47) u85 85) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4586,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1508,(R Z5499 u120 120),Z1508,Z1508⟩,⟨Z2653,(R (R Z6688 u47 47) u111 111),Z2653,Z2653⟩,⟨Z3399,(R (R Z7285 u47 47) u111 111),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R (R (R Z7626 u47 47) u85 85) u111 111),(R u1 Z101 1)⟩,⟨Z1035,(R Z5051 u120 120),Z1035,Z1035⟩,⟨(R u80 Z1652 80),Z5787,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2854 u120 120),Z6852,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4174 u120 120),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1196 u85 85),(R Z5174 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6050 u85 85),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z3052,(R (R Z6987 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z651,Z4410,Z651,Z651⟩,⟨(R u91 Z1385 91),(R Z5382 u42 42),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2523 121),Z6366,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3277,Z7127,Z3277,Z3277⟩⟩,⟨⟨Z906,Z4624,Z906,Z906⟩,⟨Z1526,Z5588,Z1526,Z1526⟩,⟨Z2671,Z6719,Z2671,Z2671⟩,⟨Z3493,(R Z7331 u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3824,Z7682,Z165⟩,⟨Z1099,Z5089,Z1099,Z1099⟩,⟨Z1811,(R (R Z5812 u42 42) u120 120),Z1811,Z1811⟩,⟨(R Z2884 u40 40),Z6890,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z485 u42 42),Z4244,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u8 Z1218 8),Z5192,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2100 121),Z6096,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3136 121),Z7035,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4464,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1403 27),Z5421,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2578,(R (R (R Z6430 u47 47) u85 85) u111 111),Z2578,Z2578⟩,⟨Z3306,Z7179,Z3306,Z3306⟩⟩,⟨⟨Z927,Z4690,Z927,Z927⟩,⟨Z1544,Z5695,Z1544,Z1544⟩,⟨Z2697,Z6745,Z2697,Z2697⟩,⟨Z3550,(R (R Z7390 u47 47) u111 111),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,Z7395,(R u1 Z5 1)⟩,⟨Z932,Z4700,Z932,Z932⟩,⟨Z1549,(R Z5708 u42 42),Z1549,Z1549⟩,⟨(R u37 Z2708 37),(R Z6751 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z182,Z3832,(R (R Z7700 u47 47) u111 111),Z182⟩,⟨Z1104,Z5102,Z1104,Z1104⟩,⟨Z1817,(R Z5832 u120 120),Z1817,Z1817⟩,⟨(R u57 Z2929 57),Z6903,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z498,Z4256,Z498,Z498⟩,⟨Z1228,Z5206,Z1228,Z1228⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6120 u85 85),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3144 121),Z7041,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,Z4490,Z705,Z705⟩,⟨(R u91 Z1424 91),(R Z5434 u42 42),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2589,(R Z6440 u85 85),Z2589,Z2589⟩,⟨(R Z3314 u120 120),(R Z7202 u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z7534 u47 47) u111 111),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z4912 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1586 91),(R Z5747 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z6778,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z261 8),Z3881,Z7792,(R u8 Z261 8)⟩,⟨Z1135,(R Z5129 u42 42),Z1135,Z1135⟩,⟨(R u37 Z1879 37),(R Z5863 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2945 121),Z6930,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5323 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2231 44),Z6218,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R Z3208 u110 110),(R Z7082 u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 Z804 80),Z4542,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1496,(R Z5473 u42 42),Z1496,Z1496⟩,⟨Z2641,Z6525,Z2641,Z2641⟩,⟨Z3372,Z7239,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3666,(R Z7579 u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1022,(R Z5012 u42 42),Z1022,Z1022⟩,⟨(R u80 Z1640 80),Z5774,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2805 u120 120),(R Z6817 u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4128,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z5154,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z6016,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2981 121),(R Z6968 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4372,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨(R u46 Z2345 46),Z6278,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3266,Z7107,Z3266,Z3266⟩⟩,⟨⟨(R u1 Z836 1),(R Z4598 u42 42),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1513,Z5507,Z1513,Z1513⟩,⟨Z2658,Z6698,Z2658,Z2658⟩,⟨Z3434,Z7290,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R Z7632 u85 85),(R u65 Z125 65)⟩,⟨Z1040,Z5070,Z1040,Z1040⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R Z5793 u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42)⟩,⟨Z2861,(R (R Z6875 u47 47) u111 111),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z437 65),Z4184,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z5180,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6066,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z3099 u108 108),Z7005,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z670,Z4422,Z670,Z670⟩,⟨(R u91 Z1391 91),(R Z5388 u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2541,Z6392,Z2541,Z2541⟩,⟨Z3282,Z7144,Z3282,Z3282⟩⟩,⟨⟨Z913,Z4664,Z913,Z913⟩,⟨Z1532,Z5606,Z1532,Z1532⟩,⟨Z2677,Z6728,Z2677,Z2677⟩,⟨Z3512,Z7344,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R (R (R Z7496 u47 47) u85 85) u111 111),(R u1 Z15 1)⟩,⟨Z936,(R Z4712 u120 120),Z936,Z936⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨(R u101 Z2732 101),Z6760,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3858,(R (R Z7723 u47 47) u111 111),(R Z189 u72 72)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R u34 Z1822 34),(R Z5847 u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2933 121),Z6908,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z502,Z4272,Z502,Z502⟩,⟨(R Z1248 u72 72),Z5221,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6150 u47 47) u111 111),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3158,Z7050,Z3158,Z3158⟩⟩,⟨⟨Z714,(R Z4500 u120 120),Z714,Z714⟩,⟨(R u91 Z1428 91),Z5443,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2593 u98 98),(R Z6446 u85 85),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3321,Z7213,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R (R Z7559 u47 47) u111 111),(R u65 Z33 65)⟩,⟨Z1001,(R Z4943 u42 42),Z1001,Z1001⟩,⟨(R u91 Z1596 91),Z5751,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),(R (R Z6801 u47 47) u111 111),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z296 u72 72),Z4056,Z7796,(R Z296 u72 72)⟩,⟨Z1139,Z5135,Z1139,Z1139⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5872,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u57 Z2950 57),Z6948,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4332,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1324,Z5329,Z1324,Z1324⟩,⟨(R u44 Z2241 44),Z6225,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R Z3232 u47 47),Z7091,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u80 Z810 80),Z4552,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1501,(R Z5478 u42 42),Z1501,Z1501⟩,⟨Z2646,Z6593,Z2646,Z2646⟩,⟨Z3378,Z7246,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R Z7586 u85 85),(R u65 Z66 65)⟩,⟨Z1028,(R Z5022 u42 42),Z1028,Z1028⟩,⟨(R u80 Z1644 80),(R Z5779 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2815,Z6830,Z2815,Z2815⟩⟩,⟨⟨Z352,Z4146,Z352,Z352⟩,⟨Z1181,(R Z5158 u42 42),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6024,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6973,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z630,(R Z4388 u42 42),Z630,Z630⟩,⟨(R u91 Z1378 91),Z5372,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6285,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨Z3270,Z7115,Z3270,Z3270⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4608 u42 42) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1517,(R Z5517 u120 120),Z1517,Z1517⟩,⟨Z2662,Z6710,Z2662,Z2662⟩,⟨Z3446,Z7317,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7656,(R u65 Z130 65)⟩,⟨Z1065,Z5078,Z1065,Z1065⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z5799 u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2868,Z6879,Z2868,Z2868⟩⟩,⟨⟨Z455,(R Z4220 u42 42),Z455,Z455⟩,⟨Z1208,Z5185,Z1208,Z1208⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R Z6083 u47 47) u111 111),(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R Z3103 u108 108),(R (R Z7027 u47 47) u111 111),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u46 Z678 46),(R Z4436 u42 42),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1395 27),Z5405,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u34 Z2557 34),Z6400,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3293,(R (R Z7166 u47 47) u111 111),Z3293,Z3293⟩⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨Z1536,Z5661,Z1536,Z1536⟩,⟨Z2687,Z6734,Z2687,Z2687⟩,⟨Z3521,Z7351,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z7500 u85 85),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),(R Z4720 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1560 27),(R Z5723 u42 42),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2748 u85 85),Z6765,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3862,Z7727,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,Z5115,Z1112,Z1112⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5851,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨(R u121 Z2937 121),Z6915,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z508,Z4292,Z508,Z508⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5268 u42 42),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2211,Z6156,Z2211,Z2211⟩,⟨(R u46 Z3178 46),(R Z7055 u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u80 Z751 80),Z4508,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1447,(R Z5460 u120 120),Z1447,Z1447⟩,⟨Z2616,(R (R Z6474 u47 47) u111 111),Z2616,Z2616⟩,⟨Z3327,(R (R (R Z7222 u47 47) u85 85) u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7563,(R u1 Z37 1)⟩,⟨Z1011,Z4965,Z1011,Z1011⟩,⟨Z1621,(R Z5755 u42 42),Z1621,Z1621⟩,⟨Z2788,Z6805,Z2788,Z2788⟩⟩,⟨⟨(R u8 Z305 8),Z4096,(R (R Z7847 u47 47) u111 111),(R u8 Z305 8)⟩,⟨(R Z1143 u85 85),Z5142,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1892 101),Z5966,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2973 121),Z6956,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z580 44),Z4348,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1345,Z5338,Z1345,Z1345⟩,⟨Z2276,Z6240,Z2276,Z2276⟩,⟨Z3252,(R Z7095 u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u80 Z819 80),(R Z4576 u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1505,Z5494,Z1505,Z1505⟩,⟨Z2650,(R (R Z6680 u47 47) u111 111),Z2650,Z2650⟩,⟨Z3394,Z7263,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3743,(R (R (R Z7623 u47 47) u85 85) u111 111),Z88⟩,⟨Z1032,(R Z5026 u42 42),Z1032,Z1032⟩,⟨(R u80 Z1649 80),(R Z5784 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2845,Z6837,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z365 8),(R Z4156 u42 42),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1193,(R Z5162 u42 42),Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z6040,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6980,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z643,Z4404,Z643,Z643⟩,⟨(R u91 Z1382 91),(R Z5378 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6350 u85 85),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3274,Z7124,Z3274,Z3274⟩⟩,⟨⟨Z898,(R Z4616 u42 42),Z898,Z898⟩,⟨Z1521,(R Z5552 u42 42),Z1521,Z1521⟩,⟨Z2666,Z6715,Z2666,Z2666⟩,⟨Z3465,(R Z7328 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3816,(R (R Z7679 u47 47) u111 111),(R u8 Z158 8)⟩,⟨Z1096,(R Z5084 u120 120),Z1096,Z1096⟩,⟨(R Z1788 u33 33),(R Z5805 u42 42),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2877,Z6884,Z2877,Z2877⟩⟩,⟨⟨(R Z482 u42 42),(R Z4238 u120 120),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u8 Z1213 8),(R Z5189 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2086 u33 33) u42 42),Z6090,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u57 Z3116 57),Z7031,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z688,(R Z4456 u120 120),Z688,Z688⟩,⟨(R u27 Z1399 27),Z5409,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2568,(R Z6408 u85 85),Z2568,Z2568⟩,⟨Z3300,Z7172,Z3300,Z3300⟩⟩,⟨⟨Z924,Z4684,Z924,Z924⟩,⟨Z1540,(R Z5673 u42 42),Z1540,Z1540⟩,⟨(R Z2694 u120 120),Z6739,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3531,Z7369,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7510,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4728,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1571 27),Z5735,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2762,(R (R Z6774 u47 47) u111 111),Z2762,Z2762⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3874,(R (R Z7788 u47 47) u111 111),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1121,(R Z5123 u120 120),Z1121,Z1121⟩,⟨(R u104 Z1851 104),(R Z5857 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2941 121),Z6921,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,(R Z4300 u120 120),Z512,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5317,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2221 u108 108) u111 111),(R Z6182 u85 85),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨Z3199,(R (R Z7063 u47 47) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z758 80),Z4532,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1476,Z5467,Z1476,Z1476⟩,⟨Z2627,(R (R Z6514 u47 47) u111 111),Z2627,Z2627⟩,⟨Z3352,(R Z7226 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7569 u85 85),(R u1 Z41 1)⟩,⟨Z1016,(R Z5003 u42 42),Z1016,Z1016⟩,⟨(R Z1630 u16 16),(R Z5760 u42 42),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2801 u120 120),(R (R (R Z6813 u47 47) u85 85) u111 111),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4114,Z7851,(R u8 Z310 8)⟩,⟨Z1147,(R Z5148 u42 42),Z1147,Z1147⟩,⟨(R u101 Z1896 101),Z5986,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2977 121),(R Z6960 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4362,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1354,Z5358,Z1354,Z1354⟩,⟨(R u101 Z2320 101),Z6258,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3262 u111 111),(R Z7103 u85 85),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4588,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1509,Z5500,Z1509,Z1509⟩,⟨Z2654,Z6690,Z2654,Z2654⟩,⟨Z3412,(R (R Z7286 u47 47) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7627 u85 85),(R u65 Z115 65)⟩,⟨Z1036,Z5057,Z1036,Z1036⟩,⟨Z1654,Z5788,Z1654,Z1654⟩,⟨(R Z2855 u120 120),Z6853,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z406,(R Z4176 u120 120),Z406,Z406⟩,⟨(R Z1197 u85 85),Z5176,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6052 u85 85),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u44 Z3069 44),Z6988,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z665,Z4412,Z665,Z665⟩,⟨(R u91 Z1387 91),(R Z5383 u42 42),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2525 121),(R (R Z6382 u47 47) u111 111),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3278,(R (R Z7140 u47 47) u111 111),Z3278,Z3278⟩⟩,⟨⟨Z908,Z4626,Z908,Z908⟩,⟨Z1527,(R Z5594 u120 120),Z1527,Z1527⟩,⟨Z2672,Z6720,Z2672,Z2672⟩,⟨Z3495,Z7332,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3825,Z7683,Z175⟩,⟨Z1100,Z5090,Z1100,Z1100⟩,⟨Z1812,(R (R Z5813 u42 42) u120 120),Z1812,Z1812⟩,⟨(R Z2885 u40 40),Z6892,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z488,Z4246,Z488,Z488⟩,⟨Z1219,Z5194,Z1219,Z1219⟩,⟨(R u121 Z2102 121),Z6100,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3137 121),Z7036,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4468,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1404 27),(R Z5422 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2580,(R (R (R Z6432 u47 47) u85 85) u111 111),Z2580,Z2580⟩,⟨Z3309,(R (R Z7183 u47 47) u111 111),Z3309,Z3309⟩⟩,⟨⟨Z928,Z4692,Z928,Z928⟩,⟨Z1545,(R Z5698 u120 120),Z1545,Z1545⟩,⟨(R Z2698 u120 120),Z6746,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3563,(R (R Z7391 u47 47) u111 111),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7489 u85 85),(R u1 Z6 1)⟩,⟨Z933,Z4704,Z933,Z933⟩,⟨Z1550,(R Z5713 u120 120),Z1550,Z1550⟩,⟨(R u37 Z2710 37),Z6752,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z183,Z3835,Z7701,Z183⟩,⟨Z1105,Z5104,Z1105,Z1105⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u121 Z2930 121),(R Z6904 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z499,Z4260,Z499,Z499⟩,⟨Z1229,Z5211,Z1229,Z1229⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z6124,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3149 121),Z7042,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4492,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1425 91),(R Z5439 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2590 u98 98),(R Z6441 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3315 u120 120),Z7206,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7536,(R u65 Z30 65)⟩,⟨Z985,Z4924,Z985,Z985⟩,⟨(R u91 Z1590 91),(R Z5748 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),(R Z6793 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3883,Z7793,(R Z272 u38 38)⟩,⟨Z1136,Z5131,Z1136,Z1136⟩,⟨(R u37 Z1880 37),(R Z5869 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2946,Z6931,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4316,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5324,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2232 44),Z6220,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R Z3209 u110 110),Z7083,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z806 80),Z4544,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1498 u85 85),(R Z5474 u42 42),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2642,Z6526,Z2642,Z2642⟩,⟨Z3373,(R (R Z7243 u47 47) u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R (R (R Z7583 u47 47) u85 85) u111 111),(R u65 Z62 65)⟩,⟨Z1025,(R Z5017 u120 120),Z1025,Z1025⟩,⟨Z1641,(R Z5775 u120 120),Z1641,Z1641⟩,⟨Z2806,(R (R Z6824 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R Z348 u72 72),Z4136,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1164,Z5155,Z1164,Z1164⟩,⟨(R u101 Z1902 101),Z6018,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2982 121),(R Z6969 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4376,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),Z5368,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z6280,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨Z3267,Z7109,Z3267,Z3267⟩⟩,⟨⟨(R u1 Z842 1),(R Z4600 u42 42),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1514,Z5510,Z1514,Z1514⟩,⟨Z2659,Z6700,Z2659,Z2659⟩,⟨Z3437,Z7292,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,(R (R Z7638 u47 47) u111 111),(R u65 Z126 65)⟩,⟨Z1041,Z5071,Z1041,Z1041⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R Z5794 u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42)⟩,⟨Z2863,(R (R Z6876 u47 47) u111 111),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1204 8),Z5182,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 Z2042 104),Z6068,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z3100,Z7006,Z3100,Z3100⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨(R u91 Z1392 91),Z5397,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u34 Z2547 34),Z6393,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3283,(R (R Z7163 u47 47) u111 111),Z3283,Z3283⟩⟩,⟨⟨Z914,Z4668,Z914,Z914⟩,⟨Z1533,Z5615,Z1533,Z1533⟩,⟨Z2681,Z6730,Z2681,Z2681⟩,⟨Z3515,(R (R Z7348 u47 47) u111 111),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3591,(R Z7497 u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨(R u27 Z941 27),(R Z4714 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1554 27),(R Z5719 u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2734 101),Z6761,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3859,(R (R Z7724 u47 47) u111 111),(R Z190 u72 72)⟩,⟨Z1109,(R Z5111 u120 120),Z1109,Z1109⟩,⟨(R u44 Z1826 44),(R Z5848 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2934 121),(R (R Z6912 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z504,Z4276,Z504,Z504⟩,⟨(R Z1249 u120 120),Z5224,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R Z6151 u47 47) u111 111),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u46 Z3172 46),Z7051,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z722 u110 110),Z4502,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1429 91),Z5452,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2594,(R Z6448 u85 85),Z2594,Z2594⟩,⟨Z3323,Z7214,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R Z7560 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z1002,Z4953,Z1002,Z1002⟩,⟨(R u91 Z1597 91),Z5752,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),Z6802,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z297 u72 72),Z4064,(R (R Z7843 u47 47) u111 111),(R Z297 u72 72)⟩,⟨Z1140,Z5136,Z1140,Z1140⟩,⟨(R u101 Z1889 101),Z5946,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2951 57),Z6950,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4336 u42 42),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,Z5333,Z1329,Z1329⟩,⟨(R u44 Z2242 44),Z6226,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3233,Z7092,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z813 80),(R Z4556 u42 42),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1502,(R Z5479 u42 42),Z1502,Z1502⟩,⟨Z2647,(R (R Z6674 u47 47) u111 111),Z2647,Z2647⟩,⟨Z3380,(R (R Z7260 u47 47) u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R (R (R Z7600 u47 47) u85 85) u111 111),(R u65 Z67 65)⟩,⟨Z1029,(R Z5023 u42 42),Z1029,Z1029⟩,⟨(R u80 Z1646 80),Z5780,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2824,(R (R Z6834 u47 47) u111 111),Z2824,Z2824⟩⟩,⟨⟨(R u8 Z354 8),Z4150,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1182,(R Z5159 u42 42),Z1182,Z1182⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6030,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6977 u47 47) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z639,Z4398,Z639,Z639⟩,⟨(R u91 Z1379 91),(R Z5373 u42 42),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6286,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨Z3271,Z7116,Z3271,Z3271⟩⟩,⟨⟨Z883,(R Z4610 u42 42),Z883,Z883⟩,⟨Z1518,(R Z5542 u42 42),Z1518,Z1518⟩,⟨Z2663,Z6712,Z2663,Z2663⟩,⟨Z3447,Z7318,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z7657,Z139⟩,⟨Z1066,(R Z5079 u42 42),Z1066,Z1066⟩,⟨Z1765,(R Z5800 u42 42),Z1765,Z1765⟩,⟨Z2870,Z6880,Z2870,Z2870⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨(R u8 Z1209 8),Z5186,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R Z6084 u47 47) u111 111),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨Z3105,(R (R Z7028 u47 47) u111 111),Z3105,Z3105⟩⟩,⟨⟨Z679,Z4446,Z679,Z679⟩,⟨(R u27 Z1396 27),Z5406,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u34 Z2558 34),(R Z6402 u85 85),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3294,Z7167,Z3294,Z3294⟩⟩,⟨⟨Z921,(R Z4678 u120 120),Z921,Z921⟩,⟨Z1537,(R Z5668 u120 120),Z1537,Z1537⟩,⟨Z2688,(R Z6735 u85 85),Z2688,Z2688⟩,⟨Z3522,(R (R Z7365 u47 47) u111 111),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,Z7501,(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4722,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1564 27),(R Z5724 u42 42),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2753,(R Z6766 u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3864,Z7729,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,Z5116,Z1113,Z1113⟩,⟨(R u44 (R u34 Z1833 34) 44),Z5852,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R u121 Z2938 121),Z6916,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z509,Z4294,Z509,Z509⟩,⟨(R (R Z1253 u72 72) u120 120),Z5276,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2217 u108 108) u111 111),Z6161,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z3180,Z7056,Z3180,Z3180⟩⟩,⟨⟨(R u80 Z752 80),(R Z4518 u42 42),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1455,Z5461,Z1455,Z1455⟩,⟨Z2621,(R (R Z6476 u47 47) u111 111),Z2621,Z2621⟩,⟨Z3337,(R Z7223 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7564,(R u1 Z38 1)⟩,⟨Z1012,(R Z4982 u42 42),Z1012,Z1012⟩,⟨(R Z1627 u16 16),(R (R Z5757 u42 42) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2796,(R Z6806 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z306 8),Z4098,(R (R Z7848 u47 47) u111 111),(R u8 Z306 8)⟩,⟨(R Z1144 u85 85),(R Z5144 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1893 101),Z5974,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2974 121),Z6957,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4356 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1347,Z5346,Z1347,Z1347⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6244 u85 85),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3258 u111 111),(R Z7096 u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u80 Z822 80),Z4580,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1506,(R Z5495 u120 120),Z1506,Z1506⟩,⟨Z2651,(R (R Z6682 u47 47) u111 111),Z2651,Z2651⟩,⟨Z3395,(R (R Z7283 u47 47) u111 111),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R (R (R Z7624 u47 47) u85 85) u111 111),(R u1 Z89 1)⟩,⟨Z1033,(R Z5027 u42 42),Z1033,Z1033⟩,⟨Z1650,(R Z5785 u120 120),Z1650,Z1650⟩,⟨Z2850,Z6838,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4166,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1194,(R Z5163 u42 42),Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z6046,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6981,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z645,(R Z4406 u120 120),Z645,Z645⟩,⟨(R u91 Z1383 91),Z5379,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2490 57),(R Z6352 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,Z7125,Z3275,Z3275⟩⟩,⟨⟨Z901,(R Z4618 u42 42),Z901,Z901⟩,⟨Z1524,Z5574,Z1524,Z1524⟩,⟨Z2667,Z6717,Z2667,Z2667⟩,⟨Z3488,(R Z7329 u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3817,(R (R Z7680 u47 47) u111 111),(R u8 Z159 8)⟩,⟨Z1097,Z5085,Z1097,Z1097⟩,⟨Z1799,(R Z5806 u42 42),Z1799,Z1799⟩,⟨Z2881,Z6885,Z2881,Z2881⟩⟩,⟨⟨(R Z483 u42 42),(R Z4240 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u8 Z1215 8),Z5190,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2093 121),Z6092,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3118 57),Z7032,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4460,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1400 27),(R Z5412 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2571,(R Z6414 u85 85),Z2571,Z2571⟩,⟨Z3302,Z7176,Z3302,Z3302⟩⟩,⟨⟨Z925,Z4686,Z925,Z925⟩,⟨Z1541,(R Z5678 u42 42),Z1541,Z1541⟩,⟨(R Z2695 u120 120),(R (R Z6743 u47 47) u111 111),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3539,(R (R Z7388 u47 47) u111 111),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z7517 u47 47) u111 111),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z6775,Z2764,Z2764⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3875,(R (R Z7789 u47 47) u111 111),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,Z5125,Z1132,Z1132⟩,⟨Z1854,(R Z5858 u120 120),Z1854,Z1854⟩,⟨(R u121 Z2942 121),Z6923,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4302,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5320,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2228 44),Z6190,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z3202,Z7064,Z3202,Z3202⟩⟩,⟨⟨Z761,Z4536,Z761,Z761⟩,⟨Z1483,(R Z5469 u120 120),Z1483,Z1483⟩,⟨Z2630,(R (R Z6516 u47 47) u111 111),Z2630,Z2630⟩,⟨Z3353,(R (R Z7233 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3651,(R (R (R Z7573 u47 47) u85 85) u111 111),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1018,Z5006,Z1018,Z1018⟩,⟨(R Z1631 u16 16),(R Z5764 u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2802 u120 120),(R Z6814 u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z326,Z4116,Z326,Z326⟩,⟨Z1148,Z5151,Z1148,Z1148⟩,⟨(R u101 Z1897 101),(R (R Z6010 u47 47) u111 111),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2978 121),(R Z6962 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4364,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1355,(R Z5359 u120 120),Z1355,Z1355⟩,⟨(R u101 Z2322 101),Z6260,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3263 u111 111),(R Z7104 u85 85),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4592 u42 42),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1510,(R Z5503 u120 120),Z1510,Z1510⟩,⟨Z2655,Z6693,Z2655,Z2655⟩,⟨Z3413,Z7287,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7628 u85 85),(R u65 Z116 65)⟩,⟨Z1037,Z5058,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5789 u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2856 u120 120),Z6854,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1198 u85 85),Z5177,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6056,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3074,Z6989,Z3074,Z3074⟩⟩,⟨⟨Z666,Z4414,Z666,Z666⟩,⟨(R u91 Z1388 91),(R Z5384 u42 42),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2529 121),(R (R Z6384 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3279,Z7141,Z3279,Z3279⟩⟩,⟨⟨Z909,Z4644,Z909,Z909⟩,⟨Z1528,Z5596,Z1528,Z1528⟩,⟨Z2673,Z6722,Z2673,Z2673⟩,⟨Z3508,(R (R Z7338 u47 47) u111 111),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z176,Z3828,Z7684,Z176⟩,⟨Z1101,Z5091,Z1101,Z1101⟩,⟨Z1813,(R Z5814 u42 42),Z1813,Z1813⟩,⟨(R u57 Z2915 57),(R (R Z6896 u47 47) u111 111),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z489,Z4248,Z489,Z489⟩,⟨(R u8 Z1220 8),Z5195,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2106 121),Z6104,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3138 121),Z7037,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4470,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1421 91),Z5424,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2582,(R Z6434 u85 85),Z2582,Z2582⟩,⟨(R Z3311 u120 120),Z7185,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z929,(R Z4694 u120 120),Z929,Z929⟩,⟨Z1546,Z5699,Z1546,Z1546⟩,⟨(R Z2699 u120 120),Z6747,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3564,Z7392,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7490 u85 85),(R u1 Z9 1)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨Z1551,Z5714,Z1551,Z1551⟩,⟨(R u37 Z2716 37),Z6753,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z187,Z3837,Z7702,Z187⟩,⟨Z1106,(R Z5106 u42 42),Z1106,Z1106⟩,⟨(R u44 (R u34 Z1820 34) 44),(R Z5839 u120 120),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u121 Z2931 121),Z6905,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z500,Z4264,Z500,Z500⟩,⟨Z1232,(R Z5213 u42 42),Z1232,Z1232⟩,⟨(R (R Z2166 u108 108) u110 110),Z6126,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z3150 121),(R (R Z7048 u47 47) u111 111),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4496,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1426 91),Z5441,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2591 u98 98),(R Z6442 u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3316 u120 120),(R (R Z7210 u47 47) u111 111),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7557 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z989,Z4925,Z989,Z989⟩,⟨(R u91 Z1591 91),(R Z5749 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z6794,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3884,Z7794,(R Z294 u72 72)⟩,⟨Z1137,Z5133,Z1137,Z1137⟩,⟨(R u37 Z1881 37),(R Z5870 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2947 57),(R Z6946 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5325,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),Z6222,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3210 u110 110),Z7084,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u80 Z807 80),Z4546,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1499 u85 85),(R Z5475 u42 42),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2644,Z6528,Z2644,Z2644⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7584 u85 85),(R u65 Z63 65)⟩,⟨Z1026,Z5020,Z1026,Z1026⟩,⟨(R u80 Z1642 80),Z5776,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2811,Z6826,Z2811,Z2811⟩⟩,⟨⟨(R Z349 u72 72),Z4138,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1173,Z5156,Z1173,Z1173⟩,⟨(R u101 Z1903 101),Z6021,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2998,(R Z6970 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨(R u27 Z1364 27),(R Z5369 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6282,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨Z3268,(R (R Z7113 u47 47) u111 111),Z3268,Z3268⟩⟩,⟨⟨(R u65 Z859 65),(R Z4604 u42 42),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1515,(R Z5512 u42 42),Z1515,Z1515⟩,⟨Z2660,Z6701,Z2660,Z2660⟩,⟨Z3441,(R Z7307 u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3786,Z7640,(R u65 Z127 65)⟩,⟨Z1044,Z5074,Z1044,Z1044⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z5796 u42 42),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2864,(R (R Z6877 u47 47) u111 111),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z443 65),Z4200,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,(R Z5183 u120 120),Z1206,Z1206⟩,⟨(R u104 Z2048 104),(R (R Z6081 u47 47) u111 111),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R Z3101 u108 108),Z7007,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z676,Z4428,Z676,Z676⟩,⟨(R u91 Z1393 91),Z5403,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u34 Z2553 34),Z6394,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3284,(R (R Z7164 u47 47) u111 111),Z3284,Z3284⟩⟩,⟨⟨Z916,Z4672,Z916,Z916⟩,⟨Z1534,Z5616,Z1534,Z1534⟩,⟨Z2682,Z6731,Z2682,Z2682⟩,⟨Z3517,Z7349,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z7498 u85 85),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4716 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1558 27),(R (R Z5721 u42 42) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2738 101),Z6762,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3860,(R (R Z7725 u47 47) u111 111),(R Z192 u72 72)⟩,⟨Z1110,Z5112,Z1110,Z1110⟩,⟨(R u44 Z1827 44),(R Z5849 u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2935 121),Z6913,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z506,(R Z4280 u42 42),Z506,Z506⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5231 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2170,(R (R Z6152 u47 47) u111 111),Z2170,Z2170⟩,⟨Z3173,Z7052,Z3173,Z3173⟩⟩,⟨⟨Z724,Z4504,Z724,Z724⟩,⟨(R u91 Z1430 91),Z5454,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2597,Z6458,Z2597,Z2597⟩,⟨Z3325,(R Z7216 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7561,Z35⟩,⟨Z1005,(R Z4957 u42 42),Z1005,Z1005⟩,⟨(R u91 Z1598 91),(R Z5753 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2784,Z6803,Z2784,Z2784⟩⟩,⟨⟨Z298,Z4068,(R (R Z7844 u47 47) u111 111),Z298⟩,⟨Z1141,Z5137,Z1141,Z1141⟩,⟨(R u101 Z1890 101),Z5954,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2953 57),(R (R Z6954 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,Z4344,Z560,Z560⟩,⟨Z1330,Z5334,Z1330,Z1330⟩,⟨(R u44 Z2243 44),Z6230,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3239,Z7093,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z815 80),Z4568,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1503,(R Z5480 u42 42),Z1503,Z1503⟩,⟨Z2648,(R (R Z6676 u47 47) u111 111),Z2648,Z2648⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R Z7602 u85 85),(R u65 Z69 65)⟩,⟨Z1030,(R Z5024 u42 42),Z1030,Z1030⟩,⟨Z1647,Z5782,Z1647,Z1647⟩,⟨Z2829,Z6835,Z2829,Z2829⟩⟩,⟨⟨(R u8 Z356 8),Z4152,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1183,(R Z5160 u42 42),Z1183,Z1183⟩,⟨(R u101 Z1941 101),Z6034,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6978,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z640,Z4400,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5376,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,Z6288,Z2435,Z2435⟩,⟨Z3272,Z7119,Z3272,Z3272⟩⟩,⟨⟨Z894,(R Z4612 u42 42),Z894,Z894⟩,⟨Z1519,(R Z5547 u120 120),Z1519,Z1519⟩,⟨Z2664,Z6713,Z2664,Z2664⟩,⟨Z3449,Z7319,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7658,Z141⟩,⟨Z1067,Z5082,Z1067,Z1067⟩,⟨(R Z1786 u33 33),(R (R Z5803 u42 42) u120 120),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2872,Z6881,Z2872,Z2872⟩⟩,⟨⟨Z471,Z4230,Z471,Z471⟩,⟨Z1210,(R Z5187 u120 120),Z1210,Z1210⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z6086,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u57 Z3106 57),(R (R Z7029 u47 47) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4448,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1397 27),Z5407,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u34 Z2560 34),(R Z6404 u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3296,Z7168,Z3296,Z3296⟩⟩,⟨⟨Z922,(R Z4680 u120 120),Z922,Z922⟩,⟨Z1538,Z5670,Z1538,Z1538⟩,⟨Z2689,Z6736,Z2689,Z2689⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R (R Z7507 u47 47) u111 111),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4724,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1565 27),Z5731,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2758,Z6767,Z2758,Z2758⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,Z7730,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z5117,Z1114,Z1114⟩,⟨(R u34 Z1834 34),(R Z5853 u120 120),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u121 Z2939 121),Z6918,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z510,Z4296,Z510,Z510⟩,⟨Z1254,(R Z5283 u42 42),Z1254,Z1254⟩,⟨(R (R Z2219 u108 108) u111 111),Z6170,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3188,Z7057,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z753 80),(R Z4520 u42 42),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1469,Z5462,Z1469,Z1469⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,⟨Z3339,(R Z7224 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3644,Z7566,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1014,Z4985,Z1014,Z1014⟩,⟨Z1628,(R Z5758 u42 42),Z1628,Z1628⟩,⟨Z2797,(R Z6807 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z308 8),(R Z4108 u120 120),Z7849,(R u8 Z308 8)⟩,⟨(R Z1145 u85 85),Z5146,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1894 101),(R Z5978 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2975 121),Z6958,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4358,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1350,(R Z5348 u120 120),Z1350,Z1350⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6250,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3259,(R Z7098 u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4584,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1507,Z5496,Z1507,Z1507⟩,⟨Z2652,(R (R Z6686 u47 47) u111 111),Z2652,Z2652⟩,⟨Z3397,(R (R Z7284 u47 47) u111 111),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R (R (R Z7625 u47 47) u85 85) u111 111),(R u1 Z92 1)⟩,⟨Z1034,(R Z5032 u120 120),Z1034,Z1034⟩,⟨(R u80 Z1651 80),Z5786,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2853 u120 120),(R (R Z6851 u47 47) u111 111),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4168,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1195 u85 85),(R Z5164 u42 42),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1974 37),Z6048,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6983,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,(R Z4408 u120 120),Z647,Z647⟩,⟨(R u91 Z1384 91),Z5381,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2516 121),Z6358,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,Z7126,Z3276,Z3276⟩⟩,⟨⟨Z904,(R Z4620 u42 42),Z904,Z904⟩,⟨Z1525,Z5587,Z1525,Z1525⟩,⟨Z2670,(R Z6718 u85 85),Z2670,Z2670⟩,⟨Z3491,(R Z7330 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3823,(R (R Z7681 u47 47) u111 111),(R u8 Z160 8)⟩,⟨Z1098,Z5086,Z1098,Z1098⟩,⟨Z1801,(R (R Z5811 u42 42) u120 120),Z1801,Z1801⟩,⟨(R Z2883 u40 40),Z6889,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z484 u42 42),Z4242,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u8 Z1217 8),Z5191,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u121 Z2096 121),Z6093,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3132 121),Z7033,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4462,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1401 27),(R Z5413 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2574,(R Z6416 u85 85),Z2574,Z2574⟩,⟨Z3303,Z7177,Z3303,Z3303⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨Z1543,(R Z5694 u120 120),Z1543,Z1543⟩,⟨(R Z2696 u120 120),Z6744,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3543,(R (R Z7389 u47 47) u111 111),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7518,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4905,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1584 91),Z5737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,Z6776,Z2766,Z2766⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3879,(R (R Z7790 u47 47) u111 111),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1133,Z5127,Z1133,Z1133⟩,⟨(R u104 Z1863 104),(R Z5859 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2943 121),(R (R Z6927 u47 47) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4304,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5321,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),(R (R Z6214 u47 47) u111 111),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3205 u110 110),Z7066,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z764,(R Z4538 u120 120),Z764,Z764⟩,⟨(R Z1494 u85 85),Z5470,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2632,Z6518,Z2632,Z2632⟩,⟨Z3357,Z7234,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7574 u85 85),(R u1 Z43 1)⟩,⟨Z1019,(R Z5008 u120 120),Z1019,Z1019⟩,⟨(R Z1632 u16 16),Z5767,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2803 u120 120),(R Z6815 u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z343,Z4120,Z343,Z343⟩,⟨Z1151,Z5152,Z1151,Z1151⟩,⟨(R u101 Z1898 101),(R (R Z6012 u47 47) u111 111),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z6966 u47 47) u85 85) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4366,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1356,Z5361,Z1356,Z1356⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z6274 u47 47) u111 111),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3264,(R Z7105 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z4594 u42 42),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1511,(R Z5504 u120 120),Z1511,Z1511⟩,⟨Z2656,Z6694,Z2656,Z2656⟩,⟨Z3415,Z7288,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R Z7629 u85 85),(R u65 Z117 65)⟩,⟨Z1038,Z5066,Z1038,Z1038⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5790 u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2857 u120 120),Z6855,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1199,Z5178,Z1199,Z1199⟩,⟨(R u101 Z1996 101),Z6058,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3089,Z6991,Z3089,Z3089⟩⟩,⟨⟨Z668,Z4416,Z668,Z668⟩,⟨(R u91 Z1389 91),(R (R Z5386 u42 42) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2532 121),Z6388,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3280,Z7142,Z3280,Z3280⟩⟩,⟨⟨Z910,Z4652,Z910,Z910⟩,⟨Z1530,Z5602,Z1530,Z1530⟩,⟨Z2675,(R (R Z6726 u47 47) u111 111),Z2675,Z2675⟩,⟨Z3509,Z7339,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z177,Z3829,Z7685,Z177⟩,⟨Z1102,(R Z5093 u42 42),Z1102,Z1102⟩,⟨Z1814,(R Z5815 u42 42),Z1814,Z1814⟩,⟨(R u57 Z2916 57),Z6900,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z492,Z4250,Z492,Z492⟩,⟨(R u8 Z1221 8),Z5197,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2109 121),Z6114,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3142 121),Z7039,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4472,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1422 91),Z5431,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2585,(R Z6436 u85 85),Z2585,Z2585⟩,⟨(R Z3312 u120 120),Z7186,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z930,(R Z4696 u120 120),Z930,Z930⟩,⟨Z1547,(R Z5702 u120 120),Z1547,Z1547⟩,⟨Z2700,Z6748,Z2700,Z2700⟩,⟨Z3566,Z7393,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35098 ok35098)
