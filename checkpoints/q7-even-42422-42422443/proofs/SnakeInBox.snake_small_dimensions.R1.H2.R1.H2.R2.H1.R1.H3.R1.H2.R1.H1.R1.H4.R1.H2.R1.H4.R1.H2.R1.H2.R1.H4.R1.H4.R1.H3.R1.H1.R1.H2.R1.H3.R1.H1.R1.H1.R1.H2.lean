import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012668542779456) (lf 8781713150650979549278) (lf 57349)) (node (lf 12148088997) (lf 8265006128515753967656) (lf 12148088997) (lf 12148088997)) (node (lf 1925259) (lf 999873890375827464) (lf 1925259) (lf 1925259)) (node (lf 974951) (lf 720660608143589402) (lf 974951) (lf 974951))) (node (node (lf 7379454313395251101828) (lf 864793392700719162) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877964951692) (lf 8265105220901695832128) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16846135515) (lf 8191093036038052151308) (lf 16846135515) (lf 16846135515)) (node (lf 70927023841377) (lf 8781496943784004911136) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 16576544782) (lf 1564823) (lf 1564823)) (node (lf 70925010214945) (lf 1071938082556772366) (lf 70925010214945) (lf 70925010214945)) (node (lf 3326223) (lf 129753378816036) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798358) (lf 1117019159478976540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 1062970470351863900) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735783) (lf 1062971565098647566) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277151) (lf 1062952873400860732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 1116976280136253464) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 8486529186987256873000) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 140746616209416) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 792718202181648410) (lf 17114833147) (lf 17114833147))) (node (node (lf 97316510998665) (lf 1135039057157390448) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622121) (lf 8265105231896812109908) (lf 35737416622121) (lf 35737416622121)) (node (lf 138553499295962) (lf 9445525676248111906828) (lf 138553499295962) (lf 138553499295962)) (node (lf 70926620958785) (lf 9445723845626832846880) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 720660063086346376) (lf 954849988058529820) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 1062947928685772826) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 1062937480237678606) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 8781541985277836836906) (lf 3277089) (lf 3277089))) (node (node (lf 18144022470681) (lf 6862999530218191224862) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567473) (lf 9126920200) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856716849) (lf 8117288049742616723476) (lf 62129856716849) (lf 62129856716849)) (node (lf 3342703) (lf 1062958370959065158) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1220741) (lf 139647641436188) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364884) (lf 666609716033650700) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224768237) (lf 1062934181703188506) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 9372063014101892137072) (lf 483379) (lf 483379)) (node (lf 123710025097375) (lf 9395896332) (lf 123710025097375) (lf 123710025097375)) (node (lf 141303956250849) (lf 8707628904894762926116) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 981886983952621706) (lf 810743593928343580) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7010609527555859234970) (lf 98417699848234) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 93464394285070) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 9445732858323645743146) (lf 3326257) (lf 3326257))) (node (node (lf 123705863954577) (lf 8412724190796216795166) (lf 123705863954577) (lf 123705863954577)) (node (lf 15369674885) (lf 8117261021547782684680) (lf 15369674885) (lf 15369674885)) (node (lf 2056437) (lf 8707628896098669903892) (lf 2056437) (lf 2056437)) (node (lf 3408255) (lf 1071977664975962192) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061028098481635332) (lf 1116985076229275688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12684976269) (lf 9298239976024551850036) (lf 12684976269) (lf 12684976269)) (node (lf 53332287348809) (lf 9445426597056309575692) (lf 53332287348809) (lf 53332287348809)) (node (lf 70927023726687) (lf 738678305187987488) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 954862087250813074) (lf 7822230218754297856024) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 1112473779751305228) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690051105) (lf 129751768203276) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 990882084149657636) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 1035930175722176540) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658630518499585720348) (lf 1062952878165819452) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1941613) (lf 108857557303310) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 990888681219489840) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 8855220874082240544808) (lf 11476967587) (lf 11476967587)) (node (lf 963883583378350214) (lf 93467615510536) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121131061) (lf 999880487445594132) (lf 8121131061) (lf 8121131061)) (node (lf 139647641542782) (lf 14898937944) (lf 139647641542782) (lf 139647641542782))))) (node (node (node (node (lf 286727) (lf 1117024658312331376) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 7896107275837910876200) (lf 125905424130181) (lf 125905424130181)) (node (lf 663565) (lf 1152996279988125704) (lf 663565) (lf 663565)) (node (lf 2023655) (lf 6493992588950267789338) (lf 2023655) (lf 2023655))) (node (node (lf 1155211) (lf 1080969473349779520) (lf 1155211) (lf 1155211)) (node (lf 34637904994319) (lf 9150593972437638709312) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967070875) (lf 6936741460621285212172) (lf 14967070875) (lf 14967070875)) (node (lf 70927023808577) (lf 9445624766435030515744) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 31337759285257) (lf 9150593950447406153752) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023575) (lf 806241100255068180) (lf 2023575) (lf 2023575)) (node (lf 141302345474209) (lf 792718200033984526) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408153) (lf 7305703380186586021930) (lf 3408153) (lf 3408153))) (node (node (lf 122606352326811) (lf 1135043453861691420) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 16577822828) (lf 12953575599) (lf 12953575599)) (node (lf 140203773452463) (lf 17180917774) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375461) (lf 122058407919676) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 95667175669788) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 9298239969427482083368) (lf 26940786663433) (lf 26940786663433)) (node (lf 981902380739747986) (lf 891789696731037708) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 17114816747) (lf 96767358402586) (lf 17114816747) (lf 17114816747))) (node (node (lf 96766755176584) (lf 1144052853481914492) (lf 96766755176584) (lf 96766755176584)) (node (lf 1369129474381430824) (lf 8855446079352376918102) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 69825498701911) (lf 8707709956493916209164) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002337) (lf 129753110380576) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 828750302635262088) (lf 1116979577059786780) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416524441) (lf 806241101060374560) (lf 12416524441) (lf 12416524441)) (node (lf 1603345246266892386) (lf 891802890870751246) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3227941) (lf 11409162282) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293663) (lf 8486313008707584557086) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 6272559592575707807752) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926083956785) (lf 6936714443421567451156) (lf 70926083956785) (lf 70926083956785)) (node (lf 3408249) (lf 129755660517446) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1543577607) (lf 963857191340261406) (lf 1543577607) (lf 1543577607)) (node (lf 163831125205026) (lf 9298239972726016966702) (lf 163831125205026) (lf 163831125205026)) (node (lf 103367511405016791359471638) (lf 8707529812508821061644) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304224719069) (lf 10335485978) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83417800140907063963435012) (lf 8486213926217247342616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 806241099449761800) (lf 1466531) (lf 1466531)) (node (lf 140202699612319) (lf 9395961868) (lf 140202699612319) (lf 140202699612319)) (node (lf 9482770506747171700960) (lf 792723700276658212) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 18143888236557) (lf 1080959575597105180) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 846775148047990832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407143297191) (lf 1062942977795899406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359031) (lf 8781713122063677227050) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454617) (lf 9298167906335885885470) (lf 123708011454617) (lf 123708011454617)) (node (lf 125358554284164) (lf 8707583853505326350344) (lf 125358554284164) (lf 125358554284164)) (node (lf 2056439) (lf 8117360107336654782484) (lf 2056439) (lf 2056439)) (node (lf 9664815132) (lf 1071978764487606352) (lf 9664815132) (lf 9664815132)))) (node (node (node (lf 9740205152083657170950) (lf 1008901983707070510) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879620749) (lf 8412724206189379584058) (lf 11879620749) (lf 11879620749)) (node (lf 48934106505241) (lf 6936696424625011425292) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358887615) (lf 8707601881097975398432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080579607) (lf 7084387477402337886232) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 806241099718197260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329681) (lf 693635708220506126) (lf 70925010329681) (lf 70925010329681)) (node (lf 3260681) (lf 1071946878650286116) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 1080969471201902620) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107381) (lf 135804584968272) (lf 12685107381) (lf 12685107381)) (node (lf 16980484331) (lf 5906235406) (lf 16980484331) (lf 16980484331)) (node (lf 3178833) (lf 120958090969136) (lf 3178833) (lf 3178833))) (node (node (lf 8338730055520019054755) (lf 7084360464600666636328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 792708306576998408) (lf 1646665) (lf 1646665)) (node (lf 16980582645) (lf 9932832788) (lf 16980582645) (lf 16980582645)) (node (lf 136348770959388) (lf 15972810840) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 1138821) (lf 1144052853146370172) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 9150539916047970631720) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972615) (lf 1152996279988191240) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466033208) (lf 8707601877799440515098) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 147336437276676) (lf 1008923973939626070) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458762415) (lf 9298239982621621616704) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810525) (lf 93467883945996) (lf 1810525) (lf 1810525)) (node (lf 70926889590897) (lf 1062937480238071840) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88520954929301) (lf 9150620972045170425880) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 1112518860265586708) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668512) (lf 10334978062) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277083) (lf 96768432144426) (lf 3277083) (lf 3277083))) (node (node (lf 122608365592731) (lf 6862945487022662680606) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 8707493781512778776584) (lf 12819325087) (lf 12819325087)) (node (lf 9372026984762365821102) (lf 6936669407425293664276) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3457383) (lf 108857557385286) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 109960827043868) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 8486313017503677579310) (lf 97318121808009) (lf 97318121808009)) (node (lf 12544308438262711230484) (lf 999876089398542348) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16846119099) (lf 103364428267546) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 810731499300290584) (lf 1204243) (lf 1204243)) (node (lf 11879702673) (lf 9298240000213807661152) (lf 11879702673) (lf 11879702673)) (node (lf 1576329145255452758) (lf 8117459182130410602508) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304358904001) (lf 9445804910420125663264) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1270031589472165906) (lf 837761893560287260) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 34638710399019) (lf 806237802793877540) (lf 34638710399019) (lf 34638710399019)) (node (lf 15906676963) (lf 999889283538255886) (lf 15906676963) (lf 15906676963)) (node (lf 3244331) (lf 999892582073565226) (lf 3244331) (lf 3244331))) (node (node (lf 10625612834976808796184) (lf 8412553054010376405022) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197630113) (lf 8191020976244990836744) (lf 141300197630113) (lf 141300197630113)) (node (lf 140753663541484) (lf 8191093040436098662420) (lf 140753663541484) (lf 140753663541484)) (node (lf 3187075) (lf 122052099637328) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 1134993977180651550) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 8855274923874838855732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951382) (lf 6493947545257412608012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527069) (lf 8707854079378573721626) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371454885892) (lf 6862945483724127797272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 12013600776) (lf 31339638464533) (lf 31339638464533)) (node (lf 9371954918371161194654) (lf 120955675049996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9482770504547611443392) (lf 8707655926492527198244) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 33537051025429) (lf 963869282075574300) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311931) (lf 990890336124108848) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726115) (lf 96762929217550) (lf 15906726115) (lf 15906726115)) (node (lf 3522871) (lf 108863462883376) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453079192) (lf 9298194927933650157598) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1468229558448218118) (lf 738665111048454152) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2056403) (lf 103364025614356) (lf 2056403) (lf 2056403)) (node (lf 98965711314996) (lf 17180917840) (lf 98965711314996) (lf 98965711314996)))) (node (node (node (lf 110511187370119) (lf 1116988374764159022) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250893) (lf 8486529196882861523002) (lf 15906250893) (lf 15906250893)) (node (lf 66526426865689) (lf 8191075021639542636556) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445881521099734106334) (lf 8707628902695739670560) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10268893319) (lf 8486340027006813945880) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 1112511163147206668) (lf 1564857) (lf 1564857)) (node (lf 70925010313305) (lf 846758097832804366) (lf 70925010313305) (lf 70925010313305)) (node (lf 3195149) (lf 1062939679261392932) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736230924) (lf 1026938369496236060) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472885) (lf 130853897093200) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980484325) (lf 129749620490254) (lf 16980484325) (lf 16980484325)) (node (lf 3293521) (lf 8707863098672456384560) (lf 3293521) (lf 3293521))) (node (node (lf 10773348927599102173218) (lf 8855247895680004816936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933703852041) (lf 8707655911099364409352) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980549861) (lf 8707854076080038838292) (lf 16980549861) (lf 16980549861)) (node (lf 1116979578335592478) (lf 8707863122861712195676) (lf 1116979578335592478) (lf 1116979578335592478))))) (node (node (node (node (lf 1204359) (lf 864774701003046936) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 8855446054063609479208) (lf 11342766243) (lf 11342766243)) (node (lf 1513271053890756680) (lf 8707863076682223829000) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 136905708437688) (lf 8117333089037425393690) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 148437156880390) (lf 1117015862554853472) (lf 148437156880390) (lf 148437156880390)) (node (lf 1071953480082866342) (lf 9372081002112122585152) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 139103053766869) (lf 792710505600253964) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889525313) (lf 1062937480238137376) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 101715631349909) (lf 783713199668314140) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 98416626106394) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 765699900402040846) (lf 15504023779) (lf 15504023779)) (node (lf 3490079) (lf 103365502009386) (lf 3490079) (lf 3490079))) (node (node (lf 999903581619609754) (lf 9150341752166807830558) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 792708304429236232) (lf 17114325151) (lf 17114325151)) (node (lf 62129856946257) (lf 8781343814799604269076) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244397) (lf 1062958370958999622) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122437) (lf 125353990062108) (lf 1122437) (lf 1122437)) (node (lf 828759099802173604) (lf 8855301942174068244526) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443482325) (lf 5682263784414951669772) (lf 16443482325) (lf 16443482325)) (node (lf 70926889492541) (lf 84668301574170) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161191059) (lf 1080947480969052184) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 9372081019704308629600) (lf 16174686353) (lf 16174686353)) (node (lf 140202833862875) (lf 9445624755439914237964) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224751809) (lf 765702102512386084) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 120407194820755) (lf 1035920280117379100) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 12013830180) (lf 105016045559963) (lf 105016045559963)) (node (lf 134706081079461) (lf 792726996127137806) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211569) (lf 8707854088174666743850) (lf 3211569) (lf 3211569))) (node (node (lf 88521357598865) (lf 7822284265248361283614) (lf 88521357598865) (lf 88521357598865)) (node (lf 9445602264933327044768) (lf 6051225685288554807304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140753663525040) (lf 765693305882492948) (lf 140753663525040) (lf 140753663525040)) (node (lf 3416479) (lf 140746079010896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 864783497096069160) (lf 13356032135) (lf 13356032135)) (node (lf 15906250923) (lf 8855446060660679245876) (lf 15906250923) (lf 15906250923)) (node (lf 53332287348821) (lf 8191048000041778364428) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131196) (lf 130852219371546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117108257235077) (lf 6641611576436974796824) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568007182266614972436) (lf 98415686041612) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1843297) (lf 122055186694156) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569883) (lf 1116991671687872540) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 1062947930162167856) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846282987) (lf 891816085010481166) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 990888681219424304) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 6641611585233067819048) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497927) (lf 765686708812726280) (lf 118210990497927) (lf 118210990497927)) (node (lf 1728691) (lf 8707754996888236507156) (lf 1728691) (lf 1728691)) (node (lf 123154967126112) (lf 999920069864292440) (lf 123154967126112) (lf 123154967126112)))) (node (node (node (lf 110512261177481) (lf 1080962876280012852) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906349197) (lf 9298239979323086733370) (lf 15906349197) (lf 15906349197)) (node (lf 66526426767385) (lf 6936714439023520940044) (lf 66526426767385) (lf 66526426767385)) (node (lf 9408965512754617893054) (lf 8781442900588476366880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546503) (lf 9150485864056349065240) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 1112518859728715788) (lf 1564851) (lf 1564851)) (node (lf 70925010313249) (lf 990873288056143886) (lf 70925010313249) (lf 70925010313249)) (node (lf 3211535) (lf 8781641061171104284708) (lf 3211535) (lf 3211535))) (node (node (lf 52229017165839) (lf 1117015860944044060) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 129749620555827) (lf 1564735) (lf 1564735)) (node (lf 1648379043718676526) (lf 14764703758) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3539287) (lf 8781713125362212110384) (lf 3539287) (lf 3539287))) (node (node (lf 11342749859) (lf 8486340035802906968104) (lf 11342749859) (lf 11342749859)) (node (lf 1925327) (lf 891787498379329544) (lf 1925327) (lf 1925327)) (node (lf 16443547829) (lf 129752305074196) (lf 16443547829) (lf 16443547829)) (node (lf 1080959577409585198) (lf 140752253354076) (lf 1080959577409585198) (lf 1080959577409585198)))))) (node (node (node (node (node (lf 155653) (lf 1144019867797536832) (lf 130857722298476) (lf 155653)) (node (lf 11342749829) (lf 8855301938875533361192) (lf 11342749829) (lf 11342749829)) (node (lf 128657491869834) (lf 9127460872) (lf 128657491869834) (lf 128657491869834)) (node (lf 974935) (lf 8117288053041151606810) (lf 974935) (lf 974935))) (node (node (lf 7379454317793297612932) (lf 1008908580776837178) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9150548936441364922432) (lf 1433647) (lf 1433647)) (node (lf 14832853147) (lf 90169349013516) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841345) (lf 891800692518862880) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 13745439023113) (lf 9150548914451132366872) (lf 13745439023113) (lf 13745439023113)) (node (lf 2023615) (lf 1466382) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 1153002877057400846) (lf 141302345490653) (lf 141302345490653)) (node (lf 3178773) (lf 130852890460196) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614550765582) (lf 1135033558256893980) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 14899634270) (lf 4228243487) (lf 4228243487)) (node (lf 132507192058031) (lf 1071978764487606286) (lf 132507192058031) (lf 132507192058031)) (node (lf 3318163) (lf 12617187388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 729663413244969092) (lf 1143997877900525592) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15503515811) (lf 9298185926231953539112) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 8781713103371979554824) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 792718202718519322) (lf 16980599019) (lf 16980599019))) (node (node (lf 97317584773261) (lf 1144046256412147824) (lf 97317584773261) (lf 97317584773261)) (node (lf 62125695688745) (lf 9150548947436481200212) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553297944788) (lf 7305757406889440149516) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926084087873) (lf 122056528871456) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 828750302635278484) (lf 1008893184392282140) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 1112518860668239898) (lf 12953526441) (lf 12953526441)) (node (lf 15772442787) (lf 1071944679626637326) (lf 15772442787) (lf 15772442787)) (node (lf 3326241) (lf 93464394596394) (lf 3326241) (lf 3326241))) (node (node (lf 35736342749213) (lf 7379508364282998194206) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567457) (lf 1062924286097997832) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084186193) (lf 8707583860102396117012) (lf 70926084186193) (lf 70926084186193)) (node (lf 3482023) (lf 120959567364166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 810734804009386014) (lf 1351813) (lf 1351813)) (node (lf 1342104577880973346) (lf 8486529190285791756334) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1761367) (lf 666609716570521612) (lf 1761367) (lf 1761367)) (node (lf 141304224768221) (lf 1071941381092147226) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 29138736029715) (lf 7895918115857467949080) (lf 29138736029715) (lf 29138736029715)) (node (lf 417827) (lf 9372081028500401651824) (lf 417827) (lf 417827)) (node (lf 140202833862815) (lf 1062926485121794060) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956250817) (lf 8781415881189735350308) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 981886983751221386) (lf 837765192095219740) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 12013879338) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13208400242012121219110) (lf 990885382684229646) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375413) (lf 129753781469226) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454623) (lf 8486511167091189219358) (lf 123708011454623) (lf 123708011454623)) (node (lf 15302557896) (lf 84671522357256) (lf 15302557896) (lf 15302557896)) (node (lf 2007267) (lf 8781415872393642328084) (lf 2007267) (lf 2007267)) (node (lf 3277185) (lf 1153042459476590672) (lf 3277185) (lf 3277185)))) (node (node (node (lf 9740205143286557491204) (lf 1134999474738790440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906349227) (lf 8265006138411358617658) (lf 15906349227) (lf 15906349227)) (node (lf 66526963769431) (lf 6051252709085342334988) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138711704186634747966) (lf 738678305724858400) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 806234502648332300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690018385) (lf 130851279847436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 999889283538616356) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 1135009369000722460) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 1062958375723958342) (lf 106115557187765) (lf 106115557187765)) (node (lf 1639378441600868452) (lf 13288128526) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 11811881008) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 9150368779262130241576) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 8707628889501600137224) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8389566517) (lf 9932767252) (lf 8389566517) (lf 8389566517)) (node (lf 98965375057948) (lf 1062971565098647640) (lf 98965375057948) (lf 98965375057948))))) (node (node (node (node (lf 286739) (lf 1135039056821846128) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 8855337967672552390696) (lf 12148056197) (lf 12148056197)) (node (lf 893021) (lf 9127526408) (lf 893021) (lf 893021)) (node (lf 2023639) (lf 738675006653104154) (lf 2023639) (lf 2023639))) (node (node (lf 1269899) (lf 1116998270368809024) (lf 1269899) (lf 1269899)) (node (lf 61026184060943) (lf 9298167925027583557696) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569883) (lf 765688907835981836) (lf 14698569883) (lf 14698569883)) (node (lf 70927023743073) (lf 990879885126402080) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 48929945329673) (lf 8486529178191163850776) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361316282518) (lf 98416223453204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589668572) (lf 846761396367736846) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490073) (lf 792726998274670634) (lf 3490073) (lf 3490073))) (node (node (lf 122606352326807) (lf 1144050653250650140) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 1071986465699643500) (lf 12953575583) (lf 12953575583)) (node (lf 9372026984762366017742) (lf 6051225691885624573972) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3391845) (lf 129754989428796) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 98965710602268) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9298275998224501112872) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 76971182768140) (lf 1744981) (lf 1744981)) (node (lf 17114816731) (lf 8707655920994969059354) (lf 17114816731) (lf 17114816731))) (node (node (lf 96767761850508) (lf 711652306021744664) (lf 96767761850508) (lf 96767761850508)) (node (lf 1369155862660497448) (lf 9150593984532266614870) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332690001951) (lf 8781496932788888633356) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002305) (lf 130852622024736) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269787) (lf 1134993975837704220) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 12013797408) (lf 16711622825) (lf 16711622825)) (node (lf 1603340847750594596) (lf 90165322481678) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309861) (lf 1062942977796210730) (lf 3309861) (lf 3309861))) (node (node (lf 35736342732825) (lf 8855247890182446678046) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 6936642379230459625480) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419363565) (lf 738671708118220820) (lf 141303419363565) (lf 141303419363565)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 1008893187614048286) (lf 2617319431) (lf 2617319431)) (node (lf 11745452195) (lf 8264979113515059462196) (lf 11745452195) (lf 11745452195)) (node (lf 122609976631495) (lf 8781316788803793485836) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304224653533) (lf 1062934181703254042) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980732527781374738436) (lf 9150296712871999160344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1112485874110955528) (lf 1466515) (lf 1466515)) (node (lf 140202699579551) (lf 1062926485121859596) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506747171700928) (lf 8117360116132747804708) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 33537319477275) (lf 837768490630152220) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 891811144321777712) (lf 1548349) (lf 1548349)) (node (lf 1108016365720846502) (lf 1153014971685486606) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424567) (lf 103365904662576) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454609) (lf 8486529181489698734110) (lf 123708011454609) (lf 123708011454609)) (node (lf 15302557828) (lf 6272631650169745866760) (lf 15302557828) (lf 15302557828)) (node (lf 2023651) (lf 96766955749396) (lf 2023651) (lf 2023651)) (node (lf 86871083409438) (lf 1153043558988234832) (lf 86871083409438) (lf 86871083409438)))) (node (node (node (lf 9740205152083657170948) (lf 1026916382216585262) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906250917) (lf 8486511182484352008250) (lf 15906250917) (lf 15906250917)) (node (lf 66526426882073) (lf 720652911562194956) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204578824415) (lf 8781388857392947822624) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 5838725143) (lf 7822257240352062128152) (lf 5838725143) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 846775145632071692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332689952801) (lf 738671705165299726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 1153011673150914596) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 1116998268757737500) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 1466448) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091621) (lf 120952453726222) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211601) (lf 8707854091473201627184) (lf 3211601) (lf 3211601))) (node (node (lf 1351717) (lf 7379508369780556333096) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 8117360100739585015816) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712114405) (lf 1062930883168370708) (lf 16712114405) (lf 16712114405)) (node (lf 138547794247708) (lf 17180917848) (lf 138547794247708) (lf 138547794247708))))) (node (node (node (node (lf 1204357) (lf 83572547616792) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 8265105207707556298792) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 120955406614536) (lf 16040714439) (lf 16040714439)) (node (lf 140754200477940) (lf 6494019610548032061466) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731940485) (lf 1117010364996714582) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 9372026958916594040896) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 8707628891700623392780) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889590881) (lf 1153009474127659040) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 84122774184073) (lf 9298194924635115274264) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 806234503587856410) (lf 4362543129) (lf 4362543129)) (node (lf 140752589652128) (lf 1062934181702746126) (lf 140752589652128) (lf 140752589652128)) (node (lf 3293467) (lf 8707655929791062081578) (lf 3293467) (lf 3293467))) (node (node (lf 855771900802187414) (lf 8264898036627138740254) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325179) (lf 666607512983814152) (lf 17114325179) (lf 17114325179)) (node (lf 9372026984762097385646) (lf 693635711844433940) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3539303) (lf 990900775847329862) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9463472261) (lf 116557896908828) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 8264979110216524578862) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832804051) (lf 9395355660) (lf 14832804051) (lf 14832804051)) (node (lf 9372081034554964132026) (lf 891797393983979546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1812111379) (lf 864774695634042904) (lf 1812111379) (lf 1812111379)) (node (lf 11879653521) (lf 9372026976508780085344) (lf 11879653521) (lf 11879653521)) (node (lf 1576312652513853470) (lf 108861046964236) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358772929) (lf 6494019616045590200356) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1270046982769180699) (lf 864783491727163420) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33539064422427) (lf 1112485875990003748) (lf 33539064422427) (lf 33539064422427)) (node (lf 130307497681061) (lf 11006148622) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309867) (lf 1062942977796276266) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652056) (lf 8486340030305348829214) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7121298999747529801888) (lf 81372987424776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507124990128) (lf 90169885884436) (lf 132507124990128) (lf 132507124990128)) (node (lf 3219847) (lf 720976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 1144001176435408926) (lf 11208302727) (lf 11208302727)) (node (lf 11879669925) (lf 9150422829054728552500) (lf 11879669925) (lf 11879669925)) (node (lf 1108003719927611542) (lf 6936669403027247153164) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664527037) (lf 9445723842328297963546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83418980840616371656237060) (lf 8264898033328603856920) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 16577003528) (lf 33538661720085) (lf 33538661720085)) (node (lf 9371954918371161129118) (lf 8707854071681992327180) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9482761497348356702400) (lf 8781442902787499622436) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51129237069845) (lf 1008905279020367900) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 999897535378866224) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846266603) (lf 999895880608120846) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 8707755012281399296048) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 9298239963929923944478) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1468229559387742214) (lf 8191093033839028895752) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2056371) (lf 8707709960891962720276) (lf 2056371) (lf 2056371)) (node (lf 102264246198330) (lf 1071986461069115472) (lf 102264246198330) (lf 102264246198330)))) (node (node (node (lf 110510650499205) (lf 837768496401563700) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684927117) (lf 9150611983537613340730) (lf 12684927117) (lf 12684927117)) (node (lf 66526963769417) (lf 87970325725196) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099734106302) (lf 792721500716531744) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429659287) (lf 9150422813661565763608) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 12013633548) (lf 1515687) (lf 1515687)) (node (lf 53332555800609) (lf 891794094777597966) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 1153011673150980132) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1026943867054456860) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 135805658841168) (lf 16980123837) (lf 16980123837)) (node (lf 1135039063399416036) (lf 720910) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342673) (lf 129754184122416) (lf 3342673) (lf 3342673))) (node (node (lf 10773348921001831055364) (lf 9150395800859894513704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512009) (lf 8781442887394336833544) (lf 13490512009) (lf 13490512009)) (node (lf 16980549845) (lf 9445723839029763080212) (lf 16980549845) (lf 16980549845)) (node (lf 1134993976845107230) (lf 9445732885811436437596) (lf 1134993976845107230) (lf 1134993976845107230))))) (node (node (node (node (lf 1335431) (lf 963853892805378072) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 9150593959243499175976) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 9445732839631948070920) (lf 5839167571) (lf 5839167571)) (node (lf 140754200477880) (lf 8191120065332397817882) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 148437157003279) (lf 1135030261064368224) (lf 148437157003279) (lf 148437157003279)) (node (lf 1071961176731410602) (lf 8265105225299742343240) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 139103322218709) (lf 8117360102938608271372) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889394241) (lf 1153009474127724576) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101715094446217) (lf 810734797835190300) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 135800021450778) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 846764694902669326) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 891806190077001770) (lf 3178785) (lf 3178785))) (node (node (lf 999903581619609750) (lf 9297915704756752678942) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1581121) (lf 74772159512584) (lf 1581121) (lf 1581121)) (node (lf 62129856946225) (lf 6051252713483388846100) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342701) (lf 1071965570347958342) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000375941) (lf 131951059927068) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 8855337970971087274030) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832803989) (lf 5903624713299868942348) (lf 14832803989) (lf 14832803989)) (node (lf 68726792364093) (lf 990876586591518746) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403111059) (lf 6198817661073102192664) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 9150621013826612281444) (lf 132504104607913) (lf 132504104607913)) (node (lf 123710025195679) (lf 76971720179724) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224686305) (lf 8117333094534983532580) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 120409073901723) (lf 1080956277062172700) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 16577232932) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 846770192460890126) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 8781641064469639168042) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910169) (lf 9150449838557864919070) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602263833815416992) (lf 6272586614173472079880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 958563) (lf 765693306419363860) (lf 958563) (lf 958563)) (node (lf 3539325) (lf 999920069864292432) (lf 3539325) (lf 3539325)))) (node (node (node (lf 891803995751907463) (lf 900812294115098664) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 12684976293) (lf 9298167918430513791028) (lf 12684976293) (lf 12684976293)) (node (lf 48934106603593) (lf 84671790792716) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 140747824168986) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136316053) (lf 6862972505321892069400) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 135799081385996) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051161) (lf 8707863078881247084556) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227907) (lf 8707755005684329529380) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1135006070465789980) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311925) (lf 1112519961656279088) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943787) (lf 12616957966) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 999895880608383024) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 6862972514117985091624) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520135) (lf 765686709349597192) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224480056518695862450) (lf 8781541973183208931348) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 131951060148336) (lf 14764703832) (lf 131951060148336) (lf 131951060148336)))) (node (node (node (lf 110512261243017) (lf 1116991673299042356) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498378748044) (lf 7896107289032050409536) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 103971162662587912732344344) (lf 738667310071709708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105473) (lf 8117414157129253093408) (lf 2105473) (lf 2105473))) (node (node (lf 14429708439) (lf 7896161310237346398232) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 1153057303689166860) (lf 1466535) (lf 1466535)) (node (lf 70925010280529) (lf 999880487445102606) (lf 70925010280529) (lf 70925010280529)) (node (lf 3244303) (lf 122056797306916) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 1135030259721961500) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362592315) (lf 129754385449048) (lf 4362592315) (lf 4362592315)) (node (lf 1648386740367253550) (lf 1062970465587003406) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3277145) (lf 108864268189756) (lf 3277145) (lf 3277145))) (node (node (lf 125905424130211) (lf 9150422822457658785832) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695883) (lf 108860778528776) (lf 1695883) (lf 1695883)) (node (lf 16443416757) (lf 130851816718356) (lf 16443416757) (lf 16443416757)) (node (lf 1008911878976176192) (lf 8781713149551467921500) (lf 1008911878976176192) (lf 1008911878976176192)))))) (node (node (node (node (node (lf 286725) (lf 1117015862219309152) (lf 140753327095916) (lf 286725)) (node (lf 15369314469) (lf 9150449844055423057960) (lf 15369314469) (lf 15369314469)) (node (lf 761937) (lf 1062924286098538504) (lf 761937) (lf 761937)) (node (lf 2040055) (lf 87971265249306) (lf 2040055) (lf 2040055))) (node (node (lf 7379454317793767399558) (lf 1135009370343440442) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189349391) (lf 8412724209487914467392) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967070931) (lf 8707601870102859120652) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808625) (lf 108862389141536) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 129754385448974) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 738675003700232206) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 140748495257636) (lf 3195157) (lf 3195157))) (node (node (lf 88521357615255) (lf 1117024657037197340) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 16577708126) (lf 8523341855) (lf 8523341855)) (node (lf 140203907735759) (lf 15838576654) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342687) (lf 120958896275516) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 86871082516508) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 9150620980841263448104) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 9445795890026731372552) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 8117360110635189665818) (lf 16980599003) (lf 16980599003))) (node (node (lf 97317584773257) (lf 1135043455203901560) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446959) (lf 9150593983432754987092) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553499295956) (lf 8117414146134136815628) (lf 138553499295956) (lf 138553499295956)) (node (lf 116061638510497148659695680) (lf 8707863089876363362336) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 828746454143238280) (lf 1026907583170199580) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 806234503990509600) (lf 12953526425) (lf 12953526425)) (node (lf 1053968771944571042) (lf 765702099425329166) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3178789) (lf 990885382684540970) (lf 3178789) (lf 3178789))) (node (node (lf 53328528793629) (lf 8264952079822667284510) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862469153) (lf 1071931485486956552) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084186161) (lf 6272631656766815633428) (lf 70926084186161) (lf 70926084186161)) (node (lf 3252619) (lf 8707854103567829532742) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 837756401773658142) (lf 1105927) (lf 1105927)) (node (lf 163830319898658) (lf 9150620984139798331438) (lf 163830319898658) (lf 163830319898658)) (node (lf 52232775721031) (lf 8117234002149041668108) (lf 52232775721031) (lf 52232775721031)) (node (lf 139105067180253) (lf 1153006175592775706) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 29139004497941) (lf 8264852997332330070040) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 9372081032898448162936) (lf 1482931) (lf 1482931)) (node (lf 140202699612375) (lf 1071933684510752780) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956119745) (lf 7305703376888051138596) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8043618172539877081226) (lf 864786790262095900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 1062947929759514666) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400238163494748198) (lf 999892582073188366) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391797) (lf 130853293113386) (lf 3391797) (lf 3391797))) (node (node (lf 106113677861009) (lf 8855446048566051340318) (lf 106113677861009) (lf 106113677861009)) (node (lf 14228717700) (lf 8707556831907562078216) (lf 14228717700) (lf 14228717700)) (node (lf 2007251) (lf 9445498659048394145812) (lf 2007251) (lf 2007251)) (node (lf 3309953) (lf 14898937936) (lf 3309953) (lf 3309953)))) (node (node (node (lf 9740205152082650513412) (lf 810743600102408238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906201741) (lf 8855301948771138011194) (lf 15906201741) (lf 15906201741)) (node (lf 53332287348761) (lf 6272613637970259607564) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138711704186634616894) (lf 8191093047033168429088) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954862087049461892) (lf 8412526029114077249560) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 806237801183264780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010329689) (lf 140746884644876) (lf 70925010329689) (lf 70925010329689)) (node (lf 3211529) (lf 11006509092) (lf 3211529) (lf 3211529))) (node (node (lf 51131384602653) (lf 954868679756480540) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953559227) (lf 1112519963132674118) (lf 12953559227) (lf 12953559227)) (node (lf 139104127639781) (lf 1062958370958917646) (lf 139104127639781) (lf 139104127639781)) (node (lf 3260743) (lf 1062946276331159600) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 9297942731852075089960) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789254) (lf 8781415865796572561416) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852564565) (lf 1062930883168305172) (lf 7852564565) (lf 7852564565)) (node (lf 102263909990428) (lf 1153043558988234840) (lf 102263909990428) (lf 102263909990428))))) (node (node (node (node (lf 1161947396767268868) (lf 1135043454868357240) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15369412773) (lf 7896161319033439420456) (lf 15369412773) (lf 15369412773)) (node (lf 761869) (lf 1062924286098604040) (lf 761869) (lf 761869)) (node (lf 13872528070710259515448) (lf 738675007189975066) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1400971) (lf 1135012668878323776) (lf 1400971) (lf 1400971)) (node (lf 61026049810447) (lf 9371954901322555981888) (lf 61026049810447) (lf 61026049810447)) (node (lf 16846119067) (lf 765688908372852748) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743041) (lf 999887084515360800) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 48930482233353) (lf 9150611964845915668504) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515577) (lf 12013699092) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 84667764260878) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162395) (lf 792726998811541546) (lf 3162395) (lf 3162395))) (node (node (lf 122608365609119) (lf 1144052852273938460) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 630578719991365640) (lf 17114341567) (lf 17114341567)) (node (lf 9372026984762366017710) (lf 6272586620770541846548) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3359079) (lf 130854501072956) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 102264245534748) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 9372062974519473537064) (lf 92919941079177) (lf 92919941079177)) (node (lf 51133264076821) (lf 76971719639052) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114816699) (lf 8781442897289941483546) (lf 17114816699) (lf 17114816699))) (node (node (lf 96767761850504) (lf 756688302966538264) (lf 96767761850504) (lf 96767761850504)) (node (lf 1369155863667154990) (lf 9150621011627589025888) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 69825498701855) (lf 891789697402585100) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358969537) (lf 140748226822176) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 32437673631771) (lf 783718697226534940) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 1062947929088426016) (lf 16711622809) (lf 16711622809)) (node (lf 1603345245797105700) (lf 90165859352590) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3162411) (lf 1071950177185169450) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 9150395795362336374814) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197728417) (lf 666607517010395144) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192107185) (lf 738671708655091732) (lf 132507192107185) (lf 132507192107185)) (node (lf 3506553) (lf 8781713137456840015942) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764803079) (lf 1080950781652107294) (lf 4764803079) (lf 4764803079)) (node (lf 12550758563) (lf 8412553066105004310580) (lf 12550758563) (lf 12550758563)) (node (lf 122609976533143) (lf 9445399575458545303564) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653501) (lf 8191345245313766752282) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 83418980840616371656237074) (lf 9297870665461944008728) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 98415418146824) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161194702) (lf 1071933684510818316) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9482770506747171569856) (lf 8191147092427720228900) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 51129505521691) (lf 864790088797028380) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 135801497845808) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108012517094375590) (lf 891809487940616206) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473719) (lf 8707709976285125509168) (lf 3473719) (lf 3473719))) (node (node (lf 864779649745617040) (lf 9150611968144450551838) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 6493992579054663139336) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 8707655917696434176020) (lf 2023603) (lf 2023603)) (node (lf 92368641548328) (lf 15838576720) (lf 92368641548328) (lf 92368641548328)))) (node (node (node (lf 84122371432583) (lf 1035923581471342638) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685025421) (lf 8855446063959214129210) (lf 12685025421) (lf 12685025421)) (node (lf 66526963769429) (lf 720652912099065868) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204578824383) (lf 765699902952259616) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10268893331) (lf 7896044216647034552344) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 98415686647820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329633) (lf 765693303332175886) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326217) (lf 990882084149723172) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 1135012667535654940) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 2023504) (lf 16980091067) (lf 16980091067)) (node (lf 16175177957) (lf 122052099571726) (lf 16175177957) (lf 16175177957)) (node (lf 3244369) (lf 8781641067768174051376) (lf 3244369) (lf 3244369))) (node (node (lf 55528894308389) (lf 8264952085320225423400) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 8191147077034557440008) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712114389) (lf 1153002877057957908) (lf 16712114389) (lf 16712114389)) (node (lf 139647305891868) (lf 1071986461069115480) (lf 139647305891868) (lf 139647305891868))))) (node (node (node (node (lf 1335429) (lf 783709907710230552) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 9150548923247225389096) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 8707854069482969071624) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 765696604417376282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 79174300680324) (lf 1144031962760986710) (lf 79174300680324) (lf 79174300680324)) (node (lf 131404458746027) (lf 9298276011418640646208) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709890978005) (lf 8781415867995595816972) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889590849) (lf 999887084515426336) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88520954929289) (lf 9372026936926361485336) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 806241100657721370) (lf 8120705081) (lf 8120705081)) (node (lf 6913040483) (lf 1071941381091704846) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 7305757423382114566186) (lf 3490077) (lf 3490077))) (node (node (lf 999887088878043286) (lf 8486258965512056012830) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819226783) (lf 693629111150690312) (lf 12819226783) (lf 12819226783)) (node (lf 9372022478413690945710) (lf 8117261028144852451348) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3178861) (lf 999907975236288582) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10000343173) (lf 117657408552988) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 8412553062806469427246) (lf 101716705222793) (lf 101716705222793)) (node (lf 121510330785941) (lf 1062926485121253388) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1026904284635299864) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 9298276029010826690656) (lf 12953460881) (lf 12953460881)) (node (lf 1576329145255452702) (lf 8707754992490189996044) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304224751857) (lf 7305676355290286866468) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1270046982634954770) (lf 1008898681950502940) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 94905178124558541550665770) (lf 98417297195044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369789605) (lf 1062939679260966926) (lf 15369789605) (lf 15369789605)) (node (lf 3326251) (lf 1153014971685863466) (lf 3326251) (lf 3326251))) (node (node (lf 10625756967207516225564) (lf 8855274911780210950174) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9445602264933595545776) (lf 8707529810309797806088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153054011731837104) (lf 8707601874500905631764) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3375485) (lf 129749620555856) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355786375) (lf 783718703803252776) (lf 13355786375) (lf 13355786375)) (node (lf 12685025451) (lf 7379562419573154644020) (lf 12685025451) (lf 12685025451)) (node (lf 1108007568553853078) (lf 693631313797922828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 8707863086577828479002) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99516071190675) (lf 8486258962213521129496) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1062947927477813256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9371954918370892693662) (lf 8781641047976964751372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162371) (lf 103365099356196) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025421) (lf 1035926877187244060) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 12013928496) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726059) (lf 11811553294) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 8781541988576371720240) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453030032) (lf 9372026940224896368670) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 127007486189767) (lf 90169080578056) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859795) (lf 891794095449096212) (lf 1859795) (lf 1859795)) (node (lf 105562781081664) (lf 1153051255569743952) (lf 105562781081664) (lf 105562781081664)))) (node (node (node (lf 92919001391241) (lf 864790094165835828) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349221) (lf 9150620990736868098106) (lf 15906349221) (lf 15906349221)) (node (lf 53332287234073) (lf 8707583855704349605900) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099733975230) (lf 96767761055776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671546515) (lf 7896107267041817853976) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 16577036300) (lf 1515671) (lf 1515671)) (node (lf 70925010313297) (lf 81369229328398) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260685) (lf 120957285662756) (lf 3260685) (lf 3260685))) (node (node (lf 18144022454287) (lf 1035951066443415580) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091061) (lf 140754065293392) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 129749620555790) (lf 1957999) (lf 1957999)) (node (lf 3391829) (lf 130853695766576) (lf 3391829) (lf 3391829))) (node (node (lf 10773348927598900822020) (lf 7084387486198430908456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490503816) (lf 8117414143935113560072) (lf 13490503816) (lf 13490503816)) (node (lf 16980549813) (lf 122055723565076) (lf 16980549813) (lf 16980549813)) (node (lf 900812293779554344) (lf 129757136912476) (lf 900812293779554344) (lf 900812293779554344))))) (node (node (node (node (lf 1204363) (lf 1008889889079164952) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 9298167911833444024360) (lf 11342766215) (lf 11342766215)) (node (lf 14430150867) (lf 129751499767816) (lf 14430150867) (lf 14430150867)) (node (lf 8523849851) (lf 93468823470106) (lf 8523849851) (lf 8523849851))) (node (node (lf 1215997190170861574) (lf 1144037460319125600) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176731410598) (lf 9150548940839411433544) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1135030266232520916) (lf 8191147079233580695564) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926621089889) (lf 8191345248612301635616) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 101715631349897) (lf 837756396002066460) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 12013748250) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 87966299193358) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 108863060230186) (lf 3211553) (lf 3211553))) (node (node (lf 999903581552459926) (lf 8264925058224903012382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356162593) (lf 74772696383496) (lf 35738356162593) (lf 35738356162593)) (node (lf 70926084202577) (lf 6936696429023057936404) (lf 70926084202577) (lf 70926084202577)) (node (lf 3285391) (lf 1153030364848586822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 136349106503708) (lf 1155205) (lf 1155205)) (node (lf 828759099802173576) (lf 8855401021365870575662) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 134705007206549) (lf 6936642381429482881036) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658419772) (lf 999883785980477466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161240211) (lf 6641539518842936737816) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 9298276032309361573990) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025162911) (lf 990868890010124300) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224686273) (lf 8191120070829955956772) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 837756402512576650) (lf 1116985074618007580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001394393243) (lf 1112518861339328548) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547813) (lf 891806189405683726) (lf 16443547813) (lf 16443547813)) (node (lf 3260721) (lf 122057199960106) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954585) (lf 7896107270340352737310) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369674953) (lf 6493947543058389352456) (lf 15369674953) (lf 15369674953)) (node (lf 958547) (lf 8117333085738890510356) (lf 958547) (lf 958547)) (node (lf 3359103) (lf 14764703824) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 1008898685172187176) (lf 1122313) (lf 1122313)) (node (lf 11476967565) (lf 9150620987438333214772) (lf 11476967565) (lf 11476967565)) (node (lf 66526426882133) (lf 8707556834106585333772) (lf 66526426882133) (lf 66526426882133)) (node (lf 9335178535360133824700) (lf 8781713113267584204826) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810731505810817156) (lf 6862999526919656341528) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 806225706555179020) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690051153) (lf 8781650055176219508748) (lf 53332690051153) (lf 53332690051153)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477269) (lf 864793387331960860) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 1153019922709741616) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442795) (lf 1071960072789655566) (lf 15772442795) (lf 15772442795)) (node (lf 3547567) (lf 11811815472) (lf 3547567) (lf 3547567))) (node (node (lf 6644080675) (lf 7084333443002902364200) (lf 6644080675) (lf 6644080675)) (node (lf 127008023044231) (lf 8117333079141820743688) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389599349) (lf 81369766690836) (lf 8389599349) (lf 8389599349)) (node (lf 136349106659448) (lf 1062970465587003480) (lf 136349106659448) (lf 136349106659448)))) (node (node (node (lf 6198790635083801870468) (lf 1135006071808557108) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877965000868) (lf 8265042170506912530496) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14967087323) (lf 738667310608580620) (lf 14967087323) (lf 14967087323)) (node (lf 70927023841401) (lf 8191201133424225517600) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14429642887) (lf 8265096191712208519192) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 98417296834574) (lf 1466519) (lf 1466519)) (node (lf 53332287299617) (lf 9932275726) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 8707863092075386617892) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870927) (lf 1144037459110920220) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362592303) (lf 129750358917208) (lf 4362592303) (lf 4362592303)) (node (lf 132507192090855) (lf 1071977664975962126) (lf 132507192090855) (lf 132507192090855)) (node (lf 3211615) (lf 8781541995173441486908) (lf 3211615) (lf 3211615))) (node (node (lf 12148056227) (lf 7822284270745919422504) (lf 12148056227) (lf 12148056227)) (node (lf 1925339) (lf 74772696924168) (lf 1925339) (lf 1925339)) (node (lf 991351) (lf 8781713109969049321492) (lf 991351) (lf 991351)) (node (lf 1080969473014235200) (lf 129757271130206) (lf 1080969473014235200) (lf 1080969473014235200)))))) (node (node (node (node (node (lf 155655) (lf 1135030260728823904) (lf 140753461313646) (lf 155655)) (node (lf 125906229469349) (lf 9371810772940340330536) (lf 125906229469349) (lf 125906229469349)) (node (lf 893009) (lf 1071931485487497224) (lf 893009) (lf 893009)) (node (lf 2089207) (lf 6272631660065350516762) (lf 2089207) (lf 2089207))) (node (node (lf 7379454317793767399556) (lf 1008911879311720512) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060971) (lf 8855446067257749012544) (lf 61026184060971) (lf 61026184060971)) (node (lf 16846151899) (lf 8781388846397831544844) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808609) (lf 8707755003485306273824) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 48930482233365) (lf 8855446045267516456984) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023591) (lf 806234503185203220) (lf 2023591) (lf 2023591)) (node (lf 141302345490593) (lf 765696601867108366) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227925) (lf 8781713118765142343716) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282395) (lf 1144046255204073500) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 1062971569863491678) (lf 12953575611) (lf 12953575611)) (node (lf 140203907735727) (lf 15972810766) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 8781641074365243818044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 92368640737308) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 9150666016837537234984) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 720652908340822028) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 8191147086930162090010) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662154376) (lf 1144050654458658936) (lf 87970662154376) (lf 87970662154376)) (node (lf 62126769446953) (lf 9372026969911710318676) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (node (lf 116061638510497148122693696) (lf 9445732852826087604256) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 828750302635278472) (lf 1035914782559158300) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 1112479278651703328) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 792723697592205326) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 999892582073499690) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749209) (lf 8412526032412612132894) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241696) (lf 1152996279987585032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722499121) (lf 6493992585651732906004) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375481) (lf 122059079008326) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006706695) (lf 864777999537930270) (lf 1006706695) (lf 1006706695)) (node (lf 163831125229611) (lf 9298194936729743179822) (lf 163831125229611) (lf 163831125229611)) (node (lf 103367511432038939215151126) (lf 81373255860236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 990876586591584282) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46731190542357) (lf 8412426949922274918424) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 806221308240166920) (lf 1532083) (lf 1532083)) (node (lf 122610245099679) (lf 1152998479011381260) (lf 122610245099679) (lf 122610245099679)) (node (lf 141303419248833) (lf 792723699739787300) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 18143888236565) (lf 1035923578652311580) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 1112518861741981738) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143526599) (lf 11408850958) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506485) (lf 140748897910826) (lf 3506485) (lf 3506485))) (node (node (lf 123705863905425) (lf 9150593953745941037086) (lf 123705863905425) (lf 123705863905425)) (node (lf 15302459524) (lf 87970057289736) (lf 15302459524) (lf 15302459524)) (node (lf 2007219) (lf 792714903646765076) (lf 2007219) (lf 2007219)) (node (lf 83572548526104) (lf 1062971565098647632) (lf 83572548526104) (lf 83572548526104)))) (node (node (node (lf 79791760605869319544422404) (lf 864786795630952494) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12685025445) (lf 8855337977568157040698) (lf 12685025445) (lf 12685025445)) (node (lf 66526426882121) (lf 6493974566855176880140) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358887647) (lf 90170691190816) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 954862087250813060) (lf 8486313005409049673752) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 1112482575844458508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690018337) (lf 8781713105571002810380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 1062939679261327396) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1008911876090232860) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 16576610384) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726117) (lf 1071965570347876366) (lf 15906726117) (lf 15906726117)) (node (lf 3342663) (lf 1071953475720118320) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 6862999535715749363752) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442438) (lf 9445498652451324379144) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7852564533) (lf 1071938082557263892) (lf 7852564533) (lf 7852564533)) (node (lf 105562444922908) (lf 15838576728) (lf 105562444922908) (lf 105562444922908))))) (node (node (node (node (lf 1106053) (lf 1144050654123114616) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 8265096200508301541416) (lf 15369281669) (lf 15369281669)) (node (lf 892941) (lf 1071931485487562760) (lf 892941) (lf 892941)) (node (lf 113643749955258445950812216) (lf 90170288537626) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1155085) (lf 1144019868133081152) (lf 1155085) (lf 1155085)) (node (lf 131403519221931) (lf 9150666030031676768320) (lf 131403519221931) (lf 131403519221931)) (node (lf 9224371956933029675162) (lf 8191120057635816423436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023611969) (lf 10738073632) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84628054252200188107210772) (lf 9298185917435860516888) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 1062947928283119636) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564941984) (lf 990876586591076366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195163) (lf 8117360119431282688042) (lf 3195163) (lf 3195163))) (node (node (lf 122606218076311) (lf 6641584558137745408030) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 76974940848136) (lf 12819325103) (lf 12819325103)) (node (lf 8855513644349823500462) (lf 6493947549655459119124) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408231) (lf 140750105870396) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 105562780467228) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 9372080988917983051816) (lf 97318121824393) (lf 97318121824393)) (node (lf 12544200349672429731860) (lf 990868890009583628) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846250171) (lf 8117414153830718210074) (lf 16846250171) (lf 16846250171))) (node (node (lf 792721505079361672) (lf 783709901133414424) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369155863667154984) (lf 9150666047623862812768) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 69825364418591) (lf 891789697939456012) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358904033) (lf 8781713116566119088160) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10404224882845128286226) (lf 810740295393411100) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 1112518861070893088) (lf 1531963) (lf 1531963)) (node (lf 1603345246266892324) (lf 990882084149297166) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3195179) (lf 1153014971685797930) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 9297969747952281223198) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695649) (lf 666607517547266056) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419363505) (lf 8117306064141126238228) (lf 141303419363505) (lf 141303419363505)) (node (lf 3539321) (lf 120952453791824) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4764852231) (lf 1116979578671136798) (lf 4764852231) (lf 4764852231)) (node (lf 15772115115) (lf 8486340042399976734772) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951430) (lf 5903651734897633214476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 120956614574106) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840614172431630340) (lf 6641584554839210524696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 135798813491208) (lf 33538930286629) (lf 33538930286629)) (node (lf 8265145767599913156766) (lf 8191345237617185357836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9482770506746634698944) (lf 96768029491236) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15944730714125) (lf 900818886352863260) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 98418102566960) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040960235) (lf 96762392346638) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 891809488611885104) (lf 3506487) (lf 3506487))) (node (node (lf 1008894837821472912) (lf 9150620975343705309214) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1468220762355195910) (lf 6936714436824497684488) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2056419) (lf 8117414150532183326740) (lf 2056419) (lf 2056419)) (node (lf 95667176431662) (lf 15972810832) (lf 95667176431662) (lf 95667176431662)))) (node (node (node (lf 110510650499207) (lf 1080959577745129518) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906349233) (lf 9298167921729048674362) (lf 15906349233) (lf 15906349233)) (node (lf 53332287332377) (lf 8117288045344570212364) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773386943) (lf 93469226123296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671562903) (lf 8412553050711841521688) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 990890333708189708) (lf 1515699) (lf 1515699)) (node (lf 53332555800657) (lf 792714901499052046) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 11006574628) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 1080973869248479260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559221) (lf 129754385449040) (lf 12953559221) (lf 12953559221)) (node (lf 16980517101) (lf 655374) (lf 16980517101) (lf 16980517101)) (node (lf 3260753) (lf 122057602613296) (lf 3260753) (lf 3260753))) (node (node (lf 10773132748219717271556) (lf 8486313014205142695976) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 48933166964745) (lf 96766150443016) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712114357) (lf 120956211920916) (lf 16712114357) (lf 16712114357)) (node (lf 864777999202385950) (lf 122060555403356) (lf 864777999202385950) (lf 864777999202385950))))) (node (node (node (node (lf 1138823) (lf 810731505474502680) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 8486511172588747358248) (lf 6912598055) (lf 6912598055)) (node (lf 130856783569094) (lf 122054918258696) (lf 130856783569094) (lf 130856783569094)) (node (lf 1153058410315284664) (lf 765696604954247194) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 148436083138566) (lf 1080987065535823968) (lf 148436083138566) (lf 148436083138566)) (node (lf 855780697969082534) (lf 9372062987713613070400) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 139103322218715) (lf 7305703363693911605260) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889525345) (lf 10738139168) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88520954912905) (lf 756691601501437980) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 846761400327438362) (lf 8120639529) (lf 8120639529)) (node (lf 6913024035) (lf 738678302235164686) (lf 6913024035) (lf 6913024035)) (node (lf 3440927) (lf 8117414162626811232298) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843104918) (lf 8855193846986918133790) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 738665108095483912) (lf 17114325167) (lf 17114325167)) (node (lf 1974385) (lf 8707556838504631844884) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 13288210502) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074084997) (lf 123154966773788) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 9150422825756193669166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14295916693) (lf 1152998479010840588) (lf 14295916693) (lf 14295916693)) (node (lf 70926889492573) (lf 8707755000186771390490) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403094675) (lf 1035911484024258584) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 9372063005305799114848) (lf 16174817457) (lf 16174817457)) (node (lf 123710025195735) (lf 8781541968785162420236) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224751841) (lf 765702101975515172) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1270046982769172498) (lf 1026913080728420380) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 94905178124558541550665754) (lf 135800692539428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 1153011673150554126) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 120957688315946) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516209176) (lf 9150422816960100646942) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933595480224) (lf 9445399573259522048008) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140753663541424) (lf 9445471637450629873684) (lf 140753663541424) (lf 140753663541424)) (node (lf 3391869) (lf 130849266401360) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355901063) (lf 837761899331797032) (lf 13355901063) (lf 13355901063)) (node (lf 11879669901) (lf 8265006135112823734324) (lf 11879669901) (lf 11879669901)) (node (lf 9076798001593970114710) (lf 8117261023746805940236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 129752707727386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 117108257235091) (lf 9150341748868272947224) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 1112518859460280328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9371950412022486253726) (lf 9445723834631716569100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195139) (lf 891802891542118436) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1080962874132037660) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 16577331248) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943843) (lf 1062946276330831886) (lf 16040943843) (lf 16040943843)) (node (lf 3195197) (lf 96762929479728) (lf 3195197) (lf 3195197))) (node (node (lf 1335331) (lf 9298275992726942973982) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8707601867903835865096) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859763) (lf 108861583835156) (lf 1859763) (lf 1859763)) (node (lf 117657408987222) (lf 1153052355081388112) (lf 117657408987222) (lf 117657408987222)))) (node (node (node (lf 110511187435657) (lf 1008905282241953844) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906152589) (lf 9298194943326812946490) (lf 15906152589) (lf 15906152589)) (node (lf 66526963769369) (lf 8781370831999322030092) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881518900173848766) (lf 8707655924293503942688) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14429642899) (lf 8265042148516679974936) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 1062947927746248716) (lf 2023609) (lf 2023609)) (node (lf 53332555735073) (lf 81369766199310) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 8707854084876131860516) (lf 3162383) (lf 3162383))) (node (node (lf 52229017165851) (lf 1080987063388209180) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671898730676) (lf 1466456) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 69826572574767) (lf 130849266401294) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359063) (lf 140749300564016) (lf 3359063) (lf 3359063))) (node (node (lf 10773348927599102173188) (lf 8264979106917989695528) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794255) (lf 103363220307976) (lf 1794255) (lf 1794255)) (node (lf 16443547861) (lf 8707863083279293595668) (lf 16443547861) (lf 16443547861)) (node (lf 1080956278874701864) (lf 130856648556636) (lf 1080956278874701864) (lf 1080956278874701864))))) (node (node (node (node (lf 1335435) (lf 1080947483117223960) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 9371954888128416448552) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 130851011411976) (lf 14698586323) (lf 14698586323)) (node (lf 8389615675) (lf 8781415875692177211418) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 1117024658647875696) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 9150593976835685220424) (lf 1450033) (lf 1450033)) (node (lf 123160135155924) (lf 96766418878476) (lf 123160135155924) (lf 123160135155924)) (node (lf 70926621089857) (lf 120957017227296) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6789122479188201341064) (lf 864777994168942620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 16577151002) (lf 12416622745) (lf 12416622745)) (node (lf 15772475619) (lf 10737680398) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 8707755008982864412714) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 9150368773764572102686) (lf 1318945) (lf 1318945)) (node (lf 35738221944865) (lf 999873890375286792) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084202545) (lf 720657309608706068) (lf 70926084202545) (lf 70926084202545)) (node (lf 3309935) (lf 13288276038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 138548129792028) (lf 11074183301) (lf 11074183301)) (node (lf 828759099802157192) (lf 8486511175887282241582) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16443416725) (lf 7305577262904345001996) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658288700) (lf 10335420442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 6862900447727854010392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 9298276037806919712880) (lf 434227) (lf 434227)) (node (lf 140202833862863) (lf 999876089399083020) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224555201) (lf 93469494558756) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 981871590588432522) (lf 1134999473395925020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 138001260044443) (lf 1112485876392656938) (lf 138001260044443) (lf 138001260044443)) (node (lf 1099008066820260004) (lf 93463857414158) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309873) (lf 8707863095373921501226) (lf 3309873) (lf 3309873))) (node (node (lf 106113677910161) (lf 8855337962174994251806) (lf 106113677910161) (lf 106113677910161)) (node (lf 14295834757) (lf 693629114774667272) (lf 14295834757) (lf 14295834757)) (node (lf 811091) (lf 8191120062033862934548) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 1062970465587003472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 1080956279210246184) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906201765) (lf 9150666023434607001652) (lf 15906201765) (lf 15906201765)) (node (lf 48934106603545) (lf 8781343810401557757964) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 7379508360984463310872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460757) (lf 806229005090111500) (lf 134702859460757) (lf 134702859460757)) (node (lf 70925010329693) (lf 9445732841830971326476) (lf 70925010329693) (lf 70925010329693)) (node (lf 3514795) (lf 90165859713060) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521685) (lf 1008908577555300380) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 12617932860) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250155) (lf 108857020432398) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 1153018270220681264) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 8264925063722461151272) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865450695) (lf 8191120055436793167880) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121131109) (lf 990873288056635412) (lf 8121131109) (lf 8121131109)) (node (lf 138548129915004) (lf 1153042459476590680) (lf 138548129915004) (lf 138548129915004)))) (node (node (node (lf 7379382255801213173892) (lf 1144013271063314484) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877965000844) (lf 9150485886046581620800) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14832853203) (lf 8117306059743079727116) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841393) (lf 103364830920736) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 7895918115861830975622) (lf 9150539907251877609496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 98418102239246) (lf 1564839) (lf 1564839)) (node (lf 70925010280481) (lf 1062930883167813646) (lf 70925010280481) (lf 70925010280481)) (node (lf 3293455) (lf 9445732855025110859812) (lf 3293455) (lf 3293455))) (node (node (lf 52228882915343) (lf 1035953265466703900) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 14765416540) (lf 4228341807) (lf 4228341807)) (node (lf 140203907735787) (lf 14898937870) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244383) (lf 12617121852) (lf 3244383) (lf 3244383))) (node (node (lf 15369281699) (lf 7896071247040891846696) (lf 15369281699) (lf 15369281699)) (node (lf 1794187) (lf 990866690986868744) (lf 1794187) (lf 1794187)) (node (lf 1040503) (lf 6936696432321592819738) (lf 1040503) (lf 1040503)) (node (lf 1116998270033264704) (lf 130856782774366) (lf 1116998270033264704) (lf 1116998270033264704)))))))
set_option maxRecDepth 524288 in
private def p25148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec844908e8ccb06a40d1819f011603bc0c983370fbe0c0c0ca86651942140c1b287c88ccb19ec332908e8d8b022c04690968353067c362819f011202ac0d446c5a0f2068e0cf80890345199619690268c2f02347868d51051a3d9a2bbc08b071603ec0c941a983521f521c2c19f0116065485643378112067c05583370c6a0ffc3e4837989420d920d6c7d90faa06b43e44337833e02241bc90b1070a067c2bb83ff066e067c33283b9071a0c0c1808ca10c6a022409186c506ca128c21e80ab0c2e1f7433e87e08d8b199419b819f07720e341818ca10fda19f482787e88ccb0c940cf83850aef022405587c703421f221c2c577214d0cde1bc819f01120cdc8584365811602248578c5102c6389219bc6c50d6619ec2bb819f011202ac85387e10fba42a42ff83850c3a177433287bd0f821efc3dc87b50eaa0d943d187c90fa60d5c160812d066d0d961a5863f06ca1f243e9814d05820cda2bbc379033e1004045808907f6023483c8195097a42cc05587e10fae1f541c586c70d8a064c3ed87dd060a03bc14b87c70f9e164423585771ecd42ce0cf90a520f20de46509095100619f430d87fea16302ac3ea461b8c0a186a852c08b21430bd41788192a12b022c8504379833e02241bc8ca10d06425483c80ab0fc1425685290a686f319ec8529095033e022405590a720f20de43e381ab0f910de63f0861d0bfe022c0cf8195094e0224077819306f20e443e9866505820d443e487c10f721d5419b90af8292053464d50a58736067c0448173034702ac0d15095833e022485290af0a0602ac65090950d061a543f087dd0c0e2842857d0a5215b42ac853c19f0112429a855c08b2152389c0ba8d52a153022c0bb81791a11429e05587caa14b067c045808920f2065428180ab19421a0c3f04a138c0a284a851c1990ffd3d7e0bf8130994302247af8ca0a1430e2c1dc82f503253d7e2048f5ea13f4054377509d81f6426e20e8452a13302240555097872a0a5c47fc30503251eee3b187a50df51d6e04b8007026106be3ad875d0f7506a60cf808b003e004400b83fb035206542658399032623fc3ec81af0f8d06a63e581a90fb142563e581a70f8d1d4e3df8752a1270e5414b41a38f92068c3e55091811602246388c4f02fe309a847c7d50fba1a243f0508d8ff60b5a30ac6050c29422e2d485a50b3e3f4a844c605204d1c5e1608381025a17f418c80e90e2d201e2fe8311100d40a63029028a10f174432d5085872e163a2b5c5f10ad51d2e35087d485770c8c1c682bb07691c5e0c082ed0e961c5a841c16d1ba142060b58c568f5b0e4c3d642d7857e0b5a83fc6070c4219c20d1c1a30fa941f61628371063617d4173480b90161a5434887fc9017202c34f8800a0f71f7c34a87d4a0f3022c26181948f5b023404582c70c5a0d2215bc08d01120adc13f808d0112007c00882b70ada084413d46df8dbe1eb2175c2c505d51e8e046808b058e1e8a83bc2c506360b9a6c8c1491b2115ae2b58658900f184416a87fb8e8a1ea20ccc199100e1a543fd41998d261a844004195832a0c040cc50759b22055c6e750738bea196a3d1c38706811e463d18790a0e318142f783210c2941b6836810ea0df1ee4384506d8e8a1c22835c5190a991d163dc87448e9318b433a46e18dc21d24176478d8f7e1e32385c6210bb50ba62fc82e88dbf1b7c3855069858a0b92174c2c505d13b0e1458ec2901f203440786830ffd0cd630f82c10669419e34d880c85371884339429985320bfc14d49f5890604fa171c2c505c527a649989e906a627d2832c2c70c4e0d1a831c60b01e6107422850618c0a17ac50a505f8b9e14fa507c2c706812816302905e8cbb17cc32e49ff8c0a283a4fec609044614842a543bb940a27fc22e89fc825317042e88440824304a417a8120876f0eec17883b6940f281c50086871409417e19585ed0c3141765468ab30d3e2ada55fca8f157e1a0c560505b8876127a82cc03d0129415e194823ca0a302248285055864608f4829c2ff0769414601d8094a09f0c9c30d47ab807a0f1a3a5c7ab0e954136302832b0c3508fe11f83010ced412e305857f0806108c262862b08a20c0433a504981e6049a11fc60708a21744338423b84760bcc11f4a158656186247fc0ef01da133c47ec3ff0045116647e88ff120611644844a138bda184a508c32d0c35283e1968618941b283450a8a1b08b22842506ca0d142611745074a0d88c611b450648fd91f6240422e88fc91f7118c23688faa08f17ac30950458de21ecc39c472f8f621cb236cc6d90e5e0912821c1752083013c04b4733883e176a36ec6dd0e6540fe08b80dc8e571e0c395503d890a176a81dd011048940e63d9872ea06f011c04c5035809e40ce14580988e4b4064392503181324046808872ea05f1224201502d809a0192815c287048940a619590278bd2185a812c32904711d7e3d8875ea0471c9c3d986e4a0430bb43a187bf0e91407e1188080a03b013c04c501b8dde40663d886f6a02f045418550158f621c32809c70f20231ecc37c47298f4a1ca23bbc609043e0c2a224c3930c5a0d12104c1fb0412008a20dc60308361794224852f0eee1efc3c4500f865203cc229900b024a104402a807b07c5403610f854aa01703cc228500980ae0f9a101c5150a8507e60fc82030045) (q (ReplayFast.packedGroup 6 0x43de02a8022a1eb037c2fc820d21e70c7c83450f18dc61d7c1e747c3850a40c43e150ef808e40ca876c28d048943ae2a0844307a543960ef8022a18701041e5453d8a6a14f42ed50a98cce1b3a84ac115046941ee01f90e4a09700e402a83f30101403e05b813e9d2b010421d83ca91f7011c04b411182220464185480988260f82403c0b701bd1fa623f84810a6a176a3e2c80910211f0e14282468f7305fc7af8007012d0276004809c846b08bc11a830a88b71614825441b88b6106a2e4c5c921851c5e20e900e8343068438b47b78bc2201a3d9c08d0fd11ec620a909484071804101423f8c0e08fa3d2c47711f5151630085448a8718042a144478c06111a307c5fd0c1d18362fe860c8c2317f430846638bfe198a16ac2bf05a90b6615f82d88f3b0b1c83d4787811a42a23acc4151d291cd63ac87348e031d64380400d8f660032393c7b30e4d1c563c387148f171ee43db47838f721e2a3bdc7830f891d8e3ce87c28e9f1e743bd46db8f4a1b6a3a6c7a50ec51b563d886d485db1d3c17646d78e9a0bb2006c6d700191b6e36d800c8dab1b5400650e9811606523a4c4250e910a6e303829aa0d7182483542bb8d620aea4fac08b13e928463028a10a08f18148234a158c0a28520a0c08b028104f6045813c8287022c0a1414581160512338c6070ce10d261638348868f0b1c1a346798c0e19e2339c6070ce50d0e163834284a30234128413f811604fa309c6050c2519de3038676817f0b2c05f42e7858a0b9a2a6c6090a994036304900c8a9718242a541e9859207a204ac0890129402e305900a889f182c22744578c16115a228c60b08a1115630584548abb02342ae47818f3a1e02873c08b004209340a150e58616046416d80dca1c7010c21c853d0795438620984029c03120470041e1806e078401150df87ee127a3cfc7830f3d43761fa83c6a19f045c86750d980a2436286dc09f21994366029830aa19f433c06f4811811a204286bc0890146025286ac08901464162869c41508fa141426750d18052042c03150cf803201f2866c08900660252376c7590dd9021e0449058810b021400780868cb317c432c50c7809a431a858c41f091d380623f85da8ebb1d740b090b08ebb31ac0aa8e008ea31b74389472185da1d743a8470f8f661c3a374c6e90e41425e84b815902ca380284bce8b029638ea2aec55d212d432e8658c6918a6053465250cba19605240b18e2ea19739ec0ab8dfe8de31ecc37850c9840a08ea863c10d07de018a862c043078d112616384489ecf016c0114e4d811a3d9a62cce4d199e056462c4e4d82aa05b47264a2f8c560d02515ca2b143a1a1c51750bd871642f40cd4e03864a42bc08f4345858e0e441a24c57821a018a627cc4f02c2052c0b28c56989f380c0b68159189d380e63781551c05430e2e785590a9a1652860c88f110e1a1c445509b8c16426a85fc2c7068942f617a83b288a7182c229470d8e1a032c3d88702a1770e7c15647418eb21d0285cc1d3039e0c941da50b7883a176a85ac03b016e0392859ce4506663cba38cc7870e3142c60a58c548e0b052c0ae8d928dd31e74374406b8dca01a63d98704800301ac0008068a15f0c041d950ad887210cc85150ab8866429284ec60b21391c1e3d28706a153157420150a78e1a1ec438d457788fa15da391c7590e45429620190a38ab2155c2ed506f873e06d23bad06f0ee942660458402a12f079c12850958cde134a847c6670b2141ee31383428eaf1ecc3ab5079864a0eca833c43b01bd413e08b807ea04f1e74390472d8e5a1ec439b4f678ab6100a74ac47d0cce3a52786c47d1d2b140c2694c51811602dc4fa48118ab60942407c73f0ee12036305860709ad202e305860709991c463ce87109013078414048058b5e1642401c0390105200602a83f307c51ffe1d483af06151fce16582c900451fc63f884ef09fa3a723f8cfd909ee3a523f7c6d30b0e1b3239fc7830e7d13c627887ef09c613bc7f947ef89e23f0c26d8fca89e3139427d84f11f751fb63bb830b07c60f9410c83fb0822008c21284508fd7010421d83c48fd3155420147e1810201fc19481228faf00e41e34203842a080a26ac329024d134626a83f709a11efe1fc83fd099d15fe2c2857f08051d2607b84508ceb181c1c987488683181c33a42e5858e0da417382e506821ef601f81fd0f6b02dc0114797865608f21bcc2c706f11d564078755100219f440147558d121a5440846f790161ffc406869910111b9e21b85da8c33181430c46c5812e1ade03186178dee1ec437141998c2e428c0cc90671009199617a82f10339185e30b81c120f61f7230bc7ef0fe61a543f845778a0a12821c2c32101b90de61c8834086cb0e341da43378f4a1b9a0d6c605209d069614b82250b15068e0d285770346067c19b83650c2e068c0cf86ab035a0e1219bc617066e0ffc1bc87ea8c2f15dc19b87df034a15dc0d1819f0d7e0d9684a87ca834b15dc0d18337033e004400e90ab0c2e06940d083650fbe1f643e3850309360c941db83b906e20c0407281228c2f1f242bbc19f213106b61ff83fb09a615dc26641a98f661e5a0d1c19f0346022405581ac8347067c04480ab066e1f7c33281a30116067c0ca84bd0d8a42940d4840107f61d5465086bb0d6e16443ee87c70fae1f3c23586168eab) (ReplayFast.packedGroup 6 0x101c5b54b87970e2c822ebc3fd244e38042eb8524a44f0ffc17e805b0fe5175e83484a503a2120c24090bf0616175c89f847d244e48a4915c40713a5175e05880b508fa0ef491392290bae1e964e985a71aaa3dbc7a589b51b95175e3d289d31816175c6b14c0b87d60fb4605522988fa299a913c483154a101c71f52258d861b2430383ad076211fc23e83fd07fe489c22b82fd01fa03dc70081e70a4a008c1079224a44f1b0c3648607094a11fc23e83fd07ee114417e80fd1c020f8c0f383bd0a49489604982808d870ff41fb86ad0d86162a911c1d1075a0ebc2418481217e11649114b87858a2c145b08b87161e05fc0a88aa0a4471824237861908bd2a96241847d1547299c72b4aa19256246c1aa891c94cf37e47fe8f8b137e36124e9cf7f1ade378c7e289bf816626d60a88588935738a42d38e3e92df0ab48e6901c8baf3e9c7bd817f0bad1e96533896f025a26fa2ebc9d313560d544da4589a28a15368098f5e88df20442ae82c91c01117e2c485830d9111660e883ad0762073c1fe83f70c96126432486b90d561af42c58609244615342a38e0116ee088622c822108de119422f8aa488df2a8c2378aaa844311c43d2846b154103fe1ff80210036005407f82208a9b074424c83ad0762192c32486bd07fa0fdc355858b0b220a4c1d483af20d6073c91186090a9a175c18583cb0026003c07f52238c1211fc23e83ff08a20bf407e80f71c02079c01192218126487e0218280a43b05cc267521b809e0f4204ec285055a1ce439b9039203202741225219828647c409f44b58cc212d290bc445242b013c1e75213807a0f12908c04d079d483e08281470166032c38190192315483633b867105e2170430a520b89120502110c0230fe6088418546238c46189420152098372066a903c287048d48168308a050791480e36886cf0bd22852900c5e10c2142fe1c390be8cc7187433151ff8afe19ca8fec621068147ee23e91f9882a100a8fbd109102113361fc87bf099a0e6433951f58a9e15ca8cbd197201d47ce09f8143094647c61c8879ca3df120c24f51ed8a06442a8f5c43f0dcd47a6244900ea3cf120c0a1510b882a442a882d1050dc547960c4900ea3c7192c28484a107fa15ca8f0c18903a5477e2a985510872477621985daa3b7076c00651d98e021dca8ebc0a320a144060599100a3ab1bb43b951d38852463a8e8c409194d07ce0ed81f2a39f1d343b651cda0321cda8e5c51d0a32008c1f283e308221d228e4c5030941471e2089062a38b10441f151c38912066a8e0c20d01c145e68bc8402a37f153c2c850f5807a43d28d3c5f9234d46f60048064a3770fd43d551b9868618bc20151b7a04607ca863c3ef218d46d629387aa8abf121c2af8402a367121c242918e8f5f1c843d751b1844207a28d7c487080546b613880aca357139c0bc804f088a12cc3c291a98e02457a87ac0b721ea42d28d3c20d20d1461e0869186a30700ec3f5843b230641428d2c4132149468e145809aa343156c817503b83b60a1481d9036a33f0c44306519d851a40728cdc6f90e1e04c28ccc4a1093e17cc31185daa2eb02cc8ba43938c5a0e4c33951978722050a8cac28d232740c487646e98dd206ca8c8c403091a122c8c7c5310a6e176a8a6c029008e4534371901922c146360568086a31705d447d5189a2ca026a8c3c04722d144060278175001a44028c2c3f30fd5046e01a843b1d2a037c07285f9023641a28c1c07701bd46062f8853ea2ff0c7c173517d884a114a8bdc0b70285431e863804d21e311148785179828618bc1a151778172112c214517582ee04c28b9c3930c5a0d0a8b8d0a7036545be00d8210a2db428c817516ba022026a8b4c17909ce457c8b3c1b322cb409c37e516380b20c2a8b0c175012d457e0bc8096887b194421e84a2a2bb153c817c08b205d456e0458411080545660f38524a2af44bc2ed51558a763a528a9c3f3008210ec06f80e501de0c7c0935151821a453e0238062a29b0414031514b850a0262061c1db03de030c36d51498a9e43828a3c3f7225945160bf809a868b03742fd80de8523189c1a2422f852208ba8a1c509094145062a985510bb544fe06e80df227b17ec834513b8bf20baa89cc0b3029e3d7a89bc3d1050615042c75135888a0f3a876c1db21d944ce70085db0aa6100a898d0ef0c2e0182897c0b90851431629d90c481cf0f443dd901c81c3039c00980e0a25b14c429b83bd1c02128c2b28402a257122c2ed5103829e440a894c17f012d449e021853b21b9443e01c910e8fdb192c2b9471787e614ec3eb42918b5a104c2a780a500aa00e41f9910f078a02041f0811d022a418c3f6866f05221642117c0a500aa00e41f9910f0fae0f1404081170a6208bc2a58716a21b0a1481b86f90de240e48868090a24b1bbc0485123808614ec1e5501ba0360242890c6d30da2188433c511f872618b433c511d8a32152a81bc28520391e4614690368daf1e4436b511b883a114280bc11d202d1c5e38b83e4a23312cc3c08764a22f17cc32d511588fa10443d951138ebe1b8a888c03b01c9443e1f9805500fd44360028244a217199c26651098c620d12883c0f501f2008a882d019012d440e0598130a2031be404b50ff83b60912817c415205d43f61e290fb8bee14fa87cc03103ee0344293842b0795))) (q (q (ReplayFast.packedGroup 6 0xf2c009803d13ea1ffc6548b911996321462e810b05a6054445847ff8ffe10247bf8c051dce059c085879a8fff10247da47ef8b5210623bdc04721a11a9e6e98bb51bca37ac6fb83f10812312404480a319fe373402383a10b5210643b887690ef640643af86a721de23ec04c84af1bfa0a141e78dc11bb21e962ad90e08d93038408a83cb007a1b246f2840918911b2636487a502b6057465447a58fde10246548b910f4a32123f7cf81180a3b9c3d2c1050f370b4c45846c99d22102463a46c38be2071c36186c88f334754000479586020bc4093478b87c210442884741809a44d2364ce9502411b0e03b87d68cd31e0c3d446638ca2192480245d7801e45ba237c2b5076d117e0108210875f00e41e5429582fe23ea149c16701210a3e26183990ced092e22991c508a1036606c80d70045079e228822083c314f408ac043079503c6023910500c9024e15f83530f6d01c6077819c80b726fc481809307fa045424c843900b60f0403882f7064a380436986cd0b024562038c11500b60f040f08903093223dc21d843900e226fc049848109060ff4092830901de38048ac845f08de23e405483ad03a5016e08a843b0872126403889030126016c3f783af024a0c243c580f080b726fc08a84391206126421d847d0126418c038847f0902120c1fe83ff07ee092c237878b1c0223e407883ad024a02fc36986cd05e6008c2c09159077a0f7c02d41e1822a10e424c8903012612042418087038a098436687ef11f2181c2374115894a242403889bf012611fc241847d07fe18d43258649022a095c12e803d07960f14293853f07d2172c0f3851901e20a3c1418293052a07840888aa50bae1e946e545d7954a120c23e85a713a626aa147c48307fa0fdc23784490b2903c61ff80ed81e203b401141e1852a0a4c0888283020202fc011804503c22a8c2b187950f3640643a082ab051e08ac2038c02851f101c6958e0b228a3b8a0f0c7ff0ac607843cc833700c600ac0148da683c3101c5f44115937e1924325890900e211fc240848308fa0ff41fb811507960784129853d06120c0c36186bd015206740e941158c92192c24183fd07ee010c08a8609051e11bc22488050501078629f8519022b0454147858e822b16bc1404071812611fc24183ff022e045401c80bf0bae0f2c1e2807103c2008c0f384a50c96192429f45d7890611fc0498117022a02fc01c811d137e240c2408499087219a436686c907360eb485f85970b56024c4df866312020a0c48188f70906045c86d847d0bad19a61ff86070cd21e2c86c80228baf175c56d8af115f126fe049848308fa0ffc16582c5058e0bf416482f90b8e198c141819d153a2a7c01c802300da074c1d689be953f0b2c1628a9d05de0bf40928092953b10ec02080e48d6f011c35b809895370b1416591109213193c2524903920627fc04949038c9217b4252490185260a5480b428f851e0a020f0c3ff03c1096e0bf825a8f73405480c87b891f3112485f86cc91ef0ec42d786d291eb45142c486f900061bc4048425b805a096a3e0c0f700451e2e16481e71c01198e125846e8c7f151c1f3425ba206053c12ac7110dea0242125c3fd07ee083e30486070b29024e049848308fa0ffc107824b07220934883819c8497083c0498255090611f41ff8f4d033a0c2407c80f508de092c01142558c9210e4252420f802a024c241820f04aa0a3c8fb420f87fe083c131825b0f15083e01e820f11ea478c90f420f88fa024c24180150c7e067418482fd0cc6380428c83f708fe12041fe83ff0f82163c147918f041e0ffc3c547c1841e16ac2d7878b8f1600f401c80a88f1707541d683b120b20a02331c6490bee129231fc3950722204230ec61d0cc618fc3c587c091eb16bc2d580150126120c23e83fd2212488440881d5052a160c35e819d22b2129417e83090872380223cc47911ea240447b846311f124062358465153d23d623c8a9b11ea11dc54e4479921211e44808473120511e623c847515552426230846708d224227a6c303072a11ba22cc409192d024e22c84a50872024a6b8c25d1b691e964d580b30f492e1e1fe8a678b5615ca049c45903a2120c24083ad217e024c2d586c308de0a0c5334b838bc2467a533c5ab0d860ff42b984a508fe1204241847d087626fc8c746c387fa0fdc07fc6090c0e162a049c459094a07441d683b107fa0fdc91180930b2e1ac42ca8283087607441cd80ff14ce1b0a58fc02b163b011c0324af195e22c748a286f90dfe1c3c39f9139055a373258ec4091ae12bc62048fc695b72c7415687372032103c56d914515e12c762038b4c94cf11f49158a668d8711fc240848307fa2c7c7148d111c02456415687370d86406486d8099008e2f0a361c53d0501175e5918407163503fe241847d137d024e0e892230d8611641d883a9075e073c1fe83f70d92163c30382830526489407f80930bae149470082c5008608441e38079047926fe5af8b1d16062e0c4df8b0c936b00fc06e45d783a21b0c1fe83f70b1e0a0c1d783a90d92181c07f8093090612041d690bf08fe11f4107820d0bae14f23ffce2b1b9a02cc7158dcd1ee23d344da8d568baf0b2c06e8b8681271b2430381d1090612041d690bf07620ea41d781cf08fa0fdc14090db0126175c80483e70ffe006489f8b87970e) (ReplayFast.packedGroup 6 0x19148ab528b8e4e07ba944c03502260394165830a954b076c552528787fa128a867c035014a433a3bac775021d4a161b580e4896b05fc25a4a019432287c3468a00a50705e48205281871a164293fd011048d36866d08f7ea4fb056c0b08baa9d4f050c05e85da9d373a6c2228ea6a3e3314473d91f100a542a628190a8a4070ccc124800b025d430632f90c10d121a3c44c4251858e0b241284a1582da055471d4679a242480c50a85c10cf149ee2478402a03f01541f24ad3814a407a568cad315a20c2a93cc1671f09420e8418dee8d8b011c36252778c0e163293acd0d029e33d200ac021002a0392939c16702da37ca83dc0b720f549c602a901e8da3181430386d093ff17b44ff526f8df61d3490b526d89360dda925c4e7249544461999110a4d7166c7e752218b4a4882065c10b02a6032a3d8c50508fa1ec284fc333240d0a6e355829a823b00dc08e909ea4d30e241da526787423a4a918c14b2462429c9245265821a04146ee52638d8e0eda920c10724814986813873ca4bf0e3433b525d8c922be292dc54907cd49660a59231866648c2824c74901ca037c18f9048a37b46f40f7525783c6149292ac33302962572929c14b036d472623e91c8a4a319ac319524f8f1a49363d38610822700d408980b501bd08ce119822d0615492e222923ea49305dc8ba52478b323dd2922c5a120051fc627587f0a48713f420c5175829641ba395c6dd0e5607cc15190fe86eb42d4241837522e902ee07780bb13e949060ae81b68e1b0414852814701661c3291fc177096548f62418140a4770e2c1d9523988163ef273dc48322f536860b081671b3d36460b0815b1b2136766d0816d02d236726d0ce7b02ce368291bc4dd09ea3a9a91ac60907cd48ce2b983fd093948c60bb8132a45f0b2c163814281eb03d407789b49fe713ac2808ff2a13f08cc03e4135a13e04d2895c48d225548b62fc9068a457195c2bb51cb81de048a028c0a500a1172e2e591caa2a7454c3f55105851a44120d7c695035d43d687a86c88ff7013c3e1431186221fea907c029241d016e284805aa4130e5490447b7857e1eda4b5c5e112d518fe209863ea40314244845159862248021b8c37122b11d263058748a027404c09b48a9914e223c34a88a8a4531b543718064a44f120c8705225851a05e4882522389061282910c3a50559487e32b8052a43b05cc0a250958db61bea088c11101b94216842858a8abf02342af50178a324032353c47d0a0a127a11ac3f121a102161f987d680ff0fb435340538906128a028c05100fe4254040405180a6014480b8235010947de27384450965413e01a904ea03f00dc80f51e589fa478e08381b2a38b1ca43984497892e100a8d4c7870bb545d601d80b70906403c85a814301be128c2fa83910f3a0c7c12e9068a14b051c8ba44958866125485250dd808243728cfc48923c94626311865aa21300e41f983c4827704ec8845023a04607ba8b7c22b008e00ac8b1d0e500c9297e0bc84e114bd439637190192295164e20e844e8b1b164c1fc858c8ff7458c3fd8b82a19702dc09e4dff80b24392650c0f3024518f66ff817f1cf918362f382d68803313c86540db8bf6036c8bf43178bbe0c5c30641a588020fec04681a50531187e07d819c874f0a9c34f8ca0862b178c16b41af862a17741a8861f074e06bc31e516b81160234507834705e2170430c51638bc20b528acc31b0bea41a235cc6b9064e4222236c5e108d944e62f486128d5b022c04686ac871f0e3c2c8513785621f4a0a6c14d036944463978246a20b45ac87651038a0a074285fc64f09414166008801d20cd41162f7904486430c84173504586421862804c3210bde41a21bac37509451ab61c78a0e86cb0c9c35683649f6b13f42d084189f030ab482280909e9b0c042284a5f94be12ca3c2c7010f09026e04d8e91a39a0ab2334c5290cd218326f2c1db20550cee241833b0281374e0ed8248995343bc1458b9098930a148a58b91a39a0aaa57cd0a323f52bc614282aa95b70ca411b42e3863e0b8a555c1db05561b6636c8738953f2a7c04c4aa586660922551c0a121992a7e37f879f0af51e8600d89fd07c51cd639a87a094bf1e14380809680cf019c035c06b0191274e1d581d4836b05d48c481b4830b02ec0c2813e937f059483749ab851a1ada1e4c039079125ae18882d892cb0b041c0872092070c7c06d81248a8b08542a2490183be41ea2a2c5150a8923e60bc80f091ef013c80c875f226e0262402d217009e46a43b347e187de01342229119079d1b0e3af9019009e485404b844324391a9e02683d08cc714c429b86559c021272307c0f30fc117c62f984408b7b13f41f8810d0f321062218c47d0f6510be21885bd085d11b6188860e80af015c8b1411f8652047a140c2810ca217cc2f88fb50d92102466542818ca217cc2f8865505021b2465484091f010a0614086c30d4e198c2fa86510be617c42f4846d0d923382236c167100a0ad4236480582ce20144bc869f057225da402c4fb0d461a8408a8ee705a60ae452f446d92ca11b44b342818caa17c42f9865121c61b2414047ff89f61062236c46d12d51b2601e83ca8d8717c43288e951bf1038e010801501c51a9e2f985f1075e17cc2fa86c301c2125c26c86630ca217c432a86350d9214140e086a7022a)) (q (ReplayFast.packedGroup 6 0x2bb2039c2f905de0bf417d826315ca0a141378ae8804b01040218039007a009417d82f905de0bf416382c5059601cc2048af715b22b8c56e8aeb05a615541f8810b024a1b1435b88dd257205cc14183bf04a22384572842d06662bbc4fa8ae08aab00f42e942518aaa0942039c039007a01ca46fc72d055521fe16482c7168a20445c5487588122bda407c1492219018e204806315e51f8640784188b9b011c8a5406390ea09cc031829f10ea098401e85c705f60be417e887f052e210c0c987e10b9a2c945838b3115fa2c4c142814702ea24623f0c2c50596433403680dc8b9b21d443f88430fe609e413087e1080e0bec17c82ef05fa2d145738b63160a17345904881828e47923f0c87504f21f8243fc06310f70a7c8c6487596560bbc031829f05f20ecc2028b5f16fe0bbc1cf82fd0346048c5bb8b0d02ba041c459484590ea22041aa888c902f473485d43b986b60d4452841a388762a6a031c0631656068c1dc47f38112205a2e3c089007a1fca1dcc3b9080e2c121dcc4090772171a22bc1db03eb00c40fa43b988ae4b6c1dc48178066065a22bc2f905fa04ac0c9817505f60bbc1638457080e205c573887915aa028412b8845168a0ccc1368b6090f3453490783e92581205e17782fd058a0b2c01d905101ba028409345cd83b600c488041a39656018c17d82f905de0bf412c8817034604ac0c9840915b22b940ba826f058e2bac199814b1239068e40b81a30b99210e17c82fd058e0b2c09e91c3245d068e40b92db0345208e2048ad89043153c8fc481784e2018a3f0c407165917662048af28ba7102457645cd8812101457745c7880e168e2028b8088af101c57b43b9880e2c820d1c40915bd01ce2048ac680c74b6459481a300c62b240198197169601cc58483b916a60be417e82c715fe066c0bc90410df21c3c8528b15247a4b720cbc2c9059643da031c07316120ee45a98b2900c60fc45a74063a5b2041401481a305920b2c01e8023008a018c371901922be2bfa039cb29034601cc0cb80ad08124144574419785920b2c01a90f680e72d2c03983eb169d01ce5a583b90b462b2496e85d905fa115c5a58b531652068c17c82c71cf62c540cb8177169e11144de80731091168e1dc8b5312be136459482c7080a2d4473d8b1502ee1f845a743b9a5ba257c59482f905de0b14165850307722d745a785a30b8e04040838b09006a03722e3c81712be2ca417782fd058e171c0918e7b162a174c5a483a30296173440cc96d06aa25722e6c2fb05f20bbc2e682c509364a222e9c2fb05f20bbc2e682c7058a49b494445c7858e0b144218b4906ee195c96b45a385de257c28185c70c2a2d3c5ae82f9077211f440b8b290346174c17e8ac9024e04344218b490b46206441086890d3e208c8ff881e90870b1c1d188e906a622ca2d1c0af12be2d3c5948ac9021a0bbc17e81270a062d7413c92e125be2d645848b150b46051c2dc88b8902f210c05688169087210c5ae82f905de0ee44af8b2903460b1443c887b10860be417783b91652068c16292d910fe253c52a487f83460b2416282cb0066008c036887f129e237a43fc1a3035621fc4a7d2b7169d21fe162894e90f72ca40d1807310862d7417c82ef0772257c59481a3058a21e643a82c50ba6171c17c82ef0c2a1444289887b08fa1a2434f887f23fe21e2421c9a3015a210a4d1d2e516a6210c59481a305f20bf4162840516a24b6c5a78b15032e05dc95b807313454ade1f58b4b00aa4ada972c95f0a064b72039c06f00e61fca421c95f10864b7240bcb4f16520bbc17e82c51592049c086881690872ca417782fd058e0b142818b4f108639ec5848123020e205a421cb5316520be417e82c5162a065c0bb8842a5c720b4415834d105d4b8617782fd058a0b2c01d812701b94b7e244922ea5bb10145a8495fa5b2257c13c92d6a5b7120c91752d988122ba24afcb2912be13f45a752d7880e2d624afcb4905f20bbc1d982c7058a257c52b8a6306a6259a4afc2c7058a4b5c525835912bd4b5e162834d069e254a96ac0df063e039262bc3f118ad4b4e1f88cc88dd31ba400052d18e3606ca19ec0b7067a050a967c0fb08a14afe20792be8a3f147c2a54fc39f8613847e5512185e2448263fc40518fd4b362038ce0a59710142038cd2a25b195c3f5843b1d2a44b4964c3f709454b1e1f487eaa58b0fd43f552c3880a305236dc1db0db54b062159212a57f102c65e52bd881e4aee2068fbea573237c17585370bf60f0a36dc0b306661b6c3988dd2996f102465b4fad880e3eb295bc0390fe54ad620384051f494ace2058e8aa5631024957c40d1f794ab62048ee4a557101c78052a9880a3fd2953c40519a14a962028cb0a54710347c9528d881e330291fc561080e2c4694b8cc08eff00c40ae82d3019107d616981f48efb139c2228177247e052c3be877f0e1e1d3494681308ea31d440974ae796222c3c1854ae195c22b7c1854ae595ce2b9418552a1994e052c639529f829e38ba94ec0ef227d421e2e29086a5370ec428481d4a0eb41d40aa816d1b294a6632b9222a52f103c7e64ff389ee3fca27cc4f91f750c961928122a52b10d405c80dea527156c8fd52919f1a16747c7528f860a0bcc091528d800e44d2879c0e521e6037a8abc2591e5139f67c7850109d239f221ec43d0946) (ReplayFast.packedGroup 6 0x3a220f8c02b0e721cec3938337237900160fb800503e12a960518f690456304a389d2590e261b745524ed9866639ba76ac43f0d913b3e2e0905e8a3b14740f44a5b94b60d345454d1b8baa173c247452383d217542e7852324f518f631e8d1a9d7f1d2401183dd01fa115272dcf8f0a43396c1998f468447088c29081e89d230bcc7b34e6782fe03c211bc02b046d0646244900f22f60644139825d2371383e0ac8db3866624c2699c18b031a08ca641c43b1d2a14dc2988e0115d5314e0208bd5a31e0f1a5c8c7eb08763a548a38aea97170e2c1da4b81a39e10625bfc17915ed2dee8318749041308245b044f1858a0c74185437d8d1a2ae21bdc37d06f6276a26ec4a709e21372561c6a3157f2a5455f8ac315252dde1798305024d020602a83f30072443c0409063202e407a2ccc0390b312dbe02683ed24511ba61f8810d0dd12d8e015822b20592d8601c83f300aa020a5afcbf716bb08ac051416382c6056c6e74b2982ee2ca254ac65f15290efe02183be96b3169c9354b558b4e49125a9c5a7248d2d4604592268e1b00a438647f1833e1fc25a7c4f7246d06be1bd81ae83c714cc0f14b4b816e465a128c04304a12d2624291768f6306343d84b4581de4822582c0fb160903de07b917c968700945b74b3b811645e2033c02900cd1c961fe91988b1318a42014237a06e1c9411b41538166054c2c4474187de1d0259cc1750d892cc6044803904d21662596c17f09c625b2403c483008210ec628905b037a201a073c04f0cce10542c8858b050615040734b2b8f76486a594d0a509d6051c0829170964b00ac115806483c7078c590c54711c108de11b822b07d246d40f94b1f84562c7a58ac02b236e2c72589c5d50a7d2c3e2c59085145d2c361d28f8e87f30fe42b94b098baa170c2204b07a08e284c8614b05897a446a581c1170399161e3dd9214872f161c1cb867295ff2b0c55f8ac595862b1254aca95157e2b0c57f4a958d0a1a3433f8a94958b1a645624ac38d3e1a245614aff8d0a19f45484ac38d2a2b0a57ecb9101312bde27391e28147028c7724af388760dd2573c1790d8929461f7804d0e82444c868433d891a0cf22ccc08507e601542e58a5081472b9c0518efb0b32383c7778af315ee36cc5648e671a66011c5ea840921b6320a57bcaf315ee3b640278d3295ef2bcc8c28bd5008e34ca579c0a31df616647078eef09c62cec59c8d3302fe025c37d86fd066e409c3c084b308862bcc6d9843b1d2a101c780843d8a6e14c4700843c95e716647078eef1102102411a8e671906436c5ea4ac982ee220485390a48b3316646994ac7816e454a2ccc59901463bec77784e3158e2f541f884190eda0cdc3b49019008e23ec11a817318a236ca563c5990906022c77780a31df62cec59c80391a66102464190cd21b602847338ecf02f22bb476c8055221202141f984330872172c8d28a511e0609e41458ed5073e026a08dc039016e10ec08d89a39346014a2ccd2ab0906022c2cc8ac922923c0c2d08ecf04e22b1a564ceef17aa0fc40518efb1db20fd43a0804d0ece1bb411a8ac88b3316645634aef8c96450a2ccc48301163bbc0518efb21b616647338f031a66452476c8aed87d620122ccc5990b423c041388ece95d71b242b884a295b3463c3d540a381462b62574c0390fae0f142fb851b0a7d2b9e2028ef495bf12248ad4a5589fa06d2051cadf1dca295477a92ad1906022457380a321b615dc6998ecf17aa192c32b8f051daa01cc2d483a11e060a2c74890ee95cf02247728e6700e63c0c13c8ed504ca09c475f8ecf050e0e7c2d082ad0e721cdc81c9019048a00248a58d3295cb104402a83e3202e0202571c73f05592b8621d86a695bf3b940438ac695bb06244fa4ad99e02101c7724ad58112484c568d0ad23f52b263f58db2958f10246414a55880a3b92528c08521f644224dec0270121268e05b92851cf5261621d90ce92db111488c921482df0b5c0b787150e8d25ae062896a92bf261c4c2868712ed1a8e4af86a315121a3455b46a38d161a8c54b495f8d3e1a743428a8c9233329461e815318a5137648c8fdf09ba3ee24aec67d1119253e860889c9233137c2748fae91d313c47f28fb109ea3f62470c5510a4921fe18282f3024921de8c7808490eb11f4885909d0eb1208e2d090330bb3476420c44bf897e12e420145d382aa0242212c42501ee02fa2d1c5ed0c29155642f8859054a215217ec3f324e10b2e2038024859300d416282cb207d08de115804722c501ce2a791fa804b0b14165802500e62c3c54e85a280e72c0c012807316b208dc1648ad5058e2dea164c02500c6436c43a42c787e200a408586b6846f0a0c142828b10fd01ce0128073046d0aa6441887706aa226a11bc08710e901ce0128063014621d2012c02516060b2403982710bb101ce41181eb0ba6155417d82ef046e0aa4054840905f60be414b82ef05fa2b94574828500e50aa62e98b4305f60bbc41181eb046e174c17c82970aaa2d5402382c7058a0a14115914b13b6276437f82790e7e2d7c1a682a890470efc59c45d384ca17622aac2fb05f20bbc17e8ad0877f0bec177825104d608f2164c06321b61762128c2c9058a14ec1084025807a0094411407384562152012c409004a010401c803d15ee2b1c56e804700e6026437d8337046a)))) (q (q (ReplayFast.packedGroup 6 0xe5c3398341076a0c340e5836502e206042b685b8830315d40c081a1134226dc4d8891d117e080c0f6878f0e8a25aa0d0c2150c0215d40d08a7314a623cc51b8203057e03a416041a18aea068452588dd149a11dc10185df249d068610a86010aea0afc10b80e9034229a4519820305830e0c36b4217842a18042ba88ef11b6080c1c1857f0f26131439080eb11d9068615f82150c0211dc8ac87a70f1a1b841018a34830318044c888d113ee27ec4f389db0bc211dc15f82170dc249320b8c2bd071a1ac48d482bb056e11bc0e281bf0c5a0e5c33985750682482c25383b5061a072c0cf83650cbe0e6c0b881a1088e15bc2b6857f098a085418a8381058218041bf846d01d21c8417687930ef21c642a181810b7e04b44b8833512e5111e15e844688db243c45a8905121a1a4c1af8f8e86ff0dfc47244478d6216e21bfc38105821804074872105da1e4c3bc87190a8606042df812d12a2254c19ac465088d0c5610a860104061e4c4b280e901d6238c101878f0f0614540f685e70a5906861c082c10c02068418a8335127a278c46b821701d24084306433587020b0430087b7115a24b449a80e908ee085c3d741a1925e233c4f981a113b10c562cb82d71f1e3d2c157873d062a1d8c49e8a1b11ae1a94096849318790c56109893511a6277c0d0c21703410b5e1a98355127e15ac49b42138b2e3e3c7a58693055e1ce40d485631f1615bc2b68a2282e305c448b8999131e264c45d83530c2105c6109846d05ae271c465899f139a24a4062837f0ada15ac1a989d7092605c418a42d78bc21c2449189c1118a26741a9856d0ad603141bf8f8f1f16272416b863702e31d0c3a387530e2a0cd40b88241011e09fa384c709124a15ac4958aa120e91c261a98f8f0d261844463856b119918462f08477018a42348ac446d935a26944d3891b0ad640b44d7421384061e3c3c687450f4e084c45e89ad134a177c16ac4770c21084e2f381ed05aa0d4c4918929115611dc8ac40938ce616041a0920b094e0e5c0878213139e23244ca89c31352249c4e5847703da024a109c213142e24e44f78a2511aa288423b80c50c1a03a4836421388da084c55d890b14860b644bf421387020b043848a45130224441098353025a18340748b1720411c260f68709116e1ede1a9812d1c611c262fe8381058203a43848975128e11dc10987af8f5e4562384c35303421edc1098477147d11b65188a5d12aa239c16cc2130341043e4d98a4f11e229d44b089f914d603a423b85e1018a11b408786930e1229dc3a286210ad60b640f68a708c5b18b433a84490ce612242bf49b3936618b433a91730892468433951a986360dbc1da4c3d818a178c1af816e8b77428491d42258b1608942c8415f82be059461e452f8abe46a2295c52b0b7614ba3f4ce9520b6438c3f451018902188c25150bf887644048964665955e2ac434a8a868b97142485f43ff83a2199430c414f8812053c71f4197a21210cc21c808500aa0fcc01c83f707fe12041ef81970b96176a8e6d04714260f2a555c28515550496178812487bf182c30483dea387151c92b50ab9c0242aa8d9c2f505e2066a4d1c0410876268a410d1b3104146f618d8323042146e6115802b211d46b68d69050a36f0bfc178823c898f131c96751b5880e48e28d3c3a10559466e23e90be819702cc0655199891204fa8cbc0890b31020601c8080a02705fc8098294a31b04a4364517d852a05fc059919aa2f31be48bbc70f026543268648a0a87c701642a483e2a2e317cc8b1c41f0881237e46f8de4a11f011c58e8617206540462cd8ca896e303b409144958872125257fc4150b56423a36fc82710760a9c417446d88ee031408786df08d9185619386148f830e3451745ef860a08f2190c5ef064103f607e87c0843b107412541f9843a07e254cca9515fe2a62515d0ed20221e420fac52703e90b2e1658b70940f281c51586830d2a1a6c55b515b85962daa8a9c02516d5221680e91cd24410eee1d083ba90fb21f41a688848dc30e0c07486e0a28f131451751439132226c33e889ca23712248bd5119871a0d0203dc07b12051c0e81a90190e05442e2038bf0a2030ffc251411586de045287dc83f108219f441e50f78d261a044c541c98392498a867c0ad20a140b61ab9074912b40b444a88530952212262ccc591f1142b67c78f8909d23dfa44ac4ab095a22524a1c28d128523a641b84dd89ba23a24c6c68713190b8e4bc897b0cfa25f208ac31f022a0b8a852c0590826496a08ac31f234e045283ac6931f1d30e66538c5b02b2334248ccc39123241d40b4929e923330e448c509d977e0ccc5ec508182aa05b47274dd19ba2329c0b48f84a0bf1d747bf503f856a4142816c89d112212bc4254fd9a03e0f8420989fc9f733ee49508c5a9f733ee471881611c093ee60aa81491cfd333e2048cce9ecf036c8914c399ece3ee461c815918893ee60a890809ecf059c83a411581b60452171c2e3245a036c8614f039e063c16206840519813c0e7de8f018812334210cc21d0431032e014842d01952b960ba87b925a1020657280809df715642014ef588fa022474a843b15d6127c25185030c461962777c4430a82407a772c4071f153a6e30990470bd215ca744c1792345086610c80228c1b0d4c062860c8e7718a433841f79d36) (q (ReplayFast.packedGroup 6 0x159c8dd48dba072351c6aa8de51b0d235e34188a291a300c436d48c7918e2c92408c5a108e50516820901d02e60a0c0a28021102110b621688d091ab0fac92148d1880a233e2038ff4919b02dc45acb4b1675205e81a828b102d1b9e3648ed50dcd21d61cf9252885b1014216827119a110b6202842d01823f6c27e83eb1ed235e44028fef22ba21d47278ff9208616a42ec442d8182101445a40cd85a610b408380cc916b3f6c1f58ff71ed222d47da48c9873e2c32463d1d50fdd231620288bd8146304c5528f691f0a3cdc015873903b61b9439381f303de149c16990dd1bdd22ee20a80ff207a100a45ac769203240d46bc47f185a61f8a060c40901811d8e2648340818303046394747969e3a8239ec40918d1030606080868a9b1534894472b850a04da101c0bd23e50306060820301422f1a101ce75040609cc13c82610e7a1fc43958407207639c2101ce850e8e080c68f88bb21c609743b185a7009e22d445b8ee5080e02240318b2f1ce23a941429037103249fc23e8af91c0a0cbc05e814291771d1c1018d1f0ec6013c044827d0ab647ec45a85a7116e101c75248b787d6138c5c09134916b101c74c4763811201cc1328e6f1d2e3a8c81b83eb24dd080e3b1826504051d8e68f8299116e1d8c45a8285206e1bfc39f82ad0b66252473f834f0ff522de7378277206e1be481c828521fe028a3f8c4071a4104de199817f228a1be438790390fe204da45ac4071ce122b63b587692072406481580092065169e2d38ea890eb153c2d580e690330a14199927f206d1fc600582428ea30e5447f829c84931d4412447c78c620d1a3dbc0690e4e43e2060c40701811ebe3049276818303042048c7281833aa413880c08f4f05448be477987ea2b523a9c28d058d1d1623e91ec81830304101472b880e39a20fbc43b23823a52060ce75081231cc74283ed01821ce4371875f24221bac0158747011207dc2cb85a90e8a153c03987530a4e1cac3d341f78e8e09e40448e8507da030439c86e30ebe484419b876d0dd61cfc115805d08321de42a780730f5e07dc2d587ed07ea43220fbc08900e607da3d7c67b1cfa0e84157477981823a1439c87470dd61cfc37290390e4e08ac02e87791bca1e9e1328e6e8ef309e40f58e81055e0e84758864b2376149c002823b06b60d6449f47538fda07da060c0c10ea609dc72f40c18e8e3a14026805d018202bc2048c630a763a5461d812118da08d40858a510dc61f1c638901900e631dc81a8c2681831d1c742805d224e018c3d380c1011201343d78e6500e639ac3bc86e3203240d468b47af80c61e9c5288e628f4f09dc0448b271722366a3bcce63046a366a3b1c5a70b423aba3a9c40918cd1d1e2028e9e8e8b3aac2d08e748e871714247473d880e3a1a239c2870456237a233c0b70082008a231d0fd0fad0d16045848d23490b962fb90b681f3022424180ef816e00ec8bd813f1696066c8d980ef220e03e41a280dd21ce0b92230c46308ce2a242308a8288cf11cc2338a8088c729fc53e846314f50dae8f3836b2445034e3418689114903360698003019919d624180b724322d2c628905100762cec25084c1038246cc94e819a8bc7487c8f84589a196403c24685e286a70d541a9883e87270e4c0398674840f0c74103922c868328bc2c483408e730fb45b14715811a0a62384c3ad0da5019e05980668dc311140278a5e8daf086c2c746b385ea42ba358ce99020a37aa352c40f1f8d19ce2028ef88c6f0bdc18183b488df0dcc237462d804a2cd2314d0971efd18462038f528c1b01d456d45ff880a3daa1b3c627070e0d9c1a145fd8bde3d745ac8fcc8bdf2d542f5cb531ee5179e82282108bc70e1c1a145e18bc20a2c1438d3e8bc3353c1468f0a8b7f0bd42f744cd87fa133218ac35906290b5618c82d48b47140c8cd458580aa3f622b5c68d0ad504b6359812c898f108c26343e388260f8a14dc38d0535030e39480c28aff09c4598456b8b2e2b12297c50310e914b60bf8e0486c70e1c18d8363076912e61c4928089270bcc82944778bd615ca236c70f2072480a229c6d70a85111e01386b68767102465c43978c120c0c1838607052e16521c1c00b03dd0e060ed837f84562dba1b7c75f0e81082e2438efa83fb07f4105802286cb1fc47d784e11f610cd640c8315869a0d6c4b1430d8116120c8a442d988fa10e4219852e812f013c0bc809705af459483742c188a22b7c2294213881a304a0afc21302be05840b2815d18890af6112906b0b150aee41083c6842f27f488e8210842b0e6c2cb82a70aa9084e6ce815f187605ac6374203880e3aa20b1c5ff0bfa28b20afc20302c6057c65242039b3a31a20d0c2f32239060618d836f076505c623e84a082df007400880dc825b12e43e0410f864e168a049c2bd071a1ac415d91a9056e024c3158629021e1614201410f857a1ac42db4093857a0e3435891a905760adc23781c5037e18b41da830d0396067c1b2839b06820e5c33984a7241616040b8810f0126149c2b6856b0aee06041018aad14ba260448889cf157a124c0d085e3025a03140b742038406084c1ab835512a9084e7c78f8b0c6e1a4c71789c3025a25d2101c98313a2291c16c891283430d4c1aa89828303285c4f78a2505ae084a0b8c2bd071a1ac48d482bb056e11bc0e281bf0c5a) (ReplayFast.packedGroup 6 0x485c70d40d199d2362c11b8d8c80632ee45dd903b1729001646790db000a09cc13b825d1f1600c40688d8504ee09cc7c581510166153440c825d04ee00940448b471e663cfc16386a705162b447a440d197c620645d1403184e63e2c3018cff10323702002c03d004a436c301808902f605f40598005048209847c5815100621edc59e893d0a9a3bc477e82c70d4e0a2c5688f068063054405990db01122f5c5d18ad700620b4c2a68c190d4e10ac56880d10e06308a002c60302fa02cc0ec8029000a34d41c08d48800b00147608285058e3bc20eccbd717c62e8c01881db206e013c84a417d811233fc5da8db512d637ac8dc8b2d1bfa4a4c6fb417b853e099413c836f102205ec4bf80a282f702cc01e827902f6349469d81510f6d05ee04480051d72294416388df1d85001601480b30e7208ac1bf91b90dca1b8c07882c303ba076403487270ebe05f40bd921b0c02150c3c787930f061c841688109000a033c2f28528902309e486d8265102222f45d047ff8b521ffa45ec0b3009e40dc37c8925122d204686d8be086df0f3486d856704f20994301897513020dbc45e8ceb1022340245ed16f103236a21b7c60304ca260413c808923f6260c45e8cfb0dc60dbc67b4983a2de0a1447381371b5126060448da519da36ec8dc8b2d1b8647ec6df497597262ea440c8baa92e346e46fe496b976a36d48b78dc0919f023c1e688cf0859258e018804f0db5233e86d8407119d01ae11a810b00d5233e202860312c609b4138826904ae3e2c7288c151be23ce477b804d119d258e202860312c636547128e511782099470c8d0f050a0b1c72349398052076c49c4963880a25ac4b189711fea10144ba8d7892ff00a402680b3070225fa4bac279079a25d44c08983224e3b2a4c1c285058e09dc77649818052013c11b897f8db63d2a4bacbeb10322fd24b8c6031b9237c413c8dcf103233e24b5c40512d6099460a8f6b04c202cc01e84051f1605443db825d1ded25ae202860304ca37c24b1cf0f1e7209e401e86031b7a2f740598f1702a21edc75d893f927e43123dbc22b0f6e1ce21c1c03102d60b4c1c182d321f124e6115873905a6408a2fcc5f90d911ede16987b70dc9249601891da917b33ac39c8b928a9b013c2a64603917a4b1c301436b98a20dd405b848320a200ec04490db030a06e40e080dd09420dac90c825d21ce3a4489e4603917a2bcc301840712c60f340608939124a22f4047896b128e1d5a4b5cbf1178a09b412b8f8b17462f8c0a5817520862596199917892c724e4492803b21b6435c8854939917a2bcc49c47bb8f7644d249cc9390c07017445e82cf879a4b1203fd1b900fd0a2627488c680ff00ac58f822b162a1b9437180f1058607740ec872720321d7c002901d242201fc16782890c0603ac2294947928e41424b0c3cd12ab023c3ab493f879a0fd249cc407127104ce0ba8333029604ca49cc29f124a22f4828808f127202b449f89478fd601dc0fb493f879a1d5a49cd0db15c224e460c493d9a6a09746a4493997462f145968c0c926f09c45ab8c82925709dc13c90510fd610ec74a8c8300ee038417b922c924f09c45658c82924b09dc1e6808f0eae22f41e690db2589245e40c8bce919f00a436d48bd880a233c04783cd085a475c86d90dd04f214ec13288bc922741cc07049119de245bc799490fa4de40da105c4150415243648684051d9524360269195080a3c3a485c90b0ce719cc1f6890d22de101479d490d880a35f2485c4051ed922062038d56901b370481b8dcc8efb10146bc4779880a3f6a3abc0c1085a1d5c3bc877d080e2202184c3090606064c406488187d613f40318ce115ea153c619804f15da336423e841500e6457400e8c5b02ea410c37d86fd20321d348138769079e0f4444084190886150462385970b1610ec74a866b23a524165648c468ef3101c3ab80c10ef21df467083eb09fa013c67188230146327c12c919519211df63ab8cc88ef330cc3abc42d0eae1dbe203877901821df4051890515da3ff40608aed07d613f40318279170a3e241388f6f190637d4018810711ba0b4c38e871b204e01a439390190ede1dfc80e841900160a8c0f749059fce030413c8fe11f0613ac94186fd204e09c47b180972492057472480f91bd11df60518d731b0a0fac3bc80c104f235fc6ad84450efa344424180f915d633f421c859311ff057416982eb12a11de620388ff01461de44828aa3011201cc60e4905811247ec2ad80731e8640ec7b94779818223fc051841508fa018c02e83ed0056241408686c502e620343bc4905811201cc7f348ff880e02240398d8491e3153c3f648ef82ba025a473cdb500e636c246fcec100e63af23abc4070182237c02783612006028c3ab825711ab46547a1475781463dcc2d0828b206a1be437f901920721cfc3b48de52176235479982611f150d8621688df01820d84138804f04f2028c3ab84fd07d6208c8ca82651e211d5e7b187571f05239627e88228eaf168440b4361818209c405182791fd23dd47c684fd15da0e7c7ff847d11c637ec08382d302ba490438e871b00d21d5c80c877f06c2410c82080b1065e487472c48e388762baa46fcd8504ca236a46ec39f2481236e05180c104e2236a464c8c91eee0e8c7a548db9ae60fac6aa8d870b42490c46d876a8acf))) (q (q (ReplayFast.packedGroup 6 0x25c86d876e812f05ec00280870062120c301809704ee09e413280ad15de033c2d48d371f1e352c6818939174d033e3018031000a025c13b915d04f209940678d3119f635145cf89391f11033e067817d14a22e820becb9d1a8234b449c8f82819f2e4c67b804d116d025e04380ad079a02240bd800505a200c43018097019e101c6c040cf880e35d45288ba2812f101c67f403182fa00c404b8277019d09168af84eb0bb1025e0188097000a45747b18f6f012e180c6e58a5117dd025e04b817d82f6001401882770ac2023c1e6810921b60d82084c48304ca09e404380890ace02b4201807f082d040e1149036812f05ec0028031090609dc1e6808f0eae2bbc86d915d0ac2013c301808904ca025c2d4810302fa042460d82c31fc905f6027817d206e1bec3a691351de645bc608417d9e6a29445f341039b6e2edc8b78dc4812f05ec002803d04f209dc1e6808f0eae120c57790db22ba15840278089012e040c7c48109206e0a1437f927f0e7e0ab41d0834f183605f477f410997be237c7a08f3109f6231a081c17b000a00f413c8277079a023c3ab848315de436c02788b71f06040c81b82850dfe49fc39f82ad07420d3c779817d1821040e75c8bdb05123cd204bc17b079a023c3ab90db009e180c0448097116e2ec4473916f1b7d025e5d78dad22de36ea018c4071ee6040c13984071f16097401883cd21b603043018097053237e480185ef0b6605741458948812f00c40818407012e05ec084800484531bfc1428ae28213097413992db090602248718b890211025e30183cd21b603041398f8b1ffa13ac04b815d1bf104268b68ad10405040e01880cfa1b62582018c04f02f6001430183cd010e02b4018827304ba01fc20380cf0696040c0848c23181a3064271882282130974014810920023f8c79f810b1355042612e804f14a23ccc7f69037050a168441186fb153e1d342549214820709740278103181a2f8c60c87bb206d040e12e810314a20b1c1428f3e820700a42ba82731f1609747998b7d16f240dc14286f90df61adc81c83370e9a04240818b1d243608a412382450662145c22940cf809e37ac40687bb1bed01fe56e85050312482c07b917309a100c60bd8005010e02b40278603080e00c419f807f1da22fc47b28f79005646548688a5102163c4c3728f7104c201a456e86a71f1602c421580ce80ff05ec0028483030a013c1e6807f184630342d0828b104622dc54f84d91832197c24f81892136134203fc17b000a0f34014807f15ba14142bb86a70312482c05880f709a210ac1b6829b1f16440c080914f0d6e1b9414580691e0e033e16980ce80ff00a4027817b000a4b6c2418089079a105c201836f00fe3bf480091951e7d0dbe2418787049e48f48f38173038202f4078872504562cf219fcdb5176a25c46e64031880e05ec0028087015a013c3018089079a0b4419f803106972fc47b28a511ee100c61e6808902f60014168803100fe3bf460c916f1e7d01fe03f8bd720762f8a03fca51122100c61e6808902f6001424182d1007a09847c5834b1dfa30647f1802b04560b4c03f8739021603c429386e502e60f2c0348031027d0d2e60e8a511fcd0cfe6da8bb51b9a37ac6fb90f10e7100c6058803085a32b748fd8505031203dc3df417b811e0f340bd90db085905ee203840502f6180c13482771af63dac6f88c1504ee09747ee8f3905870a14163417b82f60fac3bc41dd808a1b6a0bdc77d011e0f3421690d502f5051619f814482f7101c0bd81dd058617fc132890d12150b0e16184051ff646e477b42c38c060994339828b237210146d782c71dd909062028ff683bb436c0ecc405182505ee00281d902f646841328603080a37c47f88a511fb905f6014873904560b4c3db86e500164a2a0bdc1d902fa17fc02e817a82fb07640be84051e7208dc77b41d9a1b6076413292c283b3436c961817da1b605ee1e6827911890016203800480d7023c1e690d50ead00160028269079a255486a800580d60014684800500d638ac0bd804d119e022413b8e0902fa389c0398e2d232a0994709417d80d600140bd86031b1e2944711417b82fa09a41e6800500d605ec4aa417d800a01ac0bd8e2b04ee25820bdd0db177a09c45e2406b880e01aa068cad10d4d01ae035819f011e0f343ab826900d6067c1e6808f0eae0014068406b879a030486a800500d6034613b8f7280d70f3406090d521b60014301806b1e96098413c8f1317e2373476881db009a00a40598f650daa1b8c11a406b879a030486a90db000a180c1a5806b19de355c5cc8d2704ca25fc69c406b879a030446790d521b60014027817b016605440688bf11da200a4169806b1ec9034686a90db011209940688f1082f70f3406090d5000a180c6e540d186660544059854d009e0d2c068897f1d9a15dc03990650532250c76940d1979a2fb48ca807317e50016203800501a209dc72b4005800a0f3406080d104ee09cc7c586031bf23f9c08384fd10ea1c6c80c90431b0903461e68955000b101c00240318856033a002c8cf000a00c47258d131646180c6cb90db178a00940448a51058e395414586a715a23972018c27921b6099413b80050c0600c4068817b1a0a341c49c8d0a82f705ec7038285058e38320bdc8cf011208dc39c91b90dc6387c3af80731c2e) (ReplayFast.packedGroup 6 0x40dc79442c99e461d5c6ee425b9e4e385412d8db8817b00146b786c3017a033e00280a320763ca205ec2cf0ce610f408e82c9100e001416482631efe3ecc06780bd088a3f12067c6ef1bc600b414940bda5b6001480c875f2082033c90a817307d227d45b68013017a2f52164c005079a0fac16486d50e964b1c3718b6908591b8e02786e28e970b2458d842c8dab0b245b3842c87d700147e2800507d61bbc6f1802d029e02421f5c04f000a40648948e3e84a3382c8948ee2823b10f41678673011e00141e6854f082a47ec3d8922b205e11f428284310022007c405827b224614ec862915521c614bc50983e91ade047403c825104220b9c17a82f321360a5c86983eb02e60a248208541165504765078f7f002e1f643e9811d0fba42cc1da874a887b19cc21e808f0156001429d915505a209d42a183b71b4220ba21ec0051d1e028c21e8673000a00bc227808b1ade013c3be817922be1b5437c86fd0de21e04048816123ee4b6c7bf8b67225a37723bec0051f89113e0028d6f0d6e1be43788091029238fa21ec6c30ce600142a78415205e10c46b78e3f101e3ca2216c039022e4a5421d8e95089e10f2167c005059e3d72046c08d23f50b3e0028c03059e07ac0478005079a08ac11d83f5085a1de61f78fb2859f0014167893f17a1047e2df811e859f19cc00283cd0a9e0b3c1fa912704763b7c6d5824707de29443fa91fb1dc50b3e16786728edf430c31191ea86cb139c1b2475782ce4432061c22b2296439406186fa8e87082c45d4739846e2efa061c0c300c11c860028c2a8e07436c6154673800a19cc7de46e3a4de44a236ac02d02b6406c8af46c3800a3d72339c40d0ce600147ae827119811ade027800522be410c71e4673800a3ef40b48005081a161c13b80a30ce609947944673800a013c13c8f7f046e300c8a5828503b61be437e9039204e090c1998e3f22ba436c7e28e8f02f213844df42298452452a213c48f0a46109c011465f84ea195688b91228c4302e405b848e8c07346c20146018c421aa432d45ff81161ed21c1c0690e4e0e0a2f7c58f210a0a5a2f2c5f10ae5176631187430cb5172604591908b0f0014660457796be3d2a2a1c5431efd091e1238c028a8723249338e7285370a6c36445298d9215cc2f99188853745c42b9424796ba3d720bdcb5d193d05a60028d6e812f44040f0400588120012018d08302d249e2002c407006200141bf8096806300142a18247009e05ec0188cc911ca327a018c29b080e00c40028ce0870319ec2884031806212440bd819f012e00142a7853b04d60b4413a80ab11920edc3ea80730a52165c2b9838109d6221c2b3c49b22450e0664e85a9070114a6018817b033e091c00280970a7609ac055827505a223241db87d500e6013c2b08cd90a5209122a9c53b05a10fae33585c882f7101c002809702f60dfe1358ce085a316ac478417b880e05ea144d0e300860f2c92b91dc82f70014012828919c2091c0188005193e025c86283eb05a20f34060800515ea05ec1bf855319ca1da43ff437f8b560dfa2a9c2d1079a030404b800520321d7c8209037242a05cc221825f21a6323a2a1c3eb199114a61f490c519c10b46168800525990b46168829a8a2f10cc89142d1879a0304018809704d6001466483eb1866013c1688c9e896311f4577445f8026117a254c553235d114e2a89256885b02a442d438199be01cc66b437f8c9623c428485370a620ef432a436f8eb21d140b984430b0e410203fd22b00fd039e2849298812f001420492a706de028c073804d07da0f342048757012e001423e850519920dfc671841518661b0c37190d107010dfe015800506fe0e065708c4686ff0fb400284070216338461989ab04b232421b7c409000a33642048005254e1024073805d000a0f3466483f514a21fac623433f880a335207bc405185d039e0518407079a10243ab8097000a2e3c6708c33007202949538005081233241f5804f079a1d5c04b80f70a0a0964648919519c616b42a780e700e6339427d87d881ef001466483eb009e0f3466c8b2d226a22dc22284e318b61d9419f896d0f0233948e6817313ea12c407b868511250db621d920086c3120c2e5434b8082419a04bc005012e0cc62048c9e812f102401883cd0eae025c00282890536101c670833118650cfe284864b1122164c227847f09390cc61f58005009e0b460bd882319b213ec23e8aef19c90a6e0028ce28513001466440978812025c123c005186505f63238572812f10240518097000a0f343ab8c9f1992101c670817b19b21054218903b192105ee1f5804f000a22dc59685a918b633942418aee828b105402790190ebe0264820828302e6163c87590d28213153c57f40cf891a051204bc409006101ae2028c9a80634a9c002c00504d201ac002c00507d6023c1e68c0b21b61d5c13b84071fcd001600280cf0062025c1e690db011e22042b0827706c100160bd8005019e025c01883cd02122202067c0970c0600c4002817b019e33bc1e690db0182120c6a884071aae09dc8ae8aeb04f2349c6a984390b263d2c22288fe819f05ec0028087012e00c430180ad01120f346778b991aa20b445288d52812f05ec002809700620f34067827704ca042486d88da819f00c406740978062025c13b80cf880e361204bc3cd02f6)) (q (ReplayFast.packedGroup 6 0xfae204812918e50f4e2028f0087a3046c09483cf87e60f8c13780ab221e4094825420785ea44fa08dc11b00063e5a099c8c9105d046e08d800308120994659411b80063e5c08d82790269046e0018f970006358c001811b026604a40608f511ef638d478e8f9f073e052c1428a548267028c00181350252046c6b18003026619d411741338a9e40bc0608003009a43347a88f7b1bae3c747cf8fa705a6041c0ae828502f2246c4a08b451161046e137811b04e204a400183cf1dae357c6568f7f1c663c6c741905f005e024437790150265046e137811a826b000c12a411b84e2000c09a8207195a046c95142078006046c1034135800609c4094854f079e357c6568dd51f223a0c6d0813501221bd4817902716fe3e521e7c003078f09c412a4393884e123c21190a48253436c094422f880a3e8a094c12907260fcc02a84132212065c40483e307be10cc3d9822f059e48ac13d422fa2b608ba1c9c00305933e5c12ac409196504a612a82c907e60154884808510120f8c29b841d088204a408b82ef04722d821b5c3e3059f418c5b0823905ea1142094c08522120fcc02a88090a62104c1ef82e5083a0f8c01c8129022e2d8411c82f5063a11440b782ba8593000c16492a319590b260018206857b0fcc887904b07c6409212ac00322b6095415e8cad0006456c95182bd87e6104c1ef822e84ab456c2d680030a9e095407f822f040d096e48c87c882d3153c07f8403104205a212ac413040f10142048cb0836f045c74a843b130a081c0704169890a17941e540bd88aa0b3a026c2eb0bf614dc1d7401382b23d7a001c04d04e20134135804d04de19cc2c380030116153c8fd8005009a004c12c8169017a35ba0b4cda1028b10ec2f140bd800a02f43778091137a00bc09a811b17a102f6027800520323a3c8af8fc48027000c0028f7f02d200140098167100e378a009c00500261bbc04888070269004e027848315de022c026915b0b5a00141e690190ebe410480e8173050648f44fa8393002616342a0860907a20fa41e3877920d60bfc0288c02800700140018c55017a103471d40bd800a3dfc0018c551c1600bc02685ad0a9e02f43ae8e0501221bbc37a90271a1a1d7c80c8005009e1adc820901d082a11f40b9828311ee1d642c78e450a820e8c1e98443099e13640db84691c7102f6002800318aa382c017804d0b5a153c05e8d0d028a1bbc048814f15c2364a001c673000609542c3854f08fa10543d9804d0b5a03fc0028f7f22b60f340aa8ae10fd63a5421d83e90a6214dc15e866b0bb635bc897804f11ee110c37783cf01221d84017870f1d6e04cc73042558a9e000c8fd847d082a1ecc0028f7f009a16b412a81550f920b243f182b1056a46fc3f387ad069a1f9212acc7b1882322c4b18c2a826b00bc0168daa800700147bf804d017a1d7412c8003197e322c63592590e221bf48218c2a8007013412c80051efe000c68e8d2b1ada34fc017825524b1000e00280031dc63a34017844e817b001402682591c7e456c00283cd017a04d4580842d258904d60028cc1000a3dfc0aa80031f8902f60028f7f017a30ac6958cf51a7e055401780b3066604d404840bd800a3dfc02780bd009e00147bf81550006096c7718de1005e1b6a001c54d0f72000c89240bd98f631044688c8a809b013413b80bc823b056462a40bd817a161a026c04d0ce5023688b8912809b02f4002808d023a45746a78d2b009a120c615915d1ada34ac6a783cd0e0603e468e827919ea3dfc169839f02ba0b244a686b308aa35a4167c44512a10b2617585fb0ca2128a08ec08d000a353c04680051a56153c05e808d023a1c8404491fb009b00145cd8d6d1ad201343a083ef0ece1bb4592411d811a02f4002854f0e42022486d91fb04f23dfc1328d1d1a1a35b469f923109ce35a2046c0bd000a0f342a7804f011a3264763808923f63d6c08e82c917d200ac7ab90c714a239cc1b58dc685933d6c86d8e7301f209e40bc915f1b8e3dfc37e815d204e2bdc7ab411d800a02342a780bd193202248fd8f5b009e388489486f90df61c3c3a6811d17d21d047ab411da1b639cc13c8f7f24b20994785408d817a0014046915d023a0b246008ee31f620fac65f42c9809e0014164843d01f20b3a21ec04f000a0f341b582cf84ca10f41678ede887b001421e90370df61d343a08c02887b00145ec8a511b710b3e5fe8f23059e3772164cc7b171a32ec015822b07de1d048898b1c823b4574002811d1dc632fc132903b1e4d047608e8587000a09e47bf915d01f23a3c7d98de309ce23ba08ed0db0b0d02362a780bd023a023404491fb000a0b246008ee31f620fae1f7916f04ca3c9a164c54f017a0474046800507d60b2413c8f7e85930014164804f000a14b489486fb0e9a1cac21e452d800a1ce470a443d9e461d045ec43eb8a9e02f408e8265011b001463d8b8d197631541f786e322de32fc0468c8a823b02f4002858721b609e47bf843d023a410437e878104ca0fac81d82c8887b001405e858704f23dfc2a7808923f6436c71e8e8d0d6e05d40a582650df211b479343eb9cda38549258f2285930b2470542cf8056030a164c72b1d6d04760bc852c817b001433986c3023a02f46b78005218a455413a825f07d23dfc16482cf1bc21d5c79342cf809e001489a87670e02) (ReplayFast.packedGroup 6 0x8ec364816908822c242fd85ed009642940f483d1214a16ac2b7819f07d202248a487c7090a00ac209854f0ac20124128829700ca13442ca910707b602fc47e40658b2e067c209858109920f9c02280650dd60cdc39f876d0832058c157806710ae218c0d7886080cf024c0e88101030613bc27d8f8f1be6394c18a815100cd060e7c183a1062a37b47ef816b125d058e7bb84f509f63d82025c41307b20f5c26284250b2a46c447e40498b2e129c01580892292104c2a7856109b212ec25f84b70832058c3b5876d0e4e0cdc0328001163a00240228049009607bc1f382bf07260c3c2c183cf06f60bb438c81831322266c0d7899884a3063433784d083e304d4044914902f60fac14d84850416104c2b080250236153c13283970f8e463c62986e71daa0fa411d854704a223842cb85ab0ade006c0f28b070c7e131425b859505060a5c178838920d20f445038f8f1eee27a4155831503e1108e05683b710ae218c42c885d0d360d447c741098826153c07f80892292121410581090cce162c1128547052e176c1c4864708ee1b2a14dc13504ca046c0bd8135053616ac29683d107d6022420991490bb208ec3e3850b09ba28744fb84230a82123a211c5c50846107c1758613141a27b41aa8f828a8315b48c6452d826a099414d85ab026a2c1c26e850b0112104c8a483eb0bb2046c0bd8561004a153c1cb85410f8e08ec1e8852c8a83346c315856d0dcd14b64fb8a1f143a286c234c67d1cb50a6e09a826505350e4e7a582d319dd054e6aa8e291ed2372c0a98f6e8537046c09a817b07d600f4234854f01124524209829b0a6e08ec1c980590bde0f6c292d1632425133e056809488d3104c2a780ff023605ec09a823b011245241f58d1b0ac20094213853704ca104c07f803d1a3602241c980590bde0f6c90991eb0c56188c3188591052e0bc41c486190d96142c26e8ac31eee08ac72d89f68727104c1c9862b0c46162c112859104460a5c75f82f10712202430c83bd0d96142c5618f77045628347f5443d8c46176424786210c8e107c879439388260e4a1f5c11b02f610f411d85ab0b2e04d40449149091612240158561004a081c2b7856d089e1b243d583eb07d213742858441083228742fd876d13da0cdc1af8001163a0314678444f8ada1b2426e850b088217ec49a897303da254a103c0892292104c2a7826521ea10fc1cb856d2256081c2a3801b11c10fae5ae83ea840f00f4245848d09121b9c310863f2016081c160443d826a1584012817b02f90fae7b48f4b02d6372a0bec4130a9e03fc04491490b9214a4132825102f90f462028aa484a3104c2a3852503ca17ba0bdc271026b046c0018561026a05ec3168ed7166e31ec5e88413004e0fac18683d11d8e34ac023843d0cae0944048814f217e36aa128c6ef20320944218914b1d6d10f608d813502f62f44695804707a231ec0018ed707d60c34705802708263dfc2e986ef20320d2c12843d182f604d40018ed707d60c347058c7b02362f4401385610c5a16b413782591a563dfc75b804702aa0244377901922220f44128417b826a000c7cb813519820fac09a811b02f609bc123823b015209bc209854f04c60e5c8ad82630f9a452423f84810cae09bc186854f231e44b42b98597104e053c93a8dc7155636e20bdc02f07d6104c09a8f7f02f60d2c214815501221bbc6b787b91f8910a61868e3e82f7046c1f584130a9e16b407f915b02f6096409a8f7f061a300c6b78e3f1f8a3ca40aa817f12ca0a52213c76f0ae50fae09a844282fb17240be912a826b04d405143d185060f4209ac409026a046c5c743cf8fc20aba1a5c43104f505ee13785ad0a9e01cc23e83cf07a2007429b85310d5a0dac3229250826b04d420492d307d60f4c204811b069608ec054817b0f9a4524240847f15ea109a1a5c3eb07a6102412c826f061a00ac62d8c33194e32440bf83330d8a404c08080b101660d2c62344278ac2009464f918f05a23a546728c47199213a408587990fdd0fae20483d302360fac11d80a902f61f340398cd887d7096413785ad061a15840128cd918b6329c648807307a20ccc356913687a30f3c039801d0826153c07f91bf0b1e19ac2a3853706d50f3e039801f003a104c2a780ff0ae619443228b2106d711f42ed844b086610a2094c40d1eb1046e08d836b089e0f4408d836b061a0fac09483cf20bd0f461e8836b07d61584234843d0c5a109c63d443d823604a41e7811b06d611a402a812907e64614267880905de328421e44cf87d63dfc1b5807307a2046c8c28427009a1fc4620446982360dac02a910907e610cc404900b08790f4608d836b07a2113e044819722910f4609483eb02360dac186844f07a2417a227c12907d6398408d836b230a065c1e88d9f009a45243f88f7e86d7046c22787f306d5113e1f584439f7a1034660443d823604a48878b61056602aa216c71d0e361c3c80c875a87d70fac2b0802502360dae044803306d6104c1f983df05750dae2a7808921c209c402a910907e6107c1b5880887d710241f544278236104c186812908fa0c240399109010a46141e88439086614c46c885db084e1f221f5c11b07a60c3409483eb00e6028c8c283d1009a311c7dc87f1194d109e055866b0b5a0ac48df43eb87d6046c1e9830d19b2316c66491851209))))) (q (q (q (ReplayFast.packedGroup 6 0x5be525835114ad055e444888b0d0a223a075c225052e164206dcf891f1e13a44a740d5877229841a68a788173211443e835106b621ca033cc39210238c40ab8f8480bf002c38b81a30a9e104c0ee800b02de0b6c170804900be02a42a791230ae6036c0e781cd0d7e18040f2405f8092068c8db854f08260774842800b02de0b8416280ff03c6000c057805f016e02e406a84010bb6204c412866d0b220e2441786df034e39d202fc0af058a07ac2b0817b0802097c3e48839104e20940fe83db07ba20c441a80eb083620cc06d881300be300c5f78bf700ce304a0d1c00b02de0b1402481a2823b04747bf41a38826153c07f81e32246109c2b9843703ae06942c8416d8b7e05b411e416f8092002c38b83bf02dd05667c7815903450796934859083bb0e641ca859082df104c2a780ff007e078c8918085084e15cc21b801f02de075c108822520ad05b63bb86d682b305b40ac8cd682db05b40aa8e5283af17cc38541a3866a25644a6895b035e252a0c1c183197a05ac620418382da059c6ef411d942a047465e417d8a76002a0bdd12b027d05a6351905d155e1a24543415982b2318209ac977023725e4342897c8213096c3a140c3915624842388928812749cc626816b19ad019654a8a99157e15ac3488a96809309ac00540139fe61d1a005c04900063e5c09a82790092046c09a800b04e2091c11d854f16a2022403991491efe004c5df8c0117d22e6c132817f17b21f1c84e8991050a276c84983950c3e4292009c0491efe04d400582710a9e2d44044807304ca004c7638d2b1d6e3b8c3958e0a8027002c2a78413026a09c4044914916a209941cb801b00923dfc23f848100ca004c1f48ad90852054458540658016153c09a808922922d4413287c700923dfc0248135001609c42a78413072e006c08d824704760224039893100ca10a200dc1a31905004e009801b02a233d48b78db880cb0ccc69f8db922fa3c9a00dce211c2a45bc68640139b8e0544710400b826a09e4024811b00162ffc09a808922923dfc0bd823b048e004c5df81591efe09943e3909d1261004e024811b02f6091c11d800b00ca2f42005c13504f201240bd800b1dc23dfc08d8247047604d404491490026382c0ac82651c163dfc75b87c71b65004e09a82650092002c09a8d2b008e05ec76385610c5a046c1238eb7050a2bf42cb817c801704d41328013026a00f4061802b00923dfc08d817b048e08ec04491490826153c1cb87c70016006c1f482bb0b8e2c645a081dd1615006e09a803d005601247bf8109163a1b94393801b1e4a0e0c6dc401b8056076c8b781ef05a6371a005c1350112452406187c7023605ec0098049048e08ec00d85270a6e002c1f4852480173dfc0158109163a2c54372870f0015006e8c690b10d91004e09a803d0186012408d817b048e08ec20980890a9e09941cb801300360fa45b582ba803704d4044820b229209943e3854f08260e5c01580491efe456c04988210a521b9c2b785470212238458e81d700360794372863f0e4e13140f78595059a0c5414b838913d1004e09a80892292030c08d817b04ca1f1c01e80491efe091c11d84130a9e004c1f483e324261eac29185f7083e15c42b6848f0bde18ac75f859107c20a5c00c82f1071248b430c80dd0d96021c8d689e9038e137418a89ec802704d404491491a3609943e3854f08260e5c01e802b00923dfc8ad843d02122c7437286eb0e1e1c9c39f800b162a07bc2938315084e2e1c2cb850b09ba0abc49a8f5902b23882005c00b03b63c9470a80131e4d04266b58d0d1c1e34fa061c049023605ec123823b00cb456c2a78413026a09941cb80892292122c246848900923dfc8c7817d02121b242d5856f089e13742858441143a17ec1af89ec8093028c09a827900ca046c0018bfb000604d4024806504e2022403980c31ef63e9c71a8d631ea209943958f1c8187000c0328135009209c40158d631ea2011c13286751e3a030c6eb4065826a09e42a7811b026a01240448b5104e20994032807302d22f4c5dc8bcd179e2f2c3958b9682d304d4044854f00922d4408d827104ca104c1cb8065047601cc0b48b5d030505a62b080251e963b346938e091d660ccc80980b31906369a032c13504f207c409a80890a9e01245a8811b02d20994039806517ed07c609a811b02d209c45f74169826a09e40b44183826a02248a4854f00922d4408d8561004a09c413287c708260e5c23f848100e600f48c783cb05a210e424a84991c02108c2b9854711c2006c31f900b098e114422d81d105ea49a42ca41698a9e104c09a8561004a01241388089229209941cb847f090205a409a80892292153c0248b5102361584012827104ca1f1c2098397005608ec23f848100e6060c11581f1007a463c1e582d1092a081c6a38e1d1cce3cf2103c22b22de35fc6888d8909d20ccc4fb41f19ab645bc78c41838ac20094138854f16a202240398d551c523dbc02382950df60cdc49b8dcb21a23d8a0b4c3e915b1058e3188342809301240514109840e05f2024c13504f2000c117804902360762049c5ab0211019e5d08bc317c22f1c14284f7073e0532032cba1182e2f0c3958be0809745cc1c78342809304d413281f1026a02248a4817b07d60a6c24284130ac2009408d854f072e00f441082bb099e) (q (ReplayFast.packedGroup 6 0x8ca05ccf7f09c63e22049cb7508122bea02bc88911ae228200ac00b0a760052025c67d156500560d1801502b2012c02b81530826188c32a800a80b3055c02c869f0d1a229a02cc89f0d12228a02bc0490096015c8269055002a05640a9800b0ac2024c02c815f01722464099818c81273e3c049882f107e08041ad882a817341348db90550826002c06d920b0682080402c80b91f1d036e00591b720aa104c1009149017204e43b18f8f03f21e5c02c40b59142227c34a888880af012400a81590096002c084811f01b628442b780570376072485c838d070e097c08a816d08be04f202bc0db0016012400a81590096042408f819f0ac2097c02b891914221f240c687c72291015e0848049002a0564025811f0a9e40bc0888109011645242a780490016097c05a80db082600540ac804b023e0efc0c3813b02721d8c096831f00ae07f2096c00b009200540ac804b0212047c06d81bd1422060a06dc1090ade04fc0058049002a05640258109023e036c0e781a704b6097c8a487c7025a06b40b641a780e2122428540db8016012400a81590096042408f838b03860ed418d83270bae0adc8a4813b01b6060e12f816d0312069c0e68093030603d415441cd9f1e42b48a141a7906e20b44158353215905b648c81d682bf097c8b941538116096a09fc049002a05640258109023e07540e6813f12320624285413f809605643e491490976142a08fc3b702be20bc4648e7f0ade20fc1ad882b064220f434a8eac821300540ac804b0826002c8fa80310f9207c2038c13f02820d8c22f404b80161c5c10d85ab0092104c2a7804b20ae0ca48db82fb02d9012e0058049002a05642d5821b023e104c2a7804b0752081c355822504a21642025c00b009200540ac85ab0436047c0f184130a9e081c323864122fe117c12f804b02a6074c0ee83bf034e04240384153882606f43548507027a164448c82830dbe054a08fc15f1c06047c36f81e48437002c38b821b040e16ac0ac80490826002c2a7829b03aa073c35582250b22097c849429b8436081c2d581590826002c2a786a90d7e08942c881cd04be0124849421b840e19042d5867b02b200540248413001607ac2a7815f077e204c10d91b702da0cac18e8323107a20ac4178311069a20b412f804a843716ac41d84130a9e209c10d86df05461aac41482250712094612f829684372fbc73a81051b9500c60188dd0840f153c53341f18c46197a0f7c40d193107967ae81df880a3da2018c031188e05ac66841a78a9e03fc32386412256012c753418b884a008a069c0d312d224ec150894881a7034c15282a31265034e49682a71289017e332805f156a1a7c545405f8d321a5c3488a88807f19fc34b8a8c802b002c00a8f6700be15bc01f40599152034c4ae888a807f012402f85ab00b2002c00a82db02b2062c01f81de8317073c5c581d4807f0b6c170915b007e078c2a7919f0316006400b80df04be02d48a4820b0e65062e2d5915b03c6104c2a78143034e097c0c541a78826050c8ad81cd034e0d8c0cc85da83bf017c2d5850a83af20b441e883f08d221020c6c82d107a20fc0d7882e83170de40c6818b03320c2c2ed844b214905660d18158834f104c225848507ce160426b401580161c5c00a419d85c643dc4c689888333121c9284159809202a207ac4e909ea333a06dc4130b02451c1f340158a9e0124005803f04be02d402c805f0b56456c0f180db01ea0c048db8211015215bc010801f002a03748a4841f02b21f1c0cc838d0392067410591ea833b114426e889518b220da0ccc0b9034d05668cf85890223142c0e940f581b6153c024800b007e097c05a805900be16ac8ad81e3082607c407a82110ade415405490b9039a415c2a4821b224647ac28585950c56494207ac03f0042077c08840db80b2017c2d5800b007e012407a91b707320e441c5818d042202a42b78021002a02e406e8f7f037a27fc06d40f5801603d42a78049007e097c05a805900be16ac8ad817b141e075c108856f20aa4134005915b01ea05ec0b9819f0b5615840ac80a9033a06648a484c9097609420ebc021120105ee01f808b016e37fc83d41438c1648d202cc00b0e2e016205ac413072d016602f85ab22b6002c02481e30826153c05781d705c20b6c05a801700b208f412f839700ae452489587c702860e540bd40b580be16ac0eb800b05c20124057915b03c602d418181e502f70edc0bd8401105e232473a8e7f07423ab20f2c049016a46dc181805f0b56075c00582e1015e456c0f18391072a050e1db8143080220bc413882911920a8473a4143816e44ac0a140b580be16ac0eb800b0092456c0f184130a9e097c05a8397015e0edc0f890cb080220bc41688c90a86381476c81ee816b0124057800b03ca064c20080b50f9207f20f2c08b0f79075e02481d7236e002c12f805f0b56456c0f184130a9e07941cb820684a343044544207815e0edc0f890cb080220bc415882d0a860d340f741f18686283c2e0817b816e05ea0f7c3b72196100441788c90e79079602481d70b7e46dc2a7819b205e064a0ebc00b007e097c02f8211003e452402480af0b56456c00581e30826153c1cb8513224610fc8f5912b0416100447441a7a3a23dfa0d2c3a1150d068e38b800a82df05bc52d8a6e82df05bc1ad835514c5) (ReplayFast.packedGroup 6 0xfd4228851f07cd01e633d8ab324be41fc0c640458b3a067c33d800300f2011483f88a3038e07040e58987122a2754549831301d204d405fc4910ca2126c3098aa71582031c2388775085d0116001859d00f219ec0d281a7034619dc88f873b24be19c4147830105fe0bc42b986f70ba21704315826b04b248f428e906900e2128c21d83c1017e008c02280a31e3246546ad41a794264a1c74d41a5800604d403c41a39146072c03240798cf601e40cc40fd8cf603f20cec00302d1066633d8897056a03f607e818da41a017a0c1c03f056a227433f889a807f00fc1be8a8a8273000c138813882d3102419f41398812338a09ac67b0a1503d639d86710c56100a075c285147103560d28e8081270edc4648a8680fb379439a857a80f341fc5594067852a1e1425a4049800602d403286f7015219dc39d867105fe0bc42b985d10c56447411c8403082e0fcc5b0900b203d00c60c180eb1eb9002e13b825f0062002c38b8048806f2acc4e284af155100c60188079001600dc033800320fe159c06d40798062002c01b8067000641fc28580da80cf15c4814807c806f019c8aa800b00f200da039c08d0ffa125a01bc0670062194432b8645001600dc135800300e6124c31b907d042e04e428b85da80e7000c018907f00ce01cc2b3808d8d4605a404686a10d1e2b02046c1690d462a4c3438a8e80e700c4328861280cf09ac018800301260d9c0e581bf038a01cc865913904ea02341b3907f0c4a03540c180f500ce25da039c093038a06fc0e5803106ce002c13a807920fa1ae4001907f09ba15c4039813480f301e4862411d83de3d62075c59f1f9d024e018800320fe05f4049400b84be03ac8aa803101d6195c322826b00060a64054907f008614ec891817d0936036c7bb8569001641f4249863720aa085c144400b8016075408dc87f20ad03ae13580a9000600c483f80eb04ea448c0be850b222e036c26e86270c4a220c8bd8e5a81d700c413a90870be2448a06ac0d50386072c0a0811d107a20ec342884081ab036c0df8141023a257c08d869d0d16262a049c4dd0a1605a2005c55501260854005409391120a84437403184ee00c413a80030a76448c0be843321c615cc8a0826b0e7618dc049407181aa03aa018c2770006066492f803104ea09ac038817d0a16036c02440718006497c0e580a9037e05f429d90c50ae601e41fe804900e206320ccc2770062000c0be853b0ae61cec0328049809200147e841838b5216747ba403184ee1c5c0018275030606b412f826b0152497c1cd80311eee3f448038d891e8e30842d08047045100c606d90fb0386019c2c48030832323f401187a30c650636033819c8127019404941838e2e060a0b1c1632132283a0c1c26b0152000c12f829902fa02d47bb8fd1200e36242d0828b10dd05f6509912281b705f406d889f0d0e228a0bec89d11321a1444b416d87ee2c3a0afc47f040505665ae8c1e807f1a6401f4157894e0d920aac3ed0ef1054e30582e4827f15640cc413d88124b2a09dc08b08cd04e62998452826713f43744081877a0202096c08b0321047e1838303052e1eba008cc4f25c5002e15188668007002c13b800300220b2208ac5c30b9e196a088c2f7060e08f203ec03720e242242eb832d00f902be2048cae80e702bc22f807281d72a444b4835714c902be22f89b480e704f448c404987663e72008c00b0e2e004200ac1cb0941004600583bf0222005405780730092104c00b8143003e004400e800b03c6153c07582750f4606641b5853905a246f41db87b10769044600a80af00160efc07581110b5642a2088c0150016438c0248115002a02bc039808901521f54464800b077e03ac209801702860074218830d03c6153c1b58199141e46dc309812c81d7104c00a80af00e6005c0a1801d0016078c328864506d502be00580150aa6002c07580af04d609d41db40af80160efc00a800b0aa6002c00a81150222012407581e304ee02bc099830d229243a43ea87cb11923814848863d02aa1f2208ac275001503ae00a800b02fa09d4168826b022a03ac17782f9076903ae08a800b02fa097c00a854f04d60b44209811f0c8a15bc88c84b901d5047e00a800b21c605f42a780150ae6002c135827505a2045482a811103c645547009077056e452208ac00b02fa097c00a830d04ea044413582d1033e047c17c91b70272194483281148273047c178801502fa0b4430d800b04d646dc17c8275033e438c096c00b04ee0054186811103c6380408a914908921ab405487550f9e1f343ea82a11eed047e2b09153001605f400a8275022209ac168819f03c6047c100904d025a04ce8718e00825b002c12f830d141e09dc2b0914901521f743e987d50fa206bc1a687df1f1e15bc8fe8058823f002c0be825f002a0c3413a8a0f022209ac168819f21c604560058277002a078c2b08e010c26452405487dd0fa61f343ea83a7035e1f6c2b787de82230c0c209854f060e03fc10785ad04a1004e0098111022a13e4746404b955e012c5584015801609d400a40b5816a047c34c869f1149047e44586911119004e0098fc31d25045627684df1d1504462808b4f09d23a72084c89f114619f445040fd95662ac43418a8681b71a7434588a6802b005413b800a8107104c02a8143006e020c40481fb01fa))) (q (q (ReplayFast.packedGroup 6 0x2760d28f968043097487182731efe02240218139026a30245678acd17362f642848285026e2efc24191ef24460614219864308a2469429e82990042290451e839b0956027209cc08700863a5421d81f71536083407281c70fd2006486f8142826b3f4412e82731efe14246b78de31e523ecc02387c30452042c1a68333069e38fc4ab88b9090647bc0c289028043142436892db0906488c90c91a5004204d4108904522420b9a09ad1b70cf101c63a4813901c9016e0cc80e9016a068c5ac8fd11806028c9468d6f008e48e402d8f97082601c413e8f29075a05f432787c3208a04d202dc509046e3ca402d905b034b3ecc5288de283470664123823b01d21fdc0d192391fa2300c6b78047202231247e78f2900b61e920d1c199048e08ec1fa81551415066607490db2519061e04f819c82fb1424327870882af171458941418072118a08ac18706720502074c0b5251a02240748157022a2d645b58b6d1d1e300c0be842b247210cc21c843b234a378c241870d1c7d05f67478fb309ce2db45b5815701121b2490991b502fa438c139853504ba3dfc7008f29246246940af8e3e82fb0fa46018247014600ac47c8d6e822b3a3c94680e902fa41440908115103d05f607480ac812f438c36485351c0200f40449049225e025a0abc3f5242610ac0aa8e8f18063e5c0be8fb282ab300c0aa8f9681d34a3404480b501d22d640cc805507e60214884880916f6465a074d28d016a06948cb815701d24aca0abc08507e6015401e8089230a07fc102802316c21d245b8901f10120682074c50d02ae097413981a301d23dfa0ced109010a412c0ce8080834b02d40ccc1991f6503a66b580e91e49068e1398f7f02ca25da0cec205057906667478f97235635ba0c6c61721a1060e5fc8bfd04ba2e6c4878bd882fb1d0422287650e9e0434273847a82d305743cd4139a0c6037209ac32f06ed04569328bad021f041c9328bfc8027004c44b4109a366472a07ed0a3238502d605a8ffc81d30e7c14282292176002436c40db8a7a01542fb8809068a015483184250411003e1f980ab001e1f5a06ac03900aa0fcc88791850c1e2022062d0bb24c2237205fcfc5016a102466d40b5880e3f1203ccfbb081a32fa039c41300e3016c7264045826a002c0018045006201c4330807880e3000c0058fce808b09c4005804500e2017c33080730cae3dfc001867b20fe227405a8e8f07460ad454640b584d602940518d6f180628ac8ab405f80063f3a022c2710016000c022866100be01e603c807389ca3eca02fc07122b6002c33d800316da015c509805f1f6501c60058442808b002c001804500e213947db407180060662022c00300162dcc8ad867b008a015c7db8a1300bf139402f925f0305015e3319232808b002c0018cc5081a3f0201fcedd1efa0b4c6ed4037810a003e04091088017003c33d800b006e15c401e83cb0936142a01bc00b0cf6144400580030cf6003c83f8045006e198445181cb038e07045498987122a275418980e90a16067c05f403780160014001800f006e067424d91091f5500de01b800b0006003c022803f033a126c891823b1eea056442f4037806e002c00280030cf6003c83f8045007e072c02b819d0ca2126c30983af221215947aa8f7d082e0e840394057807e02a201bc00b0cf6003c32b850a8017000c33d8045007e13a42b0802500f2225c3308037001609e4038400b8006027c005823b143205647ba4037800613a402280790cc219ec007907f007e00dc02b807181260edc06a8e7880af19ec329861306e6023201bc00309d2011403c8661112e19ec007907f0ac2009402b86510016184c0468d87037e07141b88977006e27144838a590e9205fc06289f5153a366202bc00309d2011403c866102d1003e00184e9008a02d43308079007e19ec07e800f0a2219ec0018057034e142a02bc2770cf6042433b911f0e76497c17f82f10ae6015c0638239013e01c42bb8a03144e1a54514400f8cf6144433d8003001d02d602284e90cf6000c06d810f0a21015e33d80b5241a015a087c00309d2011407e80db0cf6043c01e8277026a021c8e681cb0212181c88f86710036170417580711f19043e00184e9007e011406d867b001f003c084873b24be15cc29d804881fb0114274867b0006045409c85110cf62ac403c80fd0cfa043c557413984ea01142748561004a19ec00180db001e04243038677223e1cec92f82f10ae61bdc1bb912d05d1045602284e90cf6000c28580da821301940e5810881b719ec558807901fa19f40d68aae808b00fc0018030807f0114274867b000600fc06d86610a2201e206dc03f008a09bc33d800301b641fc28884e9112e045409c86510cf6184a08ac4e9112e1584012867b022a04e615a808c822b0454843860520e217a435c85db14b22a1c3138a6d069a10147c340db8006011401f84e90cf614440cc403f808a09bc274867b000616749488eab07460e0401f907f01b619ec0be907120521ae40518a0114ae07b42b88a8481b7023433d846f01b500fe274867b007e497c0c6403f8b3a13a433d803f080a3fdc087813915721a4455b41398cfe1a1455a410f821e185429b9232808b04e4330826f09d20112063c53b2459003e33d80031426411c74d861b0c2647341d783f907860bd417985c5001e) (ReplayFast.packedGroup 6 0x7495792011c7e10ec6f1814f016615346b7401f802a011400e8361003e09d409985b2803f007400a804506c204cc2d98263081a35ac7e08f251dc2013c0df401d805a00740168187003e01ac08e40498092021208ec187023901ae204806a805b436c00f8f5d08b21b0c00fc02d00aa0fcc00e801f02fa16cc00a405b87e6015480f821d2211007e00f802d0006080a00fc02d00b6007600a8197003a011457785b2803b44242198439032e015401c801522b6104c0228801028614242be85470b0246942ed801d003e190c319819122d61b3202dc02d07e6015402d800302fb0774042811702fa14c44018411201a200202dc02d030e016c0c392be805b00b486d8079800a0952016c01500f216cc02281bd21b6192c284922303ee378c6b78cc11f2e00b40a780910dde406481a8fce83ef10ec25241bda55e07da03cc003037a07ec86d807883f706f40fbd0db198106f62048003252d04ce00192bc8193351c1438d86813f0b4c0b380c880f3001402bc4071969012e142828b192901162dc80030b6d00c62078f98802b00c409981870e2e01e402580570cf600c4099807903f6442421981970ac201140128717000600dc0c380150cae191424d907f10ee18dc0464079806204cc042800303ba012608b817d16c210440de4045806204cc042800300ae19ec38b8037030e01140cb81fb0092012e208922b069501262b880158cf600540244045810a14c40018045082207744008117201a2d82018d0db009600c422c800500973d74018c1330006015c018804b000a080412a405f800a32da025cd6f0266000c02b803100f2436c025827500be45547bf828b1bc60e84660802d02ce3e02025c13300f200e402b867b239a436c0018fcf0516012c04f8f7e8097000c33d803104c648ac32b8299082e2924024886f0ff203d40fe81cb0095027e02b8133000600c47e7828b234e1cdc80c90351f2d01e6099807904ee110a03cc1330006015c221809f04ca0a640fb4045808a01e2100c09f04ca0a6443782011ace0a1c69e420185160a1479041f783ee0a2c2cf886e83ef3ba47cd903b1e5904ce0fb8133030e071c10041fb87e607ea101c187027904ce86d820103ee04ca100c1f71f9907f631a867b09b21a4c34d868109422a3c3e08ac083f728440f98b6083ef436c91f41f38072481202bd0db00ad07c6142828b1e75078e2d08d8680af07c402b840919c9015e02b81f3000607dc0f1808483ef07c400281f71965078e208880103c6405c0ee811716c107e62d08faa83e707c40f981c683ef10240f841f3880e07c20c5c3e10f42062a0f8d0db19822c4402b92af09623f420f7c2ff2239075e23284752429015e86d81c90006015c0eb817d03ba078c67241d783ae015c0f6c0051965079600292a483af015c660417d822e075a02bc40903924abc02b819702f9078e0cb8aee82fb2bbc7e84057a55e07240018b6b1fa22db4284864b02fa015c8ef84330fda463c29d848104f6105c3d941dd80720fcc884808500aa14dc220841d013a0fec1f041d787e644240428b610e2e015421b8531201a0f9412581d5860a0b3a0e9cd4f02fe38820e4c1c900023dca074c08901d1073e1f88f62839300042038f5c837f17848c941bb805603c20bed20102fa17b41d6864f0a12488c4ff83fe80e301541f98039035a0b74116807110120f9488e87d6835f18241f241ad810a0fcc01c859908c60fec28c88008343101c95f419d852a38420cdc14b09ce04d621691748043403c5a581130335000600081ad016a0082099c005081232d206dc0051f4902d60028fa8812f001495a4001835a2d0c0df8001012e46148cb8089007a44241f9809d033a027c3eb805504ba07fc10280db00462d843a48b710342407a04bc089007a44241f9809d0fae17dc02a9197088207fc10280d916c100060df81c9035a2d0c01080b5038a073c0e181bb16aa169c5c49005183a3f9c209810d026a2bcc74a843b1cae149c04b8177035e028c09980010056052c3728f8b0e4e09840f98f42826b3f9c60e810d08262e240e18089024237e45948e57090639340af823b035e09f409a88d282bf2d442ab841309063934044827321c64694855815e83770714056841920a206ec13987731f161c8c7f38ea911ba37e20e7c1c5039e2d548028c1d1fce36140398f4322de0a1405182c7027237e20e7c1c51fce138c20c876b0ee21da481c873f2032074c6128ba30a12073c4bb827304ba3e2c5f1828522960ab4004834f0485074e0e284190eda0cdc3b490191fce074c09c81cf0a1240120e9cd85008e2c7c2e682351ae237020e7c23b035e28620e6c10b1b45072601081ad255107160e28fe6838f102467041c587e230720e1c4e309d63a620dfc1ad19c2102401041bda02e20020ddc23b10be06be5ae8c1c835b101c01041a79ac233cc46e8d5881b7442404283f3023e036a0d2c35d06b6255a0d1cc370a1230ba0cccac718a1060e1f487eb176504d6327849500a503a689580ee813b0154210841d0b0a008a02dd2bb198500867e680b501d2066402d802116b23f44601928d013a3e5c8da92c5034902761398f7f0112300c5b68b6b2472438c03985091ade3ca402382850f8604dc1978e3f23ce120c8f784212349008602d819901d202d494691b500424b1404e81550305)) (q (ReplayFast.packedGroup 6 0x3dc406d8245027239da035c047080e3dcc132806b04ca006c5998b5b232a2cfa03cc40700f209cc12e80e704ee036e7bc8f651e261d4c6e6407988fa3dcc13288e300d73c447ba8047051a465476482c71b4d0126202800b1ed100c6198800b801600c40028bfa8063002c202915b0062304c86a826d0092000c0358121080e2f2456b8bb51f1630345d1825702ba2f8c03c815f178a05d4059833323ca429c09740799f162ed40b180db17ad01ae001826d21aa039c579825704d2101c5eb8bc91f162f1460c871317c5012601884050016304c0248269080e01e403540db85a6036a03cc26d02c64354090807901d2038c05140e984da2fda071c2d301b609c460640db82ba041c458407984e22ed2035d0d5178d0126018915b080a002c609826d01ce2bcc4938257080e2e8c6118f8b18322f145f1828d026d00c6005800d88122e3a005c405001601ac00680030aea101c02480db21aa09b40608f8b000a3764082815d00f238dc43c803080f3376401e826d1f164354241809500f209a41758edb05a604844584049800600149628fa4801b01ac00584050826000c044915b007a101c08e81c5001a0124074848316a202542ab826900f22cf407140e9a1aa000c1348d351cd236d48a68e108093104c01e800d21aa000c04481eb0092120c5a880950aae0ae415887af00f2038e29f90ab0d9101e621c8281094501266c2802b01c61b140a78ea8801b000c1368f8b21aa104c2ba80e91dea09a40068d351cd2384477e81451de100360158079009200b46ba800d1b0101e60be8ea91fce395c086814b00f104760018ff481fb047407e4177808e05be0a5817512ca45820b1c2eb087217e2035c00b080a01ac0988005080e3eac0028d6321aa001496282711f423764071825707e200a44d58f1e826300147d1406b80161014035407982ea459c8c5406b880e01ac03c82711b0901e603c816304d204c20b1c271038904c6098803d04e2400c86b80e302de453c37280690d8a05cc1368f8b1356058c4fa8257016237043bf8ec082df00ac0148db482c71b140a7c1751cad04c6023826d15e609c412b82691f16039c0988fed1cba40040a2c14b230d04c646a80a281cf104477a4079808e00f486b827104ae09a40988eae80d701e403582711af501e61388ffa80d709a4023827104ae3bdc8ca8f38802f484c91e81712392479c58280190f15002e204800b080e000c670400d89d605dc0a5806a801701e4202800b0812456c2038c3319a20dfc0238411002e339c6668c8708620fc40158c9503b6039c63b810d22a21b14372817302ea003462f80b12331039e64384110862325401583f108fa011c57085052456312c655810b0d8a05cc2699173247a234462f4017829e029c20892d3002e04840738ccb18fa310c6368431005604144d58c8c81cf338421880e709fa043407f881d0b3a140c67240e798ca1d4c61d4017a5a610ec74a8163002e324c64280e7005626aa00bce950876047423e8411028a14dc29883092266176c00b86450379058e23e8411222a1e1c6428c7501ce460401586c500a605d462e414f95c210446648ce1188e10c4163828d1921002e2028407001504a61f88fe88017053c00541198c1606ba005c1191e02102467085970016192c13582591866011c0b18129032205ba094c04725a604a46438ccd19ba31dc015810d15cd04a60948c9119b24894051416f8762142436786d3223e40240b7416398f232248ca8caa8017165c66c800b19c9053e13781c68233058c0a78409186a339c649879120321da40e28118829f058c204814f04d6061c66e8c31191e28ac64041bd89464b240a18e008367142432581f6829f4b4c20c87692032053a0bec1c302fa13f47524119823210620c8ccd9030f138c66441638812058a0bec1c31fc5058e12c8ce0829f324467187911865046666584e319b503fe96984190eda0cdc6238c330ef6332207ec1e10a7a10fc07e91ea8047046417982f50046053a074c41320a243d40b1843f07fa122415c82b101fe163c2a380e882c702dc12b88b481cb00641f340c78082430c96a80c701c9039e0738c7481c71ac408681cc804701043a484510046175421b81e905b6038a0a7c3e70a96147c301413d868618bc0b1413387e235ca098ce71232a39a2094c0a3232a39ba08ec437169101ae08681b30e3a1c7c387833700d604c2073c10d199501c67c7800b1f1101ae0038c56809334540018d128063359c0018d64805b34840018d22802701142878012803b0594270801c803f166c40b401d82f20b5c7444015803a436c00a8045003e00b4024803103d90126024802d003e436c0f281dd00d5012600a8045003a0db400e8117002a01141d6915b0092141c0e880e700aa0fcc2088b6107c2050c0f98d3309961b3432681ac8093007408b80e716c201c4001804881cf007c86d802d03c901ae00f90db027900b6204801fa1b6330400f8015008a00740168f4f025200c60cb85ca805b0054022801d005a16cc326801f006248ac07385cb0a1207dc0cb8de31f36357c7ca8e3f029e0a2c47a4031802a00b42d9801f254601240ee402d803e0054022801d000604cc2e581970061007e86d8cc1003e007400a802d0b664ac49158fc4805b007c00a8045003a000c09985a30d49007e00f8015008a) (ReplayFast.packedGroup 6 0x2ac1398017039219ec1db86130a22023411f867703de407a00bc0890822188c0c584030c5e005a025c1ad001500460088049880e3ea2008c00b0022102496640438f42471c2c2403fa1da471422b400f880a003c098402da1da3c2478a828b2175004e2d08f50801f004c2028e9f080a3fdc202802d001e16847b4400f80160fcc0078405007e3fbc6bc84eb00163a240bc828b0dfe1bf43cf87810af23bbc259403f805a077a007c00b0026018c006800f005b1014204800b00223342011c2f316e1004e00583f300aa046401c801522b60294028904f20960c0417f805b223a403458483c880230fcc05087ab0102484a006c3f300aa10441f0844b1002046404487ab242614642fb90170bb61104401855f01b207fc111400b880e0014005800d17f5002e00680051f52002c002800d053e000c009802300222d9413b801b04f23b740b1803f045607e48dd823b0ada27c2008c0230016001400685a104ee2d741328ca90021008e002800d04a9004e0068005045d004669484731a790036006801118390036008802500460034001800b053e09dc1328299002600b45d2815917ca303c142807a805b09dc051800b17420a2c001827700260a7c13c802d008637940ed807d220a22b4398872f095a1064394873707d2060c57887ab03ea15da021c26517c100b660b803d0006002c14f8049099d0036008800c804700440ec40138016168460f4011804a002c071801100460224021801304e63e2c6c2802d00963d0c14285cd24fe0ccc72b8b8902bd012e023829f053216cc7a182850b9a49fc114834f1291004e01180430022038c012800b053e021c0568b5d04763614023801300962bf41428f428097022414f859701b6047c0684013853e0a642d98b5513c232a4009404380224aa2016c025053e165c06d8b55023e3d0c7f3820b058603f46fc40238022071a009c2851e910046071800b0006012c13b8b5d00860044023802315fa002a008c00b0006012c0718011053e09dc021827900d608ec5ae8299004a004c2de807b005a012404380a902c602e426c850903960f3c2db807101a60d644f840b98006031c1438d8301723572063cd451a7602e627180c88153006c21d88e3018e182c30483f701c901ee005829f04ee08ec13c800313c221542db80ad0c9601240d9850913ca24b40b189df13b20d7c05c404b8022038c005804b22aa01ec2048c9119920b0c623402d828a00b203dc4091865012e005829f0152038c001829916ba08ec01188548027012c6bb4011802209dc009406b96ba04a465481328027002c0718003008601ec009840500d5032650c83cf0ade24d41ae8a1c80f7002c071800300862d742028003001601ac0238afc80d735f46a184731a5d012e69684731a81010e2d081e3025201aa011c0c905160a147a24013880a07c2008c00b053e02a40718003079a004407b81eb008614ec89190c501d204bc01180130a1a19ec03d402381ee002c071829f015200441e68003008614ec074812f023a012c8918a050a76010c071800b053e000c14c886f0b6e19ec0118b09020a046c0be402381c6002c14f800305321f3c8db85bf02224314891853b008600940bd802302fa415c06b821880470f541ed80230eed03a62d082408023002c14f80a901c6000c14c83cd004a04e40a780430a76448c07f812f023a16fc26a8a05002204dc2db867b02fa012e02580e882fb21ac438886d102a177c18c85150cd104de14f81368023448c502800b053e16fc26a91b70222431429d8043000627f41eb821f201a1ddc28f84f10b9e46f456f8275069210040088835107a204c2358f82823b0a7c001811c829f002c001829f01522d7411d811d8532047442a4145850e346209cc00b053e02a400180e3079a03dc0f580430a76448c86280ff025e04e42db867b0a0e01ee005829f01520a6408e886b10aa21a429585bf140a1e0c43887a90bbe2e0c16a886500f6205209cc00b053e02a4001813785320474437412f83d60a7c14c8227023a21ac437852b0b6e1e243c1867b0f1a1ea42a2831710da21c44fe85e6823b0324025c409009503de0058003081204bc07b410593fa40342a5821105e617ec13a82e681ff102408240e381fe097407f811d0016009414f8b5d047604dc13081c50272036c6c28047028a3bc477e84e30832208c3b48f072032156c071414581b63e2c14f8b1f0dd60cdc39f876d055e10641d0817d000216cc03980448273002c14f841108fa39342d98b5510be02b428286a710160b6209bd2a9023b099407fc1c7023a002c14f825f047602a42048137222a2d74001810510be32a42b68ccd19ba3a5427180fe826f000c097d2d3067e46e463f411d8006002c14f8409020a02a412f8b5d0476217c2db867b185a16f46138405185e068c88a885d030e30c2082c5a119c503a620480f681c72d440ce40db853e165c2d4800080930224208847d08061544254850515de1334405804880d73d148b780a28063120c4664007866605d48bb86f9000e4582004c47d082a0c2428187450eb216bc333844d0896064c92e8030800f0024003824880630e2c367400b801600c45f7404988961c92018c00b006201240358003080e3dca03cc139219d01ae6aa800500f201ac13b861080f301e4035825d080e09dc0e780470bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x694058800b0146124400b80c91456042c04b807f04c606f203fc0bd0dde1bcc80c870711f6027c0b9807e817b00bc14940b18922043c00b409f805e027a03fc0b1016627d40824013881e0642005c00b002a0302005c163002609bc2488017018200e42418575014a172c8e685b10756002c2ba8483022a19dc207805902f5004e0b180a30922005c08780c10026120c2ba80a5030a00dc0de807b034a059c169825900fe02f406241638922005c0b1826f021d058e0518491002e03040de80a50aea00dc0878105034a01ec02788d104b2025a087c40f032d02ee0de80bb02d1039e00b8007002100ae0158047045644c205dc2eb0bea17ec02940b5838a043c0994051833e041c0ae88af128a02ec192402382f20392003c0070052008c0cf808704d202b2026c13301b604fc08384e715c9008e0cf85750046013413981bd00f609dc00f8196809b09a406840078052001c00dc19f0036013411d857503b20994056829903aa2152026c01b0476067c2ba81d90b6602b42fe885e8037014413c81bd014615d406880b90516006c02681a502ba0b4c1328299128101560ba80d880a3028c0d680d1032e01ec81d801f012e09840de400780522a8c063826d037a095c0b18af30fd60fa41fa80e700a201548828179000e039202ac0b501fa04340158b3880a303a402a817700a1058e12b803d04da06f40b180950562028c0cf81210192069404b81c505a60a3446c41db827a02d443c80fc824f00ac57340ed81da049a003c14b000d008624180208087461402141d3a13e03a2057c05b21da02ba07fc0ff213e04f2002c00503a505560028154821f001408741d9800a091a0eac0050bc1073e0028704839b001431441c7800a36820e2c00524c9070e0028fd2837f00147e741bd800a3dfa0d7c005198506a60028c8a834f001466341a5800a378a0d1c00516e506760028b68832f00147e64191800a30120c5c0051dcd061e0028f9883070014795417d800a3f1a0bdc0051fa905660028b4c82a700147df414f800a3eea0a2c005197d05060028fca827f0014600413d800a36e209cc0051bc104de0028de6826700145d64131800a371a097c0051f9104a60028c06823b00147e0411b800a3f5a08cc0051eb504460028e72820b001471f40ff800a364a07ec0051c2903de0028e4081e7001472140e9800a382a072c0051c79038e0028e3a81b700145df40d9800a38ca06bc0051c4103460028f5c8193001460140c7800a3eca062c0051f8903060028e8e817300145b640b5800a2f62057c0051e1502a60028f248143001478d409d800a3c9a04bc0051e5102360028f2e810b00147964083800a3e52040c0051ba901f60028ed680f700147cb4071800a32b2035c0051f25018e0028f4e80c300147ce405f800a3b8a02dc0051d8d015e0028eea80ab00145e84051800a3ada025c0051dc101260028daa807f00147744029800a35ba012c4e500cd005e0028fbd000a3a3c012801121b6475c00b8079000a35bc00290db23ae091c2ba8f5d16da300c654801b0bf9009600285750022436c86a8f5d1bc635bc7d98c03051643bc0858029008e1be437f86fb03521cfc19b90d100c20fa45ae827704e61eac2d98fcd0bfa3dfc293820d055a06942b14017800a15d41fa8155002e09dc12e85b3053217842fe8a3a802f00146b780051eba300c8dc80a280230014660400f800a3ef2005c50523c100160058017000a00540078063002200b42048024805b104c400854700aa0fcc404803901121eac9098153013a082c8318f4d010500962028017080e002c0028015001e000c05580d519a5005e203800f000602d2008c00f0016104c400854707e6000c0a0400588120014008800b001e000c2bf809680230f4c002c00b22b6003c008825321c608c400283f300aa46140cb9109010a104c5b0880907be2b4c219853502a6418c65083450cd60bc485084d30936099c09e813e8023003c001800b035a001600580051546003c0018056801f003c00b8010801f0094008800f001600b400a8023810a08140114011800a00447d5402d807e09c400b802c807f002c551803f00220014005800f009208c465b8023a30a44240428b610a6a008a024c011001606b47d6403f8016029401282fd21b600b6008805e804b002c00881ad000a3eb2008c0050021004e89d82eb08720eba008c00b001e00442b08025002e004c49582548027004400b804b0026014401690c504ee0fa40058015018202bc27e84190ee61c8c22c8409187e2374651402d8096004400b802d00a2004c132800b002a0304024800b002a03042048c97195e30fc6518c2905160312016c011002e012c028800b002a03047cf84fd002600b41f487d70a4e00fa016c00b002a030420c876b0ee21dcc81c873f0e46016c0168ec5115a3ad202dc1a71a99014613c82548097004400b83c6807f358c0518dd71e3a00fc7bd404989fa02ba00bc561004a002c007803907e601548c281972212021401b8717023210cc298887700860054055801700462d8480b901f03aa016a021c0850a6200dc88480a500460acc5b0402387e600e40218023194203cc179854b00b5008e02a901f07c244741fd802280230044024800b002a018c007803907e601548c281972212021408c843908660204025853d0b66) (ReplayFast.packedGroup 6 0x1c2029c5030a5e47ba021c2730379007e36491ef00a6140c8c082730cb10026068801f0012010c55180070252011c13681bd00aa2bcc12b80f302de021202ac26d000e04a40868121026e21e40798269009b02ec01f4043801200f6087800719c5002600f8061001240fc1368257154609a433a81bd007602243f5843b1d2a0fa401b81950046412401e81010f2a2ddc507851d01da0c7c021814b123e24741a6891a8087039406d812701d100f60de80e12012030c018814b021a036a01bc4151de900260308aa300c204848ad801f04da06f40048037039e00f48c3804c807b04fc09c887901c900de01e826d037a02d4044809504d20ac415c87af006e0154021841316a2155c03f86c92302014a02ac17909ce02d4013880502ba0fbc0994043810202ec03e4037827202ec02f4009803e00f413681bd016a04848ad808908fa10541058e4d006e0c241a381db15aa2b4436483f50012473432c849d020a05d419988f3117e23ac22e84bd11d900de044820b007a09b404a82b105721ebc56886c923de014c28186588063232c460845d118500b621d80e1252a416416f8af8805700b42cc4027a2ce410200fd1b5032d007620a84892342233200dc40b0239005e0a480f6802b268c0184007800e032a006d07903020372005c25d04e611f48f480b7025a48642609222800f003400e808f002a002c2ba800700860a2c013801f034a09dc00d800f00f640d405186f904f201a400b4027815a048405a826505322052003c00d003a0444003800e803f00ac0ee401d802200540058043004e0a2c00e80ab0aea032401b81a502b6007c14c8828803f098c005825f038e007a00ec0430516005400580ab0aea16cc048886f003a00be947829d06020bc4091401d903e041c0d2400d801a010c017808f04ee00ac0078279037a05941cf828b09e606d400e80a3018a04148f4826502e6441404b402f801a010c2ba80150516002c0558055004e3c1400880c9006e026c0de8067005d026e007915b017244b202ac7150f9d00be0b0801f80f6028c81a802f20350036030804305160054005857500aa09cc0de839f0222433c4a381530122007c04d806b02f200340a7405580c2023c021802b001e023c0158027002a002c27980f1232e029c0528055037a1be4130809e814f02448cb85750b66414401d8089051602dc05381bd04c20a64520850d23d2122488d84c106d2100c06e807715d1029e145839f081625bc0c340a585160e7c205814d01ed02462ba85fc804b1244206802480ab40d402a91a2804705d40114027804e017400a800b015a021c008402b8922039a013c00b01824ac40138015001604340159151088e1b14372828b03aa05cc0ba86f101ae314419d809080570fa4086810f218a010c01580a28087034400ac043017a029407f80150196023c00580a701be455413a8121016a49f440940bd814a03fc1098014814b010c00a80cb021a0294146840f088e0fa48628196814b03bc04b4043808602f40528096817b28ac05140a5817a032c021810d002a009c07f800b01ea029408a8263032d045601381c7230e04548a886e50de2024208ac155032e445406240a58fd604541f483f515ce1b1488a80a502ea039208ac7eb07d21b140b9817518a203da07fc05d00860054135810e8087010c07ad2b10029010e07780150aea0324051809721da103c36e819700861bfc8ce807a81df096406fc10f002902460e38090817b103c00a4017817a06f200ac0170029032e00580c0802b065c2058014815f44ec17585fb0d9100960d081ae802b039c007400b8016103407a801504ee03ba00ac02501be004407a8047002a02bc13290ef0df2027e81c80a31bca025a00ac0f50016032c01e80ff04f206f404f84db03aa15d414c8047002a076411d89df012a072c04c892d13ba1be40b5834f207201246e9813c813f017c08c809f027103fe13280f4804b009406fc0f5002f09c4008400b833e005c047800a819703d40778279022a03d407781bd01be43bc37c90390196467c13b8265012e37940e940cb822a037c87786f9207203d40cf80ef011e005c06581050312482c197920704ca025a065d0ef0df240e403481bd0256032c13280fe81bf037c06440afa3ae099413b81d5206202ba08ac0ef01ea09c406841118816065a07ac19701de067c047840b002d03c6205819081df067c00540df833e436c0054093833e024a066d2db02bd00363f9800c817b05ac066402d8fe600b2000c29f000102c61fe816c814b201c0cc407f887242aa032c08b01dd002e008800b00ca1034012810f218a097c1f481d5088e042c0d28067a2aa003a032c00b04d601860878010802706840a9400b9e06002c00987eb07d210ec248801700c2017401381d900fe03c408886a7100e001408c40618016004c0608025802a0322009c491002e004c0608027100e0184515840f032e06cc0328259011a009407e406588761a9c12c809c80c3201c21d86a70fd60fa4020805f01d205fc362810101be03843a4904504421364284806700ad004e24880170182004c064826f036d004e2ba801308761a9c3f583e91d2a46144c28117014a06dc20b906120b2274c070929b075603d426c85b105be2c0c29f81730a36125c032806112da050204fc10b005501fe5ae908e8017)) (q (ReplayFast.packedGroup 5 0x19d405b824f049a063c28185ff086a02b4160806d00de43641c28460803b001c0078009002e06f41cf829f026e041c0ae88b3105e048403a802f0b66034a00bc00f00120a7c0038017000216d408d83a5211622240558261053203ac0424017800e003c00ac01b0385004e007803c8003193c33d91c9001e002414f85b3000100460ba819a801f002414f800f015a007c8288012801f0044004800f002e06f40e68015011200ac00e84f3081603dc0ba8134803b0e7c071806b02ea410c37d86fd0e9a409c8ba81d7036100560e68009053e02ac00a882502ea009407140178022002400980890056098413980170816061c0c1903b0315003e00f801100120a7c0098021037a43d400e839f0a1a009c032848d0cba003c0b2896712f642f431d892302f205f2010c01f0026210c045802b002200241308273002e008420581870dc205f2010c27304c20cf40209051016e446c81783690aae42d406e91eb00da0c1c0f4813a802f005c0354013802200940094017815240ec0254015853e06f40e685bb073e20ba008c011003e002414f80ad20a20182008c01f001200d43f5843b0042105423e8e4d002a0c240089051006e2a6c03b802c8023105423e8e4d002a461421d8035008647340118017053e0114055847d0226127c008819309860e2c02c4017874a05d40274011853e011442688250b4a005c0084023807205ea010ce9508761fac24880090042008c0ca803320a2251c8c1811300ee055c3a480e1208a079c06180310a2206ac33d80010d8e26e423889ba8067002414f80ab0065013e07b80d901fa169408140438e8a1d6407d829f0a0614bc3ac890903260e541c887c504fd00e620781a6806700cc27380be806706540118009000e212c288867b000219ec011819510961b0435d86c70d5e213c428884710a617741cf839d0c39007e0d28197003e46d2013c4e709e6053a00fc061003e21ec004401f832e009c004829f0072010c03f8089041647ec20a847d00660fa43d583c5003e2ba4219830922b614f2021c009004e00e403f810700f6013c062916902ba06f41398261019d00e61f4829f0156014c23e8415007203541e28e4d0a5e103c03881a90086069a029c29f01560fa4083803901aa0f142c9805500ce05e422288490212206a021c2851109009e0838009053e48fc044808f08fa1054726802b003e010c07e80a102ea051c1b7802709fe0232021c47d082a3934142807b06de40dc81d87fb0dfe1cfc91080570a42010a00fc08923f6155c23e84151c9a082c96d801f00a62b44022811e811f01fc062880500f501fe044802a80cf103c0a24055881e) (ReplayFast.packedGroup 4 0x16941148096803309f42418185010e19ec28481c923de488c21992190d6a1af42288019003606e423c83f50826050c066401ba446120c0c2923d03a204943ce401782b2033400840158002018413983610016003c00440138092294403e401182622944031400f808e01740ec8045039203442d2800d9892025a005c06121aa0002004c0c900c2436c000c0c10002001e00381be8003000c0078007002a002c0078009053e001c00081bd076e1acc00980170076003407985bb002204bc23e85032392127c3558f0d09a2104484d400d890602dc5a5800c802f004c003800f001200040de800b053e1acc1cd8137064a041c00e80f3002e09740264017800e04dc14f8299010a0a140284001800e003c0e18009002609cc01f800104c2046c042828521fe1cb4910400b800e003c0e1801b000e003c0e18009002e06f41cf829f0026002c2da811b09fe422c31c80931522126c4b4815d029604dc1ba80f28017004c0048017037a0e7c003800f0596068c14f800b01e605d40a58011025e11f4281801d026e247c0b8849f0ea2190c3248291086a49542ed855d01090076003814b02ea0e7c08380b303621c74034846d0efe021412e803e8017004c0048017037a0e7c003800f0596068c14f8483003a39ec6288b4b01f200ec1ba90510016))) (q (q (ReplayFast.packedGroup 3 0x2c004805d001a098412e81bd015e003c008805f01ca046409c822b05a60544085892f116221fc3064011801e01840068261037a00240d287a70209003e0628061001a156c5a880010906061422a826100120174005825d015e06f40088013045608ec1fa815513d6282416984450101003603080090016005400b81bd04e6011c02e81d9001e19ec0e48597001a034200bc047002e0274072811906661f0a00bc017020a1cac3d3813c802f035c3d38130802b01840058009008e005413e8017033a027408c8139019a0a14041809907de063200bc0610012002c000801504fa005c0de804700ba006402281c90742) (ReplayFast.packedGroup 2 0x14008801384c206f42ad843b1d2a1fac11d81d907ea3b3c03990e10cb216e458380b103ee07241eb81cb07750046004800b00020184043800d15e601740078005087609f490085b9039213942d2805d047607640828a1902fe07044cb40058fd60fa402e800500b607640dd400f80f24b12006c061010e)) (q (ReplayFast.packedGroup 1 0x456c5684005a36a002c030800900ba02240008087001a1fac1f4800f000a017c08c916f00260272002c00100c2002402e800b001a003c57980870112) (ReplayFast.packedGroup 0 0x1480c7000e000c0cb8061000a00048da8415011211f428286a71016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25148 : (runProg 6 (evenMask 217) (s25148,get4 s25148 0) p25148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h86 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4546,Z7846,(R u1 Z3 1)⟩,⟨(R u86 Z920 86),Z5366,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 Z1903 101),(R Z6858 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7299 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z190,(R Z4838 u8 8),Z190,Z190⟩,⟨(R u86 Z1147 86),Z5725,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z2310 101),Z6954,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3267,Z7442,Z3267,Z3267⟩⟩,⟨⟨Z565,Z5029,Z565,Z565⟩,⟨(R u91 Z1388 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2455,(R Z7051 u71 71),Z2455,Z2455⟩,⟨Z3390,(R (R Z7561 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z747,(R Z5184 u78 78),Z747,Z747⟩,⟨(R u27 Z1565 27),Z6662,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2837,(R Z7164 u71 71),Z2837,Z2837⟩,⟨Z3754,(R Z7709 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4748 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5403,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),(R Z7335 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z391,(R Z4899 u8 8),Z391,Z391⟩,⟨Z1206,Z5789,Z1206,Z1206⟩,⟨(R (R Z2379 u78 78) u102 102),Z6981,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z3283,Z7478,Z3283,Z3283⟩⟩,⟨⟨(R Z613 u108 108),(R Z5064 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1424 91),Z6282,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2529 121),(R Z7079 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3472,Z7603,Z3472,Z3472⟩⟩,⟨⟨Z778,Z5235,Z778,Z778⟩,⟨Z1621,(R (R (R Z6744 u52 52) u71 71) u116 116),Z1621,Z1621⟩,⟨Z2869,Z7196,Z2869,Z2869⟩,⟨Z3825,(R Z7779 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4767 u8 8) u78 78),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1042,Z5568,Z1042,Z1042⟩,⟨(R Z2166 u108 108),(R Z6909 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3186,(R Z7374 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z459,Z4928,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5870,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2417,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2417,Z2417⟩,⟨Z3307,Z7498,Z3307,Z3307⟩⟩,⟨⟨(R Z668 u78 78),(R Z5102 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1494,(R Z6418 u104 104),Z1494,Z1494⟩,⟨Z2594,(R (R Z7100 u71 71) u108 108),Z2594,Z2594⟩,⟨Z3551,Z7626,Z3551,Z3551⟩⟩,⟨⟨Z812,Z5292,Z812,Z812⟩,⟨(R u98 Z1758 98),Z6773,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u121 Z2931 121),Z7224,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3882,(R Z7806 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4796 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1129 86),Z5648,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2228,Z6931,Z2228,Z2228⟩,⟨Z3219,(R Z7403 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z508 u78 78),Z4982,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,Z6040,Z1353,Z1353⟩,⟨Z2439,(R (R Z7031 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3341,(R Z7540 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z685,(R Z5133 u78 78),Z685,Z685⟩,⟨(R Z1521 u22 22),Z6522,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2753,(R (R Z7138 u71 71) u108 108),Z2753,Z2753⟩,⟨Z3644,(R Z7667 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z862 65),Z5336,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R Z1813 u97 97),(R (R Z6814 u52 52) u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u57 Z2950 57),(R Z7267 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4046 u8 8),(R (R (R Z7823 u52 52) u108 108) u116 116),(R Z4046 u8 8),(R Z4046 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4710,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z5374,Z925,Z925⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z6862 u104 104),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7308,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4855 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1156,Z5735,Z1156,Z1156⟩,⟨(R u101 Z2317 101),Z6960,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3271,Z7460,Z3271,Z3271⟩⟩,⟨⟨Z579,Z5039,Z579,Z579⟩,⟨(R u91 Z1392 91),Z6186,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2477,(R Z7056 u71 71),Z2477,Z2477⟩,⟨Z3433,Z7569,Z3433,Z3433⟩⟩,⟨⟨Z754,(R Z5190 u78 78),Z754,Z754⟩,⟨(R u91 Z1584 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2850,(R (R (R Z7169 u52 52) u71 71) u116 116),Z2850,Z2850⟩,⟨Z3775,(R (R Z7723 u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4754 u8 8) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z5413,Z995,Z995⟩,⟨(R Z2112 u97 97),(R Z6892 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z3142 121),(R (R Z7339 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4903 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5819,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2388,Z6989,Z2388,Z2388⟩,⟨Z3293,(R (R Z7483 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨(R Z617 u108 108),(R Z5070 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1428 91),Z6302,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z7086 u71 71),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3491,(R (R (R Z7608 u52 52) u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z787,Z5242,Z787,Z787⟩,⟨Z1642,Z6751,Z1642,Z1642⟩,⟨Z2879,Z7204,Z2879,Z2879⟩,⟨Z3859,(R (R Z7791 u52 52) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4776 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z5582,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2194,Z6914,Z2194,Z2194⟩,⟨Z3196,(R (R (R Z7379 u52 52) u108 108) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z480,Z4932,Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5982,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2424,(R (R (R Z7018 u52 52) u108 108) u116 116),Z2424,Z2424⟩,⟨Z3311,(R Z7505 u108 108),Z3311,Z3311⟩⟩,⟨⟨Z673,(R Z5111 u78 78),Z673,Z673⟩,⟨Z1499,Z6450,Z1499,Z1499⟩,⟨Z2639,(R Z7104 u71 71),Z2639,Z2639⟩,⟨Z3572,Z7630,Z3572,Z3572⟩⟩,⟨⟨Z822,Z5296,Z822,Z822⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6790,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2935 121),Z7232,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z3978 u8 8) u78 78),(R Z7810 u104 104),(R (R Z3978 u8 8) u78 78),(R (R Z3978 u8 8) u78 78)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4819 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1133 86),Z5687,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2232,Z6935,Z2232,Z2232⟩,⟨Z3246,Z7408,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z518 27),Z4991,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,Z6054,Z1357,Z1357⟩,⟨Z2443,(R Z7037 u71 71),Z2443,Z2443⟩,⟨Z3355,(R Z7544 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z689,(R Z5144 u78 78),Z689,Z689⟩,⟨(R u86 Z1531 86),(R Z6612 u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u86 Z2788 86),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3689,(R (R Z7674 u52 52) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z878,Z5341,Z878,Z878⟩,⟨Z1818,(R Z6821 u104 104),Z1818,Z1818⟩,⟨(R u121 Z2973 121),(R (R (R Z7274 u52 52) u108 108) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R Z4178 u78 78),(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z4178 u78 78),(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z5387,Z933,Z933⟩,⟨(R u101 Z1995 101),(R Z6868 u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z3076 u52 52),Z7317,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z4876 u8 8),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1183,Z5748,Z1183,Z1183⟩,⟨Z2329,(R (R Z6967 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3275,(R Z7465 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z592,Z5048,Z592,Z592⟩,⟨(R u27 Z1398 27),Z6224,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7064 u52 52) u71 71) u116 116),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3446,(R (R Z7574 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z766,Z5196,Z766,Z766⟩,⟨(R u91 Z1591 91),Z6728,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2856,Z7177,Z2856,Z2856⟩,⟨Z3789,(R (R Z7769 u104 104) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4758 u8 8) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z5516,Z1027,Z1027⟩,⟨(R Z2143 u34 34),(R Z6896 u71 71),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z3150 121),(R (R Z7349 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z406,(R Z4908 u78 78),Z406,Z406⟩,⟨(R u86 Z1230 86),Z5848,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7003,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3299,Z7488,Z3299,Z3299⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z5076 u78 78),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1449,Z6350,Z1449,Z1449⟩,⟨(R u98 Z2573 98),(R Z7090 u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3521,(R Z7613 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z798 u8 8),Z5252,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1652,Z6759,Z1652,Z1652⟩,⟨(R (R Z2906 u104 104) u116 116),Z7210,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3866,(R (R Z7798 u104 104) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4782 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1094,Z5594,Z1094,Z1094⟩,⟨(R Z2219 u108 108),Z6920,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3201,Z7385,Z3201,Z3201⟩⟩,⟨⟨Z484,Z4940,Z484,Z484⟩,⟨Z1321,(R (R Z6014 u52 52) u116 116),Z1321,Z1321⟩,⟨Z2431,(R (R Z7023 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3315,Z7509,Z3315,Z3315⟩⟩,⟨⟨Z677,(R Z5119 u78 78),Z677,Z677⟩,⟨Z1504,Z6470,Z1504,Z1504⟩,⟨(R u101 Z2732 101),(R (R Z7111 u71 71) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3579,(R (R Z7656 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z826 u78 78),Z5305,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6798 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2940 121),(R (R Z7244 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z3998 u8 8),(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨Z176,(R Z4823 u8 8),Z176,Z176⟩,⟨(R u86 Z1137 86),Z5693,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2239,Z6941,Z2239,Z2239⟩,⟨Z3258,Z7420,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z546 91),Z4997,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z6084,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2447,(R Z7042 u71 71),Z2447,Z2447⟩,⟨Z3373,(R Z7549 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z697,(R Z5166 u78 78),Z697,Z697⟩,⟨Z1539,(R Z6622 u104 104),Z1539,Z1539⟩,⟨(R u86 Z2797 86),(R (R Z7149 u71 71) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3694,Z7679,Z3694,Z3694⟩⟩,⟨⟨(R Z905 u22 22),Z5348,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1836,Z6826,Z1836,Z1836⟩,⟨(R u121 Z2977 121),Z7280,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨Z4242,Z7834,Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4740 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5399,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6875,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7326,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4886 u8 8),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1197 u71 71),Z5752,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2361,(R Z6974 u104 104),Z2361,Z2361⟩,⟨Z3279,(R Z7471 u108 108),Z3279,Z3279⟩⟩,⟨⟨Z603,(R Z5059 u78 78),Z603,Z603⟩,⟨(R u27 Z1404 27),(R Z6262 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z7069 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3465,(R (R Z7584 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u71 71),Z5205,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1598 91),(R Z6736 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2862,Z7186,Z2862,Z2862⟩,⟨Z3813,(R Z7773 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4762 u8 8) u78 78),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1037 u116 116),Z5538,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z2160 98),Z6901,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3173,(R (R Z7370 u104 104) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z441 65),(R Z4917 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1243 86),Z5852,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2411,Z7008,Z2411,Z2411⟩,⟨Z3303,(R Z7494 u108 108),Z3303,Z3303⟩⟩,⟨⟨Z657,(R Z5083 u78 78),Z657,Z657⟩,⟨Z1476,(R (R Z6386 u52 52) u116 116),Z1476,Z1476⟩,⟨Z2585,(R Z7095 u71 71),Z2585,Z2585⟩,⟨Z3546,Z7620,Z3546,Z3546⟩⟩,⟨⟨Z808,Z5259,Z808,Z808⟩,⟨Z1657,Z6765,Z1657,Z1657⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7219 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,⟨Z3875,(R (R Z7802 u104 104) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4788 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1125 86),Z5634,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2224,Z6927,Z2224,Z2224⟩,⟨Z3206,(R (R Z7393 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z500,Z4966,Z500,Z500⟩,⟨Z1331,(R Z6030 u71 71),Z1331,Z1331⟩,⟨Z2435,(R (R Z7027 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3320,(R (R Z7535 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z681,(R Z5124 u78 78),Z681,Z681⟩,⟨Z1512,Z6482,Z1512,Z1512⟩,⟨(R u101 Z2740 101),(R Z7119 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3613,(R Z7661 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z833 1),Z5327,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1800,(R Z6810 u104 104),Z1800,Z1800⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4022 u8 8),(R Z7818 u108 108),(R Z4022 u8 8),(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨Z186,(R Z4834 u8 8),Z186,Z186⟩,⟨(R u86 Z1141 86),Z5703,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2243,Z6948,Z2243,Z2243⟩,⟨Z3263,Z7432,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z555 91),Z5018,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z6092,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2451,(R Z7047 u71 71),Z2451,Z2451⟩,⟨Z3384,Z7555,Z3384,Z3384⟩⟩,⟨⟨Z733,(R Z5175 u78 78),Z733,Z733⟩,⟨Z1553,(R Z6641 u108 108),Z1553,Z1553⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7159 u52 52) u71 71) u116 116),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,⟨Z3724,Z7685,Z3724,Z3724⟩⟩,⟨⟨(R u86 Z910 86),Z5358,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u101 Z1896 101),(R Z6848 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2981 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨Z4406,(R (R Z7839 u52 52) u116 116),Z4406,Z4406⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4550,(R (R Z7849 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u86 Z921 86),Z5369,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R (R Z6859 u52 52) u104 104) u116 116),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7301,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z191,(R Z4842 u8 8),Z191,Z191⟩,⟨Z1148,Z5729,Z1148,Z1148⟩,⟨(R u101 Z2311 101),(R (R Z6955 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3268,(R Z7453 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z567,Z5033,Z567,Z567⟩,⟨(R u91 Z1389 91),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,(R Z7052 u71 71),Z2464,Z2464⟩,⟨Z3412,(R (R Z7562 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z749,(R Z5185 u78 78),Z749,Z749⟩,⟨(R u27 Z1570 27),(R (R Z6674 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2839,(R Z7165 u71 71),Z2839,Z2839⟩,⟨Z3756,(R (R (R Z7714 u52 52) u108 108) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4750 u8 8),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z977 91),Z5406,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2102 121),Z6881,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),(R Z7336 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z393,(R Z4900 u8 8),Z393,Z393⟩,⟨Z1208,Z5793,Z1208,Z1208⟩,⟨(R (R Z2380 u78 78) u102 102),Z6983,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3284,(R (R Z7479 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨(R Z614 u108 108),(R Z5066 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1425 91),Z6284,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2532 121),(R Z7080 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3475,(R (R Z7605 u104 104) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z780,Z5237,Z780,Z780⟩,⟨Z1622,(R Z6745 u71 71),Z1622,Z1622⟩,⟨Z2873,Z7199,Z2873,Z2873⟩,⟨Z3830,(R (R Z7783 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4771 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1063 u5 5) u22 22),Z5572,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2170,(R Z6910 u108 108),Z2170,Z2170⟩,⟨Z3187,(R Z7375 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z462,Z4929,Z462,Z462⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5871,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2418,(R Z7013 u104 104),Z2418,Z2418⟩,⟨Z3308,Z7499,Z3308,Z3308⟩⟩,⟨⟨(R Z669 u78 78),(R Z5103 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1495,(R (R Z6434 u52 52) u116 116),Z1495,Z1495⟩,⟨(R Z2616 u52 52),(R Z7101 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3563,(R (R Z7627 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z813,Z5293,Z813,Z813⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6775 u52 52) u116 116),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z2932 121),Z7225,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3890,(R Z7807 u104 104),Z3890,Z3890⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4797 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 Z1130 86),Z5656,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2229,Z6932,Z2229,Z2229⟩,⟨Z3233,(R Z7404 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z509,Z4983,Z509,Z509⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨Z2440,(R (R Z7032 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3351,(R Z7541 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z5136 u78 78),Z686,Z686⟩,⟨Z1527,Z6590,Z1527,Z1527⟩,⟨(R (R Z2775 u22 22) u53 53),(R (R (R Z7141 u52 52) u71 71) u116 116),(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩,⟨Z3645,(R (R (R Z7669 u52 52) u108 108) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z866 65),Z5337,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u97 97),Z6815,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u57 Z2953 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4138 u78 78),(R Z7824 u108 108),(R Z4138 u78 78),(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4714,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z926 86),Z5378,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R (R Z6865 u52 52) u108 108) u116 116),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7312 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4856 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z5736,Z1158,Z1158⟩,⟨(R u101 Z2320 101),(R Z6963 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3272,(R Z7462 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z580,Z5042,Z580,Z580⟩,⟨(R u91 Z1393 91),(R Z6202 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7057 u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3437,(R Z7570 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z757,(R Z5191 u78 78),Z757,Z757⟩,⟨(R u91 Z1585 91),Z6702,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2853,Z7174,Z2853,Z2853⟩,⟨Z3776,(R (R Z7727 u52 52) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4755 u8 8) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5415,Z1001,Z1001⟩,⟨Z2117,(R (R Z6893 u71 71) u104 104),Z2117,Z2117⟩,⟨(R u121 Z3143 121),Z7340,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4904 u78 78),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5820,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2389,Z6990,Z2389,Z2389⟩,⟨Z3294,(R (R Z7484 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨Z618,(R Z5071 u78 78),Z618,Z618⟩,⟨(R u91 Z1429 91),(R (R Z6334 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2564 u34 34) u52 52),(R (R Z7087 u71 71) u104 104),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3495,(R Z7609 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z789,Z5243,Z789,Z789⟩,⟨Z1646,Z6753,Z1646,Z1646⟩,⟨Z2887,(R Z7207 u104 104),Z2887,Z2887⟩,⟨Z3861,(R (R Z7792 u52 52) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4777 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1069 86),Z5591,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨Z2207,Z6915,Z2207,Z2207⟩,⟨Z3198,(R Z7380 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z481,Z4934,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5984,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2427,(R Z7019 u108 108),Z2427,Z2427⟩,⟨Z3312,Z7506,Z3312,Z3312⟩⟩,⟨⟨Z674,(R Z5115 u78 78),Z674,Z674⟩,⟨Z1500,Z6458,Z1500,Z1500⟩,⟨(R Z2642 u116 116),(R Z7106 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3575,(R (R Z7639 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z823,Z5298,Z823,Z823⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6793,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2936 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3982 u8 8),(R Z7811 u104 104),(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4820 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1134 86),Z5688,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2233,(R Z6938 u104 104),Z2233,Z2233⟩,⟨Z3251,Z7409,Z3251,Z3251⟩⟩,⟨⟨(R u27 Z531 27),Z4993,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1358,Z6058,Z1358,Z1358⟩,⟨Z2444,(R Z7039 u71 71),Z2444,Z2444⟩,⟨Z3357,(R Z7545 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z5145 u78 78),Z690,Z690⟩,⟨Z1533,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1533,Z1533⟩,⟨Z2790,(R (R Z7146 u71 71) u104 104),Z2790,Z2790⟩,⟨Z3690,Z7675,Z3690,Z3690⟩⟩,⟨⟨Z883,Z5342,Z883,Z883⟩,⟨Z1823,Z6823,Z1823,Z1823⟩,⟨(R u121 Z2974 121),(R Z7275 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R Z4182 u78 78),(R (R (R Z7829 u52 52) u108 108) u116 116),(R Z4182 u78 78),(R Z4182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4733 u8 8) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z5390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),(R (R Z6870 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7320,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4880 u8 8),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1187,Z5749,Z1187,Z1187⟩,⟨Z2345,Z6968,Z2345,Z2345⟩,⟨Z3276,(R Z7467 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z593,Z5049,Z593,Z593⟩,⟨(R u27 Z1400 27),Z6238,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7065 u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3447,Z7575,Z3447,Z3447⟩⟩,⟨⟨(R Z771 u71 71),Z5201,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1592 91),(R Z6731 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2857,(R Z7180 u104 104),Z2857,Z2857⟩,⟨Z3792,(R Z7770 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4759 u8 8) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z5525,Z1029,Z1029⟩,⟨(R u98 Z2148 98),(R (R (R Z6897 u52 52) u71 71) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z3155,(R Z7362 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u1 Z411 1),(R Z4910 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1239 86),Z5849,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7005 u52 52) u116 116),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3300,Z7489,Z3300,Z3300⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z5077 u78 78),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1455,Z6356,Z1455,Z1455⟩,⟨Z2574,(R (R (R Z7091 u52 52) u71 71) u116 116),Z2574,Z2574⟩,⟨Z3524,(R Z7615 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z799 u8 8),Z5253,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1653,(R (R Z6760 u52 52) u116 116),Z1653,Z1653⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7211 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨Z3868,(R (R (R (R Z7799 u52 52) u104 104) u108 108) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4783 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),Z5595,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2220 u108 108),Z6921,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3202,Z7387,Z3202,Z3202⟩⟩,⟨⟨Z485,Z4945,Z485,Z485⟩,⟨Z1324,(R (R Z6016 u52 52) u116 116),Z1324,Z1324⟩,⟨Z2432,Z7024,Z2432,Z2432⟩,⟨Z3316,Z7510,Z3316,Z3316⟩⟩,⟨⟨Z678,(R Z5120 u78 78),Z678,Z678⟩,⟨Z1506,Z6474,Z1506,Z1506⟩,⟨(R u101 Z2734 101),(R Z7113 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3589,Z7657,Z3589,Z3589⟩⟩,⟨⟨(R Z827 u78 78),Z5308,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6801,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u121 Z2941 121),Z7245,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4002 u8 8),(R Z7815 u104 104),(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨Z180,(R Z4826 u8 8),Z180,Z180⟩,⟨(R u86 Z1138 86),Z5695,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2240,(R (R Z6942 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3259,(R Z7426 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z548 91),Z4999,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2448,(R Z7044 u71 71),Z2448,Z2448⟩,⟨Z3375,(R Z7551 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨(R u86 Z1541 86),(R Z6624 u104 104),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3696,(R (R Z7682 u52 52) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z906 u22 22),Z5349,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u98 Z1848 98),Z6827,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2978 121),Z7282,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z4246,Z7836,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4743 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5400,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),Z6877,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7327,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4887 u8 8),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1198 u71 71),Z5761,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2367,Z6976,Z2367,Z2367⟩,⟨Z3280,(R Z7473 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z605,(R Z5060 u78 78),Z605,Z605⟩,⟨(R u91 Z1421 91),(R Z6264 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),(R Z7071 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3469,(R Z7597 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z775 u71 71),Z5206,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1606,(R (R Z6740 u71 71) u104 104),Z1606,Z1606⟩,⟨Z2863,Z7188,Z2863,Z2863⟩,⟨Z3817,(R Z7774 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4764 u8 8) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u116 116),Z5547,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z2161 98),Z6902,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z3178,(R Z7371 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z443 65),Z4921,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1245,Z5854,Z1245,Z1245⟩,⟨Z2412,(R (R Z7009 u104 104) u108 108),Z2412,Z2412⟩,⟨Z3304,Z7495,Z3304,Z3304⟩⟩,⟨⟨Z660,(R Z5084 u78 78),Z660,Z660⟩,⟨Z1481,(R (R Z6388 u52 52) u116 116),Z1481,Z1481⟩,⟨(R u98 Z2586 98),(R Z7096 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3547,Z7621,Z3547,Z3547⟩⟩,⟨⟨Z809,Z5265,Z809,Z809⟩,⟨Z1658,Z6766,Z1658,Z1658⟩,⟨(R u57 Z2916 57),(R Z7220 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3879,(R Z7803 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4789 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u86 Z1126 86),Z5636,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2225,(R (R Z6928 u52 52) u116 116),Z2225,Z2225⟩,⟨Z3207,(R (R Z7394 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z501,Z4967,Z501,Z501⟩,⟨Z1347,(R Z6032 u71 71),Z1347,Z1347⟩,⟨Z2436,Z7028,Z2436,Z2436⟩,⟨Z3321,Z7536,Z3321,Z3321⟩⟩,⟨⟨Z682,(R Z5125 u78 78),Z682,Z682⟩,⟨Z1513,Z6488,Z1513,Z1513⟩,⟨(R u101 Z2742 101),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3619,(R Z7662 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z836 1),Z5328,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1801,(R Z6811 u108 108),Z1801,Z1801⟩,⟨(R u121 Z2945 121),Z7263,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4034 u8 8),(R (R (R Z7819 u52 52) u108 108) u116 116),(R Z4034 u8 8),(R Z4034 u8 8)⟩⟩⟩,⟨⟨⟨Z187,(R Z4835 u8 8),Z187,Z187⟩,⟨(R u86 Z1142 86),Z5709,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2245,(R Z6951 u104 104),Z2245,Z2245⟩,⟨Z3264,Z7438,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z557 91),Z5021,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z6100,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2452,(R Z7048 u71 71),Z2452,Z2452⟩,⟨Z3385,(R (R Z7557 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z735,(R Z5176 u78 78),Z735,Z735⟩,⟨(R u27 Z1554 27),(R Z6642 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7160 u71 71),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,⟨Z3729,(R (R Z7701 u52 52) u116 116),Z3729,Z3729⟩⟩,⟨⟨Z913,Z5360,Z913,Z913⟩,⟨(R u101 Z1897 101),(R (R Z6852 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2982 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨Z4526,Z7840,Z4526,Z4526⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4662,(R (R Z7850 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u86 Z922 86),Z5370,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z6860 u104 104),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7303 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z192,(R Z4847 u8 8),Z192,Z192⟩,⟨Z1151,Z5732,Z1151,Z1151⟩,⟨(R u101 Z2313 101),Z6956,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3269,(R (R Z7457 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z576,Z5036,Z576,Z576⟩,⟨(R u91 Z1390 91),(R Z6158 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,(R Z7054 u71 71),Z2465,Z2465⟩,⟨Z3413,(R (R Z7563 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z751,(R Z5187 u78 78),Z751,Z751⟩,⟨(R u27 Z1572 27),(R (R Z6676 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2840,(R (R (R Z7167 u52 52) u71 71) u116 116),Z2840,Z2840⟩,⟨Z3757,(R (R Z7719 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4751 u8 8) u78 78),Z35,Z35⟩,⟨(R u91 Z980 91),Z5409,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),Z6882,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),Z7337,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z396,(R Z4901 u8 8),Z396,Z396⟩,⟨Z1210,Z5799,Z1210,Z1210⟩,⟨(R (R Z2381 u78 78) u102 102),Z6986,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3286,Z7480,Z3286,Z3286⟩⟩,⟨⟨(R Z615 u108 108),(R Z5067 u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),Z6294,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2537 u97 97),(R Z7082 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3488,(R Z7606 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z781,Z5240,Z781,Z781⟩,⟨Z1626,(R Z6746 u71 71),Z1626,Z1626⟩,⟨Z2874,Z7202,Z2874,Z2874⟩,⟨Z3854,Z7784,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4772 u8 8),Z88,Z88⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z5578,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2175,Z6911,Z2175,Z2175⟩,⟨Z3192,(R Z7376 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z471,Z4930,Z471,Z471⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5872,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2420,(R Z7014 u104 104),Z2420,Z2420⟩,⟨Z3309,Z7503,Z3309,Z3309⟩⟩,⟨⟨Z670,(R Z5104 u78 78),Z670,Z670⟩,⟨Z1496,Z6438,Z1496,Z1496⟩,⟨(R Z2618 u52 52),(R Z7102 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3564,(R (R Z7628 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z820,Z5294,Z820,Z820⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6776,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2933 121),Z7226,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3891,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3891,Z3891⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4813 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1131 86),Z5659,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2230,Z6933,Z2230,Z2230⟩,⟨Z3234,Z7406,Z3234,Z3234⟩⟩,⟨⟨(R Z510 u78 78),Z4985,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1355,Z6050,Z1355,Z1355⟩,⟨Z2441,(R (R Z7033 u52 52) u116 116),Z2441,Z2441⟩,⟨Z3352,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z687,(R Z5139 u78 78),Z687,Z687⟩,⟨(R u86 Z1528 86),Z6596,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2784,(R Z7142 u71 71),Z2784,Z2784⟩,⟨Z3647,(R Z7670 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z872 65),Z5338,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1815 u97 97),Z6816,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u57 Z2954 57),(R Z7269 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R Z4142 u78 78),(R Z7826 u108 108),(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4722,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u86 Z927 86),Z5382,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6866 u108 108),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R Z3074 u52 52),(R Z7313 u108 108),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z4857 u8 8),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1164,Z5737,Z1164,Z1164⟩,⟨(R u101 Z2322 101),(R Z6964 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3273,(R Z7463 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z583,Z5044,Z583,Z583⟩,⟨Z1394,(R (R Z6218 u52 52) u116 116),Z1394,Z1394⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7060 u71 71) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3441,(R Z7571 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z760,(R Z5192 u78 78),Z760,Z760⟩,⟨(R u91 Z1586 91),(R Z6723 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2854,Z7175,Z2854,Z2854⟩,⟨Z3784,(R (R Z7728 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4756 u8 8) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z5416,Z1018,Z1018⟩,⟨Z2130,(R (R Z6894 u71 71) u108 108),Z2130,Z2130⟩,⟨(R u121 Z3144 121),Z7341,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4905 u78 78),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5844,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2392,(R Z7001 u104 104),Z2392,Z2392⟩,⟨Z3297,(R (R Z7485 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z621,(R Z5074 u78 78),Z621,Z621⟩,⟨(R u91 Z1430 91),Z6338,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2565 u34 34) u52 52),(R (R Z7088 u71 71) u108 108),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3517,(R Z7610 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z793,Z5244,Z793,Z793⟩,⟨Z1648,(R Z6756 u104 104),Z1648,Z1648⟩,⟨Z2889,(R Z7208 u108 108),Z2889,Z2889⟩,⟨Z3863,Z7794,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4780 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1073 86),Z5592,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨Z2214,Z6916,Z2214,Z2214⟩,⟨Z3199,Z7383,Z3199,Z3199⟩⟩,⟨⟨Z482,Z4935,Z482,Z482⟩,⟨Z1307,(R Z5998 u104 104),Z1307,Z1307⟩,⟨Z2429,(R Z7020 u108 108),Z2429,Z2429⟩,⟨Z3313,Z7507,Z3313,Z3313⟩⟩,⟨⟨Z675,(R Z5116 u78 78),Z675,Z675⟩,⟨Z1501,(R Z6464 u104 104),Z1501,Z1501⟩,⟨(R Z2644 u116 116),(R Z7109 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3577,Z7640,Z3577,Z3577⟩⟩,⟨⟨(R Z824 u78 78),Z5300,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,⟨(R u121 Z2938 121),Z7235,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3986 u8 8),(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨Z172,(R Z4821 u8 8),Z172,Z172⟩,⟨(R u86 Z1135 86),Z5689,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2235,(R Z6939 u108 108),Z2235,Z2235⟩,⟨Z3252,(R Z7415 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z541 91),Z4994,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),(R Z6074 u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2445,(R Z7040 u71 71),Z2445,Z2445⟩,⟨Z3359,(R Z7546 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z691,(R Z5146 u78 78),Z691,Z691⟩,⟨(R u86 Z1535 86),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u86 Z2792 86),(R (R Z7147 u71 71) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3691,Z7676,Z3691,Z3691⟩⟩,⟨⟨Z898,Z5345,Z898,Z898⟩,⟨Z1825,Z6824,Z1825,Z1825⟩,⟨(R u121 Z2975 121),(R Z7277 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨(R Z4186 u78 78),(R Z7830 u108 108),(R Z4186 u78 78),(R Z4186 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4737 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z5394,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1998 101),Z6871,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3100 u116 116),(R Z7324 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4882 u8 8),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1189,Z5750,Z1189,Z1189⟩,⟨Z2356,Z6969,Z2356,Z2356⟩,⟨Z3277,(R Z7469 u108 108),Z3277,Z3277⟩⟩,⟨⟨Z596,Z5053,Z596,Z596⟩,⟨(R u27 Z1401 27),Z6246,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2490 57),(R Z7066 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3456,Z7579,Z3456,Z3456⟩⟩,⟨⟨(R Z772 u71 71),Z5203,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1596 91),(R Z6732 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2858,Z7182,Z2858,Z2858⟩,⟨Z3810,(R Z7771 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4760 u8 8) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5526,Z1032,Z1032⟩,⟨Z2150,(R Z6898 u71 71),Z2150,Z2150⟩,⟨Z3158,(R (R Z7366 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),(R Z4915 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1241 86),Z5850,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7006,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3301,Z7492,Z3301,Z3301⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z5081 u78 78),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1469,(R Z6370 u104 104),Z1469,Z1469⟩,⟨(R u98 Z2577 98),(R Z7092 u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3525,(R Z7617 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z801 u8 8),Z5254,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1654,Z6761,Z1654,Z1654⟩,⟨(R Z2909 u104 104),Z7212,(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨Z3873,(R (R Z7800 u104 104) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4785 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1123 86),Z5598,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2221 u108 108),(R Z6924 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3203,Z7389,Z3203,Z3203⟩⟩,⟨⟨Z488,Z4947,Z488,Z488⟩,⟨Z1329,Z6018,Z1329,Z1329⟩,⟨Z2433,Z7025,Z2433,Z2433⟩,⟨Z3317,(R (R Z7518 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z5122 u78 78),Z679,Z679⟩,⟨Z1507,(R (R Z6478 u52 52) u116 116),Z1507,Z1507⟩,⟨(R u101 Z2736 101),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3591,Z7658,Z3591,Z3591⟩⟩,⟨⟨(R Z829 u78 78),Z5309,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1797,(R (R Z6802 u52 52) u116 116),Z1797,Z1797⟩,⟨(R u121 Z2942 121),(R Z7257 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4006 u8 8),(R Z7816 u104 104),(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨Z184,(R Z4827 u8 8),Z184,Z184⟩,⟨(R u86 Z1139 86),Z5699,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2241,Z6943,Z2241,Z2241⟩,⟨Z3260,(R (R Z7430 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z550 91),Z5013,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R Z6088 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2449,(R (R Z7045 u71 71) u104 104),Z2449,Z2449⟩,⟨Z3376,(R (R Z7553 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z726,(R Z5173 u78 78),Z726,Z726⟩,⟨(R u86 Z1544 86),(R Z6628 u104 104),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2806,(R (R Z7155 u71 71) u108 108),Z2806,Z2806⟩,⟨Z3708,(R (R Z7683 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z908 u22 22),Z5352,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6833,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2979 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨Z4274,(R (R Z7837 u52 52) u116 116),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4744 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z5401,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2093 121),(R (R Z6878 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3106 57),(R (R Z7328 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z4888 u8 8),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1199 u71 71),Z5765,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2376 u102 102),Z6977,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3281,Z7474,Z3281,Z3281⟩⟩,⟨⟨Z608,(R Z5061 u78 78),Z608,Z608⟩,⟨(R u91 Z1422 91),(R (R Z6278 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R (R Z7074 u71 71) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3470,(R (R Z7601 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z776 u71 71),Z5228,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1614,(R (R Z6741 u71 71) u108 108),Z1614,Z1614⟩,⟨Z2867,Z7191,Z2867,Z2867⟩,⟨Z3823,(R Z7775 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4765 u8 8) u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1040 u116 116),Z5562,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2162,Z6906,Z2162,Z2162⟩,⟨Z3180,(R Z7372 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z450 65),Z4924,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1247,Z5866,Z1247,Z1247⟩,⟨Z2415,(R Z7010 u104 104),Z2415,Z2415⟩,⟨Z3305,Z7496,Z3305,Z3305⟩⟩,⟨⟨(R Z665 u78 78),(R Z5085 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1483,Z6392,Z1483,Z1483⟩,⟨(R u98 Z2587 98),(R Z7098 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3548,(R (R Z7623 u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z810,Z5269,Z810,Z810⟩,⟨(R u98 Z1752 98),Z6767,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u57 Z2917 57),Z7221,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3880,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R Z4792 u8 8),Z141,Z141⟩,⟨(R u86 Z1127 86),Z5644,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2226,Z6929,Z2226,Z2226⟩,⟨Z3209,Z7395,Z3209,Z3209⟩⟩,⟨⟨(R Z506 u78 78),Z4979,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1350,Z6034,Z1350,Z1350⟩,⟨Z2437,Z7029,Z2437,Z2437⟩,⟨Z3326,Z7537,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z5127 u78 78),Z683,Z683⟩,⟨Z1516,Z6490,Z1516,Z1516⟩,⟨(R u101 Z2745 101),(R Z7126 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3620,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z840 1),Z5329,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1811,Z6812,Z1811,Z1811⟩,⟨(R u57 Z2947 57),(R (R Z7265 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4038 u8 8),(R Z7820 u108 108),(R Z4038 u8 8),(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨Z188,(R Z4836 u8 8),Z188,Z188⟩,⟨(R u86 Z1143 86),Z5710,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u101 Z2304 101),(R Z6952 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3265,Z7439,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z558 91),Z5022,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),(R Z6114 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2453,(R (R (R Z7049 u52 52) u71 71) u116 116),Z2453,Z2453⟩,⟨Z3386,Z7558,Z3386,Z3386⟩⟩,⟨⟨Z738,(R Z5177 u78 78),Z738,Z738⟩,⟨(R u27 Z1558 27),(R Z6643 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2833,(R Z7161 u71 71),Z2833,Z2833⟩,⟨Z3752,Z7703,Z3752,Z3752⟩⟩,⟨⟨(R u86 Z914 86),Z5364,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u101 Z1901 101),(R (R Z6856 u104 104) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7290,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z4538,(R (R Z7843 u52 52) u116 116),Z4538,Z4538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4666,(R (R Z7851 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z924,Z5372,Z924,Z924⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6861 u104 104),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7307,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z193,(R Z4852 u8 8),Z193,Z193⟩,⟨Z1152,Z5734,Z1152,Z1152⟩,⟨(R u101 Z2316 101),Z6957,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3270,Z7458,Z3270,Z3270⟩⟩,⟨⟨Z578,Z5038,Z578,Z578⟩,⟨(R u91 Z1391 91),Z6178,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2471,(R Z7055 u71 71),Z2471,Z2471⟩,⟨Z3415,Z7564,Z3415,Z3415⟩⟩,⟨⟨Z753,(R Z5189 u78 78),Z753,Z753⟩,⟨(R u91 Z1580 91),Z6678,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2841,(R (R (R Z7168 u52 52) u71 71) u116 116),Z2841,Z2841⟩,⟨Z3763,Z7721,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4752 u8 8) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5412,Z989,Z989⟩,⟨(R u121 Z2109 121),(R Z6886 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3138 121),Z7338,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4902 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1219,Z5813,Z1219,Z1219⟩,⟨Z2382,(R (R Z6988 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3288,Z7482,Z3288,Z3288⟩⟩,⟨⟨(R Z616 u108 108),(R Z5068 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),Z6296,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,(R Z7083 u71 71),Z2541,Z2541⟩,⟨Z3489,(R Z7607 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z783,Z5241,Z783,Z783⟩,⟨Z1629,(R Z6747 u71 71),Z1629,Z1629⟩,⟨Z2875,Z7203,Z2875,Z2875⟩,⟨Z3858,(R (R Z7787 u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4773 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z5579,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨Z2193,(R (R Z6913 u52 52) u116 116),Z2193,Z2193⟩,⟨Z3195,(R Z7377 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5954,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2421,(R Z7015 u104 104),Z2421,Z2421⟩,⟨Z3310,(R Z7504 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z672,(R Z5110 u78 78),Z672,Z672⟩,⟨Z1498,Z6440,Z1498,Z1498⟩,⟨Z2632,(R (R (R Z7103 u52 52) u71 71) u116 116),Z2632,Z2632⟩,⟨Z3569,(R (R Z7629 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z821,Z5295,Z821,Z821⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6789 u52 52) u116 116),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2934 121),(R Z7230 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3974 u8 8),(R Z7809 u104 104),(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨Z165,(R Z4815 u8 8),Z165,Z165⟩,⟨(R u86 Z1132 86),Z5668,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2231,Z6934,Z2231,Z2231⟩,⟨Z3245,(R (R Z7407 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R Z511 u78 78),Z4986,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1356,Z6052,Z1356,Z1356⟩,⟨Z2442,Z7034,Z2442,Z2442⟩,⟨Z3353,(R Z7543 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z688,(R Z5141 u78 78),Z688,Z688⟩,⟨Z1530,(R (R Z6604 u104 104) u108 108),Z1530,Z1530⟩,⟨(R u86 Z2786 86),(R Z7143 u71 71),(R u86 Z2786 86),(R u86 Z2786 86)⟩,⟨Z3651,(R Z7671 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z875 65),Z5340,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1817 u97 97),Z6817,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u57 Z2955 57),(R Z7270 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4146 u78 78),(R (R (R Z7827 u52 52) u108 108) u116 116),(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z928 86),Z5383,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6867 u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z3075,(R (R Z7316 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z247,(R Z4858 u8 8),Z247,Z247⟩,⟨Z1178,Z5747,Z1178,Z1178⟩,⟨Z2325,Z6966,Z2325,Z2325⟩,⟨Z3274,(R (R (R Z7464 u52 52) u104 104) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z588,Z5045,Z588,Z588⟩,⟨(R u27 Z1397 27),Z6222,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2485 u104 104),(R Z7062 u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨Z763,Z5195,Z763,Z763⟩,⟨(R u91 Z1590 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2855,Z7176,Z2855,Z2855⟩,⟨Z3786,(R (R Z7729 u52 52) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4757 u8 8) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z5417,Z1021,Z1021⟩,⟨(R Z2139 u34 34),(R Z6895 u71 71),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z3149 121),Z7347,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4907 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5847,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2401,(R Z7002 u108 108),Z2401,Z2401⟩,⟨Z3298,Z7486,Z3298,Z3298⟩⟩,⟨⟨(R Z639 u5 5),(R Z5075 u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1447,Z6340,Z1447,Z1447⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z7089 u71 71),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3519,(R Z7611 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z796,Z5245,Z796,Z796⟩,⟨Z1651,(R Z6757 u108 108),Z1651,Z1651⟩,⟨Z2894,Z7209,Z2894,Z2894⟩,⟨Z3864,(R (R Z7797 u104 104) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4781 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1077 86),Z5593,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R Z2217 u108 108),Z6917,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3200,(R (R Z7384 u52 52) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z483,Z4939,Z483,Z483⟩,⟨Z1318,(R Z6000 u104 104),Z1318,Z1318⟩,⟨Z2430,Z7022,Z2430,Z2430⟩,⟨Z3314,(R (R Z7508 u52 52) u116 116),Z3314,Z3314⟩⟩,⟨⟨Z676,(R Z5117 u78 78),Z676,Z676⟩,⟨Z1503,(R Z6466 u108 108),Z1503,Z1503⟩,⟨(R u101 Z2729 101),(R (R Z7110 u71 71) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3578,(R Z7652 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R Z825 u78 78),Z5304,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6795,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2939 121),Z7242,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z3994 u8 8),(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨Z174,(R Z4822 u8 8),Z174,Z174⟩,⟨(R u86 Z1136 86),Z5691,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2236,Z6940,Z2236,Z2236⟩,⟨Z3257,(R (R Z7419 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z544 91),Z4996,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z6078,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2446,(R Z7041 u71 71),Z2446,Z2446⟩,⟨Z3372,(R (R (R Z7548 u52 52) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z694,(R Z5153 u78 78),Z694,Z694⟩,⟨(R u86 Z1537 86),(R Z6618 u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u86 Z2794 86),(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3692,(R (R Z7678 u52 52) u116 116),Z3692,Z3692⟩⟩,⟨⟨(R Z904 u22 22),Z5347,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1827,(R (R Z6825 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u121 Z2976 121),(R (R Z7279 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨Z4210,(R (R Z7833 u52 52) u116 116),Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4738 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z5398,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6874 u52 52) u116 116),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R Z3101 u108 108),(R Z7325 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4885 u8 8),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1195 u71 71),Z5751,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2358,Z6973,Z2358,Z2358⟩,⟨Z3278,(R (R (R Z7470 u52 52) u108 108) u116 116),Z3278,Z3278⟩⟩,⟨⟨Z602,(R Z5057 u78 78),Z602,Z602⟩,⟨(R u27 Z1403 27),Z6251,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2503 57),(R Z7068 u71 71),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3463,Z7582,Z3463,Z3463⟩⟩,⟨⟨Z773,Z5204,Z773,Z773⟩,⟨(R u91 Z1597 91),(R Z6734 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2859,Z7185,Z2859,Z2859⟩,⟨Z3811,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4761 u8 8) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5529,Z1036,Z1036⟩,⟨(R u98 Z2152 98),(R Z6900 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z3172,Z7367,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z437 65),(R Z4916 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1242 86),Z5851,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2409,Z7007,Z2409,Z2409⟩,⟨Z3302,(R Z7493 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z5082 u78 78),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1470,(R Z6372 u104 104),Z1470,Z1470⟩,⟨(R u98 Z2584 98),(R Z7094 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3545,(R (R Z7619 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z803 u8 8),Z5255,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1656,Z6763,Z1656,Z1656⟩,⟨(R (R Z2910 u104 104) u116 116),Z7214,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,⟨Z3874,(R (R Z7801 u104 104) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4787 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1124 86),Z5601,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2222,Z6926,Z2222,Z2222⟩,⟨Z3204,(R (R Z7392 u52 52) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨Z1330,Z6020,Z1330,Z1330⟩,⟨Z2434,Z7026,Z2434,Z2434⟩,⟨Z3319,(R Z7531 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z5123 u78 78),Z680,Z680⟩,⟨Z1510,(R (R Z6480 u52 52) u116 116),Z1510,Z1510⟩,⟨(R u101 Z2738 101),(R Z7115 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3599,(R (R Z7660 u104 104) u108 108),Z3599,Z3599⟩⟩,⟨⟨Z830,Z5310,Z830,Z830⟩,⟨Z1799,Z6803,Z1799,Z1799⟩,⟨(R u121 Z2943 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4018 u8 8),(R Z7817 u104 104),(R Z4018 u8 8),(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨Z185,(R Z4831 u8 8),Z185,Z185⟩,⟨(R u86 Z1140 86),Z5700,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,⟨Z3262,Z7431,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z554 91),Z5014,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z6090,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2450,(R (R Z7046 u71 71) u108 108),Z2450,Z2450⟩,⟨Z3382,Z7554,Z3382,Z3382⟩⟩,⟨⟨Z728,(R Z5174 u78 78),Z728,Z728⟩,⟨(R Z1549 u78 78),(R (R (R Z6638 u52 52) u108 108) u116 116),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2815,(R (R Z7156 u71 71) u108 108),Z2815,Z2815⟩,⟨Z3716,(R (R Z7684 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z909 u22 22),Z5356,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z6835 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2980 121),Z7284,(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨Z4298,(R (R Z7838 u52 52) u116 116),Z4298,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4747 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z5402,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3112 57),Z7330,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z390,(R Z4898 u8 8),Z390,Z390⟩,⟨Z1201,Z5771,Z1201,Z1201⟩,⟨(R (R Z2377 u78 78) u102 102),(R (R Z6978 u52 52) u116 116),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3282,(R (R Z7475 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨Z612,(R Z5062 u78 78),Z612,Z612⟩,⟨(R u91 Z1423 91),(R (R Z6280 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3471,Z7602,Z3471,Z3471⟩⟩,⟨⟨Z777,Z5232,Z777,Z777⟩,⟨Z1620,(R Z6743 u71 71),Z1620,Z1620⟩,⟨Z2868,(R Z7194 u104 104),Z2868,Z2868⟩,⟨Z3824,(R (R (R Z7778 u52 52) u108 108) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4766 u8 8) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u116 116),Z5567,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z2163 98),Z6908,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3181,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z455,Z4925,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5869,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2416,(R Z7011 u104 104),Z2416,Z2416⟩,⟨Z3306,(R (R Z7497 u52 52) u116 116),Z3306,Z3306⟩⟩,⟨⟨(R Z666 u78 78),(R Z5086 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1493,Z6404,Z1493,Z1493⟩,⟨(R Z2589 u116 116),(R (R Z7099 u71 71) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3550,Z7624,Z3550,Z3550⟩⟩,⟨⟨Z811,Z5273,Z811,Z811⟩,⟨(R u98 Z1753 98),(R Z6771 u104 104),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u57 Z2926 57),Z7222,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3881,(R Z7805 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z161,(R Z4795 u8 8),Z161,Z161⟩,⟨(R u86 Z1128 86),Z5647,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2227,Z6930,Z2227,Z2227⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩,⟨⟨(R Z507 u78 78),Z4981,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1352,Z6038,Z1352,Z1352⟩,⟨Z2438,Z7030,Z2438,Z2438⟩,⟨Z3337,(R (R Z7539 u104 104) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z684,(R Z5131 u78 78),Z684,Z684⟩,⟨Z1519,(R (R Z6518 u52 52) u116 116),Z1519,Z1519⟩,⟨(R u101 Z2746 101),(R (R Z7137 u71 71) u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3642,(R Z7666 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z859 65),Z5333,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1812 u97 97),Z6813,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u57 Z2948 57),(R Z7266 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4042 u8 8),(R Z7822 u108 108),(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨Z189,(R Z4837 u8 8),Z189,Z189⟩,⟨(R u86 Z1145 86),Z5714,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u101 Z2307 101),Z6953,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3266,(R (R Z7440 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨Z560,Z5026,Z560,Z560⟩,⟨(R u91 Z1387 91),(R Z6122 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2454,(R Z7050 u71 71),Z2454,Z2454⟩,⟨Z3388,Z7560,Z3388,Z3388⟩⟩,⟨⟨Z739,(R Z5178 u78 78),Z739,Z739⟩,⟨(R u27 Z1564 27),(R (R Z6658 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2834,(R (R (R Z7163 u52 52) u71 71) u116 116),Z2834,Z2834⟩,⟨Z3753,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u86 Z916 86),Z5365,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u101 Z1902 101),(R Z6857 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7296,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z4542,(R (R Z7844 u52 52) u116 116),Z4542,Z4542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25148 ok25148)
