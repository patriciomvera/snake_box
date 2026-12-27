import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s39651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 8191237152325639897102) (lf 57349)) (node (lf 12148121769) (lf 131952939196460) (lf 12148121769) (lf 12148121769)) (node (lf 11806492703664705568816) (lf 783713203023888414) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6913040425) (lf 13154803780) (lf 6913040425) (lf 6913040425))) (node (node (lf 221195) (lf 3162443) (lf 8781650059574266019860) (lf 221195)) (node (lf 131403519221903) (lf 954868683447631936) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695883) (lf 837764095133827116) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017710) (lf 8117197971152999383048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 3211649) (lf 114362363281476) (lf 6641530511650192507012)) (node (lf 1515699) (lf 131956697751652) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 1144046258828066868) (lf 14295916693) (lf 14295916693)) (node (lf 2089207) (lf 8707754990291166740488) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 756691608145297438) (lf 8707800059272789360708) (lf 51131384569883)) (node (lf 68723839311917) (lf 1080950782456741916) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 9127223304) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985967) (lf 8781496932788888633356) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597575) (lf 3359007) (lf 8707863079980758712334) (lf 1597575)) (node (lf 1368103) (lf 95666840535086) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 131951999320094) (lf 811075) (lf 811075)) (node (lf 15906726115) (lf 17181892736) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3293533) (lf 8117360110635189665818) (lf 9961593105864873598986)) (node (lf 1369129474381430824) (lf 1144019867797536832) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15906480269) (lf 1116987273641721900) (lf 15906480269) (lf 15906480269)) (node (lf 1085498367919390896) (lf 6493920521460625080328) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546515) (lf 954846693215076376) (lf 140751448047696) (lf 10671546515)) (node (lf 3825639465) (lf 136355549110392) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419007622332438) (lf 1080980471687053376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 6936615359831718608908) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312397) (lf 131951999672350) (lf 8707854103567829532742) (lf 10537312397)) (node (lf 139100906021021) (lf 6862999529118679597084) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 16577036300) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 8707800028486463782924) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 120956211920916) (lf 10000343173)) (node (lf 2751782921) (lf 954870335466537012) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821735768159698950) (lf 9371810772940340330536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 1112519962998456388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027202697) (lf 3178861) (lf 7674737332057157451802) (lf 14027202697)) (node (lf 132504104607913) (lf 117657073090646) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966972615) (lf 864786792409727022) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 8191047997842755108872) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 711654512359882780) (lf 8707746005082144538672) (lf 84122774184073)) (node (lf 12416524441) (lf 1080949682676662296) (lf 12416524441) (lf 12416524441)) (node (lf 16644751572) (lf 9298276022413756923988) (lf 16644751572) (lf 16644751572)) (node (lf 68726792364093) (lf 84671790792716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 8707863122861712195676) (lf 10551960982613777399830)) (node (lf 9298023808193998979228) (lf 9298023790048298139676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088922192) (lf 882803942785318926) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304358904001) (lf 7674512145478718750734) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8117450179329202356244) (lf 10134560903)) (node (lf 15906250925) (lf 954865384912748602) (lf 15906250925) (lf 15906250925)) (node (lf 1477224662940811272) (lf 9372062974519473537064) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1957999) (lf 1071971068510322768) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3408249) (lf 108863462883376) (lf 46731190542357)) (node (lf 11363716799950966136882) (lf 126456924258400) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586323) (lf 9297996781644673400884) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 8117360100739585015816) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 963877533110681628) (lf 8707746011679214305340) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 1080969473886257176) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 1117024664419237990) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 120955675049996) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12953313433) (lf 783720902490964012) (lf 12953313433) (lf 12953313433)) (node (lf 12819325103) (lf 9150620974244193681436) (lf 12819325103) (lf 12819325103)) (node (lf 15906676933) (lf 882790193923776538) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 129751902421006) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 7674737325460087685134) (lf 90119)) (node (lf 15369412777) (lf 1135001673426501676) (lf 15369412777) (lf 15369412777)) (node (lf 17248559295) (lf 1080962877219045406) (lf 17248559295) (lf 17248559295)) (node (lf 991333) (lf 13960110160) (lf 991333) (lf 991333))) (node (node (lf 1155085) (lf 3178833) (lf 103364428267546) (lf 1155085)) (node (lf 1071961176731410598) (lf 107215269396544) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794187) (lf 864785692898099244) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 5460875831733246869512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957683957892) (lf 711652313336627224) (lf 130855037943876) (lf 7822230220957683957892)) (node (lf 2023609) (lf 1135032463510175844) (lf 2023609) (lf 2023609)) (node (lf 14832804037) (lf 9298023806540972556346) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 8191291192222633558024) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 810734803673841694) (lf 8707854102468317904964) (lf 51131384569869)) (node (lf 68723570810909) (lf 1080956280014962716) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763637916) (lf 882803942382665736) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304358887615) (lf 8191237151226128269324) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3457315) (lf 7231817312605183361044) (lf 1335443)) (node (lf 3154436103) (lf 1035923581135798318) (lf 3154436103) (lf 3154436103)) (node (lf 1859779) (lf 1080958479843557416) (lf 1859779) (lf 1859779)) (node (lf 1126030764565946594) (lf 882808893070671932) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171593) (lf 3277151) (lf 7305757414586021543962) (lf 1171593)) (node (lf 132503030849709) (lf 1026937272601968724) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 9298185928430976794668) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 7674512142180183867400) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 107212585041944) (lf 140752253354076) (lf 14429642887)) (node (lf 4362543129) (lf 138554572824700) (lf 4362543129) (lf 4362543129)) (node (lf 14430134423) (lf 1144019866924875840) (lf 14430134423) (lf 14430134423)) (node (lf 17114816731) (lf 8707502790911056789516) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345229) (lf 1135014319085289502) (lf 8781650087062056714310) (lf 14832345229)) (node (lf 106115557073053) (lf 1080962877084827676) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530088654) (lf 891811141905858572) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023611969) (lf 8707854071681992327180) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1155205) (lf 3424567) (lf 6936768486617095995412) (lf 1155205)) (node (lf 11342766217) (lf 1026927929504596020) (lf 11342766217) (lf 11342766217)) (node (lf 963883583311200390) (lf 1116985074618466344) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091565) (lf 1112503470458011718) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3309933) (lf 9445624763136495632410) (lf 1812111379)) (node (lf 1466419) (lf 1035945571368353878) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 1135002771931267118) (lf 14966972559) (lf 14966972559)) (node (lf 1859763) (lf 103363220307976) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 774704907143184412) (lf 8191246178216592326704) (lf 12416393365)) (node (lf 1531963) (lf 774702705234247704) (lf 1531963) (lf 1531963)) (node (lf 16644735128) (lf 1117018059967332448) (lf 16644735128) (lf 16644735128)) (node (lf 114852675792886373586534460) (lf 7305604284502109274124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12819095707) (lf 1026913083346157608) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 9371909845535072895004) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 1062947927880466446) (lf 15504023779) (lf 15504023779)) (node (lf 141303956250817) (lf 6493947546356924235790) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 8707754996888236507156) (lf 11208351879)) (node (lf 15906218125) (lf 107214866743354) (lf 15906218125) (lf 15906218125)) (node (lf 647179) (lf 1080959579623637036) (lf 647179) (lf 647179)) (node (lf 13503584176538449985582) (lf 1071978765091717214) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 129754184122416) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 16107724896) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 9298023803242437673012) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 7231970428395444469768) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868947) (lf 1026927927893983260) (lf 8707755018878469062716) (lf 120409073868947)) (node (lf 35738222026781) (lf 9298122867041077215256) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1144050660901109880) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 140746884644876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1581213) (lf 878304193461829676) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 936833390257528858) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 7305703364793423233038) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 8781541969884674048014) (lf 1106053)) (node (lf 15369347205) (lf 878300895061114926) (lf 15369347205) (lf 15369347205)) (node (lf 17248559293) (lf 8486340030305348829214) (lf 17248559293) (lf 17248559293)) (node (lf 1621361843396968488) (lf 14765416540) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 120956614574106) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 1035935129564659776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832771277) (lf 9298023798844391161900) (lf 14832771277) (lf 14832771277)) (node (lf 141303419363537) (lf 7231763262812585050120) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910023) (lf 774702708119928856) (lf 122059079008326) (lf 1677910023)) (node (lf 1564839) (lf 131956831510630) (lf 1564839) (lf 1564839)) (node (lf 14295802005) (lf 1116994970223116346) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315284664) (lf 8191345235418162102280) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361557) (lf 954849991749959710) (lf 8781650085962545086532) (lf 10537361557)) (node (lf 106115557187765) (lf 7084324429206577840156) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701915) (lf 990866690986631176) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 7674737324360576057356) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3440943) (lf 8707556838504631844884) (lf 1089541)) (node (lf 11342766215) (lf 1116999921649516590) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 8486285992607378423848) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517284) (lf 891820490371940420) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155209) (lf 3440993) (lf 8781496940485470027802) (lf 1155209)) (node (lf 132504104607919) (lf 131955623551060) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731143) (lf 1144046258291195948) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 9445399573259522048008) (lf 2056437) (lf 2056437))) (node (node (lf 31337759285257) (lf 1035935126880305176) (lf 130857722298476) (lf 31337759285257)) (node (lf 8120639513) (lf 1135043458626453624) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1135039060378615872) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034554964132026) (lf 6936642381429482881036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730829) (lf 878296496611885096) (lf 8707854109065387671632) (lf 121508719730829)) (node (lf 139100905971885) (lf 837755299040804892) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915261587614) (lf 1062947927746248716) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70926620958785) (lf 9445732841830971326476) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1613957) (lf 3359035) (lf 8117360107336654782484) (lf 1613957)) (node (lf 828759099802173576) (lf 131954483036212) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581701) (lf 1080989266169593896) (lf 581701) (lf 581701)) (node (lf 130307497500845) (lf 990906273405468723) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 3285391) (lf 8781587012478017601562) (lf 14161191059)) (node (lf 417811) (lf 1117010364661170262) (lf 417811) (lf 417811)) (node (lf 6510223439) (lf 9150620984139798331438) (lf 6510223439) (lf 6510223439)) (node (lf 8389599349) (lf 120955406614536) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 810733704162213916) (lf 8191291214212866113584) (lf 12416393365)) (node (lf 105016045559963) (lf 6862999526919656341528) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 139654083887200) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 8707556834106585333772) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12819095695) (lf 131952670761000) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 1116978477548699676) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 9932529684) (lf 1876069) (lf 1876069)) (node (lf 1157564759124345024) (lf 8117261024846317568014) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1122313) (lf 3227973) (lf 8191291198819703324692) (lf 1122313)) (node (lf 26941189316623) (lf 131953878720570) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 7822230229749414133804) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 3391869) (lf 108864268189756) (lf 99516339626131)) (node (lf 16443220149) (lf 138547794247776) (lf 16443220149) (lf 16443220149)) (node (lf 51132995624981) (lf 131953475715124) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547829) (lf 7674728314962298044424) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618171440365453450) (lf 131951864864796) (lf 7674737355146901635140) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1080990364607496216) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 806221308240166920) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513899808129212) (lf 7674638245168773726220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368227) (lf 954870334929666092) (lf 1368227) (lf 1368227)) (node (lf 35738356260913) (lf 6641602572536254922782) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143297191) (lf 990876588403556378) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 8781442890692871716878) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 8781587005880947834894) (lf 1597573)) (node (lf 1026915284316078212) (lf 878307492130979886) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 9445602264933595545776) (lf 1080969474288910366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255283307) (lf 15972810803) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3178845) (lf 6936768489915630878746) (lf 1171471)) (node (lf 35737416622121) (lf 1116998270033264704) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 963864884700430380) (lf 15906480325) (lf 15906480325)) (node (lf 141303419347121) (lf 8707502788712033533960) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 837753102903230488) (lf 120960238452816) (lf 10268893331)) (node (lf 2023591) (lf 1135033559263707238) (lf 2023591) (lf 2023591)) (node (lf 134704470204565) (lf 1117024661466447930) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833435) (lf 8707863076682223829000) (lf 8523833435) (lf 8523833435))) (node (node (lf 86322065875085) (lf 107212987695134) (lf 8707800060372300988486) (lf 86322065875085)) (node (lf 103916399665309) (lf 9150359765465805717532) (lf 103916399665309) (lf 103916399665309)) (node (lf 69825364451359) (lf 1071955126732570632) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881518900173848766) (lf 8781541968785162420236) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 103364025614356) (lf 1409392645)) (node (lf 15503515783) (lf 878304193998700596) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 1080962877890134056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441399468076) (lf 1112503470323793988) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1712269) (lf 3359079) (lf 8191237158922709663770) (lf 1712269)) (node (lf 12953460909) (lf 1135023663659057236) (lf 12953460909) (lf 12953460909)) (node (lf 7449731087) (lf 810743596881182766) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 7305793455477668479024) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 1144052856904466556) (lf 16711622837) (lf 16711622837)) (node (lf 16711868629) (lf 1135023662652194900) (lf 16711868629) (lf 16711868629)) (node (lf 70926889492573) (lf 8117234002149041668108) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 34636696870927) (lf 837761898996252712) (lf 8781650092559614853200) (lf 34636696870927)) (node (lf 9298023808194401697964) (lf 9150422815860589019164) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 12013649934) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 6493920524759159963662) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 7231970434992514236436) (lf 1543626759)) (node (lf 59926672416781) (lf 1135014320561684532) (lf 59926672416781) (lf 59926672416781)) (node (lf 663621) (lf 1117024660258488360) (lf 663621) (lf 663621)) (node (lf 8855504637150434525356) (lf 1112511167710609488) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 8781641055673546145818) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1144031966183538774) (lf 1466515) (lf 1466515)) (node (lf 131955422773452) (lf 8412553066105004310580) (lf 131955422773452) (lf 131955422773452)) (node (lf 8389566549) (lf 140746616209416) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 864776894858919964) (lf 8707854091473201627184) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8486340027006813945880) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846135515) (lf 1080990369707769956) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719069) (lf 103363488743436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140077751713934) (lf 1134999474403246120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1080989265364287516) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 1112503467102568468) (lf 15906676963) (lf 15906676963)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11342651529) (lf 3375433) (lf 8191345242015231868948) (lf 11342651529)) (node (lf 61026184060943) (lf 1135009370007896122) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679499) (lf 9150395803058917769260) (lf 1679499) (lf 1679499)) (node (lf 140203773452495) (lf 6936606350433440595976) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525703317) (lf 3359103) (lf 129754989428796) (lf 117108525703317)) (node (lf 516153) (lf 139651063988320) (lf 516153) (lf 516153)) (node (lf 64327672045589) (lf 1080990366486544436) (lf 64327672045589) (lf 64327672045589)) (node (lf 1040503) (lf 9445615746041636225032) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 1134992877333479452) (lf 8781541999571487998020) (lf 33537051025429)) (node (lf 35738221977645) (lf 9298275989428408090648) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861148) (lf 666607519627640840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 8781442889593360089100) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15369314467) (lf 1026915282369413164) (lf 15369314467) (lf 15369314467)) (node (lf 11806208975238779568176) (lf 1080958479172468766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1108016365720617126) (lf 12616958003) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211535) (lf 9445579720543152078862) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 8707745986390446866446) (lf 90117)) (node (lf 11611218053) (lf 131954482970668) (lf 11611218053) (lf 11611218053)) (node (lf 11806492703664571351088) (lf 1080959578684112926) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 991335) (lf 13154312260) (lf 991335) (lf 991335))) (node (node (lf 1155211) (lf 3195211) (lf 9445732846229017837588) (lf 1155211)) (node (lf 131403384938639) (lf 954870336271843392) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 1080966176693501996) (lf 1794243) (lf 1794243)) (node (lf 8855513644349823500462) (lf 8190984947447971807240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822122132367603810436) (lf 3342721) (lf 120959433146436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 1117018061242564708) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 9298276004821570879540) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023655) (lf 8781541966586139164680) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 774706006654812190) (lf 8781587035567761784900) (lf 33537050976269)) (node (lf 68723839311901) (lf 9371657643955939688476) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703500) (lf 12013600776) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304358985951) (lf 7305793435686459179020) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1204363) (lf 3408159) (lf 84672327663636) (lf 1204363)) (node (lf 3154452519) (lf 107214061436974) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 1116979577060327454) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 882803945067020336) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745353871) (lf 3342685) (lf 8191147086930162090010) (lf 11745353871)) (node (lf 1369129474381414440) (lf 1144021520621748288) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8707854109071898083468) (lf 1135001672419639340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107209818288) (lf 6936642379230459625480) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 122060555403356) (lf 14429642899)) (node (lf 3825639449) (lf 136355548954691) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248573974) (lf 131954281021504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 7231763265011608305676) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 1116979578335592478) (lf 8781641079862801956934) (lf 12684861589)) (node (lf 106115557138605) (lf 7084360458003596869660) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 1112485874379390988) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 8781587004781436207116) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122437) (lf 3522869) (lf 129752305074196) (lf 1122437)) (node (lf 3825606697) (lf 98965375418420) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 1080980470076440616) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057823949) (lf 936857579513495603) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1712305) (lf 3195245) (lf 8117459189826991996954) (lf 1712305)) (node (lf 16174686377) (lf 117660831187030) (lf 16174686377) (lf 16174686377)) (node (lf 16040714439) (lf 1080969475362652206) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 8707556831907562078216) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 878288799225069596) (lf 8781532981377116962864) (lf 10268893321)) (node (lf 16711622825) (lf 711652310450946072) (lf 16711622825) (lf 16711622825)) (node (lf 14363033752) (lf 1080990368768245846) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672658419772) (lf 6493947545257412608012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10551960982613777367054) (lf 963862688562855976) (lf 8781650099156684619868) (lf 10551960982613777367054)) (node (lf 1564735) (lf 1080980469271134236) (lf 1564735) (lf 1564735)) (node (lf 1585337444088905808) (lf 1112496869630050318) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224751857) (lf 8117234003248553295886) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 8707745989688981749780) (lf 11208302727)) (node (lf 130304812916909) (lf 954870335869190202) (lf 130304812916909) (lf 130304812916909)) (node (lf 647235) (lf 9372080988917983051816) (lf 647235) (lf 647235)) (node (lf 69826438291503) (lf 1112519963803762768) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46730922074117) (lf 3424633) (lf 114361021104176) (lf 46730922074117)) (node (lf 93091568025198314593337364) (lf 16106913803) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 864790090944610356) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 8191147077034557440008) (lf 16712114405) (lf 16712114405))) (node (node (lf 102814874558611) (lf 85771235885084) (lf 8781532987974186729532) (lf 102814874558611)) (node (lf 1548349) (lf 9298113859841822457880) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 1135039062928752742) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 122055186694156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581215) (lf 810742500255236140) (lf 1581215) (lf 1581215)) (node (lf 12819325087) (lf 1117024659453181980) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 882790197346467866) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 8117459183229922230286) (lf 155655)) (node (lf 15369314437) (lf 1135014320024813612) (lf 15369314437) (lf 15369314437)) (node (lf 12953559225) (lf 7822257243650597011486) (lf 12953559225) (lf 12953559225)) (node (lf 8120999977) (lf 13959618640) (lf 8120999977) (lf 8120999977))) (node (node (lf 1206980094170578948) (lf 3211601) (lf 107762474844186) (lf 1206980094170578948)) (node (lf 1071953480082833550) (lf 1026926277485690944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1925259) (lf 8412580083304722071596) (lf 1925259) (lf 1925259)) (node (lf 141303419363565) (lf 78074452492296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957885309060) (lf 878288798956634136) (lf 140750642741316) (lf 7822230220957885309060)) (node (lf 1564851) (lf 1144039659006836836) (lf 1564851) (lf 1564851)) (node (lf 16443482325) (lf 8412670162993851039802) (lf 16443482325) (lf 16443482325)) (node (lf 17249018101) (lf 8707800026287440527368) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478020865789331144716) (lf 878300893987373086) (lf 8781641078763290329156) (lf 10478020865789331144716)) (node (lf 68723570745373) (lf 9150341751067296202780) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298154428528259072156) (lf 891787497708085256) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358756543) (lf 8707745985290935238668) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7305604288900155785236) (lf 1597587)) (node (lf 6912598055) (lf 131953073414190) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 6641611585233067819048) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 891816085010481203) (lf 1941613) (lf 1941613))) (node (node (lf 14026924169) (lf 3318163) (lf 8117414153830718210074) (lf 14026924169)) (node (lf 106114751783081) (lf 1026937276360065108) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449747535) (lf 1080990365949673516) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 8117233999950018412552) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 1026904287253135384) (lf 129757271130206) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 139654083993726) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 1080989267780206656) (lf 14967038151) (lf 14967038151)) (node (lf 17114816699) (lf 5682263784414951669772) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607389) (lf 1144001176099864606) (lf 9445732873716808532038) (lf 14832607389)) (node (lf 139101174472877) (lf 9150395794262824747036) (lf 139101174472877) (lf 139101174472877)) (node (lf 1004422578034032798) (lf 1112497969007476748) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926889590881) (lf 9445723834631716569100) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 7231916391796985692180) (lf 13221601413)) (node (lf 12416589993) (lf 1035926879670681652) (lf 12416589993) (lf 12416589993)) (node (lf 1035941177349128326) (lf 1134999473396383784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057627309) (lf 1062958375723958342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1812127763) (lf 3342701) (lf 8117504225823265783834) (lf 1812127763)) (node (lf 434227) (lf 1035945575126450262) (lf 434227) (lf 434227)) (node (lf 16040714383) (lf 1144009971320225838) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 107761266884616) (lf 1728691) (lf 1728691))) (node (node (lf 1253525) (lf 878296495806578716) (lf 8707755012281399296048) (lf 1253525)) (node (lf 11584834534455804051482) (lf 1080958478769815576) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 131956831207520) (lf 1794139) (lf 1794139)) (node (lf 141304224768237) (lf 7674539165976971395084) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14966579355) (lf 1026927928699289640) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 1026906483659112476) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 1071955127135223822) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410608) (lf 7231817309306648477710) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8781541973183208931348) (lf 13355835527)) (node (lf 130304812884109) (lf 1026922978950807610) (lf 130304812884109) (lf 130304812884109)) (node (lf 876611) (lf 9150368781461153497132) (lf 876611) (lf 876611)) (node (lf 13503584176538181550126) (lf 1071986465699643500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 130853695766576) (lf 83418980732527781374738436)) (node (lf 12416622741) (lf 136348770959456) (lf 12416622741) (lf 12416622741)) (node (lf 8043744303020015894674) (lf 954862083492184116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 7305757404690416893960) (lf 16980549845) (lf 16980549845))) (node (node (lf 6862900449933387776138) (lf 1035913685531148316) (lf 8781541995173441486908) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 131951596666904) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 1144052859924365436) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 6936768482219049484300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581209) (lf 864785695783780396) (lf 1581209) (lf 1581209)) (node (lf 17114325151) (lf 9372062967922403770396) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563297027211302) (lf 936847139119169562) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178765) (lf 7674638246268285353998) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 9445624756539425865742) (lf 1138821)) (node (lf 15369412741) (lf 837765197531136046) (lf 15369412741) (lf 15369412741)) (node (lf 12953526449) (lf 9150422816960100646942) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 14899634270) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 3408215) (lf 129752707727386) (lf 11610988677)) (node (lf 1450033) (lf 131954281373760) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 9371810775139363586092) (lf 15906513101) (lf 15906513101)) (node (lf 141303419363505) (lf 7305550239107557474312) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838675991) (lf 783709907374686232) (lf 129755660517446) (lf 5838675991)) (node (lf 1564823) (lf 131956831969382) (lf 1564823) (lf 1564823)) (node (lf 16443416725) (lf 1135009369001033786) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 8707854069482969071624) (lf 2056315) (lf 2056315))) (node (node (lf 10537361549) (lf 954870333990141982) (lf 9445732872617296904260) (lf 10537361549)) (node (lf 106115557187757) (lf 7822194192156302082076) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 1062924286098300936) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 8117459182130410602508) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3178801) (lf 8781343814799604269076) (lf 872488965)) (node (lf 15503532199) (lf 1135002772938129454) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276964839618) (lf 1080959579355201576) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1639370194860933164) (lf 891820486345408580) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11879424137) (lf 3490145) (lf 7305793443383040573466) (lf 11879424137)) (node (lf 16174686383) (lf 131955624009812) (lf 16174686383) (lf 16174686383)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 84671522357256) (lf 2007267) (lf 2007267))) (node (node (lf 10330428896601853558792) (lf 131951597019160) (lf 140753327095916) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 1144050654123114616) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 1144046259633373248) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 783718703467708456) (lf 8781641085360360095824) (lf 8117414155484147122316)) (node (lf 139100905971869) (lf 8412553052910864777244) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371950412022486253726) (lf 1112518859728715788) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421270592) (lf 8781713105571002810380) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8191147083631627206676) (lf 1105927)) (node (lf 1417261) (lf 1116991672963498036) (lf 1417261) (lf 1417261)) (node (lf 4765294601) (lf 9150611973642008690728) (lf 4765294601) (lf 4765294601)) (node (lf 139104127393965) (lf 990906279244038224) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403111059) (lf 3309935) (lf 9445669799132769419290) (lf 10403111059)) (node (lf 1482931) (lf 1117010368419266646) (lf 1482931) (lf 1482931)) (node (lf 184724396580942) (lf 1135039059170656302) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131093) (lf 122054918258696) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 878300893853155356) (lf 8707800048277673082928) (lf 12416393353)) (node (lf 138001528627387) (lf 810731502253277208) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376087579) (lf 1135043453861691488) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180221) (lf 8781343810401557757964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14966579343) (lf 131954482937896) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 1134992876326617116) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 12013699092) (lf 7852630117) (lf 7852630117)) (node (lf 1157564758855909568) (lf 96766553096206) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 2751668233) (lf 3260741) (lf 8707800032884510294036) (lf 2751668233)) (node (lf 61026184060967) (lf 131954483085370) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679555) (lf 810742497369554988) (lf 1679555) (lf 1679555)) (node (lf 140203907735759) (lf 5682227753418909384712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 3416479) (lf 114361826410556) (lf 117108525670547)) (node (lf 134702859460757) (lf 138546787385411) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 1116991671688233012) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 8117450172732132589576) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539877081226) (lf 131954482839580) (lf 8117459212916736180292) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 9298194924635115274264) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 806222407751811080) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 8117360102938608271372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1859747) (lf 963864887586111532) (lf 1859747) (lf 1859747)) (node (lf 35738222010417) (lf 7084324430306089467934) (lf 35738222010417) (lf 35738222010417)) (node (lf 1108016365720846534) (lf 11811577904) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293453) (lf 7231970431693979353102) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3293467) (lf 9445669792535699652622) (lf 1138823)) (node (lf 1026919682362589316) (lf 954858787842981934) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 565315) (lf 954849988864278558) (lf 565315) (lf 565315)) (node (lf 7449960547) (lf 15973376110) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961448981879698046982) (lf 3195229) (lf 7231916395095520575514) (lf 9961448981879698046982)) (node (lf 35737416605737) (lf 1116999922857476160) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 1080981569856520236) (lf 13758931085) (lf 13758931085)) (node (lf 132507057660081) (lf 8781289765007005958152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 878304192119652376) (lf 122059750096976) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 1135033563021803622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9003002017000365523092) (lf 1135039059975962682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 9445732839631948070920) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186389) (lf 1026907585788018718) (lf 8781587036667273412678) (lf 103914386186389)) (node (lf 139100906021045) (lf 9297933718055750565916) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 806222408020246540) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 9445624755439914237964) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 107762072190996) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 864790093830291508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 864783493874843688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639781) (lf 999906875724562483) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14027202701) (lf 3424615) (lf 8707745992987516633114) (lf 14027202701)) (node (lf 132504104607917) (lf 1135023667417153620) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448519) (lf 9297969756748374245422) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 7305604282303086018568) (lf 2023651) (lf 2023651))) (node (node (lf 1261038683667218440) (lf 1134990678310223896) (lf 7674728336952530599984) (lf 1261038683667218440)) (node (lf 12953526441) (lf 6346382606463792283672) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 1080990368634028116) (lf 14430150809) (lf 14430150809)) (node (lf 70926889492541) (lf 8707529812508821061644) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 9445732879214366670928) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 9297996768450533867548) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 846775145766289422) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002305) (lf 6936642382528994508814) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 8117414150532183326740) (lf 2617368583)) (node (lf 59927477723149) (lf 1144013270727770164) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436383241) (lf 1135039058768003112) (lf 5436383241) (lf 5436383241)) (node (lf 9298240007368015970476) (lf 1062963873282097232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3391859) (lf 9445723842328297963546) (lf 1220629)) (node (lf 1482805) (lf 125353654517856) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 8486340042399976734772) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7231916385199915925512) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590831888008332066826) (lf 878307490923020316) (lf 8781641067768174051376) (lf 85232590831888008332066826)) (node (lf 1126004373065261234) (lf 9150422813661565763608) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853147) (lf 9150621013826612281444) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719037) (lf 107761535320076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302685) (lf 1135014319756378152) (lf 1302685) (lf 1302685)) (node (lf 12953575599) (lf 9150611967044938924060) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 1062947928283119636) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 114358739402766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 756688309476966532) (lf 3457353) (lf 8707854076080038838292) (lf 756688309476966532)) (node (lf 11142328850567662002214) (lf 1135014320964337722) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695939) (lf 9297969755648862617644) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 3383707) (lf 130854501072956) (lf 99516071190661)) (node (lf 466967) (lf 1035953267949748324) (lf 466967) (lf 466967)) (node (lf 64327135043605) (lf 9298194940028278063156) (lf 64327135043605) (lf 64327135043605)) (node (lf 974951) (lf 7674737322161552801800) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 9445624786226239815748) (lf 51129237069845)) (node (lf 35738221977629) (lf 6862900449926877265948) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492372788973043740) (lf 693629112828510216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634747998) (lf 7231970430594467725324) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12148121763) (lf 1026927928967725100) (lf 12148121763) (lf 12148121763)) (node (lf 96718788228421268288241712) (lf 9297933719155262193694) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 12617932860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8781532962685419290638) (lf 155653)) (node (lf 15369347241) (lf 1116987274916986924) (lf 15369347241) (lf 15369347241)) (node (lf 12953575613) (lf 6862999530218191224862) (lf 12953575613) (lf 12953575613)) (node (lf 8121016361) (lf 13289021510) (lf 8121016361) (lf 8121016361))) (node (node (lf 1171595) (lf 3260747) (lf 9445795896623801139220) (lf 1171595)) (node (lf 131404458745999) (lf 963875882702389312) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 9297996777246626889772) (lf 1925315) (lf 1925315)) (node (lf 9372026984762365821102) (lf 8707493781512778776584) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957885309074) (lf 702645114081869848) (lf 122058944790596) (lf 7822230220957885309074)) (node (lf 1515687) (lf 1117018065000661092) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 864793389479493690) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 9445624753240890982408) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 783713205909569566) (lf 9445669822222513602628) (lf 51129237020685)) (node (lf 33538661785629) (lf 8412471988117571960860) (lf 33538661785629) (lf 33538661785629)) (node (lf 995415378645057692) (lf 16577003528) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 141304358985919) (lf 7674728317161321299980) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335435) (lf 3440927) (lf 6493947549655459119124) (lf 1335435)) (node (lf 6912548903) (lf 1026916381881040942) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 1134993975838244894) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 891811144321777712) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 8707655920994969059354) (lf 7600842271574514024582)) (node (lf 97318524526761) (lf 116557561462868) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695823) (lf 1144008871808598060) (lf 1695823) (lf 1695823)) (node (lf 1153054011731607728) (lf 7231790284410349322248) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 129757136912476) (lf 10671546503)) (node (lf 8120639541) (lf 136355549569144) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 1116998268757999680) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 7305550241306580729868) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 1116999920575774750) (lf 9445723866517553774662) (lf 14832345237)) (node (lf 106115557138589) (lf 810733701276532764) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579599) (lf 1112496869495832588) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023808609) (lf 9445669791436188024844) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 130851816718356) (lf 13221568645)) (node (lf 3288670217) (lf 107214464090164) (lf 3288670217) (lf 3288670217)) (node (lf 127008023044231) (lf 1080981569588084776) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823917) (lf 936857586157355078) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936845489046913160) (lf 3244397) (lf 8707755000186771390490) (lf 936845489046913160)) (node (lf 16174817457) (lf 1026938372113596502) (lf 16174817457) (lf 16174817457)) (node (lf 13893165199) (lf 131953073061934) (lf 13893165199) (lf 13893165199)) (node (lf 2056371) (lf 9445426594857286320136) (lf 2056371) (lf 2056371))) (node (node (lf 1253527) (lf 756690508633669660) (lf 7674737344151785357360) (lf 1253527)) (node (lf 16711622809) (lf 6862945483724127797272) (lf 16711622809) (lf 16711622809)) (node (lf 136353804877976) (lf 1117024663345496150) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658288700) (lf 6936669403027247153164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671579287) (lf 92368305651752) (lf 8781713150650979549278) (lf 10671579287)) (node (lf 4362592315) (lf 963856088607408156) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 891811142040076302) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 8707529813608332689422) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 8781532965983954173972) (lf 13355786375)) (node (lf 12684992653) (lf 963872584167505978) (lf 12684992653) (lf 12684992653)) (node (lf 745551) (lf 783720899605282860) (lf 745551) (lf 745551)) (node (lf 13503584176538450182222) (lf 1153035865829670992) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801155093) (lf 3449251) (lf 120958090969136) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 16107266144) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698602707) (lf 8412580087702768582708) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 8707655911099364409352) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407060603027) (lf 107212853477404) (lf 9445615774628938547260) (lf 120407060603027)) (node (lf 35738222026805) (lf 963853889584152600) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 1144046262183510118) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527037) (lf 129751768203276) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286297) (lf 878300894926897196) (lf 1286297) (lf 1286297)) (node (lf 17114325179) (lf 1135039057962696732) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 891797393312735258) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 140747018862606) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 8191246159524894654478) (lf 548871)) (node (lf 12148121733) (lf 1144008872681259052) (lf 12148121733) (lf 12148121733)) (node (lf 12953559217) (lf 837756398552432670) (lf 12953559217) (lf 12953559217)) (node (lf 827433) (lf 16577593424) (lf 827433) (lf 827433))) (node (node (lf 1206988890263601156) (lf 3293521) (lf 108861986488346) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 1026927930309902400) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8634058124478226382986) (lf 1080969475228434476) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192107217) (lf 6493893499862860808200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 756688309610414104) (lf 114362497499206) (lf 1237015)) (node (lf 1466535) (lf 1144039662764933220) (lf 1466535) (lf 1466535)) (node (lf 14832803989) (lf 8486457139288823463994) (lf 14832803989) (lf 14832803989)) (node (lf 16712114361) (lf 8781587002582412951560) (lf 16712114361) (lf 16712114361))) (node (node (lf 10478164998020038606868) (lf 878304192522305566) (lf 9445723865418042146884) (lf 10478164998020038606868)) (node (lf 95509714830349899919687724) (lf 6641602571436743295004) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1135028616360984732) (lf 936847137911209992) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 140204578824415) (lf 8781532961585907662860) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597603) (lf 3359023) (lf 7674539170375017906196) (lf 1597603)) (node (lf 11342766243) (lf 131954482987054) (lf 11342766243) (lf 11342766243)) (node (lf 6778691653) (lf 6862972514117985091624) (lf 6778691653) (lf 6778691653)) (node (lf 68726792478821) (lf 1112519962461585468) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1450127) (lf 3375457) (lf 8191201130125690634266) (lf 1450127)) (node (lf 11879702697) (lf 1035944471856726100) (lf 11879702697) (lf 11879702697)) (node (lf 5436465167) (lf 1117024660526923820) (lf 5436465167) (lf 5436465167)) (node (lf 1007699) (lf 8191020976244990836744) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 130856782774366) (lf 1253401)) (node (lf 3825541145) (lf 139654084452478) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 1080990367291850816) (lf 14967038103) (lf 14967038103)) (node (lf 16846250171) (lf 81373255860236) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1144021518340046878) (lf 9445795924111591833670) (lf 121506572181645)) (node (lf 139101174472861) (lf 9297969746852769595420) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144036915530088606) (lf 936847138179645452) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590849) (lf 8707863078881247084556) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1220741) (lf 3506487) (lf 7305703368091958116372) (lf 1220741)) (node (lf 11879653513) (lf 1035935128759353396) (lf 11879653513) (lf 11879653513)) (node (lf 1035945575395639430) (lf 1144006672785342504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 1112518863621029958) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3162479) (lf 8191291202118238208026) (lf 10134659219)) (node (lf 483379) (lf 131955757768790) (lf 483379) (lf 483379)) (node (lf 8781650092566125265038) (lf 8486529190285791756334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056518695862450) (lf 108860778528776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094446217) (lf 783712106397941788) (lf 8781541988576371720240) (lf 101715094446217)) (node (lf 11585104751533025091634) (lf 9297933715856727310360) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 136355548954720) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768221) (lf 8117261023746805940236) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10671546511) (lf 1035920282600914984) (lf 10671546511) (lf 10671546511)) (node (lf 4228341807) (lf 1035913683048071196) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 1153019920428040206) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171700928) (lf 7305604285601620901902) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 9445624759837960749076) (lf 13355901063)) (node (lf 1062952877965025420) (lf 1026927929907249210) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876635) (lf 6862999537914772619308) (lf 876635) (lf 876635)) (node (lf 140203907735787) (lf 1112519965682810988) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 140749300564016) (lf 83418980840616371454885892)) (node (lf 16443187381) (lf 136352529055840) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1080980470881746996) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8117414143935113560072) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043492070650799079562) (lf 1035935127148740636) (lf 8707854098070271393852) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 1116976278525444120) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 135798813253640) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131196) (lf 7231916387398939181068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105563720745112) (lf 878307491996762156) (lf 105563720745112) (lf 105563720745112)) (node (lf 9371810785588751483038) (lf 9372080982320913285148) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 1112503467505221658) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195149) (lf 8117360104038119899150) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 8117504219226196017166) (lf 1204357)) (node (lf 810742502202294404) (lf 878304193596047406) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 17248559289) (lf 9297996769550045495326) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 16577708126) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758734477) (lf 3424599) (lf 130852219371546) (lf 13758734477)) (node (lf 26941189365801) (lf 131954280783936) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432077) (lf 954857685445673004) (lf 14027432077) (lf 14027432077)) (node (lf 132507191877809) (lf 7674485120582419595272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080563219) (lf 810731505138958360) (lf 130855172161606) (lf 2080563219)) (node (lf 2023615) (lf 1117019160754192486) (lf 2023615) (lf 2023615)) (node (lf 134705007206597) (lf 1080989267377553466) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523849851) (lf 8781641045777941495816) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684861595) (lf 963877533244899358) (lf 8117504250012521594950) (lf 12684861595)) (node (lf 139101174472891) (lf 774704904257503260) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 1062947927477813256) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106302) (lf 8191246158425383026700) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 9445426601454356086804) (lf 1409359877)) (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 954875284410613892) (lf 9150368779262130241576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1639378441399517228) (lf 1112497972765573188) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14026907785) (lf 3514795) (lf 7674728324857902694426) (lf 14026907785)) (node (lf 106114751766697) (lf 1117009265149542484) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 6493947543058389352456) (lf 2007251) (lf 2007251))) (node (node (lf 1261021641035644936) (lf 131951596429336) (lf 7231970450385677025328) (lf 1261021641035644936)) (node (lf 12416622761) (lf 1144050657881211000) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 131955623198804) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926889607277) (lf 7305577262904345001996) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1302559) (lf 810740301231980584) (lf 9445723872015111913552) (lf 1302559)) (node (lf 139100905906333) (lf 8486340029205837201436) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 1071955127001006092) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680481138641207360) (lf 9445795892225754628108) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 8707655917696434176020) (lf 1006706695)) (node (lf 33538393350157) (lf 1116999922052169780) (lf 33538393350157) (lf 33538393350157)) (node (lf 663623) (lf 1080990365681238056) (lf 663623) (lf 663623)) (node (lf 9298240007368016167116) (lf 1112510068198965328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3342703) (lf 8191345245313766752282) (lf 14161207443)) (node (lf 1532083) (lf 1135024763170685014) (lf 1532083) (lf 1532083)) (node (lf 16174948559) (lf 7084387492795500675124) (lf 16174948559) (lf 16174948559)) (node (lf 8121131061) (lf 129751499767816) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253513) (lf 837755301926486044) (lf 8781587024572645507120) (lf 1253513)) (node (lf 138001394393243) (lf 7822257240352062128152) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 1144050653250650208) (lf 14967087323) (lf 14967087323)) (node (lf 139105067049149) (lf 9445426597056309575692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14966841503) (lf 1116985075893731368) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 1144000075715575836) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1112496870032703508) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 103363622961166) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 8781587009179482718228) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 1116994971498381370) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794253) (lf 8412526040109193527340) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 3441021) (lf 120958896275516) (lf 117110136283283)) (node (lf 16443154581) (lf 138551552344160) (lf 16443154581) (lf 16443154581)) (node (lf 64327672045637) (lf 1135006070466150452) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040562678857908) (lf 8191237149027105013768) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 8191246189211708604484) (lf 1286173)) (node (lf 68723570860077) (lf 1135039057694261272) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 666607515064238088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872510601273245884) (lf 8191147079233580695564) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11611218083) (lf 94567328907308) (lf 11611218083) (lf 11611218083)) (node (lf 70922862567473) (lf 7895981169550786134046) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846502) (lf 12013928496) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326221) (lf 7305757407988951777294) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 8707854072781503954958) (lf 1204359)) (node (lf 1026919682631024772) (lf 954870335063883822) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 581699) (lf 963857188119035934) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 15972884590) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067773902854) (lf 3244381) (lf 7305703371390492999706) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 1135012668542779456) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906611405) (lf 9371909854331165917228) (lf 15906611405) (lf 15906611405)) (node (lf 141303419117745) (lf 5682263782215928414216) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893319) (lf 864774700667502616) (lf 129756331606096) (lf 10268893319)) (node (lf 1515577) (lf 1144040758518464614) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 9298276008120105762874) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 78074720927756) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572230805) (lf 1026927928028200990) (lf 9445669823322025230406) (lf 121506572230805)) (node (lf 103916399599773) (lf 783712103512260636) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 12013633548) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2105473) (lf 8117504218126684389388) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 108861583835156) (lf 4630683653)) (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1080969474959999016) (lf 1630279) (lf 1630279)) (node (lf 130307900350637) (lf 999906877402497092) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1450121) (lf 3211625) (lf 8781532969282489057306) (lf 1450121)) (node (lf 16174686381) (lf 1144030862913814612) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 8412553062806469427246) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 7674539163777948139528) (lf 2023635) (lf 2023635))) (node (node (lf 1261038683667202056) (lf 1135014318682636312) (lf 8117450194722365145136) (lf 1261038683667202056)) (node (lf 12953526425) (lf 6862891440528599253016) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 1135039061720793172) (lf 16711868569) (lf 16711868569)) (node (lf 70926889361469) (lf 8781316788803793485836) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882882575) (lf 878307491728326696) (lf 8781713142954398154832) (lf 52228882882575)) (node (lf 9298023808194401632412) (lf 864776896805077020) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585320401457348688) (lf 1112492471583473678) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969585) (lf 7231790287708884205582) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 7305793440084505690132) (lf 4764852231)) (node (lf 1351139265865973805) (lf 1144021519816441908) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 565257) (lf 1144046258022760488) (lf 565257) (lf 565257)) (node (lf 9298226494919463764140) (lf 1071971067906097203) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944596496403) (lf 3252619) (lf 103365904662576) (lf 15944596496403)) (node (lf 33538930286613) (lf 125357412614240) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 1080966177230372916) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7305703361494888349704) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897477251082) (lf 954848892238331932) (lf 7305793462074738245692) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 9297996766251510611992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070931) (lf 1117024664285020260) (lf 14967070931) (lf 14967070931)) (node (lf 141304224653533) (lf 108861046964236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953313437) (lf 1144006673658003496) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1071955127537877012) (lf 134706081079493) (lf 134706081079493)) (node (lf 3416479) (lf 120955809267726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 3490121) (lf 8781641052375011262484) (lf 106507)) (node (lf 131403519221927) (lf 1144016569262653498) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794255) (lf 9371756731943835041836) (lf 1794255) (lf 1794255)) (node (lf 140203773255855) (lf 7305541231908302716936) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117110136316053) (lf 3441023) (lf 140750105870396) (lf 117110136316053)) (node (lf 516119) (lf 1035953271707844708) (lf 516119) (lf 516119)) (node (lf 14832804051) (lf 1117024661063794740) (lf 14832804051) (lf 14832804051)) (node (lf 974935) (lf 8117459179931387346952) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 1144000076588236828) (lf 8117504248913009967172) (lf 33537051025421)) (node (lf 68723839311925) (lf 7895918118056491204636) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 806229004821676040) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634747966) (lf 7305757406889440149516) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15369347235) (lf 1035922481624170540) (lf 15369347235) (lf 15369347235)) (node (lf 11806492703664705601592) (lf 9371720695450234617886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121016421) (lf 16577429564) (lf 8121016421) (lf 8121016421)) (node (lf 3260687) (lf 7674728318260832927758) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 9445615749340171108366) (lf 548869)) (node (lf 12148088965) (lf 1116999921515298860) (lf 12148088965) (lf 12148088965)) (node (lf 12953575601) (lf 810734800788160542) (lf 12953575601) (lf 12953575601)) (node (lf 843817) (lf 13959299123) (lf 843817) (lf 843817))) (node (node (lf 1269899) (lf 3342667) (lf 96767358402586) (lf 1269899)) (node (lf 855780697969049742) (lf 105562445185088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 7822284272944942678060) (lf 1925339) (lf 1925339)) (node (lf 9372026984762097385646) (lf 8781280757807751200776) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230218758660702340) (lf 878287699444989976) (lf 129755526299716) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1135032459752079460) (lf 1515671) (lf 1515671)) (node (lf 117112149942421) (lf 1080969476167958586) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8117504215927661133832) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 878297595452440606) (lf 8191345268403510935620) (lf 51131384569877)) (node (lf 68723570810925) (lf 8486258964412544385052) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616763703452) (lf 846751500763291656) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358887647) (lf 8117450174931155845132) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597579) (lf 3490079) (lf 6936669407425293664276) (lf 1597579)) (node (lf 3154436131) (lf 1026927929101942830) (lf 3154436131) (lf 3154436131)) (node (lf 1728707) (lf 1144001175227203614) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 936845484885434416) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171597) (lf 3211615) (lf 7231970438291049119770) (lf 1171597)) (node (lf 106114751783085) (lf 116561319559252) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 1080989266438029356) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597390000) (lf 7305577260705321746440) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14429708439) (lf 83572212629528) (lf 130856648556636) (lf 14429708439)) (node (lf 4362543145) (lf 138554572365948) (lf 4362543145) (lf 4362543145)) (node (lf 14430134471) (lf 1135012667535917120) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 8190993956846249820172) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861581) (lf 1134993976845107230) (lf 8707863110767084290118) (lf 12684861581)) (node (lf 139101174472885) (lf 8412526031313100505116) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 891789696731340812) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 8191345237617185357836) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 140747421515796) (lf 10000375941)) (node (lf 11879653543) (lf 1026919680415924276) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575865442498) (lf 131952670408744) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091597) (lf 936857582130823238) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3260781) (lf 8781541976481743814682) (lf 1204243)) (node (lf 8855301943827497320616) (lf 1026938375871692886) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040845519) (lf 1116988373153349678) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 96766150443016) (lf 1859795) (lf 1859795))) (node (node (lf 10268876937) (lf 756690503801831452) (lf 8117459201921619902512) (lf 10268876937)) (node (lf 9150449853405299277976) (lf 1080956279746527256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16644751512) (lf 131956696973408) (lf 16644751512) (lf 16644751512)) (node (lf 114852675792889672121417788) (lf 7231817308207136849932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10671579279) (lf 107213658783784) (lf 10671579279) (lf 10671579279)) (node (lf 4362592303) (lf 1080981568782778396) (lf 4362592303) (lf 4362592303)) (node (lf 6778806307) (lf 936826793187762190) (lf 6778806307) (lf 6778806307)) (node (lf 141304224686273) (lf 84671925010446) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 7674737328758622568468) (lf 10134610055)) (node (lf 15906349229) (lf 102263910301754) (lf 15906349229) (lf 15906349229)) (node (lf 876623) (lf 8486285994806401679404) (lf 876623) (lf 876623)) (node (lf 13503516619794991923246) (lf 1062970470351863900) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 3506553) (lf 122057602613296) (lf 46732801187861)) (node (lf 12685090997) (lf 16106913859) (lf 12685090997) (lf 12685090997)) (node (lf 14430134419) (lf 1080969475765305396) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 8781442887394336833544) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 1026906486276390940) (lf 8117459208518689669180) (lf 102815008776339)) (node (lf 35738222026797) (lf 1080981568514342936) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029675162) (lf 1135043461646352504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 130851279847436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953297049) (lf 837764098019508268) (lf 12953297049) (lf 12953297049)) (node (lf 12819226783) (lf 1144046257217454108) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 891811142845382682) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7231916388498450808846) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 8707754993589701623822) (lf 77978150488493595035746308)) (node (lf 15369412781) (lf 810743599766863918) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728433) (lf 8412553054010376405022) (lf 141300197728433) (lf 141300197728433)) (node (lf 991273) (lf 14764703795) (lf 991273) (lf 991273))) (node (node (lf 1206988891270258698) (lf 3342673) (lf 114359544709146) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 1035933476740448320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432133) (lf 9150449846254446313516) (lf 14027432133) (lf 14027432133)) (node (lf 132507192107185) (lf 6936615357632695353352) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 120959567364166) (lf 2080579607)) (node (lf 1466519) (lf 131956831207435) (lf 1466519) (lf 1466519)) (node (lf 16443416773) (lf 131953878368314) (lf 16443416773) (lf 16443416773)) (node (lf 17249018041) (lf 9445669789237164769288) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478164998020038606860) (lf 864777999202385950) (lf 8707863109667572662340) (lf 10478164998020038606860)) (node (lf 95509714830349899516968988) (lf 6862963500321660567580) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1826911) (lf 1112503466297262088) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 9445615748240659480588) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 8117261028144852451348) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1116988374428614702) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 783718700582027304) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792429613) (lf 891820483057057843) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1712271) (lf 3408225) (lf 8707709964190497603610) (lf 1712271)) (node (lf 12953460911) (lf 1035944475614822484) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 1135039059036438572) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 8707529810309797806088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13745439023113) (lf 1035911486507892760) (lf 140752387571806) (lf 13745439023113)) (node (lf 8120639529) (lf 1135043454868357240) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 1117024661869101120) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 6493920523659648335884) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 774711504212951080) (lf 8191345275000580702288) (lf 121508719730837)) (node (lf 103915996946589) (lf 7084387479601361141788) (lf 103915996946589) (lf 103915996946589)) (node (lf 1144036915530023070) (lf 1112503466565697548) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70926889394241) (lf 8781650055176219508748) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 7674638249566820237332) (lf 13221666949)) (node (lf 12416524425) (lf 131953476067380) (lf 12416524425) (lf 12416524425)) (node (lf 8486466157489704943750) (lf 8486529186987256873000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 1071965574978715718) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3211631) (lf 8707800036183045177370) (lf 10403094675)) (node (lf 417827) (lf 131955758227542) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 9150611976940543574062) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 114358336749576) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 878297595318222876) (lf 8117504237917893689392) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 1080959578281459736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869851) (lf 138554572243040) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768189) (lf 8191048000041778364428) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14966579351) (lf 1035935127954047016) (lf 14966579351) (lf 14966579351)) (node (lf 4228341791) (lf 131951865102364) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 693635714461679636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564759124410560) (lf 7674539167076483022862) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8117504222524730900500) (lf 13356032135)) (node (lf 1433647) (lf 1035930178205564986) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063621130) (lf 7084360466799689891884) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735783) (lf 5239505895649074839560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 3375485) (lf 107764756545596) (lf 99516071190675)) (node (lf 12685058197) (lf 138546787385355) (lf 12685058197) (lf 12685058197)) (node (lf 51132995625029) (lf 9298122882434240004148) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 7305793433487435923464) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539944263818) (lf 131951865454620) (lf 8781641074365243818044) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 1134990677303361560) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 135802974158899) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 7305703363693911605260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1306097771362959395) (lf 954857688331354156) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1581121) (lf 756691605259616286) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 990876586591281178) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244301) (lf 8707655914397899292686) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 8707800029585975410702) (lf 1335429)) (node (lf 1026919682631073954) (lf 864786795295408174) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 17248559281) (lf 864777996316704798) (lf 17248559281) (lf 17248559281)) (node (lf 7315742819) (lf 15839158380) (lf 7315742819) (lf 7315742819))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 140747824168986) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 131954483134528) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 9298113870836938735660) (lf 14832738501) (lf 14832738501)) (node (lf 141303419347153) (lf 8190993954647226564616) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838725143) (lf 878300893584719896) (lf 140750776959046) (lf 5838725143)) (node (lf 1368215) (lf 1117019164512288870) (lf 1368215) (lf 1368215)) (node (lf 121510330671253) (lf 9150620990736868098106) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 9445723832432693313544) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 86870747512862) (lf 8191291226307494019142) (lf 14832345243)) (node (lf 103916399665325) (lf 1080958479038251036) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 1062924286836965384) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099733975230) (lf 8707754992490189996044) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 96766955749396) (lf 4630585349)) (node (lf 15503581351) (lf 837768496066019380) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 9371729708147047514152) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590572) (lf 936856486645727300) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1450125) (lf 3539297) (lf 8117450182627737239578) (lf 1450125)) (node (lf 132503030833321) (lf 1117009268907638868) (lf 132503030833321) (lf 132503030833321)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 6936669400828223897608) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667218452) (lf 1116976279800709144) (lf 8117414165925346115632) (lf 1261038683667218452)) (node (lf 12416622745) (lf 1144052853146370172) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1117009263874277460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 7674512144379207122956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 17044242358287) (lf 878300894658461736) (lf 8707863116264642429008) (lf 17044242358287)) (node (lf 7084401006900703232156) (lf 1080966175619760156) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 9529876494) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002361) (lf 81373390077966) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 8781442893991406600212) (lf 4764803079)) (node (lf 59927477755949) (lf 1135006071473012788) (lf 59927477755949) (lf 59927477755949)) (node (lf 581641) (lf 9150620980841263448104) (lf 581641) (lf 581641)) (node (lf 9298240007368016167084) (lf 999913478498795600) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 3482023) (lf 8707854079378573721626) (lf 14161240211)) (node (lf 1466531) (lf 1144031962425442390) (lf 1466531) (lf 1466531)) (node (lf 16174948557) (lf 837768493180338228) (lf 16174948557) (lf 16174948557)) (node (lf 8389566565) (lf 130851011411976) (lf 8389566565) (lf 8389566565))) (node (node (lf 1515673) (lf 878304192388087836) (lf 8191345257408394657840) (lf 1515673)) (node (lf 138001528610971) (lf 837753100017549336) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853203) (lf 1144052852273938528) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719085) (lf 96766418878476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076303) (lf 1116999921246863400) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 8486529180390187106332) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 936847138716516372) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162371) (lf 107761669537806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342520455) (lf 3162439) (lf 9445669795834234535956) (lf 11342520455)) (node (lf 61027123601455) (lf 1116999922454822970) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925325) (lf 1080962878158569516) (lf 1925325) (lf 1925325)) (node (lf 140203773485231) (lf 6493884492663606050824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 3539325) (lf 122058407919676) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 139647305891936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 1080989266974900276) (lf 51132995510293) (lf 51132995510293)) (node (lf 991351) (lf 8707745983091911983112) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 8707755023276515573828) (lf 15944730714125)) (node (lf 68723570860061) (lf 1144046256949018648) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 806225706286743560) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 8707655913298387664908) (lf 2089087) (lf 2089087))) (node (node (lf 12148088995) (lf 107213927219244) (lf 12148088995) (lf 12148088995)) (node (lf 70922862534705) (lf 774706003769131038) (lf 70922862534705) (lf 70922862534705)) (node (lf 1108012517094375590) (lf 11812134960) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162383) (lf 8117414147233648443406) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 8781641049076476379150) (lf 1335431)) (node (lf 1026919682631073924) (lf 963865987097739310) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 680003) (lf 1026907583170740254) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 17181335680) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3277149) (lf 7674638252865355120666) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 1135014321366990912) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832738445) (lf 131952938844204) (lf 14832738445) (lf 14832738445)) (node (lf 1153054011731837104) (lf 81372987424776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429659287) (lf 878307490654584856) (lf 130855843250256) (lf 14429659287)) (node (lf 4362543157) (lf 1144040762276560998) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672278) (lf 954868680561950784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114833147) (lf 6493893502061884063756) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730843) (lf 1035914785042776094) (lf 8191345269503022563398) (lf 121508719730843)) (node (lf 139100906021037) (lf 1080959578549895196) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 9396215820) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841401) (lf 8191291194421656813580) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 114359142055956) (lf 9463472261)) (node (lf 26940786663433) (lf 954862086377865268) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912925767) (lf 9298023796645367906344) (lf 6912925767) (lf 6912925767)) (node (lf 139104127639725) (lf 1071964475467087940) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712265) (lf 3309929) (lf 9445615755937240875034) (lf 1712265)) (node (lf 12953460905) (lf 1144030866671910996) (lf 12953460905) (lf 12953460905)) (node (lf 16040730831) (lf 9150422825756193669166) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 8117261021547782684680) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1143997877564981272) (lf 8191237171017337569328) (lf 10268893333)) (node (lf 16711688377) (lf 702645111196188696) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 1144046260975550548) (lf 16711852185) (lf 16711852185)) (node (lf 68727329366109) (lf 9445399575458545303564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551816850382935736334) (lf 954855489308098600) (lf 9445795929609149972560) (lf 10551816850382935736334)) (node (lf 9298010295745849426076) (lf 1080969474154692636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922204) (lf 882783596854009870) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358969537) (lf 7305577264003856629774) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 7674728321559367811092) (lf 9597689991)) (node (lf 12685025453) (lf 864793392365174842) (lf 12685025453) (lf 12685025453)) (node (lf 663561) (lf 9298275998224501112872) (lf 663561) (lf 663561)) (node (lf 9298240007367613317292) (lf 1071971072536854608) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004497941) (lf 3375481) (lf 107763951239216) (lf 29139004497941)) (node (lf 11363464596172608782356) (lf 126453166162016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430150867) (lf 9150422829054728552500) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 7674638242969750470664) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 8117450201319434911804) (lf 85232590957988797898440714)) (node (lf 1126003273486450842) (lf 864774697781821464) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846151899) (lf 1135039062794535012) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653501) (lf 114358605185036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302681) (lf 1144021519011135528) (lf 1302681) (lf 1302681)) (node (lf 17114341567) (lf 1080990364875931676) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 806241100657721370) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 122055320911886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122891) (lf 3539273) (lf 9445723839029763080212) (lf 122891)) (node (lf 131404458762415) (lf 1144021520219095098) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925327) (lf 7084387488397454164012) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017742) (lf 7674476113383164837896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136348821) (lf 3506559) (lf 108864805060676) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 131956697292900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 1135039059573309492) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8191246156226359771144) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 8191291225207982391364) (lf 51129237069837)) (node (lf 35738221912093) (lf 711654509474201628) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 1112473779482869768) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711704186634616894) (lf 8117414146134136815628) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369412771) (lf 1035935128222482476) (lf 15369412771) (lf 15369412771)) (node (lf 11806492703664705601584) (lf 6862972508620426952734) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843877) (lf 13153894451) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 8117450176030667472910) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p39651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c4c8c8f31079263e3958796922b1f9442282fe8a471bfc4e687110a460d1419f830309ba006c009807b122a14e45428ac10f5e1ea456a8acd15ae1c7c3ca866f0c0e2b2248ac6ff0e220ce41a28307060611e40438085004e008c00981070a8610d448a8a43154a249c072810f00e63a944d08996922b1bfc38883450a860ce419f83070606021c04289c3131e28ec48a87a9021e296c9268988931f004c23c8027086a008c37f871106720d14083833f060e0c0c043808513222a0448e80e5021e01cc515898e9343286c0ec4991802611e4013843500461bfc3888339068a041c1838303010e02143d489d5021e26844c8924d1579275630389d4917323ec45c49a1810e021408780e5134226ac0398a2b83b23a9450dc52b1125268638f87950f2e169c4d086070cde267a4e1c0230026041c2448479010e02149218583021e277450d80e513862a744d387a903b2169c59b4a1b95721ebc54049dd94ae1ebc51d49cd804a1b9c00986e30435270e2b680731d552496012801b0f2a1e5c33a866f0a5a494a291c6ff09ba0c0c18e833f068a270c2918539150a24944e68ac100e60f141b287af0f522b3456a8ad702761c7c40687950fbe19d443289dd143d148e26e89c3068a0cfc18e830306021bfc043852312422a0455280730f5e1ea45588ab9157a04ec38f880d06c21e543ef8a610cea21941e283651436277614c83f893870ce41a2833f063a0c0c18086ff010e245451d8a4300e61ebc3d48a4f14ae296c09d871f10120d843ca87e5146e19d43378845059a0f145078a4b044626fe37d82fe8a47008c0098339068a041c26e801b0a461bec4ea80e500f601cc6bc49b5907a1f7440581368a4713744da801306721c3419f8479004e009421a85230c1a2a4c54585c90fc3179432282148a47004c00d834500f613744da860713aa039436f80230672041c18e8307060a0c0c37f8481010e021401385230d8217dc2fa88bf03b226fc3d787e10e3e19bc59349bf937e265a3f0c7af0f521f843928b36936b181c011801306720d1408383070606021c04289b503b2270a291c3030602021c1b084dd0c0e275407286df063a0c1404289dd0fc2299c2918ae50446288433882908fc30b2c3d48a7d026e0d9440882e30fc221024eec3030602021c1b086ff09ba1e54337867b14e228ac111852293ab0d1419f83030dfe2474497892724861ea4499893f0e3e19bc3ca49cd86060c040438a6506c21cac3928ad70f462b524e1c01b002624bc4cf80e500f626fe039925a936b008c0098339068a041c23c80270036181c4978ac901ca14ac03d843500e63a94449c4511d4d148e36f82cb063a0f141b282ff108a1f9441d82e089bb021c4ea86ff13a2271426e89bb248a1ea437089dd0e221c7c1808303063a0d1419c87970f2a0d8448689b50b1e19d433789b9059626cc4e683c50df608ac29189c30a72169c4df898101ca043c09b884d85fe47bc40445238df6044c17f884d0fc2225c21f852289bb27144e886ff010e009400d833f0e221ac435b86cf0dc61b8437286e7139227644df89b50f420b2c4ee83df0f2e1e541b0858f0cea19bc4dc89cd04761c5c37d85c50636043429689c309ba224c8ef526b901a239443252698dc21c42933c08712fa26ac5068a7d24cb05641b99088a4c71b1418d52618046006c29681cf0255497e38f86cca4bb122424081e10b55496e04380851d123ab40dd8e9ca4b31c041f487970f321b1413e831aa4af055403d5255891212040ef853d0b55494e11d831aa4a31f84408524f965e48bc53a524d8b4e0762925caeb0912120454c92130f5e1c0492551db85aa476a925cb2f0e3e1e4c3ca83eb0b55492616a87010e561b32923c5390b5549164ec89bb0f5e2712921c92712761ebc48e5241829e01ea91fcb2f16661e8c54c523d84b6437291dc3cd24731c5c1a6c2cd0699476e39591daa46f021404181550189224647d8890851b1c7c3ca428b85160c44146523583e208ea402c8d1100948ce2ad816ca46307240e2817105aa0d6c35c831a8eeb1dd43588770a45f0b54392835ea45b0b541ac522b8dd61dca914c3c708020bfc8f78860a44f1c0c11a85cd0be948966978d670f4635a2911c1a50a2e1612910c6ef0bc9487e1a08250917f14ac22447db8fb622fa462c8c510e32374438521d8676094490dc3110831486637e8522a3a7012c8e9521791ca212290ac4250895484e5998aeb0f522a6245ec8c311da22f2908c2d902424772907c2330bf1483611b85c90be927f64fe8605135d482e0469209853a481e3f688ed106948162ea8632a40715e4900c7f123ff234444f51fd89c21b328fdc61f091947e60a38100a3ef157436651f584f2027a8f9c5610919023603e808c813f01fc04f48938d5e224c47988da90ef23ac43b51f185fe20ec8f7c8fb108947b602e809ea3d71fac3fbc8eb0fed050e0a1831aa3d323ac40a51e7902e23b43fc51e5919222ac3f942fd85f60bf41fe51e38ada1b643a248b3916a22ca8f0c3c5059a0d9c1a651df89ba147a8eec70304660c6a1a5c2cd06ce0d2a8edc3e506c147661f2872b06b9475e26580a4a3ab07e4105802ea3a7126c21b51d1879210028e7c2370bf547366b0860118b13396192832b19c9472e11985f4a3930c7c165837905c1471e0fa8203005d) (ReplayFast.packedGroup 6 0x1e943d38a86a4f3009400983a70756085292dc67505154126012801324b6094c8249253042949de0438a3b85aa28ea939c71f0ed94126043891d0b0248bc0f69273150e41243d38ae515ee1c0438f83eb0eda1a3c3ca52738f4a1ec455089bb15261c7c3b686410c162a2a824c08701062714543896314ce0a6c1b39049213205dc7b5525b8106496c4fa9273123a49d657282bd24e149ce04180250026494c15c826d04361914572525b891211e43d587a50fc2494c92d81750b1249cc15c82c5140149ce012801324de1c7c3b68215004a004c327821aa4df020c59592711419496e92d926ea4a70b4c19982f68fc3494c3f0526f810649bc2c0896f129249c6324826ca4df020c012801314122c9c136926d8c8a086a92dd25b0b02282415d8b26a4b725bc15d8948a4a71e943d88aa113d62a4c38f86490ed9493e1d383b1249b27ac3d889f4a487181456f51ef8c0a2a3a566c48908f2162448e8ab1074a148a558c9c50f5627624eeca430f56295a4dfc99111c124763f08af10f5a2a1a3f0c7ab0f622a72291c6050c16148c3d58adb15ca1f8456f4523964e2c1c3f08b1889bb137429189bf14a624744ee81e515d624dc55880e5156a16045664ab195d62ac4566cb2f0f5e07a454c4ab1926e0c841658581156a151436f92431346043c09b880b0fba20f417249dd923a11e424489bf0b0a142c284852309ba181c3068b21162a2c0c3f0c5c9004a004c3f0491d8a46137423c802700262bac8f781550296247429d843513ba2ac49228b2095632cbc3d78a9903ce2b3455852458dd219042f286c10ed524768f7852309ba07ac909924b123a2c828f7c52309ba26fc8f78975248a15140f48aeb1532484c92587af164219bc5978b150e3e1bac3b586410c022c0a922c52309ba26fc8f78975126e2bac52980870106008c00992431346043c92281e915321ebc1e48b2f0e3e49340d9876f0a26041a926c32106c60ed4502829b07f221943ef880d00e604ea922c1e92425490e0ee9244a3df24dc529832102ea037c8f79243107a1f7440581370226043c56889a303c649169098a4f87d6293a921c36306420b7e16582dea3df25d4529808723de0e241b7924ea3df25d452980870106008c00989370202037c7989027a04e05fc82d424187f2218443287e50fbe211440682ff048204ea6bcc6ed0edd2c76376871f0edd2b263f18868950b052c0814a8182ee3e9a4dfc523137e2a0449b81550a4613744df8a81126e2a140a58337002611e4013843505a600940f28acd0dda0bdc1d88ac904312b364ba801308f2009c21a8ab50912021c0418b2f0b1615cc22e90b71f0e05dc8304a85866e0b4c3068b030de22a1417b8acd074a0ecc54c8b11965e2b5e3d78aea959b004c23c8027086a18345818ab11593181c5908b150c822af62e485e4956325d455a848908f2021c0418b2f0b1615cc75f8e8102ee3aaa542c01308f2009c21a8ab50c1a2c0c378848901ee25d43038b21162a17242f2820f05de19045028b2f0b160e2c2b98eec950304b42a44a71a4d604ea525c8e5101928ee1ec835893bb183458149bf8de60b4c29184dd15d62774568870509be26fc54c92130f5e2cbc38f86cd0c0e183458a85c9160526fe26e852313ba2b4429d8937065a01cc3828b2115d61bcc169833314762cbc3d08b3307be24943958a75149e268c087813b10121f9442289bf0f3219bc33a8b15145e1bec52549bf8e5629d452789a3079e0b3436087050a5614b43c685f306362c5411089be949f021c0428127249928ee19986f305a600940098a4e93bb148c5908aeb0912120428e89dd0e0216a459985931c2927762918aeb0de60b4c26e8025002627741998a3b16661e845978a4f874e0bdc28687750c82192410c4a3b8dfa1bcc04283df147624dc0898a4f0f2a1cac53a8a4b145e0ac41454a4b859a0cb419982d304460f3417f8845108e1f943ee880910a6292c17b80db026d293e1ef8aeb091211e433a8a2f149e0e9c1d183a5165e28144ba8589052a15c420690e4949f0ccc162841894970f341b183a724722cba51dc3df0a3a497448e879893bb1474909924b123b19bc3038b148a471374240802700361bfc291851d123a28ac4ee86e508921c445218305067e181c51d8a4b0f5217e4527866f14b52776515891d0a461bfc26e8a4314e21b8c388833f147627743d48a4f14b6190438f876b139a1db2538ca2b148614740138023091213ac37f848b004a291c538871106020c0c19f8a3b13ba1ea45278a5b0e3e1b343ca866f0b9d29c637f86b10dc2277452b87a1149e296c1ef87950cde18045254a658dfe1b8c4ea83050e2128ae37f86e706721c4248ec6ff123a1c44371802505b6004c10d4a2981ca04da50dc809026d23663f288d90d5d27362448479035616124e1c991101524fe18283030f2a1b042fa491d868a0cfc18283030a461bf428e86ff09ba1204013801b089224740898607127e2a3c4ea860d151524fe03984810036009c2248305138624fc4e689d515be1ea458e49d58b9217da4e6c60d16161ea456d49c3962217dc2e4860d15fd24fe182830306020c84165808712662b7c3d7813b1632202438f87e506c21e544228a6f0cea0f14514822305fd24ce33785f8923b247492189270f5224cc49f871f0f2a19bc303892e9343)) (q (ReplayFast.packedGroup 6 0x4c52d5265891211e493252678a8e15040a7851aa4cb13f42c250ad87d219d411782908a47148c51582410a460b4c19a86ed05ee122423c90ad0e3e49bc3b74a5f94ea297c3d88a66a15b49c4291824105a60cd4376820105ee021c91789bb058210640a583dd215a03fc2a452438d861dba856c481091216bc043926724f242b492187a513ea49944cb527994ea1e9453350ad810e281457589a312ea0dcc85652718482148c16983350dda082410082f70916122423c86590eea49be286926d834a1612291c2410a462cce37f834324d11f861f486828a4709043f08ae506762c8459583df08320ad42914ae595ca2c843d88a928a471f842918733091211e45728b210f4a1ec493c8a931666161292ec31106060942558c08324e11f86558871f0a46122423c8025002649742c2876f0eea1ba43f0525d8a46493e0f28548a4270cec1ef82c108312ac6291824113762ac4599c1e70a912ac64dd8087245e122423c8585166649b43ba49bb9562484a291c02500261bac29185810ede1dd435c871f24ba493c4dd4b2b95ca1e94595525da4de09024ddc025002626ea291c6eb010e48bc12080250026148c92e871f0eda49f44ddc9bb164149f6380926ea4bb090492e921324f71bfc937c3430e214976120833b1666493637f871096670cec2448481010e2bac53a8a5312ea2ccc1b78b21058210641ee89a30b5e42b62cb81592159296e0a581008a471bac291876f0eea1c7c936452384821bac291833b010e48bc92e871f0ea2490c52d926f14ce0dbc57282c1249949be19d80830f4a2cac160841904da0f74933525d8dd6148c3b6925d24d9296e52187a514b549b60128013249f493c3d289bb1655493e0128013249d4976120833b07be0afc20c452395621c7c3b680250026148c927cae5137719043f0c6490439148e01280130f621f84549825309bb190410e42418a4613741208ab10e3e26ec4e28ae50e0218143058adf250e2b6a4ddc4dd0f6209042918ab115261c7c4dd5217838247be17f921710492ac693d928e848307ac1204925830e3d32291c24109ba2474558927d250a0cf438083df23de05140f08925249e0c6c1698522a49f137493e9285048224741ef81e125021c042448481004a006c11d927f0f321e542d586c10a5617ca8f7c3df0e020cf40a2904924ba1e5c3cc86c524fe0c6a824c479004e004c29d8434964f258c3d58978924b1c0424484810d621adc3cb89250b55210e1f289d08fc71f8c42142e385960b8a57bc7010e3e1e4a56ac2d3074e0ccc37682f6959b1f94428834c93fb1c0c4ea49dd964e1eb454942a9810a0aa492d49d1810e26be16a872b06c11dc619984188577020c15d826d004a004c936424189ba020c0128013048241244d789c5124e27d419789d115821dc448e927d07be4a0415d8a210446277413684190c8a0ccc10d49dd95e21b4448e86f706c60e8c1d4839313ba258c53382cb01be0f348f882e28ee327d44e8802500261c7c57286490ee21dac92791ee93a34a1457b927b15aa2b924d7d049048213743d587a5251226bc4fe8acd250628341d5926e935f27644d789d115ab0eac324877493fb4a241ef84dd0f56412437b8087065e27f4504927d12764a045198223150e01cc56a813b10121f9442282ff079a29e416a839306b12b5604382c905960b344ee8a7907460d62543c113021e2b5452789a693fb4a248248241004a004c38f89fd14020eac3ba876f0c9e1bb410d49fda5120f7c380871f0f2a412412084dd0e0e19bc54385450dd61dbc1d589fc950f4a241ef87010e3e1e5433790490482137404280830036004c5279293150e1bac3b5807b0d1e1a34062529387be1c04169833312492a1e0118013020e2a1c3ba864913f92a1e0438a87072a0eac4f7894913ce260c4f1929181ce15bc0ac902ea51313743d887a520920904383891d13d62a4c55086490e3e1dc43b583b50dd6151452781eca0931374824927b25124a3e55087b115ed4a2626e90492512183c4e2528d90ca4a2e47288e2a513137448e871f0f622a4c4ddc9bb0e0218143058a8f15164a1e33785c90bea0c443ca504989ba41243078ab09583044c0878ac1149e265a942d28315ee1e7c57852838f561e9459b5281810a0ac492d527f804a006c3378675047549f657287ab164d412626e82412092094c0128013074e0852921c9630f4a25f2824c25320921eac3d29279004a004c92183df058a10641998214a487094c0128013166e490c3ba5279891611e45958b270eea1c7c32c92758dd21dba824c1e924ee299c043896306e62b9416290490666493620c83dd132e05648444acd8f4a2cac15d8a0c8483137456684790912160c2c28241150e07a4041924d24ea27d2926c02500261f8437691ef8dd2086a543c3ad076a4932120c4dd0e0e2b342a284790912161412081e924f5090604384790912160c4e6922f0b0a1bdc8f789c5124e2bdc533832f149e0b344cb810f079e49e4543829b06ce090293cc479091207a42c251ef8f6247bc38f81e9154147be1298025002647bc0f48a932487190410c51ef8eda1bb4824c253004a004c10a4acd89ba1434284850b209206ac566875524f207b493d92430f6226ec5498aa10e020fac3ca866f23dd490e26e927b138a2bdc38083eb15ca1e543379242a4f7) (q (ReplayFast.packedGroup 6 0x43942b785b70ae22ae449d89a714f205646ef90a324c216ac18d853904421f945974a61810e265c5308a6693571c4420890ed08f212240f4858903c607ac04380830026008c9428a6f1356265c5758a6702b23d0c8508185204a29f651581009357021c3d08571135629f40ac90a094df120424481e30b5e021c57889a714f22cdc0ac859721451c4620890ed080a102c23c848903d216240f181eb010e004c240802305aa210c1b083910b5e4a1435c86b1020229bc3888af112f224ec52b85b701be414a388d0ed142615c43888aea94df021c04180851fda3dcc850915720a206ec0bb894094c305648434a5f810a148a3f4c8dd0fd128fe5938974946f42647a181892141288614382370cfd287e47688c284f71e7413d4a1392c61e844be4a0f8f7a151a4ecc6e524f50d3e1668159069d2716166834e9373218447cc8fb11f126864d083fa9367247454c49858aa606ec0ad49818192056a497c869011921be476886e9243056c489d1e90fd52436286858490d31fd442f887490a31434081480d822648a2225c44b04822034876483f914a23ac444480d88960904471892110862a1424484790106243450989b3059a0dac38b832705360ff44f0886510c221a447288fb10d620fc4068851116e0d3c497894d02b226145278a1f03be162451089130ae2044c7d58177026d24be42188e314260b34497898103b626124c0c1b70376020c04281e51226288409d85c100e2133c062492f810a3fe41d78a0f0db60b82486c29913720dac38b892f130227140ac894503ca243419483fd159a21824e2c087212d24be244847903b616244a289c50ae244a2490c9d9053228ca471c08524b520f6434886b11ed112e497802711c61c041a187110dca11e400986e3087628ac00d8481004620f491b86a5020e19bc2258921146e10b44958a4701ca116483b4a37a30a11548bd4921955217fc556483d91c61c041a187110dca1b8c497802708f2004c21d86b10d9e28ac42184890106009400d84810046133c05f858304a2087418882330f2e1e54225858f24aa1a34083826d06c628dc5528a61124228fc2e082cd065220f2529c8e5107d28de51b842d22f6115c77c4a3795b62c1c4958a470ada039483f492f91c624bc38083430e221b8c05f82510466297c56f85ff15b524be471870106861c4437186e50d9e28ac4218085010648dc06286a500e219bc4978a5306d62a3a497c92f146e297e3d78b070bfe2c62529ca6b0bfe29ba497c92f0bfe24aa51bc329158204ec40888b510822a945218a0581ca0b8a471c84311c629d4597836b0e2e2b5c5024a2f91f62142502c085215a28bc4218a75150a43b41a6829710a62814479886307fa0c7c1008a5291c70cac37b8843010a42b45428a5f146e29e454783fd10ca239447187090c121b54583820914ad2a3e1b2836714ae08045044a3786561bdc368870911c6239443283fd06d60df41c08a370402279a542c3c5078e284a52fc3ef123927561f3828693a308241db49cd82fe40a21cdc087073648ba3efc83f069a1f7c42a49b58c06182457d4937846617da1fcc86307f124ce01180131509148e1ed8522905f0aac14547dd81be13764da82e284f7090413d84dd16662b9226ec27b04820cec26e86e9249a2c84595848b09020214013801b0e021c7c1ef8797051a148c3418233117e2752291c22f05560a1a26ec5230756004c1d3802504390eb637f926884f7148c120802500261f7416083ab074e09ec26e869e84f7148c3ee83a70756009400984dd0a461f741d6839504820b0419d827b091612043538405017e09441108319045e08cc344871f0f2e163c417483d85c22644457482f83d6078c41e882f0c0625aa41ec60314dd20be41787e50c06267a3f2c2cd079e05643f2482f8c0624ba3f2c6f70662043c90b47dd84f60904599852313761f9418883eb105e1f743808489090219bc4998af7106314ac2d5482f876607b441682c3243d20b60aa81ec8fcb090459989bb0e3e1c0413d85230916122424080850106009c01287950f2e19bc41785ab039e1f7416983350dda0ecc3f2831b24ca1dac346868f049203123eecb331376210c38f882d076e08143ee482f84822ccc4dd871f0e021e54337827b0a46293c41681ed0a7641244e692450fb920b60d592790fb91f9638f870105a61bb436682090b9d1f763ee87b1151617f454747dd95b617f456f43a189fa1b3213dc2411666021493889bb215a28bc38f8a990a460d8c04383a107660ec41cd8975140a297c14b827b13460564161908684f72a6414b83c713761c0452783eb24962b443cb86610cde1bf42c78b15045609ec416882f10621f943ee87df10c2214c44a83f923c20bec356851e874309045999271153202144dd90ad145e0f1c38f852306c6294c165831f07422ad452783eb24962b444e8866f0dfa0edc58a822b040a2c0c36e82e110761f9442282ff0226077c49b43a195320c7c1e38363076a0e845028a5f052e0fe443088630fca1f74428883d23c21aa48e452798dd219043b54ab59346294c4dd870115d60904244848108f2021c4ba926f03da0d040aa82c304a20c3418883610f2e297c2d5853b0b0a4a4455a527184822ccc2918395075a0e9c53a8b3314a625d4043926f03d624dc06f902302b2078c4d1526f8046) (ReplayFast.packedGroup 6 0x1344952d1130e82443a268c4a9095a13441c78733093e06a495080a720194a862aa8588a52f240424650c58d9a48b439849018c4e189436644d1871e11a423384d11202443c6ef91129303074c90549019f2e1d047c944d1871e1344480910d09524442480cebb0e6611a423285550b12160c0ba81a5032e13b44808f9120ce4a5c86049018aaa3aec2528469095a12ac480900f1e4a40447e68fbf0e76023c80987eb241623ac0da8980920312ac75d846908ca240439d8f9720d2431494bc08f007203243f587ef11d6237440a8803252d240625281d3015215542c7846908ca4a84480808f00661fac3f788eb11ba205440192a710b641b495290c8a54f11a4232906b218e4a96064929782be0dc407644d19d76125c268929723324a947c852979d76119c2548f95234e4a5c8ba44d1892e3aec23384d123323e448b8929780764a5a952d1710076119c94bd29701191346256849709a2403c8bb80a908b63c02951c011003e4a8a268c4ab095a11d41c78733094a1cec26890112026482c3c381db03c616a42c392998a721f3a268c38f0e7612ac2c7847508f23aec39984a503a602a448092a100664a640468175070605f40c187f30b0e22ac41b829f04de029400e816d09a14a867cd920b1f314a6625284ab0b1e0e3c39d81d31202119c75d8469011e1fcc45588c9094a074c1c7873b092e4a8442d9298a54709b410c52a18956125c22d9178a53f108c0228436a53b4a6c8cd84b5232d4a6e25584a923514a66902917aa52f1fcc45588c924090e3e1c790f0a2d3155442d92730b5d0e3e1c7916904ae3aec05c9198a2d345a405c838f22194a563c885aea5271acc3608772a2d30e3c8b480bf22263d7493e8ecca51f1a443c38684a513250c0f1895aa50f09b45cb52238dc21dca8b4c46908ce46647c8916924c2377c0be818300764654860906722e2156c24b9222a50b1c941ad528388521b324c0c815130149fe2db8578a4ef145c0815271867610624c0c46908ca26028b4c46908ce466459b8f90a05713b42bd4ebb84ae09547cb47f590be1fd21c7c38f095a3f6244dc5090b090e3e1c784a903a644423dac8ed11351346286902a871f12b425587b5095212942338465071e3aec808900f201a404c7fa885b0f0e18d480588c711a2227c2d785611f9a060426885789d771ed475d916901523bac93e80a71ef93aee25587b5071e12a4252846908ce02a475d8f0112023bf46ef80a71cf93aee3da80a7222649f47ae4dab8aaa16ba480ceff1e063c1442dc55524151ed6878825722250e3e23392710c6a12b41c7885b1fea0fd425684a9201a12ac80888c711a2227c46188ed12021e7425284651b56402c3ba85bb0aea1ed469384ed0e0e07ac2a44dab893e06a42aa85af0b0a16243c686eb0ed9216e053838f88ce49c431a88c911561fcc2568469071e3c947fa9261011e377c0be803902ea402c7e68fbf010e21421c7c46724e218d446488ab0fe611a4042838f015239f47759261011e377c0be803902ea3bf475d8ea710a3033c919438f810a119c9388635118e234442d88c311da20d425484ab0526129493e8f991efa3e541fa82a3053e08f413780a5003a004400f806900ce0e3c0ba88511f26060493b8f4890a305d46d58da90aaa48cc2d78f490f2205e418d8f3502ae214293ec03324c149c6256900f22d20fd4053808522d20a4c2528f9724e223b441a829f054609bc11e80a5003a004400f805f1e0200cc04687f3115621741c78175031205f48d0923321890e3e1c782db04da0852938c0a924e149e606792778ac205b2938c7ed1186119c31a8f011f2e49a6019808ca4cb2ab4446526188ce3fe292ac7050e0216ca925c47508e248fe38287010b51485e18686c90be947be380870f127d20664688818822b05740af811523de070a905c7870b5d4786022807aa26f1d3c3ad86cca15b019490a50a3850e1a2284cc70f0a8d412612c8ff995d602327b5c5110205377e3a0825b03122cde31a91e5011d2c9e54288a0962b102420a831a962311cc23c8afb85b20b5c0174aeba3ca18d256fc25915a12b5e54e91d695a300cc122920a958308f41514ab58faa19d43e74aad915620da550c04f092e145c21a4a9d839a074418d4a9980720244547d1e50c652a1645588c894f3126c04b4a6f80a210e22d6c5b108fa16b2533c47f090e16aa530c6730cda12324c7c70107ca263a3cbc7010f2d28fe0228438946f0d0c12849dd85a603dc19b82f69367021c1acc2d506b125f691f897d153a1e7c550497d8f4e1eb459b495593ba2c8248ec9b3123a2c424a2c087010a221e183830303b12116443846e90231fd442f888e86b30f8c1ac4711891211e404181e90b121c444088845128a06040bf8f6a928b3dcc0be9136908b021c0418a3690231c4493b81e303d607a40428979120a25044aa810f059a0f3c51f90ed081210544be87bf12ea1bdc36883310e12237c47388fb116a211440882ff027608840388287129a088c128894492fb25044b18489090216bc4be859721cd28fe4bc879d147e284c19f89ab87be1062388c479091207a42c481eb0026008c208840b21da1c444b18979164e24144ba924d0dca1b9c081895d12a215b407290508e231c4420890ed080a102c23c848903d216240f181eb010e12044d5870114c2)))) (q (q (ReplayFast.packedGroup 6 0x2482472c25724a9237612c927c88d3132c23448d7898e4a3a466c4c7241522fe2658980916b131c94a48ab81022612452c701127d1bf626088be8b6312f42d845eb8df617aa217c41b085d147e37e851e912f1bf48ef47098dee1c22290c6fd0a411dfe37c877e8ef71be43bd477d8df21df2220c41d0881057e040815e82bb02040ae415b8102056a050c07f01410b8616582e085cb0b2c172409b80fe026a04ec07f01390d2e1e6834a811701f4045408f80fa023a048c07d012121460c8885090d70b54942485fa53a129c94d481390d6204a414c8e51051201e42f88069003217c400484991da2122442c8b5112d21f645a887c903f22d440f41ef91ae07ba415c8d7105521ee46b887a8d5f23cc357488391e623c2429c8f310a5208647d882090bb22ac42e400f91ba003a423c8eb108d1f5e47587d6910323ac466484b91d62292237c88508dd2126441846e908f220423742ff90960bfa414c84905fd1f6642382fe83df20a40f7400f8fb2003a3ebc7d7001d47b6259807f23d928fe2118a3e94f3020c53c49378e0624da146c701051929be2118a6ea4271f049095217810e48ca906c7032419483e381920e82df021c0b7416b810e05aa0b8c08702e105ce0438172889f10942274447884a111a8ebc08523ad029604280a48f271c043c9436185aa0d821afc2d506bd1e6e380879a8f2b1c043ca416d810e05b2275c42709d5025e0418096886b108c21a47998e021e6206cc2d901b10bde16982f68bef1c0c2fb51cf8e06473a2fdc7030bf517ce38185f2a3931b748e451cb8e06472a2fac7030be917e638185f8889b10942264449884a11222e7c4290b9d10ce21184328877108c21d4439884610e221bc423086d14de38285368a2b108c28a46bf8d7e485a8e9c7c3166509063ce824091a3108c8e948a991a222a2490c07d02ee03244908090a5af17c411d52d58636052417581008a2b014424b85150bc610ea969c4c309194ab62ac92ac95431094550489b892e226a968c4c1106121460428850a59f11c423e858491a722ac46952cd892e4b2e211850908754b263bc866885030a0434152c7808a4b1624b84230a1210d2961c04d04314b06030806306354afe2e88638a577131c2aa85aaa56b108c24b850900a210d210fc7410af1085e10f8017042d4ab62ab86cca53b4a7425784b12371213e17f886b109d488e3e892230fa5205e4768816a54700a408352798846123c21a525584b23d623f6c8ed0fd94766213848ca2cb096487c50d58846014421b4f4fa2be1ce48b24c5f85aa476259bca8915461e9454d489f913e234443948db8aaa1612464c8c91f4e06047a748c982fa062486a4851838e214245dc7290f2d216e3a08634907300cc122808d240e0a8a41bcc5f18961e946314803a40e0a7a252c26d195d11a63c482850d090fc6942858886bb0b541f1835c871f09547b2423f8a1a160a02bc38f094e43cc1c784b3094e3f6c0538056822b239445d4057871e12bc253805703a6446a02bc38f00ae021425784a7015208fc0ba83f1022a39fc0be81831d7a214475443f187e246bc0c48f9e87e305d41f88f9d0302061c7a592791e6d0fc60ba817d0306062495d411587e205d404281151f3e05f40c190cd10a241c208ac085100612942aa885b24aa4a5408a8468900705d47d0817d0306433c4289072822b045425284670e7618d493e88cb1006205642f8838900736b40ba8115010a0a4c14f82a304de08f4052801d0022007c034806702da0c6c7a5826d02f208541758f3688d305d47d2817d03064ad21f8c4a501520fd41f88e7f1e123c3c0c4885b1e0d0fc61c183f5022a129423483f1100649f40c491b090073e747d28181130215847a544699f3e49f48db43f1894a216c7d2927d237d08fe054838f094e015c08a84af08d2119c11f8e7f1e123c2c1f88ddf1e0d0fc625280a908d2119c42d8f0f0e762cda11fc457071d045612b911c80af021425884af094e11a423391bd1f4646e40e98ddf2366015c0ba817d03064ab202bc467094e12c48de82571f46129425791b903a602a47868033011a1fcc45588c90c6617443f788dd10061fb447687e70fd623ac40a883724fa11a46ef91b3010a0a4c02b829f054609bc11e92a3014903a626f86cc80af12bc25884a700ae397473084b308d211941f783f306d60fc41be80e9022a057c11f80c900ea41d409681a503d903a68688197246607b495680c7025a03a2357c8db0d5d4af60238199019e042295dd0cb24f241ba95cc01f04314ade00f8214904f22d441352b5a0ee214486952ada1a2214483a438f871e43c2953c02109194a962bb91ab8f6a222a461c8c311da222a268c4ed0b150e3e1c792a5255a13441c792a72356403c25b91a6a3571cec95a849123554ad695a84b7096a404295ad00d097246a28d5c4a5235612dc9599012a35712948d592b38d221362956c4d109220e3c39985550b1206a4953838f09a23aec8898733092215542c1850909221ccc2aa858903b6155424887330b121cec0d2817508d2119c9568f9b22f64acc83652ad894a11a4233920b255a4ad425c8f2525663fea95ac46908ce3e648bc92b38baa2a62958c0ed255f237440152ad9f7e12e483552aba51622c244ac8e511294aa61178288a54f02bc268435b85aa0d6a268d10d071e) (q (ReplayFast.packedGroup 6 0x23e445640938126010c06252298532088c914545f895a02825eec45d08ae45c25d9c45908aa117c7774ba797ba2e9c1b88bb2a8bb45fc0dd8ffca8b72e945d8837117a51f8e3f188f697bf18145ef5459890e11f4a2bc7030e0219faa2ac17d011d514e0369214a8a320d43f693d49a2b01340804cf79abe34541b88cf6a89f4dac455d1e711554f26026810502060b4c9e4544da89a31643068d5ca89b183c3048c50a8974b0403d52b3897e4acaa24c6150956211a984c05526121faaa23c6330ba210e2a22c2590c69510e0bf854f02b551060c2942b287f48042bb543d8a5e4772a1dc54d09522122a1cc5390891163627685878b0e11d42c6542d8fda1fdca16808aa86f1de42d0543595d6024290bc197242d50ce2b081cb0b554c2e2a7930a913f227c2bd54319022134a1f8c3f102d90ba61748100a85f1fcc3ff808d285b000404e542b80720614045542982fe509e01d808aa84b106c01d84f7030a022c3f587ef0fe2211c43891ff25f610baa11c07b0a7a1122a10c2e5138604e232fca2b0429195e32b84770cbd507e338941d846e17d2a0dc13b0b82506640988b6a82f15840b75415821e04eaa09c7210e461232a08c3d50ef9503e008801f0439503624f81a90b09502e36c832906fa2812a04c7a3280f0f2c1fe54058cde1e62a01c3c907f950065308794a7ff123c94f53fd821e28a21aec16106b94a363d6832b0e124a341fe53fb8c3e196a9fcc71f0f2d4fde24984d8a4ff153493f53cb80fe06ec2a993cb01394fd62aa93f3898e12329f8c3eb0f354fbe2c2858d0a961ccc42388c10c69299e53385a907d61e529dbd3b725394fb62438658a7d7065c2ad8584a7d3121c2c24047808e06b404b52e589fa142c9b245198a324b929f3c199253905160ab814506354c36263930ca7cb05fc2a7857688df11bc9f1d1ff0ae94f860c881cb25394d8e32f86590e424d8a9efc00f0fdd223e400888ea7bb1d742c153db90d605ca9ecca1f0c654f5e019863323ca023298fc1d3263d4f5601c808ca7a71fdc4195297884a4a5a9e8c7f727894f3e00e807aa79b187c34253cb900221129e4c0cd06354f1e00e8106a78b0174259809ca78714bc22453c19456151294bc4c3252d4efe13c80a0a6f305c49bc816ca77b019437ec4250df947d625c91f485130c5c14453bb8b12161437587210d994ee639583e50f294ede1f18170a76b01bc2fa84468bbb175c2ee86cca767287c9d653b18cce4ebe46987fe914f205c45353ad8c2a18ca9d5c4b5108d4ea619b82f6900f201c45153a7885a2a329d2c283050a0c6a9d1c4c909194e8624681710e5a0d6a9cfc5550b054e760ff802ea73720ec17053998aa6056a9cbc52f06354e56033806906354dde24c9376a727014423a85650ac64b7c21d539189324c4a9c7c04f09324c429c6d2df253d4e2e00f821aa3e724048f95371884a4dc2920c04124814e260a0831aa70f01bc18d5385819e0104286814f02054e0e1f1835aa7031494275537f813a47ac045537d8c3e47ce04391f2a6f7162c0b8937987c621aa9bbc5e126414dd62db8574a6e712841348049012d4dc630f92d2a6df21a496d536d837623aa9b3d36723d94dae25b81bb01414da604380cf020207dc01753678ff21fb404653658c464d8e31086cca6c303240bb88aaa6bf085410c85df05ed4d762b2929ca6b74ab4366862309194d660278436a6af108c24c848ca6ab149c2755353896e48ca7b5c04f1ed54b0e24c92c2a68312dc9a053518a4e0344275534f80520862961c5e121a9042e96182f6820b042c00a8104a68b12742ef85d926894d363a886cca697071c05253498ac61b328ecc7630ea24ab48ec86cca68f013410c802902054d1695685890b0a1d441d0534387c221aa981c17726054c8630f826126414d060dd809ca67f01442f092cc914f229c2cf533d8eae1b3299dc75d0ca94ce624c85e1253d4cde3fc87ed011d4cd619a82f6a6671fac048533180a2178421d532f8faa1f4c996c71f0f354cae0ed80a4a6530f94395879aa64f17242fa53258f6e1dba991c47108fe1962990c68f0cb14bce25c92f2a63f13242d7531d89fe143c366415f8a9e057a0a1c15302854c6e29a812aa63321d498bc7f501154c56297812aa6270114988c51108694c3e375876ea61b1e1c2d4530b819205ec0ad41258242049401753098fee0272983c819260b1ff404e53038192056a1f8c1c907e205c2980c7330c6d4b2e025849f25954bfe377851aa5fb1ce431c52fb8c5a15ea8f9c4c723e54be62e88436a5ef019401752f58a56111a979c05523e94bc60bf808ea5df064494e52ed8d1216b4220c5e70a3a1102975c54d10894ba60f8802ea5cf153c0ae52e58a0e1b32971c18500720242970c04f0875482e0c8920aa5bf176c2f186cca5bb158446652db89ee10ba96ac04d25a94b662a780c902bd4a76067816ca53700cc0455295892e013c28b843aa51f073c18d52858aa623aa93ec0550139052612c9268827f04fc0a4831aa4ab130c224523380aa027a918c4c500d60292905c0cf0205477e0468001013d45a60f782fe95af1cac1f2835a953309e48f64985837622ac005809c930300a4080493f8c2a09e4334492180aa1fac3fb809e87e30b541f848fb810e48c2479c08515ad23c6263916891db01f454c48eb8072) (ReplayFast.packedGroup 6 0xc9c14c8b0b07960aa43ce82b112ce100456d886111f254542cb81db13350ac61398a8b05320c9c58583cb0e2a0aa43ce838307f6218c44187450ae22b6a139c2a90562289420a827285632c2c38a82a90f3a021c0428a5f07b6272424087c905622c0c14582870da20cbc33083170e12237c47c877d0ef60f5c2c7950c89030f6c15783d5891612040428a21051509ce5858aff07aa1c5439982a90f3a021c04287c915b62c0c368827313920cbc38488df11f21dfc2c785970b26266c56283dd0897049c0ec427385521f245818adb0f3a0b043888273148e112ca0888fd25161c24198892b226608cc4da513380f20942225c48b08f2020c04282791e3a08044fc865d04b23f82139c3d50df20aa43ce8087010a0b2c19294a911be23e43be877f04e6163c2cb8915133604341ee81d885530aa413d8b07089644cc585444b855209ec4218a6b08962c1c2448479010e07a40f1896713362b6c2c4815929f315c4848444b908653e4154827b160e090454587ad15fe2c0c2258a2b056e0ee2a7cc2a904f62c1c12094f91616548454587ad15fe2c0c2258a2b056e547aa90d4f916160aa4120921315fd53e6154827b160e44ce3d08adaa08f53e45354a71821e0ca453894028fbf14fc08042a9a26627e415482bd15fd0aa689989f905520d8c133952b14d65484523904712ce0ea41da8a8b160e0f1418f86db0e2e1f7c170526f945e20ea823c087212e020c7b4817502ee49bc8235521810e425c0418f69226627e41d782ef2a5d0aa60428fe501063da48768087212e44cc4fc8489090243f40be896703d22a2ca908a470402076c4e4899b053206ec57f8a25225e0aa42d75133891611e40438083004a004c1298f69212e0874a9990ed04aa096487e913305de54c432e553384a6004c012821905862bfaa98c3b32a5f411c0bb8966aa5b40940bf8f2eaa430d94a90552b90862c2ca878b07010609b41b18393072e2a2c52383cb063e54a636d9508aa4f1b6c171552586561b441b5871707fa20f641e8742aa471b54170552186fa29aca878b06aa3f0094009821caa0306aca80551d8daa52a2a8dc24d0431546652982e2a9f3021ca7c551787d21e62a8ac7a32a271c543bf551187c20d82a84d50905c14c261f08684a5374c2494d550f810e0e7c917550d83b2266aa85c3cb2a13264443183fca4d749ac09a55078e121d14a82c88311c119a625c8668a51b1b449465503847a01eaa64c54f2992244c04755018ec2162293bc013004649daa7fc71b0efd2cae5958b2098ff1a3c63f4a17942e07a44a654fd80b2016c414411186720bda065c11101952bc61d8858a954b122c23c82610cb5032e08780cb08ca02724aec95d15e215cc55254fb891211e42c254f987c248b255cc7690cb525764ae856f0ae22ae24aec95d0ada25e24d5c33f0f7e26aa903c2a3240e023a3c5c78b03aa16baa7bc6e324f553d602182e7049e0852a71c29d064e0a7a8b0d16104aa3e2a0d8c1b129c553ce12a8189011d4a663b0929928dd53c63b386cca9df155425e85ae8197032c087815aa9db01ac01754eb8a5e17c418d54e9a5e609e49e95483896e520a9e9d3d30539538e02494e2a9cf1b34480842927e953962428688a9c7099404b52f589824bd2334c669013d5276295949ca35746ac2bc54e187be13243cc54df868a0eb295cc011257119a63ff88d30cd1537600f92272429536e25d90aca9b317242f954d784f2482404754d58ff21fb4a1554d381a607140b654d185de0852a67c1a308220f02a66c24903e20852a65c0cd0282041aa64c17f02b5531e900808ea98b177c2ec86cca98750c4a1553ed8b6a12a4269485788221034352482b895612a48c8434b88ea4fb212ec297069609744158856a9831d0430a9434a97f07c496a54bd87561dd2a5dc4cb00d617b490a54b98956134a86ac48f21a952de47e877ea96b00fca5354b389221362a58c2590119498612c9260a62f15e498b88a2a95f030c34f54ad81ae13aaa55c06b0df950fe3af8656a7bb50fc0474a298aaa12749ee413d864628a209ac13d05f604d2a54c3250e114e1e0369386a94f126c21a54a5862e0942a51c9850fd5528625d84bd0a6d527e0eb8172a93b155426085a8a4e30afc938549b82fa2612a4cc04b0875223e44784d2a92f053c2a454958052005c08352a3809a4a8c10e52d3884a4b4aa49c06b098a1122a48c0112715523e4df82e4a91b125c21d538382e24e0c0b6548b809a041ca44c0290435521e13c829ca90b14ac2a25483837649f2a40c183011510ce24b8432a8ff06bc082547d8da61c2237bc6f70662043c414547ba5be10ca642c37f070a0dcc66a4c6d98da0dbc5c6836517210dbe636836906de31ba63fc26127f50dde1698c8528f631ec1bb8b8c98db2e3c636837b18fd51ee642837106de2e6a642c2d505a632146368389171d51e612a923d21d151ae16a82d328d551dea3b8c970db631c2a3bc6df0db231eaa3ac1ab0779047608e8c9118f60d94642411d823a31fc1b88c6e823b0dac1be8c6c8233047408c802ea8e723ac6eb5471807602325eec4ad013d2ece5d98bdd1de151be0d5946d8ec2161aa35c1ab08221d841dd54699112134a4c2d1e90fee12dc4c254678d164fea73ec05500ba39f2a32c123005d518e38187010d11225e2c98896a8c3))) (q (ReplayFast.packedGroup 6 0x114422e8efaaa1b11447c84767a9fe16143b392acaa1753fc3ac92aca9ff16242c3850b2559017e042805f00862bea9cec21327394d3e00a934ea9a30b4c16b821ca99b092c1758216a997480404854c985de068ca60c40d078152a623a84870cb545be381870500d6113a86cc1c702dd42c6858817d03124362858d0b102fe45baa53c17d03063a7278dc5b50b763c6aa4cc5b9224551e6381844ea8ab098c55c535b893a4d6aa1bc49d0caa121c2c142c988e20b22a11c45d1e11433612593809b6f153c2a690cc9b030b4c16a83be82430b6416a81708237048408d8d1482bf057c6db80af1b01067e0cf855b0b115086067819b009a0bbc08454118de2052c9d453498aca4d226c0ce0708b602a46c053fd88ea4f9e243865ca7c3222c9f653dfa3fe49fa9e5d43101154eae29386cca70b00640168214a7030b9c10b537b88e211fc32e536f877206541b0536d8e0a049c18d53698ebe4fe2998c49d0ed206ac95052c9896a4b2298dc2ef042d0cbe3d1832ea6231e84a8552e984b65302914c32724514b761919420a5b712dc9e5448195ee12028efc4ad23bd4b660bf94c8990b1eb4a92425d86ce09721b7cc8506dd4a0e0329422a47b154c9b6513386464ff26efc07d1bbd25760ba895c9ca300f4a404e2784b65152707c36328f137e612c923c859f01b498d41ef859e07ba6f4c03d25b5379602094ca9ba30c94a914d91808653326c5c3cb2a2935be1e894fe9adb15749c04b0b83964b723fdc17b25b1011e24f80468363127c0d844d18096529a168c49b29310b2623f865a82bf00ec20d807f05a20b3c6b7815f04a602346c087eb00aa1f5a0afcd6f1b1600ec20d815f1ada12743b48d8100aa0b2470c93fb0d1a4a0a0afcd6f1b16057c03f8b0b0ba237946c887691ba2121c3fd84d09b2311746c84de58926127422c8e509617057c7078d8b0ed22c2c32b4dd19b161da424e82630cb62c2e34d928285930b246f944d18076106c16882cf0fae2c2c436817509a210ba55cc49d1571362e6fc803b083601fc16882cf1b16095404687eb0fae35bc3fd4d8b9b1637ca085c10b042d362e05e845d1b0135ee0ce93849adb057c7074a6b8ab6065c2c447fb80aa360219bc54d0b3d0b2603f82d1059e0cda0afc15f017e35b20afc15f14d637420afc4591ada0b2470c803b083601fc16882cf02be390c02e800f0ff647d405e8e2682bf057c6f48d7580ca10944894d6da2660b2470c803b083601fc16882cf1b02015400787fb25e6030c6f94a8b8b6e50da19bc00f0ff647d2174c04d151505460a882e885930cdc03f841b1616015402e805302be29ac94184bf017e0b246c58d6d1af635d42248087019e14bc02686ab0322052c96a8d878322072436c83d903d935be05f9282866f29ac941807f02ea0624228845d25d2057c25f82c9066e02fc6c58d6d1af6361c2249215019e289429785f125a90cde0af803b08360b44167801d0022014c3eb886d1ade10bc276810902060cdc0a3801d0592362c6b68d7b1b0e28949c34d6f8076106c16882cf00a61f5c3f5808d04a617446b78d8705de503a6b7c01d02be0b24032806300c235bc6f28e2b144a4b52974c0bf1ae94ac637885e4a507116470351339c0e116c6c049138082051c0c8936900f5057e0bf94291226057a823c041028e482a0afc2d1059a057a585c2d1059e00ec9ef94268fc31f8433f4b078086546a581c5c923952bfe09f82e894d700ec16882cb285613dc5354adb809a5342562c03b26de50aa554c5bb09a52a2e17786ab14f304fc68a4a6b830a4ac43f74a5f809e4c42523c04b14f128960ca8351039205aa510c1cb0ac206540b648a391461fd4a1549f9897a52ca4e4c4bb089126d60648279289d26ce8f59482933703bc0174967884e4a0a495c49f035a033c2ad937b27cd23f6134865c895f10742a684af108d23be2b093e0912f156c0cb889a907b15342bd480d89324cc23e3c04508691df60258509294d1dee29585428e3712dc04e47118a9a4eaa343c4c1098e17ca340c68708fe1a0236cc0cf02d51aae212806f25d119f60c281831dd919de21885e5093a146a240c799131e0f7c1de43fb8cee19f4246432f8e2a20f4a0442fb8e2e1d12158c17702f63ea2154c6d70c5e1c5c1ba874284e7021c1398b0705520d8c9178a6b056227e41b3832f15150ac61398b0705520d8c57f82bd15610aa61978a8b056229ac1e282fb10c228bc1548b0b0e360d32154c273160e0aa43dc8afe8737143417b432f855209cc58387c715fd0bee1e28273160e0aa43ce83fd06562c0c3e18afe856309cc58380250026543c1cd821c84e70aa413982b115161f0457f42b184e6210c53583c506d60ac49468b02856309cc15487bd15fd09ce1398a8b0562289417d836306d6411a158c27315160ac417d838107f627e217dc2a904e61ccc3e78adb15162c2c38a879d065e0bec194892b0a7e14f45548ac523c6225c44888ee865f0cbc1398a8b28122c2a197c2a904e61ccc3e78adb16162a2c1e58861065e23e455495150a72164c56243fb86fa0804523432f961609cc54583cb0e2a0aa43ce886110c623e4441951523c6165c1b1836b133626cc53542b184e62a2c58586f905521e744e4829904460c9c15886ab0da21b645818aa90a7214fc562880d12550ac61398a8b1392) (q (ReplayFast.packedGroup 6 0x4a9e04284cb254e475ab45c2d305b2296ab44c04123f15a1e2868104acef158416a82d92ced5a163b4958aad070b5c169804d04355a0616b82d3009209a410a567384ce59cab3fc2551be953b604282d705b21094a765655832e59529fac61f093a4fd2b3ed2c31c2d59ee18683012cc259ec1308250acf70b5c16985e1043559be186830105ae59bab3cc45f1b0559de0e58172aceb0b5416c81c7032a05aab39c2d505a61da40d583bea3bf222c44487ed0fee477a6dcce1b04f236e2b38c267077137eeb2e82551bf559be1698251042959b61be836b19b959ae236857a807f020c01f56698106108c0258afaaccf14442685665a3d6509aa16c88b285a222201fc03f25ed598e44494b8a7a34f443f5566185ae0b4c2f0821cac7b0934b1e565f893a4dc2b2ec30d06160c04187963eacb71e1c3e852f785ae0b6421292f6acb31434b2b4bc197820dc45d756578082053cacd56558ab60482b29d1e52759594622c8ef4801300240069448a60317449808582ac9f00ec04887f3150a56c2b26c5d109da10e2a9fc0cf06aa54fab25c25b0c6d59262e585f4ac8f1bc43664adb8fea023a4c0c98115b5299e23f852514cd58eeb1d87eea59b014496654378eba1274972d43725ca1952981c0cf2a7d229e2a988a726055916211804515f5590e0da9284ac8311642289198ac7f36846ce831aac7b010cafc563b90e210ba736c177215539ae7358e6d0635490e35a9242ac731c142a25027a04e05f40c4902e833f12740cf56378eba1f42a78c17302da06541ad419f8ed2067a3aac75529e158d65de8bd30f462f52931c6b924c558ceb19922d18d918a63b686b30c5158ce5c68171172221acb18c37d173558bea18808c9baf21a46eb45058a0a034408154a7a94e3adc0bb8ea2ac5b489c085516d83461da4ad350afa15e05f40c490d6a15f42bc0bf916cac57589c9a756298aaa4b42b13c24b048e0c6ab12c1c906a256b2b11c14b28fd51b6286946cac4312442ad890c939301944e4561f81ae05c2b0ec02902d9586e1638f1b860a3c6ab0cd3bd2359585e0bf8984ac2b019403d927b0a91584e25d84d89e370c0c1484f179e363c442dc8f1691f723ec0b656118052005ca4a81e5021149b62aa926ca99700ec0c494cb2c1f1cf493f560d890e162a418c4bb1061582e067960983220402b03d3bd234958161778adb005247e2b01c769093a1972b00c17f219d57fe0329240abef0f7c342427d84fa57daacdc2d92b3557f60cd929cabf70d841dc55f985a60b5c10a55f784fe0c6aafac4bb296557ce0b880d70d99103e20782c695e3116457855f188ba114478255ef838e05caaf6c18902fa432aae5c1912b95433612f90cc90d34b8c4348de8abd7072c96843f993220fe29efd3df0fe157a625b8846abcf1ce4aab55e588ba3c3aaf1ca2b0435578612f82c6aa9f553c3f955df8186116405e950cabbb1bc49d455dba3fe15eaaecc0650899575e361876aab6b13b4ada55d589221622ae9c6150c611a063808680aba33f3c0bb8fc0ab9f060c0c4907eab9b11b42ba55cb819e4b52ae4c0cf2af1571e0c18090ab8b1bfc38087d2a9d7130c3ea87d10e1e1e249c3844929d64852ae1d3870df9532612f94c8ab831c3c18d55bfa69205caadec86b15ae1f42addc14b130156e61828290a5d3062497453f1a7e207b204dc26f036a026a1d0c50b0741199637c86fb0cc954861779520847f124411f55b789224e7aadac7332b1556ce1178a36a8db06bca3655b18c2a4812ad7d28521a156b60cb951eab5710440ca81ecab531164054950cab4f14342c355a587b20e5443555a3832e156c86c557982961434abc55a1830a1ce4a1a559f875607b2acec42903e600baacdc2d3020d5666228919aab2f23ac86045518c3a154442355958c162f62ac9c61500fa02343f987eb0fda234ca24888b0cca164426954618efe51842df5209a41252c2ac8c14f28fd563e0a7850d0a91563654e9230ab1706ac2c355898e0e1522ac3c5551169561626481d30149560e30a8666964f2c9c31c558185d60412abfc7050e0216b2abec2570e8218e2abdc7330b1955ce0359572aaf3069408148f3850a23caabbc14b2aeb068c1778104aae714ac0e985ad089e19ec0525571962a07b2ab7c6f105ed55b61ed8418aad71bfc2a355698e66161aab3c6150962211aab2c61509622122aaec3df0f31539e280955ca8ff1434a3f47598e9a1d64a7355638e5a0d7aab0c5830a721f2aaafc5f1089d55760688d6caab707cc2e755518a4a4c32040c0812aa15566035852b089d555e30a8634aaab043c96e553b805208720a6c14d2a75554e1d7821aaaa3153ca24428986260a22aa7ca850c715536069802eaa970b4c16b821aaa93175431c55478f0e1f4aaa2c2d305ae1adc36485e50435550e0208141019a040aaa0c24f04920c6aa9fc19b02e10e361fa873b071954f614d8297185d54ee1758d14aa730504066812aaa6f06bc2c255358b4e1f3aa95c043049e54aaa99c029042951fe177947eaa630a14918516f898a45ba724c45908a2392242dc25710b5543622e8ecea57b1164a864af188a23912495d2bd0332127c2ad804715e224aaa92d5250c7154be0698172aa570bac10a55258546548e50f8834aa43033c0cd8d14aa3f156c0b7551b88b25456228910caa1f) (ReplayFast.packedGroup 6 0xec497842eae4b109c21184730b12146a813cbcf204e2f8ab91c73112cd4c0e2b09302ae430f7c3cb489597862f3c2b68be490a7096487248238e5247da356cf471f0e05ec799451f822e16540e0882510462254429851f0d5a0d3a798c0431e612eceb748bb2ae3f1174783571d82f63d0a6a0cd530ade3502a82d50505f5435e83d82b121ad2e4e5c9971f2e3a328ab8fc5730ae23252b8ec56f192d5c6e2448483005d3cc61248f30aa27048c06c84e30a815186a30817f02f63cfaa30cfab02ee41fa9f3c47909161972955d37b2e264f9c2d74bdb82de048a5ebc47908e65be21ebc7150b2e0f5ca30434f879e0d3a5c5c59707ae544a5c3d2ab0b7d2e165c28b8b17b52e165eb8b850bfa2e1a5ebc6050c162f5aa72c47b29c95c66b89932c9adf23e46b757178f561e845f54ebf926e35665f08d589d033afc740817d1dd95c5686e818903023d0ab89c47108ea16bab88c8c921ed5c3e87e90f70b7243ca5f6c7a517d95c365e88bd30f3e2f52aafc06f0986557a813c7ab17c93cc60f882189cdb11cc2418584924b24947989027030a39b2798c9251e615c2e0c29058ac1b11dcb065709887e4432b83c6ff0e021f2ab82d7051e9e43e2b82c73d0e764622b77c25b220d3ce621185e498b33164301860f18a93cae35585f497bf2f8c5ef8b88976b180c5da4d618846357632085e498b335843038c5897c317fc5f04d5badde2c92492cd5b124a3cac0c08f38924b05e44924d5b8306409a62bc79f1899314e0c19060989f313c2ff860d0c12315a627cc4f0c06181c6294c4f989e183c6ad4d599ab2180c6ae4be18c1235825c5cbe10c022e2ab77c60b13a54736b7791cd1ab95c0e2b98571154d3146628860d0bfe3152628cc510c0e35625e4c65b0bc92f1612d874117352e0e1ec835a96fb2df45c18bc50b362f525c1c5970b2a2f225becb7f16fa164c5c157018c2a377a8b0d16104ae09647bd4b93972a2e6c2b68b929337485429b40fb81f6266ab7cc2312df15b1e11780a32d8d5bfe313848cadfb1ce493f56fb8aaa06a444d56c58ab65b12b7cc22d005d5bde3938792adeb1a5cb0954978a22525aa20c4f728815bce34693f6a3f7021426591faa7d311dc9f456f199ea0d9469356c5884a5b12b77d6ef18a217f462a56ef8c1618146ac56c589761232936c50d24d9598e0e781d52a8157ae0678a2505d1550ea249662a78328ac2a45361902e14340d295430a0a14dc9e048a78376229a8f3d36123ce520aa12c5612bd54cb625e84d8a47301f42a684b7284931be285939e850b0a148eb4385ad3205fca51437f86fe31bc1c5838519d131be1bf8c91071231ba1bfc37f07060dec63d47498dde146c36392208e8f1d1c354874887370ce41cd4cd585a60cd418d4c9d87d24cb2201c3cf24710ffe3db8af685f3100c17c83fe993332641b68387070a2eea64ccc9917420e2c6704c9986ea0dcc5d64bfd870e0dd466a4bf597ea32645fb859b19492fd664e8bf50b262ff264ec5950b2e3272b61c36707020de46705225ad8a4894b618d32addb06a49b956eb80d65612b54c4972d515b7e022806500f5383e70796dead8b1ddcb6256c18f4e5b02b5ac49d2d6959ee028967aaae71304ab956e988b2543a642c3c5190924fe25c893ead3b1764b4e4c6d867e31b29dbc0cf276d5986028966085cb1b7c172558783aa561aad3c1a52b4d54e603095389cb759f472d52ed898e4bb2174c1a305d14e8604393a0a777121c9dd56e78e4e1232a27c0c902f6513aa16c1bb285a4fb2b72c14b0a221dea905c04f0296144490556e38b2a43daab3c1bb1fe5511e30a84b50ccd36f620e95669b7736f46dd92dea7bb4f743f984ed150a511ab70c791080e0fb2b6fcdf921f15b7622c90f2adb71e243e8569d83e617b4b4e47e18fc20a1ab6cc67f0fc222eaa22c615288918de94f80450ba210d431b84ed2cd55b5e23f8654adab1a5c9fb4ac187de2b02b5cc5db26394efe02796b89a7f12e49df4d3d9a7a34843d18d3eada7498c3cb56d18e4a0d82901c18524064b8ab67c5e90c2a12c433356cda13644fc0dd8fe6aaa7554c10c56cb8cea0fa43ca56c98c2a4b6ab62d2252d865b12b63c3e7051d5b0e3d396c2ad8b1e7c69856c38f5a35aab60c79f0f4a349ab5fc2ab067655b2b1dc03b2c76024298cc03b263210ba9e9d3d3013d5af61ec9270ad7706ec98591e727895ae62889278ad6f01bcb24553f8aca54fab5ac75d0b110b462e882d0ad672c54a7556b18b924852b57c4c70d121a0c3c386a6ad5b56a406256ab8fee47d2b53c03b083601f42a796a6ad53145c93656a7908e1facb4c54438192510aab0c61510b51d662aa930d0f0e14943ac9560ad4b1bf400892c483af075c2d756a382961deab50c75f28cd5a7e01980908b9b08d42e685f698db1f2492642e5864603941724baf97ce2f8c3d28bce86df31b41b78baf17420d9c5d14baf86f20db45d74f45809a0bbc10e4f319efe3cc40bd8f44ad3b18842e7538b80864e2c03d569b8086086419a954125825532b4cc17f01155a5e0be82550121048e273812301b11c6e02a871aad2b11dc23a83df07b21cc2b49c0bd2cf15a462768a6ead0f01ac2629214902f06940a5968682b7205c0ad560980820b4c16c81472c115a3e186830104a25a02b46c1a726e559f622c967d1c01))))) (q (q (q (ReplayFast.packedGroup 6 0x7b417f81b5013a118c23387d727ae171c0f75455a96247ac8fa4d57830a117c0bb80c3219535560c28177212134a66aa8d570f5a34a29f1c68f27f50d061a083430a8d32de31d864d0919324665b8c910f3e323a65bc7a70f4632ca65accb719261eb465a534dab364ab424e8505269a162a9ecd3750cb54ece3a5875712cd4dd63a9876512cd4d462a6873926e9266e37682f6823f047c4cd4827879e27140e0882710b11a661308699058d4b263bc92c90cd611b42f3859d0a3a576292dd69d26a21b3290cc5552a0139ae2a68d9a9ccf1ce487a4c3f84b230fa72bc54d262d393e2da94c29c8b1efc3ca4e3f8e2e0d3a712c4bd09ae1232711c0a324b5386e45594829c2f520c0dd85530192056e0ad87f89c0b1b3406b95be9bb7139c2274beb897a15742464bd19bb62fac3d48bd09bb71e9c3d88bd49ba72344b5c84d09b9b010c03d4dc9848a53a26ddc4b704f21de43354db980de17c490a456b8ad65112463c54d25fa1ce42db93e3118d36d630f868f28a936a6069962a9b3701fcaf443d78ada1e841eb4d998f6e4fe26c4c3311ae31b44a834cd186561b4c47fd13313862812448c33f249922161ef88ba90f7164c6c5888524310b9636d837d05c104f617289c30279203e02296f923c11dfe2af85a88a430f2c3d481370efe23e440444db9012203c448887b0a42118426d842b0a35221644288fe82231b9c088412982525192667c4e301e6058c06c42318462471a666d6f715ee196a635c4ab15510b4627682d098cf19843ce877915ee359430186071ad249ec62e4c378ba224ba422c6150972211261ac05525b500fe6d6803f1c8924866fa80bd124130c62768a3e985f15342da9316985b1e1c9114c2b83d234c2490cdf5018659e241fc2d505b257ba187d49f0a9a395a16bc30d06020944aa240a18142094c16b862b2cfa59847048e010d1a1afc18794db08a23812187c0a104a60b5cb308e0108ba360a16bc83f1bea0b5c05082591c2d0b5e186830b06020c3c490963f014220fc129830d06020b5c05882509243387c41f8d9d016a5a3a41fc83f0d36028412982c305af1b2435b82d705a6085410b80510bc920feb9e80a104a658f46c14719924249a2050c7191c12030c0504719ad260286b9f80af1bea0c341858dd3051e5cfc35b8301061e388c6dc8c2d01421c6473540a1985a374cb9f80a11c4620fca6d8c2b1b720c34185828f185e381435b83010bd230c46338c350d2e19149268ccd0c16334261acdb1008655148f687f9258e4efc3f68e672856376a617d73f016a20fa616cdd32e7e0284711883f29b630ac6dc8e1b016a18ac36486b7185a30bc2f29740985f1854b9a4c2d9182232c44096ab0fea5b3c000808d1b5130aeb9f8e23107e536c050830d0616374c1478dc51b72374c6e585e918ce5d042e886451b925b3c9d988ce907f0284186830b1ba60a3cb9f86c50d6e0c0441f8c2b1b9235cc34b82450f2a49346e68ccf186e30d43d28c2e985720fc711830d0616374c147973f0d6e0c041878c2b048a01549e98e6b0d2e49346354c2b907e388c186830b1ba60a3cb9f86b7060236646ca82790e331a5c9268718907f02846e9883f185630b46cc8d891ae230fe30a86331182232c3fb87f523ea00040464c2d848a01549e98db51b722b42615cdcb1ae65cec6cd965324d120fe7118dd30c561a7c050830d06160a3c36486c50d6e1b2c16a82d3107e01242e885e5199e57e4b34826500a638946b98dbb048a30c46158c2d0c060dc41b28c3f186938966c1824527b1388e6e986be999f36e46fa40a1ae7e374c35f830d06160a3c35b80a10d2e49ec635cdf51b721c6638c85ff0c0631ac3228cce8e33319c66886450c123332050cdd306020c34128830b051e1b2435b80a10bca108c6fa82051ba60b646dc89e100ee4752050cdd32e7e08f4180830d04a21afca6d93ff0142388c2288e2481434ffc71f8719014256c422888cb1b8a2054a434e3fa7fe38fc2288e4ea7a709e425c93d29c971e7c3d08cc68e333704b2e8e3081433724b2e8e4a801312ac30a88c11102199446588150fee09e449f91f501420a7ca7183cb00121664a7e8719296d1c5625586150cca1fdc13c893f23ea028414f94e30e2a0f2c004859929fa52daba0c0432a955a2616982d92d115cfe6e98e092cfa18ac350565d80ba12cc13c93d2987f1f243e18c3e9ba759746e99678ae7b117c70457399b1a117471b4dd38172374ab2ec0b11ba5387e31597329ba7387c704973d2e7259746e9845908aa380470292c7277a38449f68e129ba759f416982d911161fb4a58808f27aa00c40ba91f91ba55cf6b9b97399c3e59e6b3c8e08ae6f02f46fa57358c6617449ff4e1f817e1a4434686952e6a385c180830d04a25ce46c183010d6e49341228e1f1b3a052441c87f3150a18e43d687af18914f669e9829d08ce4f6441a4d898ba21754b9b8d88ae7717442ea97371b815ce62e885d51c025cde028954aae6b1a546fa5733acfa3822b98c603160920fe024954a8b3f12a42dc84d3107e167aa4fc2d505b2152c2a7949f1bd555a63f9892f150a13b4ab486389a83169c1f581270f2e1b0c29b43d387a6043c48a4d37ae5a35042b98d36ae5f168c45d572d9a9e5cae3cf8d509a2334440ac8c22ae532f8c3078b88ae4f437c12c8f5a925f) (ReplayFast.packedGroup 6 0x309460d832301be1c5ca93883b108228bc92886fb18020f343d9c9c5026e04d40898c1d0a7234443048073183e08145f746fb858a0f7c3e094fd05760d8c1c983a9075604cc0f185c50f65161e12982c507be1f04a7e82bb06c60e4c1d483ab0266078c2e2816f03d61ddc1f784ed0b0e1bec4cb8b43180e309407083232a4e20ec517923b18021eceb65872712351bee16681590df62d4c5b780e70ae640ba37dc0e1205e409481a8dcf0ae633d43d983230dbe240c171881510760a8c953829e8b8b05bc1ef87c103d60fbc015801908e604042c485c50f2a1ac4b9286fb125226644b28af5154e03840ac9703205d1bee42686fa91ff05644d5484d88e6162400c802b020205bc4a188ff13251bee483928912a625ec4af8323226603944e195268b8b11cc2c48019005604040b782cd0cde19d42e2890b128625b4483928912a6253c37d822b079e043c191884d2265250e2b7904101ce038448b490b8b8a00640158101140a26a44a1890b13261c5cb928d890dca2692502c0190056040447f896d12be5c9437286ef12ee17f44b448ff88e6162400c802b0202056481188ff29f224f247fc0df14b2290438b97251b121b9452a45c5859a24a45708999148a259457a8a23021e1bec11583cf0646037c8f895268463192c353413383c60aec1d583a907260d8c16283df0f8253f45c382310b8a337c53b8c131772347453a82cb0646043c06f952710762104928813300e223fc36087290e4e246c65f88b91a2e19bca02959b1c4a08e4351958504d6031248dc7c1058a19d4aae8e250d46192c9d1828a91ff5b2c3ca8cbf0cde345c45cc6fb2a0d171611882c507be1f0415d83ab07520e4c1b194fd11fe246c36786b10dca1b8c3cb96cb0f2a163c33085c5117217fc66c48b985760e4c1b185ff06460b2c37d8d0b197a2814115956a8b8b1b9437186cf180a30345bd8c15181e302c5ff83230ae21714502822b1076210445c88b30bd611542de491b8f82224247fc7c107be224436786b10dca1e543378cdb1822343419188fe84632e1c1ef87c103d60aec1c98b5b04622d6433789199c8a1ac444842318f820aec1c981eb170e2d6c118858f2e421ac493d8607168908c615d8393058a0f7c3e081eb29fa2e1c5ad83a907560cfc3808bb116ba2cf45ab85711232246c5a880a10b0e04145aa80e720f2150ca0b852d02460c6c303823116892ec63728c6c970f0b141ef87c103d60aec1d583a9072653f45d887970f2a163c3378b870c062d625c3c363176a2e1c087860318212e1e19887dd19c2335c36887ab0ae22e1c384550784560f4a953c22307a52ec615d8393058a0f7c3e094fd17620c941988b5097630aec1b1839307520eac16283df0f8253f4a838cd7176230349538b56aa0f0d8ca838ba117761eaca8e88e113223742a83c7132a0e2d445ae86d50f5615c43a288f525165472ab5c3d31075541e6c48c1519c24a9e08787dd8daa1f726c4c7ab0ae236224d5c10f104d0aee16283df0f82484ca7e82bb08324a9c39487270e3e1ac40f481eb060e26aca8395b509ae55aaadad5b509aa1a92adac48d0056006408097250a91541e38f87270e521ac436186732a0e1e3424692d30056006429b81012e4a1512acdc66f280a17ec21284c1091a3894ab5c64b0d454a9e16283df0f8253f490981e903d6078c4d5956b0f2e5b2c3ca95070c8a1a343369373254e168c2a352a7a54e4e2c062556b858a1f04aa2c26d01721a9aa83c0950c9609b2a7ec33307461062a74c703046e0c6aa67c67f046e1a12a5bc4990bc21962a53c4990869527e2e685f7085200ba11ac31b2c4e48d411a8214a90f0674b10490d892224329d8d2f304f212e49d8546588ba114474194db1f2950c625e84bb22e9433e86790de9adf35bc45650cf84f2442243dc11310f53f461b88b8c996b011493c4c91992232d24ecc54313b2151a762c7052ad5296ea6280d114b53b063af82ef04ce533a6f6c6151ff135fe01d94b09afb1564a09858a986f15642c54871895a58ba2f7cd4d1a9e1eb469141778a12562a06ec0dd02ee171c2f780db294e35540ba803910e21da475e958b0a12116475c48719d7a3b0c6bf8d7d10e23ad4aef8eb9092e226c28485570ab251ea438c4591d72226c284855528de3b046f78ec48bdf35542e381770072060c61b90f3017a427c96390b50bde433c7e882590baa1fcc3f78a8510e218e4ada842e8bdf171c61b817702ea35540c190f3017a4b1c85a8ded1bd612743b4858905fe11f42f790d708a2430286bc5ed215917be3b4958b093a1624243847d1bda37ac17f92c7216a11448608065215a50e42f793270caa1a9442b87cf266210443b0932904ce51d27e8d09f2962433a6f8c66f0f9d37be25485b91aaf50c4a584c3782ee355422c92c721151d9e2768c368b8f03740bb80bf1d6510ce3fb8615108e00348fa40dd88be05dc06e908e85ff53fc3b384fd0ea9037606e8177030605d417f843288c7030c843443388ae423217fc491097607bc26c80a105fe422428492c508661d9c00896b085ff117484541ef8e0a1c0c22340dd830a05dc22f90cb01ba02bc7e840dd80aa05dc0c28d57214237bc6f8803901b6022403e8175048a117485b92c321ae0964a588ad110721fac3f7827104ea0fbc3fb87e900ea04b4098812f01ba)) (q (ReplayFast.packedGroup 6 0x1a66af086990ee52076913932704351f96194926b08011f7669589fd1a591f1613085e48f670c443c485f48e3b311c3078d4c84e709cc3048b208df7019411c85f68453134446884ed0ba22c9c2bd422784b24f4c13c80012411003e1148227001d1aa638f86e10f6e1db2339cd552e3a3dca2e3c581261d09961328a4680130024aab45c58e4a1dca2c3c6e30bc9147ea9580290299137604380612a99075e2b084c903ad0b8e06f837b05c621044c8925110c60bf409b44db821e0f2448a44d78226136c09d44d58da21eac38442bb8646037c36d838909b909ae3e2889084431f8c170416182c20d820dfc33b056a10620c7c6e318d9062e0f481e316f904ce9c3844e812b1f0404a88850b4607ac2a38543022f1b944484095812a4a0437d4095858a1f0415d83df29fa0d8c1c983a9075604cc0f185c5012a06340c5840b03d606fc0c780c509ae135411095d50382045c4c489a71212037c2b8904084435b9ca0041c18046004c080418f8f820f7c38080a10b4a19cca70409584d602e404a86a2822f06340998159037e062c16283df0f8253f415d836307260ea41d581e30b8a05bc20581eb08de15bc2b885c703820884389818f021e045c5b1853916d1088638080a10f2e1e5433686730b4a16ac062853912ba38920e0c7c103c60aec1d4839302de062c0c6813302b211bc2e38571079e0b141ef81eb07560d8ca7e858704422de4681810f0646037c0c781c10d5254644124221831606340f182bb07520e4c0b7813302b211bc2b8840b058a0f7c3e081eb07560d8ca7e82210a3e180c5b9451f858a0f7c3e094fd05760d8c1c983a9075604cc0f185c50cde50143ca87271c4a215a110c15908de171c2b883cf0662043c3f2851f0fba33bc1108cba8b8f16dc3d990350b8e3d52110c70101420884115831b19f614b4a02458794ae24ec5438b2f06461f720dfc18d03160b141ef87c129fa0aec1b1839307520eac09981e30b8a05bc0f580bf0162215c353866f0c8a192c2c48a610046004c1398101037e1c740ac846f0ae21ecc58c8a330456161a3d9c5b70b6a434a38ec9a3134e242438b8d888b0f05642378571165e1f9449d41bf91221b944ae81bf02b211be81780dd1e9906fe2ff899e831f0564413418d858a0f7c3e094fd05760d8c1c983a9075604cc0f185c5081607ac1f7818f0cde19d433681bf0d621e5c2c3818d120a11ba0c6c0a10e0219d433985a50d9e0254336866f059a0c8c38e80c51c4a285c4a0818d12d51c7633686750cde0b3403880bf2d5e192c5308a17128225ac08788b9101204ea2d2d3950149161e33686750cde2544237ce2514c2192cb5741bf858a0f7c3e094fd05760d8c1c983a9075604cc0f185c5031e19d433781bf08de298426b86a688df078c09982cd058a0f7c3e081eb05760eac1d4836329fa0fbc4828951142e25044b5832308de063204ac083012a29820dfc66f0f8219143258a61112209cc4b585fd12e9063e16283df0f8253f415d836307260ea41d5813303c617140f5955d0f2a1c9c0c78905037d063e1ef87c10f2a1c9caae82c529fa0aec1b1839307520eac09981e30b8a063c4a881be831f0b143e083df29fa0aec1d4836307260eac09981e30b8a55743ca86b10e4e161c2d2846f031d16964a681be8b0f0b141ef87c129fa0aec1b1839307520eac09981e30b8a4a0448d446f8db61b546368be8831f0c8c1ef87c10f2a1c4c15d83630266063c9cd434f864604ea0dfce250d49063e1e68acc83170b141ef87c129fa0aec1d4813303c60b340f5818b12c62cfc5bf8ba50df6043c1918b9d031e01c405f813b101222e45e6866f0d49063e15d83a90316258c37d8b9d07562f4c16283df0f8253f45d286db03d62cfc1b183930266078c2e282cd031e55743ca87271c4a1a8c325826b091a1324062418f86462dfc3378bcd031b22e49cd418b8576078c09982c507be1f040f583ab07520e4c1b194fd031e036c082818b132e2d0c6038c250df60c8c1188717180220ec42083cd145e49443d9418b858a0f7c3e081eb29fa0aec1d4818f020a13b406d813307560d8c1e7815903162dbc67a8af315de043c2c3881d104a21540c681bf03820d3c25b854d0e3a11ba2c3c323149604da0c5c13302b20b141ef87c103d653f415d83a9031e041406d83631c7e215442c8a53103e062c0c680890ad2161c5a99527064a2ec45b6458794a604cc38b82c507be1f040f594fd05760ea408280db06c60e4c1d581e30b8a043c413858f2aba08c45218a6109ae192c28884a284630c8ca93418f82660aec1d58363058a0f7c3e094fd0b0e21340c7823119d634e419180df0db638fc93782e2831f04cc4268159058a0f7c3e094fd05760d8c1c983a90756078c2e2816f03d62dbc38b8e3f10b2207c2d2864b031e037481a818d0e7240c20c7c095031e240c48345a5924e1f041ef8a6128025574393858f091a209c2d2811716c9241e04a864b1ea108c6099884d02b20aec1c983a903c605bc81182c50f820f7ca7e82bb06c60ea41d5813303c60e4c0b7884d0462043c0ac85c501ba037c67a8a430e2e38fc41388590b1e207cb90955d031e1b0c35887270ce6298428d9357012a3d44481c7391ea908c6aea82310b1121362c382c507be1f04a7e82bb06c60e4c1d5813303c607ac4cb8b43180e) (q (ReplayFast.packedGroup 6 0x2cc459a87a115d926ae211842521fd1f16211842521fe0b04346845515e50af62118425228617a489c4281857a0a04160469b9f0617a47c6465f884610948ae85e922c50b06211842521fe17a488442bd8f8a0af43208645084a10a414085f30cbe265ca7b82c114ad197e4cb865f058a295a32fc02d0032197a15ec7c5090a11cc34d82bd0cb91a6e3e2869b0c92108c0168425160e2eca059c0b317651f161498921090a11cc3e2865513562c042fe8601164a285e59989d293570a0421484250be62c4a3e2c48508e6265c14087c50cb62c844d58acd142d2c8621284290be6108c71a8e410bd22c4a50bc99705021f1450b8b19805a006448d4aefa9ee085250bc9970502109421485f308462c945898b2d0f4e2a5c50b8a2d0556181250bc66322111f1621284290be6108c3e2864f0dc6285c15a8b251626181630289d285030a043478a2b14e60d0c130938494e7121423983ad249a1b8c32a42a586021adc926428188f61a3c57785e71356121433f8ad705021a0ca2b847308462c9453985fd0c0a2c044e982a50a464f8c5018a97159a0d9c7144aef93560a4c4908aee95e7108c8804aef88f612143479457132e10a42128b13126e17dc6ad94cf16022814566c48508e610a4013847b23b21c7c93a49ab932e1214211847b13562b34720868f28ad2b3621184251c6a1c0437f87030bd22c5c58f87a7081a2a4252bca5716352a1e503860313fd26ae4d5869b084610948808a7588aa43fa52bcb170f5a2a42521cb1b0c0e276a519c7af15d926ae14989211355285e5948b250f5a2a5a502cae916521eac59249cd8e3e2cb43d38b2492a3120c4a849c5926e26f22fdc2330bf5270e9d38a8293471c0c18a83190e02428a4cbc99708b2268a4d5c48508e6098c9ec4997932e44824d3d1eb24d1268e211910a934348042bd499f8dd217924cbc423017e442c21295f089931324042855f2dfd083612b90e283f707ec106802e93134ef47c949819e963cdc0bd8f9c92eb2f041b2837d177525b65c69631172125ae043855b2cbd258e2df895da83204d24a8c02b02da0e740b9494d832a250e0e5941692831f749c1493b8ff221bc2174927809a0bbc13381a31301246ea7b865e9213052c28681a52699228e3c1855f0f161dfc296889faa82512a442c78f279920969e392408fbb0b6406b94c48e3b0714a9746cba0ee16dc8384699a0fe16e483c46879aaa2734830463ba99e27f433f428d851a117c31d828d099e01340218049006200442f087331766116437e8e7b1d4a3bd40c28c2e8c770a343ee80430bc2117c22c8ef2851b0a343ee80430bc21934320863b2c26446231dc4d71de6115c8b944d788ba114477e428d809a010c2f0864d0c820a3426b905f1d4a584c22b905c89af0a3402680430c9a190426b961308a2117475344d7809a40fa226c45d1d510f2e451857a8643227c6f4428d802618ec00c864d009a1ba42f087dd0796146c270848d0d961b0c26f828d0426010c10580490022176432085d1089a22143438bb3087a2094a49941d264e0c1448483210d321c72190c91b0c1e249c2c98d691a0214fc1908b7700e6135a493c6991a89246e62e859318891a6613583ad0d320312484d42322fd113662c844d127614fc5d9932d04d624243038d6519f234b46a18b7106421ea42c9811300e6506a484cc5d18aa311421f859328622b14a3243cb851a084c105864d0c9e1ba4320891b110a240c49384f912760f2c2b789089277352c3038c46924f34ec3038c4287970f2c621856f07962e2461c80e503ca2d1a1e5c6071aca33e4696832105361ea41bc83cb13420b8248dc043009200442f087330ba2246c6f4887323fe13dc5d9845d0dfa39fc78481851079246e0218049006200442f08e371c723e140c28bb30dfa45fc49394c50e96246a493c011002a149c275847d0891246e2a68f850e664614485c5b7262d2426135854903ce5ca2343c7030032004c2ec863b0c9a1a1c2469413120f1574a6249058abe53123eec6410c9a082c3ee8c59110a1c0c3a885d91c3e0e849279344910b136425d84bf29b11f763a8875d0426010c1058019002600542ec85e10c76193432786e90c82174437f83ad06020c141a292ad298a0e842a1848d1ada149c2fb875d075a0c144488769176612fc48187dd21fa43dc4428c6708a245aa3eec9050c0e33e41bc87dc920b30f41bc8c38920730a43038caa91731bfc2a04885a1fa43dc633916290b343f412a90ec909b07942a24827995a32c43d28c9e903f34bc69187a51a65168e1228c3c87ff0fd4646428d84161764320828d0b461eec3db83ff104e4cba1ffc5a300861784326862b25660ffc33cd67d2e710ffe326828d0e3e1c0410585d90c761ba432083fe8b470a3438f87010416176431d864d0dd219043cb830b07ff0ffca62428d8e3e010c00c8013002217642f0863b0c9a1ba4315828d098e1e443c396f3091a207c2d1967d1c6e1124b74428d8c76193410585d90dd2190433c8c590f6e0eb4181828c8cf31c0400c80130d7e1a1c411848c87ff1c7c33c83ff15ee1e6c413c7b318b119e602680490032004c41288270ebe1d743db8c590cf212342b181b3124a5ca2413c71f103e0c4418185f7075a3162412c0130022130c22484e526e1207e9fc801900261c043ca882327e5) (ReplayFast.packedGroup 6 0x2a5a50bc9970852108c21387b10f4e285c375851b18222ba4380871f01420e8250bc2b705022d543ba8bff142e305615b8175090600ac60a81711442263a60ac423220605ec8454bff884640ea5aac2b702ea39b250bcabf01ce29724e6c175090611cc21180190056304457687010e3e306c05089670dd61bb42c28109156e29542b7839b81ce418215bc2810846265c50b82b7085217943748c1c856f2d5450b839b132e00b400c821b056e1ec42148425126e30545b442b796aa00b400c821d0436285c1cd89cd17fe0a044cb8483183e16041da8aed18360adca06826c983f285c60f4c138f5a265a606c42908464ac25aac997142e0a045ff839b185e1eb250bc281005a006450b95e30b0f10a42118586942f265c609839b047a285c5aa8c0c98272734241847323a6304a577c02d00322bbc10e4c2f932e0ecc37692731821307e4cb8c1d8f5a0e6a60dc7b1164930562fe8ae09823304457c87a715d930463d887a91669303e59687a915d12da656e87b116091e963d28aa287372ffc0168b6900320e6caa980b3151a2734140848308e6108c8838c11043a0ed46078a9b182749ec372858298230ecc1d78a9f0c5e27b21cdc0b316d22a34140842318222a7c883862f13da0e6c54d8c0f0402182c4de4c0f951a10a40168019084a086c49b8c0e873730445b489cd090611cc01680190b061b941cd927b043530465b480b315122a5c0598a8d005a00646088a9b1666578a608c0b3132e1e94551818d181f17f45484b69939a0a042148423133e0a04211848308e610a49108582939b2ffc0598281084600b400c89cd16d22a7c3ba83b3076a08749228a9696d32da44cb80b314662a6a5b4c423050210a42c389970502108cb8280b3005a00645469553047a17fc4e249cd96d22732600c43f16252da64cb82810846441c39c9102939b2ffc1408997084600b400c8c0116d21dd41d983b5043a1ba492289cd0ed52da66008b69132d30066008c0d850210a42118587181700b400c8a2b043610a42128937180f2cbc58d4c05805a006458c8a2b043930065ff82810eea0ecc1da802d00321b8410e84291e712ffe0598281132e256c5ff8c0112ee25943d787a912f625fc370871f0ed53006059895b1802265a5ffc0b312b6265c5ff897718031ec44b24bff8166256c5f78281132e10a421386ff12ca1ea44b9897f01421d543544bef890611cc2c44bbb8f4a2c925dac4830dca5c925bcc997003200ac08081090a7e28125a2c3db2bed26c600c802103d601ea302c47300322ed215cc10f02790636214842516f102ce21184250c0a2eec0c680b305720a041364605885210940c680b305722dc42fb828113622c4c05f921d16a6181458086e3112126c615c9544816706341408429084610945a280b3220e0b145b886a7017217dc4d8916117de3db24d8c9b10c0e27fa059c18d05022ffc21184251406300405d80b298033d6cb7790ee97ff06341408473084600640f48a03012e45847b6914117df096c89a4b45831a0a042148423084a24dcb5f82bf24e248741ef8b45017e53943538bcd96ba28b25e0cb010c5e2ca2356c429084600b400c85e505e208520c6c997090611cc21180190056109420681e903c607ac0b686ad07460eac0808589031a1a1c05c8bbb81622eca0c6c48312e625944bd818d0f4225fa356c281084611cc00c809717761ab44a58bb9ae4e441a356c4730032025c015848302da108c5dc86878d0e1ab25ddc01900560bbc0804bb988e600642418429084600b42c2858924420e9c10e4a5794ae2ee457c879f15e92ee63d287ab167123fe4cc896514d223fc4944bb583d2025a5c6c6eb0a352e1e21484250ce2473a5bdcad714ed2d665ac8b390f522bd23d6c7ad16d32cc43d88af49343153c4d04b5da19e3f5a5a3d67d1c6d28ce3d58a888f5b1eb45194b45804211ec3e2c1e301490a0614087c5168a2d1c5ae86490c822dec3048b6896f710a40168019084a2c5c49b821896f319bc2f94b71860a486a4e2c429084a27145484b698c8202844cb8429084a2bf438185f30bee19bc9ba830506222c3420c87a715192d765a38b450f8a265c214842516ba2da42f9866f16e22de43058b090f3e2c325bcca57132d2dce306860f16092dc65a2842508520a043e28b4716ba2da42f9868d0ce2108c3228b711462281c14a913908aa44ea5b8c60f16b92da65b4899696bb2d1c5a287c5132e2d745b4cb1716361eac5704b5d885210945ae85f296cb10a42128afd126e272a5aec429084a24dc33789d713b61e7c4ef4b47885210945a3893714ca2d725b1ca9f15461e845444b5d94562d6e00c802d04352d663d787a315f12d1e5a2802d00322d1c5a8c6490c822ccc10c4b478f8a265c58d8b47163e1e845704b478f8a2c6c5a2848508e62d1c548818f012a19725a3c9970f5e2b825a2c99716421f141408429084a2c4c2fb830d060a0c445398b45152e10649ba8a048f8b1f145a38b510c062c92590c48508f6515c59046058c0a2c925a8ca73067e2a5a5a3c7c5132e2d445158b47270a2d4c580864f16af2ca45aac7af15d12d4e30089d296a31f145a2cb4516492d1e1a18a72968b265c3d88ae8967b1c0438f896685cb0c7c1724b2f8bfe2c22593c5ff2e612c1e2ff8a8c955717fc5554af3a4262b360f483be94af)))) (q (q (ReplayFast.packedGroup 6 0x2cf45e486e916d210b455387b1156d0aa61548aed031a0c9e3018ae085f31ba459e42a981420aa43d687b1167a1bac3748c128553265c3dc894f064e0cac18f89d7166229544c38a7706d60be443188830402082450382a91609261e3808429084e1cac9248b790de6304a4a7c9970f72307c17c91d108020d8c1e383c5131a28d44c38a1507061cac1ae894e931b265c3dc8c1f05f210041e28b7b183a239c45991d1156a3114994898d15de077c2a34c458b1e11642e04b7b86c62dea621cb73185f06345944c1f90ca4a2c60e818d162e1094303845108b211744eb82c3228a02fc76e4c1d932e1ee426a8c1b8c06063458d4beb81421ef45f58a1c982b081432d4c13956e30462168b04981f10b44964c0b88523582602c6ed0d992ffe37f963897fb1c7c370932497772a343d48b0c95d32eec5744beb8dc22cf25e4c6eb16792f062148425004e17ca5c5c6e91ab92d5e59686631625276e2c7859316aa2b2a36ac6d516ad26de4db89da96132c24524837d1519009e2428019004e008423d802b084a533ca4f867e937f37444df947c940708245014b798852109c169964693db27b41be89e496c7438c13c8fda8bf710a421285fa96b30c1ca524b57864a523ca8e4b55884e1094093853686630cc41948a9a966f1b6c3688a54966b45e422a918296532c9c5b28609162d2c6654d8a770e2f1c5c1e2836b06992bbe50e8427084a049ca9a8536943b28744b28a9e8bfb25942fe8b3895b31214239842908461b8c1028bc894072f045014abf8b2a2b624dec37d06d628e24dbc9b706fa26f233bc5570ced2a5e1ef8abe9507109c5f542b38566388a411c701104523f625088fc94ff124cb7a4a7387022ff22a8c5550aa1299e3d08b8a94cb130c86b4a5789764852502c4bf2de527de24888da935f0ab4b63426b8dc209aa4b9c4c31b712596399809492330b4cb4d48ff86c658ca41dd5c529d51bde23a950a8cef1b0c5334605807256822c5c477277515462489536875312d42a8438b88b25662162c41d2ac90ade3778676854f10a421289368457180c4e741e1856e2a9a04aca1d03c2025454b8a17151a02cc115842d150508ae50b8a8d0dca49ec073c60d137902560f085fd0906109c23d8425012a0c4c18583df07ba0f6455f840515f229fc4d685af0dce14dc52e8ad906e25b8a04ac22b03c20cfc20c80190056039c15383a929fa162c1d481e1176a285c2fe80b3012a289a15dc1ab0b110a9e0f482a6856b108c21386e50a350a9e0f0822b054e28ac1df42a784622bba073c1e1180a08ac0f0833f0832120c23983a929fa16245bc8bb5067e02cc4488a730dc625cc0738b012e06175483d422b8bfa0b14596840703c224640f08425058a121423d822b054e1a0c532802d056a0064af1422b980a07864cb81e10f562874544899703c21eac241802b0c0a05d452b8a0507be02540f181eb13ee26640b6892907160aec53482cd0e2e0f3c71f88ff10aa163c37b955d280a19d4570822b144518160f4896484630f641998391083107862fe8a1d15362cd41ef81e1066608c4a7e84190c0a0e944bb802b09060e440b88a7708e6078c5768589134a15c40ac82ef08dd08c650e8a9b132e0b1450241e194aa287454d81e1071226ba0f0ca1d153629540f0883b127208c406f89af83d225da41dca1d03d62a6a15dc3df135d078650e8a9b0bfa2cd41ef8483005620ec51782bb127207840f389a502da25dc71f89af14ed0aee2fe8b35084a0aec0878113134a350456942bb943a2a6c52a81e9057625da2fec9970eee17f452b4abf890a120c18a83d92e4517f64cb85fd16521e8457445fd942e302c50b89970f422b744cb87a10bfa2afc08b8aa6957f10b405945fd8eee17f44cb4ab3957610b45844a1d982628745598a1716512ace50e8c0a94a3272c519c60715f9289e586842d157d287660989970f5e2d645ab8a1d144e2b7450bca171631289e4e3818d0c022b8250ec9970f5e02cca7b927b15ba1b942168aa6942f19142c349f1884610945d949cd93f610b44f8499d944e10b450e4993933a10b44c9460b949604ea15bc42d15b90a0621184270de6146a073cab301ce2942059c99701660adc14085fd96b22d8a140c60b056e17f40598281132e00b400c87df23a6161c10d47df981e2a5a1cdc39b01ba3dec0bc8f4687374164814817d1e650ade2fe8a2b0bfa0adc0ba801900560e6c2c5c7df02110e6e05989cd0b1628f454f85fd056e05d414089970852108c2138bef2e0a0eec92486e5150615cc1cd49cd8bfa1b843d2c2a51679162e2fe82b702ea0a04241847308460064015860b0f4a14fc2c58109139a0adc0ba80190c1600ac2fe87a50a7e042452c8abb01ce2ffa3d2c7a5056e05d43058019005604045f782810846273688389970e720adc1c1842320c230547a747a5856e05d430580190056040449e8a5901be2ffa305ca2b0bfb265c2fe87ad0bfa0adc30589cd132d182e2fe8b370c161e9450b82d30dda2cf2305cc130bfb02cc4cb8a9b146602cc54d8b3716aa2cf43748a8d0c1617f44e247a5856e05d400c802b0f4a306a59bc0b3132e304459b4a3394662a7a3d2c0b3132e0b4c3768b3d0f4a0b4c3768b3d1821306e084850d056e05d400c802b02121bac0598281132e1dac38f8c110f4b1e945444b558142) (q (ReplayFast.packedGroup 6 0x76c0ba80710f3a1214241847b2a82228c1e187850a6e1cc4193835307c243dca7282b30716094c09d8a191522198c551413b850204ec4d4837d13150a0649e837d122d04ee194810f02762024928882110ce070ca6b8400844303e437f843f143a10943858429084e2bc4366871313e20064010812703ca01ec0ed80710f3a00ac09585390502166c35682210b0d1ab64c989c314e20bea2cdc2b3040a2acc4e18b0906fa10b45204281884a03e409381db03ca0084015812b0a7210fc50e89f1003201ec05892bd00e21e742428473041208044c989c305f61974538964104b62732093c43f13e203e437f8485090611cc2148019084e00842cd82d30dce1b342c4882d02aa01ec356873107c61b441409541024e150a368c43f13e2109407c859b105a1bfc3738429084e0b4c366848509061ab439883e3003200840aa807b08e6162405892bd05de5504104820129a61974b2096dd04b6252c0c4817d08a2430a356c43f143a27c400c8021084a055403d80f90b36121423987bd15b21954b2082011405166e4f88155087e28744f880f90dfe10a400c8427004211ec015842502022fbc15a807b06862bc438585430d9a07b44518b54887f03e42118019005610940f581e90b361f2420886ad02022ecc0f480f9176a120c01581e302da11cc2c489b101622b64492843e8d5b102420881e303d207ac07c833f0dfe0064010802b084a0b4c37382f7020614e409596e92a8226c22cdc483005607a40f1816d03d603e44b285fd135228ac57a897b090611cc2c480f908520064213802b020229645da859b157649249488a7a8b3703e437086e31565088607c862b084a5ba4038879d08e60a9c102820900f22b64a3387bd031e0e2c159822116722c6c54f893d0cc629c451a89af1351088611083f914ba293448b866314e228444d7898a87f31b6c17287e30e85088651e891f0db60c8c110874285670fe454f82b314790fe61fc8a5906f2282a1fcc38113d906363d48a2681f310a4211832b073a2e2c198832b01f211ec1e296d5181a06321e2c4252a35063600c802b0f9e07ac0f4818c873b0aa4592433181f2265c198832b01f217f43748c0a86bb09e401d936686632ba4596432b885210945b98b2716522d9449b860913ad0c9e1938af9157e26b2193c3271332164c4ca43278b2e166c56142fb981e248a17cc42515e103e607c82a901f22c92154c429084a183c30182a913a50ace16d838713d90aa649b8b12831b040408f854882c310443ea411f89060aca07cc0a101f21f044b28c43031a0be458d8603166103f614b83f9239103e64a8898d01f20df41b580fd14aa261c53b40fd931a254407c837d06d60e0415480a10f5a265c3dc8429084a03f44de89e5129e284414c89b7126e0e7207ec8630e022de4395820f13d103e64c680a112a21eb407e811f01f2058452242b38dde5c920b0c1612a3903e64a8898d01fa03e408f832b01421eb460e88e711660acc4a9857108b2170a159c0a112a21eb44c680fd023e0cac60e816191c22644172411f81421eb452a831f05f6500c1fe89a5078e0acc51840f9931a03f405089510f5a03e452a831f023e29dc0b0952885f7219452982e482c30f943958951079205844d2411f863e0f14a9440f9931a03f459b80a112a21eb41958709023e263407e8b37014225443d687010852108c21388e111d226444418ac910c61bbc92486cd0e261d142b482e50a3628e407c83c50662245a08fc98d01fa2cdc05089510f5a265c3dc8429084e047c21682fb0dea07846088ce5249215b460e95050de10bee4a8898d01fa047c05087ad05f623d4529928b064e502ca8e81e512710c9e5228a550656307217dc0a112a21eb44c680fd023e063419389970f722cdc3a382fb0c560d7452a839d8c0629321aec4730906160c172899111c21094228845d22ce3bf4a8e854914ee01e41ce86ac864f15b41938aec823f2adc0c68603155d03f64c680a112a21eb4154811f01fa1b5c0f086d3156e0cac368870911be23a45178ac90e2e1bc4395835c8da73044369832b0e12237c47088e9145e220c564871723c61bc4389835d87320d74a0189928de3298c2168a6c8daf265c3808429084e1bcc07f92490d9a0a0438987850f0215a436b832b1ae11b5e07f82810ad21bcc149802d003229dc58283c50dae1d1447b8ac9066224e44ee83af2aa6281c9548297146103f608f898d014225443d689970f72120c23985890de22bb44bb898714ee30445828571078a2adc36b82fb01fa23dc49c8ac906630cc41fe46f1823e218a21fc95f085a25a208fc98d014225443d689970f721c042418473031a2de438987830e561bc42c4843f023d03f607e8280887f255c21f8a6892af1b441958c1d11c2220c3a2857112ae10fe1e2928c823f2bb44bb8a770ae20f1408f893906620ff44308a2f1631047e58b8427004211ec212811f15a610fc8cf81df0b2a2692378c0a112a21eb44cb870116f21e043c186f1131a0aa450a8a9b01ee4ea410483af13ae0a6c5034a9b8526109c21282090a8e275c29b8299051228c250ac70116f21c4c05087ad06561b4438488e111061d0c3158c0c931b02844a887ad132e1ee460d8b3085530aa44a8ca9b031a180c548494f8e562b5ca8882b312a108ee11d814290c7183c61747ad8f5a) (ReplayFast.packedGroup 6 0xaf400c89cb04ae08044fd4097805602cc01080f9024e04e401386970b0e10a421286910be6108c88389cf15fa18bc10089fe803300ac05980210f86121424187c917d6028437f86e712ce1cc401386970b0e1a743488473084600642ff865f07320e5c04b8bb913f503e6010802b01661f2401386970b0e047c09c837d01f104e6010802b0166009c34b85870f8610a421286910be6301a093c021004e00ac05986970b0e10a421286910be629242ff8a4c81f3008401580b30f92009c34b8587023e0c7c07c411f960e271207cc021005602cc01386910582008401580b30f922fac2148425004e1a442f986970b0e088457089c526220b92013c02708aa00ac4d5402d805a183c3038b16805b08ac4eb4027884600ac880402188e611ec26c80f9005602cc0398139004e0e74385896700421e1454b87d0804310a421280f900e611cc23d84d9027200ac059839d0e16259c09d85f3023e108c5d98019004207840938783005a150c03d8b55014a09345e6402d805a008403c823a83c303e4039847308f6136409c802b01660e743858967027610942118bb3003200840f0814300f60ab495441e188e611ec26c842508462ecc00c8021045e495a09cc02b0846109471884551c6d01ce38288b8804f009c4b382810dd20caa013c427005602cc21493b308e611ec26c80f90906108c00c8021084a1ac438f8bb30bca009c5e080730a8601ec08f8127135e0ab409c412796ae28b208fc02b0846109459a4073884a108c5d9807900e503e601584250846047c71880f908e610a400c802108f60aa426c8bb3164a0554372807b12ce24dc0938b13244217fc580411f884611cc23d811f09b210940aa8bb2823f11cc211847b084a136408f8bb2831b548c31c411f88aa047a093c02b01661214239874b0cb6081432a411f8032008403d847308f6136407c802b0166121421484231c6e047c2898967024e48843a58c14824f108c239847b09b200ac71b80f9023e144c4b38019004201ec09d85fb024e2c0429c8be0827700ac09d80b2823f108c239847b09b200ac71b8019004201ec11e80f9090a417c0c680b1017a02a47c2913b1ffa00e408f8655230252c411387eb23061fdc8f6826f054e1a0a08fc02b0166047c56c81e90fa9063601580b30846109c375851b0e9a259a09dc781004d049e6008ace81f32c84015c02b0275038615695b280e72c045a98b12805701cc0158a1d08e610a42128223024e4acc2f98a4301c2271c3038ae081c308940c68073090a120c01580f917d6028437f81e10dca259c398828901c20e64088428983c208940c680ff01c300b4111801901c2086a0c6c0a101f21bfc0f086e512ce1c4c0c6807300562fac5da895b12fe14e406d832912c2044c2c98520844b088c0c6812d00e6120c2398019004210940ba85710b1201ec26b41e180e6049c039802b143a120c239858301c210a421286910be60782111c07301c2120c2398429084a24dc111858303c3078411280e100e62acc093842508ba1144555856d017e3bf2112c0e1155e10b457e42238852109449b818d00e600ac07c8beb01c214e4228822104462c6c5488ae110f62b2a111c451031a01cc01580e1165e17fc56e8a8d10f62b1a110cb0d0bfe2c7a0c6c0730056287407c80e1085210941e286910be6063429f892d0bfe24c20c6c45d031a10a42128073005628741e286910be61a7407c8beb01c2120c23d8a2705f601e451b853d045e16a44ce84511e063bfc3318401064d0636214842500e600ac50e83c50d2217cc07c818d0a7e243c3038930831b10a42128073005628741e286910be60384528842d0c1a2702070c07300562874214842308f603e4093870b2daa1792015c02b12ca04ec3e480f8805701cc0708b31005604ee039847308f61364093402b976200aa070c70701f102561178682805701cc2418473003200ac0f581e90b06040c04a841112ca2aec49e897b15ea03842b79040812b01cc09d80f903d2120c01581e302da317c00c81eb02061efc0888095090600ac0b684730b062aec4bd8a7b15ea26a49488a58827701cc2fe847308f603e409387c909b104e62d782890a6d01ce03980f881cf10a4211899e80e709ac110818d132e1f7c0c6899706620be437f8429084e02848e98a170eaa04ec29f8539056a036c0398b0d0c1a277a039c6f901ce29a45448ac31252271c16683d100e60ca4089813910122454111822514462e1c57040e797761ea4073418d831a1f0c239847b09b10cc60c6847308f60cc43e184d886630cc44cb86a90fbe474c50b8b5b06621dd400c802b2af20442200c9db15c10cc60c6847308f60cc434b84d886630cc40c6802d003211ec5a893f685f30b54392828085670c2418a841885031bfc370896684431b843db87a4831b109407c86e1031a2bc459e418d884a5ba417c80f9090a0064010847b0162055403d91d3054e0d0c33f80f90dc21bfc4b38733084a493495e838b0e9e4ecc01d96dd2c82096c6f6413b83c206344e1412781f210fc50e89f10032008409381e500f60a9c05e86ff090a120c2398429084e11ec2128af10e161b34110813b2a82082410087850cba1f4439886a107c21a2209dc221087e28744f880b1084a4af407c86ff0e1610a42138af10d9a0064010812703ca01ec1a182a7047a))) (q (ReplayFast.packedGroup 6 0x4dfa51ec53b24a928e62a685b7288121a680a88691f8128d6876914f29964542519d11909ee40fa190c4f706410bfe0d584c314ca07bc17f42cf839e0b3a518c17f145f528ca144a2daabe0c6a513c1892795288e7918f871f1e3d1c7c4854f0376167a166c4c303de25cc3458b15059a20ea50ec4ad0b722614a344a1b88b23e0a50cc5b50a9a4a949f64a17895212b48064a15808a13fca5343f18fba0fc2508d36f298114b60e7852c87e312740cb83f09417099c9c04a078ca6280e26d8d7893ff195c1a593da93fb137c28d430f9ca60c3ca398dea87e3156c1f849fb937e05ca4f8c0bd176527b638f930e880310044c280052665148602480832d025a3c03b852093d3127493649e583023d2a3a6d30f0e99277e04c80c493b7020c06249c188aa27024ebd2bd1f09274e06e817d2059273e01c95c68ecf127432a87670b05273604480c493971434ad3881702961d749e044fb89f64b824e4c26712be00a47a249c7838e07b228cc1d5116913ee26d851889e713cc27d86ae8d5b1be435641a7834e43ca4e2c5b71f49270e01982889383115c73f43af83760eba4dfcad7279926f62288ffc936f05fc81649afa58611544d749b19d9e117488049af88a244024d6c26705de4a8a4d5c4551353115c76749a5876a567a4cec27b048208149fd499981a2033c2b34997810e033c01747e18fc21a0a172c4db05ca1dba4caca370fa517362e691cc920f00bc28bc4e901b113262cd84c9120d14160d2814b00a2125c28b850524ee2ffc96785fd28f526364c68e9e91eb052c47a49939d460624755498da8563b4249cc087019e0a4c490805104be0bbc49c959d0bb6503a4c5ceb302fe3a024c3c17f1d6525fe12c8ec692cb2594763497b8c460e824bbc4e70a6d25a62e88f4492cf0134ae4496584aa3b224b0c14b2a41244e0c4817f1225257e17781a31a29256e0a7958f2b4e069413581ec92af14447b5893d147e0824369495386a61cc236cc259011e1fc48ff87f3150a1b643f1495189fe10d24a7c18921b9252e0a788f4927b14440a78104927354fc28c9420926305d40c4817f1bfa42249ae86cc8f731ee4991492d97a22ef2494c25521dd248e12a90f4923f02a47f94919828e54823dcc7b926f5245e05490029227426ca9090dc921f1da40d7826705de0efc1e083d906c123de13396029107099c441477fa63a1e343bf46f7893a1a2c37b457982ea068c2bc873d21f123d628895748db31b64abe48e985521bec8f048e18ea60f02461c04d2af122e60ca835502dd22ce00a948891571884aad48a389324a7a441c68b287d05de3b4817690f70fac1424863a136412c76d8d7b2279056e0ad93c490b71ec467347bb81921eea407c5d1147d2026a1d93e08fc71d04b358dde88831fac263805d0fee21dc04f93c504de06d4341844125751f7e0c28eac8f9316e489f47c18a9a16d48d593ec8453061c3a0854d04511efe31283a08f7705e420047b98ebe1a923d6c6f9185909960d382648803017420047a5902e0ec4ad3475983424dca3aad58127910c9e26383268e9b35e408247478e82573442d46f9898e1be214ac29519811d16133931a8e871c0406795bf15ae4924a1084e12bf91c261f593cc8df3157c313847a8def187c99d46f38a6e150a378c75d2e0e50da374c6210a7d1b9e3b18c6e8dc7137418d46d98ba230c2296c52d2a71135e06793b709ad1b5e2639459247d1b4e00a93ce8da3131c26d86ad898e515c8fb847a8d531e1c46697130abe15749c64681844e183461f465f951e4f5231dd3dd011d098e3478262881f097c207426384c61d4c9fd41fb8f021f4200cc01903f5137600c84dc89930064264462f803232da2fec0191af9049600c81248bf700644074129803204a22f9c0192df1046600c811881f7006407d459b803247ea2c3c01926f915c600c89188adf00649fa456b80324e7202fc01900bd14fe00c935a87f700641fd453d8032244a290c01915f5136e00c941289af00649d0448d803247ca242c01914c1120e00c91d488f7006424644738032471a017c019005d10feaf388c318d510a62ab8559298a4ff2213c0412c09109606a94c488470d2c9bc440191564d021fcd4ff0dee1d341e8c3a10b090f1693284d2875f4c1c973439d8e5e0d7a1ccc54d0b6a15e21cbc7030d010cc60bc8e1686570f7c3dd93f8864f1e1c31d42fb891611dc3ac42f987ea0a8a10fc189043d0b9635a8566859b1d2c99e42c18a9203a42a342bd8cf6327215ac1910db10aa611989fc854f4b1c8004289837612dc0bf937e85031bcc929423b810e159494b422b89ca139c9b88f2a81d31bbc07442259392536c9ff8cb5160614ecb6f4037806e10ba111c6152761088636c92ef0aca2e0a0f0c459221504ee00c93b927ea263a09cc01911765b9c3cb41278652136c50d411f8dc6143c51f40f9a89a27f462c40e78072037404840b380fa15aca244097891e4aca016cdf10fa900ae1d78110804f0df41fc402181523f9a00cc02b0166008401386910582108c010802b0166009c34b80190852109434885f3005a08f45948205150e488460680e70f3a2c6c58b8a4d155e0c941c389be803310a42128021005602cc01386910be61a5c2c380190c1a28ca00cc021004e00ac05986970b0e108c883869d0d2203e409380970bfe) (q (ReplayFast.packedGroup 6 0x59c916810d14b6249416785df0986187c347945705262484b4e8a9b082e224458496272d7e14d40e793cd104616aa54dc0bd04c24ddc54d410d82ce296c16785df015a043492993a905ee221c0f64a5b8d1e0b3c52d826105262484261861f28ae082455d82eb160d043605e826126ee1a3c261810d04fe101c9e68ad715370dbc09ec45f153504360b382cf14b624942ef80bd015a130c30f868f28ae0a4c490826126ee48b457a8abf11222c240fc820b2c4e5afc08693cd27f25c8455286c302324bfc5d48b41027a2f0a584c2610d1e2c145674b07a70e25cc9cb9254960b1934146927509b6009410a4acf959e2be664c8b9b1fa22e3a567d02721f92afe49285d1052624841b790f7157e092c0fc820b2c4e4e1c4b7812908912afe49282c704de2afc57c8acf27d92bd616784c30c3e1a3ca2b829312425a74582874b298a2c1c1259627270e2bd2583c28d04c2085400f80250c5e13942244b05882e1a3c149892110752be6776905b1efe479c8554a5b8986187c347945705262484130804d0e1209fc9e6878f14b51c26026829312422b740808973027d0b3e0b384c30c3e1a3ca2b829312420984990865708f248bc3848af903660134a668b0515ba1aac167831a960b09fc0ea96e095fb091cb1382cf827e0b3a57cc70902ce1a3c1308657264211e4261861f28ae2be45748b05124a2bf2582c29312420134a668add0d562b640e792d495f31c241308af8960314d40e785aa95ff2f8c5df87b1179d2be6a0786fc8e13059c34782610cae48bc26187090366249457f8af9078609fc20393cd06de2ff45cb8b9f17c62ea45ec8bbf064b0c9407e4aff924a06cc57ec11113362bee1258ae095f31a3c13086570986187ca2b829312425a74a0782172c4e2bd6261861f0d1e515c15693cd0e3e4fe43ab89ed8d9a14cc22447098d1e098432b84c3009a1c2457a827f15d24f340f2821d292a1e244f64af58e120984a66804d264211e434784c30c3e515c149892115ba4e1c355831b027e2bc60ed931495df35446a687a71a451c26130868f0cae130c4a08ae90e112bb60c08f5495d31a3c13f93cd0f122c72384c4c304c25334026868f264211e430f94570526248456e8ad90d561c22570cb892b2a2f8a496d0f721fa16e44964941809a54ec4a04add809a007401480cd2c4e0854175831b04fa4b5a56cc04d0d560c6c9c3852f027e04aa4a0c04d1a2a503c084853b0891059e261861f0d1e0a4c490969d02ce161c2b088ef0846177c3a1801d0df923feae78f3f030e3eaa3a1c1cb0986515cadf8ad72e25108e30f868f28ae098432b8acb15a6108c47f934e8b6714ac2d94387958604745398ce906da34220b3c0870986187c347945705262484130969d0e860e1c5698941002a007401480d32c4e08649af85df0fba104c9a482c70c5e059c0b18ad882cf130c3a1838715a60a4c490861f0d1e515c4a080d32c4e098400a802926be104c16380872d3a08642ef93490c5e1f74aee801d03da059c56cc7310cf64852551c45f15452b4e130868f06062aec4cd89fb8412195a4a0c1110986187c347945726ee5a7421185df2bba4d244a081db13f653c24a0c4c30c3e1a3ca2b9377128227ee36192ff0a91108e130842303b627fa1c3c4c30c3e1a3ca2b829312425a744428acb0bbe4d244fd84c3052624845658885010e187c3479457070e223e125938709050e1e30f969d05262484261868f28ae2b2c2ef93490ba2221444780bd0e8602b4130937715a6130c14989211596021cb4e861f0d1e515c2ef93490c5e221444780bd04c2076c0f481732b7a0e0422f8f1687032b641c08cf506f2349a1c0c3870702338a56ccc7319460df46444ad3a1ee12a40ba81db03d22afc0b995bd058e43f413785b909a62b3e44588890fda1fdc5ee800100aa022c73c4acb910a187c347945704c2195c1a5821711fe27ee13f81c913f523feb13886b0e39221630f868f28ae098400a802901a6035c10a821d298a092cb13827d1109223e05e8743010e02b4261861f0d1e515c149892104c24ddcb4e84230ba2177c9a4862f1282534c0b8816d15ae0d5c0da94cf0d0a498c13784132b7a223c1bf88ff15963c5c56785b90b6a116c8c64acfa24616ec8418fb1158a464a565cbd3070e2e92447d0f721fa12a42dc8abf111e517a55fcff71fe63eec5628f208e87130c30f868f28ae0a4c49082612d3a033c0c88abf084609fc0e485df0e864f32563c2610cae108c4cd824b269d108e211865695771a3c13f8aba95870fbcb61811c957f033c02682931242098455a8109020214ec224801f00da589c10a4abba79a0f7c16347098986187c3479457156e09fc3844ab7a6da4e1c92a4ab5819e021c17a82eb26924edc9bc93870ad6195a543ca87211d2ace22f8ec6955f1d9432e472f8e5e0d6a555c45d22052a9e22c8eca9547116477c4a9f95ae4c241ad4a9b88b23ba254bc1d50f2216b2544ca8918752a461f593f8951f4d249b84a8da03626148dd4a87950e3f6a544cc4b0f463132543c985223513ee24c84fb0ca929ee0d18afe94ef01ac9a54a6d88be3b42534c41703d9298e2d3844e94c3149c29782cc94bb061cb074a598302261252ac45d1df9294e11e807494a3117c7664a4d818e00ba524d2c71f25291628e925494874ef48004a418016) (ReplayFast.packedGroup 6 0x3de08682cd01de130c30f94570e86050417580f101ee4e1c261861f28ae03141eacac72655050608682cd0986187c026814b15960f5451b814129150f56086804d059a03bc0c8922d07aa052c3a18ab501e62afa565c30503e2025410d4abf8986187ca2b810d018a07a4042806b265600bcb43867b159607d455f4acb80d60d1c563d31527492afe3e98abf21e6438c890882704aa3d7a55fc13d157e0d9c673836d86da341a55fcc7719060d946464ab5829615222d3d36d0896169ca6742cd861a0b321bcd4cf050e1a121b3c37906ce337253cc4c30cf60fec26f844e87b70f6c879474383b603ba283d66d19fe0d9468d43db8e8643da166c30104a25a0a0a0ca37292250e2077c4c30c3e515cb4e82cd05a60bd40a083e70a0e034407786cd0f1e1a141ed81ec94b743bc0be8189216d141e166861f0a0e01940268a33abfe07dc100802f08f21962283c1410c3e130c1f39531021a03120a0c2cd0986187ca2b8a33028257fa27dc23521e5050617582d3270e01340fb95410402050432c8479019a049498a43d58986187ca2b969d0932203427d86550a0e0fec1ea868494670b3417582d3021a03144eec4c30c3e515c44780cd06364e942f88682911f021402686ab153a2b6204acb59012a0942166c10d2d3a223c18582cc911f0434261861f28ae05344ee8b59111e43cc026969d0c565a2c0a5960b038234540828235003a00a40689439245a08740df81dd0ca61bac26d86cc93bb01344e2414d809a0534124824f02ce0c6c16c91f882cf01940b3414d809a552c10d802903e204040a69388911f0434b4e862b2cfa223c166c9dd028e345406882cc93f71024ab683df27990b360a382cd0209279687e888503b90b3630f84c307ce0c0c1899457059a144c366882d0f1e55b434249dd86060c440268251138b56ec10d43e787d60f9c342488f8c5659f4261861f28ae0134447821d128b00a40f88a78911f18acb3e84c30c3e515c026814b2c163454082922d003a00a406680d1043655040df82cf859e07b2211c88521f90b3e2619439059d06fea2b81bf082a2c5404ad1dd01290b3e315967d0986187ca2b810d2d3a03140f180a303a64f341fd87d5059e5c443a18423110b22145768faa910b06240be90da8e871f5487e84238b7217ba1fdc6eb24bd0b3e3ea902721fa07764ba8bab17462eb46428ba082cf03342978141023604aa086c4c30d1e09840ee810d02ce2aec57489fa821b077408684c30c3e1a3ca2b8293124209849bb969d02220b3c0d9808707f617442ef820924a64d24163862f0faa14d4912867b18b10fee130868f0696108a167c10d21e6148c0ee811104c24ddc34784c3059e17442ef82092bba494c16383fb17be25bc33d8a690a6a48943268a0287f707743479377021a098405682cf0412177c92982c705ee174487985230222130c30f945705262484b4e87430c9a0fec6bc896f09b50feeaa387d3110e25149a483fa8e871f5481385359f4a46d483b8ac52309148e2918f9d030e3cda291c189030641ba167c11104c2195c563899b124a2bea0b3c1dd0986187c3479457052624841308add02960bac9c38167059e1a3c130820903b6130c30f9457052624840f48535058d0b3e14989210986187c347945705d64e1c0a5826115ba013499084790d562bc418d416785262484261861f0d1e515c0ee82eb270e052c1308add009a0434879969d156a040ca1c823502ce25bc2b5416785262484261861f0d1e515c175938704c22b74026932108f2059c0174235abda27947ce41dd821a43cc261861f0d1e515c149892104c25a740ee827f080e4f341f5878915ae1e3c1b781e5046a06cc4428acb0bbe56fa11ac04d046a195c2e392a283bb02f4130810d0986187c3479457052624849bb969d059e148c2e885df03ba06cc043888526924dc43178743104706cc87981e903b656fc1c095bd06ff0ab41bf917d22fe16dc8c2437fae3e2b1436541dd8ba243cc149892104c24ddc34784c306fe208c43581dd1389208e130868f2952223c4118924938b09844358b05082e0dba447c2610d1e52a457c922d104722140b6437fa1e6078c1b7886b245a56f41c0837f03960ab48808a332631148e1678261015a043487984c30c3e1a3ca2b82931242195c1a58423042e21ac0d9962706de105c29193cd16024fe2167c2610986187c34794570e120a4c4908add03d2076c0f288230496589c9c39314855b3e744e28f9e848f4d240b641dd857e0dba0b3c1f715c10436261861f0d1e515c149892104c2059c16785df021a06cc02681dd01e203fc0ff820913ba0bac55d93870ad65c6c552925b0e961c7c51594cf063614bc2a241dd82ce04340d9804d059e130c30f868f28ae0a4c49081dd04fe4f340f2878f046b53140f3c0d10a02041a0eec167021a06cc02684c30c3e1a3ca2b82931242098456e8247082607740f39387262a09f411a424784c20a4c49084c30c3e1a3ca2b8167021a06cc56e804d059e5a74411824b048e589c4479387027e2a940838afd055a296a54dc5012989296e30f868f28ae4f349fc878103b603a40954823809a0a4c49084c3058e08540ed81e5003e5844a1c83470a6b4c5413e410d8d1e130c52d810d04fe101c56993cd15ae2a6a086c16714b62494167868f021a08240889728821b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc088810d018a0384345806b0c5607b40e981d1038e073449283590032080c58c8a350f2e223c3589334946b2a34b1a488f8cde2e1200cc0850c960064187c5170b35080e5cd8b8f173232145c841d7821a0314070806b09862bd408680c501c21a2c07784c30272078c5749230827302140f681d303a2028c0e3892506b2053486e90fd2e1e58d45ce8bbd02720a5c3258b9481c30434062916f00d60214077969d0986187c32a865708ea038416981110032080410181d703664cac069816301ae4e9417686cd0e6219ec8e641d78222075c8138925038e436411881ec840704443ea87cb03d20a040f18ad717b615120ebd0fd11fe2b82070c65704a6187c32a8499021a0314035808501de130c101830f02ea06cc0f481db265609bc0eb823d08e603840b183d5244a19ecaac883f12ea2ad458082ad011e1fcc55682f910b728d489d483f8bde5c3c3d5874286d733f442d8cf083af130c035932b050a187c32a847501de06cc41f84990c5622cc0b994f115ae1b0c358867f03ae146c1b5924d063a0f5469e86830dbe223c54e8d6b0f5234c254ecb6f057230924bad70f1a9d223e447970f1a460cbc6a8488f86fa34cc6918c1907ae3482341ccff181233b468083d719e10f5655195e523090dae1a3931529d10c3e101861f0caa11d408680c501de0c3c0f1921d246222ccab6816d067e2494570430f821a03140f681d3038e24941ac830f2e1e2f3a187c9751751080e30f865508ea0434062806b01de130c2348203036607a40ed932b0faa56f407088b302e5080e30f810d018a11a432b806b010a130c187847316b2080c16c8acb037e28dc3ea430f821a03bc06286570c3e195424c825322de01ac315830f03c6105491888b30cf22b1a187c61f021a03148b784c30c561f540f681b50146071c34185f1061e1c3c54e430facfa0c3c6d6414d92ea2e845d6836b174503be0a580ee81eb03140ef953081df03bc0a680f50c8e130c3458d7909b6021417a86c30d72028411d8649009a043406283d501fe58521eac27b21fa221458c894881eb03bc345814d05d60bd4026810d01ea03c407f96150207076c05084c3018a01ac8b783d481eb03bc0a6810d01ea223c17580a1098601945118f3127fa187c32e82f50d160134b4e8b1703da1064b4a8102963f33247258cca963b20dc62b8c48962f0bac05084c300ca288c47d82f5009a5a7430f8b1306b21cc4081c6cd01a2140408148fb819e23ea589c4c30cde42b2447c0f5111e053250ec4591fce44fc50e909a95e3116487748f3a1ee43f487984591fe62874853488f840257fa07ac10d018a45bc0358085029a0bac07780a1009a2bc407a86ab11e6223a578c10d01de0534578916f009a040c9a380cd24ba25cc66a4af180d602143458a2b0032271607a854887bb328c6398371190105361ee8af1029a0c4c02689c5028e582c0868065267203bc34584c303d2076c85686710cde0fb41ce922f06be16bc358927b2c2a333c5898b17125a2c6449190f31637446415685b704aa4542491c5b90b763e9c4919156963321647b4492d946624b258bcc9108452c4e23989bb0847078489043dd809a27140a3960b0c3e07040778d150052087432592d3073a152c3248253020a13b4578823d029a0434054806526721a2c06d84c30c5642b492a86710cde147429c81dd07de0f742114b0d951a5c32211c071277a2c3427d97110952108c2dc859f09a6223455682a308b25b32586c833151a2dfc5d28b3f17961b74aaa4a8dae2e2fb45f44833a1da0a8c41a88330fda2a344f2c08f1f6228647d541dd93ca0fb40ea81dc95e357fc4e2414d938a187c08680f701de02840a695ff2a8203340a3806515e127164e280ef021a2c2626180c500d62bd2580c5b90b763c5c7d38ad122ad2bf6261866f2e5e113a57dc4c3018a2bd69958ae98ce25a1a531c4c30cde298a4e2c10d009a2ba492e89c495d32ba430f810d009a03dc077868b0142251410d921d018a2bb60509231050604fc0f64ae9821a2ba40e880c495d3046c30f810d009a03dc077868b01422afc9168ad3043a086c3258649243a1b5493d814b15bb144c08246d58142046c55f868b098618ac4f280c5010a074c09c81dd9466077427d85b92e2107760ee86d495a700a4a5f4abf809a021c06786ab2b9528ce69496c11aa61e8c6924a238e0a51e2496c38121f91b5649690f281ef130c8b789a281df03dc30f806501de013451980f700ca2afc92a8a2309be4ce429c80ef01e6043430f84c315a60f9c1428191060627eca2b830b01b65a749de8a610a261b343c7868507c209cc23986d515ba0d9c69786091a551b5663b8cad104e1b52511c0f700ca2afc077810d0c3e130c56983e7050a064418189fb028e0c2c0ba92a304a6019492a851d047a4ce4086969d0986187c9de8a610a9249ec59986b1153e2b7455a8a2322020ab451a808f0fe61fac55682f91519288e22c8a23011e1fcc55687c905f207823e4c7c921d92b7687990f721fa11642dc8c212ace429a546ca8d21a528ce0788a3295a70134261861f28ae03dc0328abf0492093c92a852f06364bdcb2b853904e52afeaff80f6956b2ad4b788d12956b2ad41be83711a092ad666b836b19c51d0e67e8d6706e2346207bc4c30c3e043407b83e72a6203120a0c357153d) (ReplayFast.packedGroup 6 0x3840ef805fa4620a0c0a2401981de130c00c805f0366021c0a081650c8e136c2e3830f0edd0596077805f0366021c0ed8019021a187c18b804300ca02a44478165049e0d2c4cd821d005205ca19acd0f1a460d9467843178986187ca2b814101de017c0ed81b3003204340628a7700d606fc141886b062e2d6466a816513fe0054a9d4165810e187c329816508e50c5e07084c30c3e515c043969d062e1bb4503934f2b7d0c5e07084c30c3e515cb4e88b32b7e1bac187c6e10a910506077805f0366021c00c969d0eae1d2c0a0804300ca4bdc216414183d21a2cae281db03660434b4e861f018a06fcade8e0501c318acb3d867880bf006407784c301c2017c34586490c8e474c0a08043049e266c10e802509b64c3c2a441418c8e1a2c08684c3018a4874042859b03da074c0e382e480bf038400c810d09860c5c187824f00be05044fd84188283010c077824f0492130c30f94570282249404392f706b105a689e81891ed9050602180ef049e266c0329339021a187c0b486590696534423c8141245e0dbc9de88f282d3495459980ef02d2048c139847282d32ccc32992550a3a130c30f80870b0e11cc96984db02d2152c987897921e643f487b8bbf0b3e2d045f18ba919a22f0a02fc06524aa130c856824f0c3e017c0df943c861f00640708317166603bc08684c30c3e18ac062925d16b24874035886b138e249418794b70cf2025419a836f21fa2efc5f187a72ae64fe45f349c7821a48744e3485b90b63dc24f2c03b262d25e65df8bb706ca2ea218bc0e100320434b4e84c30c3e1d5c3a5831700ca0924856925512f227945fe826b0d0a27540f649e58086019492a969d04e64bdc5304979849e130ca2b805f037e1b3429991dc862f0064261861f01c203bc086969d0c56031492e8b5900d621ac18b830f296e19e404a8335067620fe1b7813d827a43ca187c0850ca60c3c2394317862e071c16c816a81c3006426180e10d16192432382171af2136c00980250431038644780e0862f187ca2b87570e964d2454f95f281c3130c30f9457003203bc086969d018a06fc43580e1124a0c5c329821702222b82216ca6124a90c5e08680c50032130c30f831717fa09ac34280a303d90c5e04284c309b6187c969969d28ae06fc43580e1050255cc17242818c561d5c140967b23fa2032140c67903af1b340a6c4e509c21512070c1c721b205ac2b1872305b23014459401981de0434261862b0032019451180e10d1605340d981e903b6223c85692550ce219bc0eb92ab085a0a0493d85390d9e192c58c883f062e0e0241fd0dd2e1e1d0c15ccce3182e347c15c8b5e8e870a5c1fb8cc9065e332a325c57106fa5c3c5a48c7317ee0ae464a437d87020df45f98c8707ae324a2b8cc7b169a325c15c8bfa86fb0df463e8bf107ae31c2216c087008607dc2b8802f02c60fb2140c92d2e1e0a0458c831792462c6a140c281062e0df4647860919150c5e659860919510a0663c860918e905960b292d2829b0064077814d0502223c0328043040207dc9f39255024600ba140c0ef029a044418b82810a910c5e0a680e10142130c00c806514460c5c19a824906b31d0c0f6414d81c21a2c00c8065267203bc08684c30152192c492814d07de078c18b9213147649540918359085a11cc9558af911e510b6509897886b308f487e8b19085a2be42d7848908e50536077864b124a0064070868b0142130c0328a23111e093c12490ad0cde07b41ac8ab7029a075487e970f2c69192e00c80a901c21a2c05084c300ca288c99c80ef021a223c11e824f049242b4338866f0e86192c1f7927107b205bca0b93fd04a610b441f970f137e0ab442d8523240d26fe2dd85b908b2461a41fc83f28b6148c4df82a3155a223426984a9095a116480049bf88b23f9c8818f6d209612b4a61483fa1e6437487b82a309520f12216d0ed21fa0a8c47f8ba7106a1fb441f89e5011e10b47c7483fa30a51c47d2474383922ada325c04303ae4ff4b0e821c83af021c05084c300ca288c325847326e205a406983ed2a81038600c8065008603bc086861f0caa195c23c84751622038405489bf0366076c0b981d70366034c0b181e90986019451188b32a82495445a87430a722a7441f970e953b34d46788c2105722daa41fc5071a4230645b082b919cd1d0e3a185ef107e5c3c2838d308e8743f43a1860919ed05ce26186ab02e62b5c54f868506ae0a1a4dfc6570032019402181d7003202a432b804300ca187c32a8b1108ea11e4077810d02822a7418bc88f0031050626180651446010c30f94d3062e22ccaa083e7028205ba18bc4c302da05c435589d5137d06fe26183e72a61038600c804300ca187c32a8b1108ea130c51180ef037e06cc0f481db0faa1f44088878915ae1e04a78871d01c106fe32b80190086019430f8655162211d423c80ef062e10240eb81e300ca130c0df888f153b11cc546c12324a9223e0328dcc837f534c0b681bf11650c5e077831702221f52443cbbf17120a645cf43178032596c054804300ca187c32a8b1108ea130c511888f0fa207b43c481d9110e0c5c55b4a3595ae4c24916488f8986019451194d30fa21e2456b9541116605c20ebc20100f50386aa088b28033043406280e10d1601ac26181d704062bd400c42038666078cab692308033)) (q (ReplayFast.packedGroup 6 0x6413484a101064dc49b98193073a06840f485e100be044409e405f92e6047402486410d16187c00c82690942020c9b8937303260e740f281a1014e07a405b85df0bc2130c09e82f7060e0c0c02f82871176062c344413d870e04f2024c61f003209a4250808326e24dcc05b811d034203dc31585e10cf20794261865b09b6531427284e1009204442a240498c3e006413484a101064dc49b980b709860124315811d0bc219e407b865b09b6531427486ab09c213940f28545146e08540b2c01f0891047600c84a101064dc4024826926e6130c30f88fd2642196426d868b02e64c3c6bc8317043a07c490f8193290a0b9207ac0650a92495426f92fe80bf15ac28b9370807f1be4a62401980be055407a805f00ca010c00c85df0bc21744b4e89af24aa149c97f803f14c2585201fc62b2cfa5cdc01f8b471ca637ec6eb410d8286042626180651446010c03d925503f204a4aa040f580be006408680f500be010c00c85df0bc25a7408e868b0c8a190c32081e9021228ec9de816519322be41ee84fb137e22120b2caf121e5047607a84c300be0194511861f168a07ac0f481671a2a57fc16c954081eb03d402f8019021b0824aff40f580be010c00c85df021a5a7430f862b01ea047434586430c8204240c78165070e2b5c1ce835f25a61c4c4dd8b1913c6009e4f580271411063ea7b95fe82cb2c4c49693bd2e1d047607a811d00be006408684c3028e06440b2818f0c9a2c1493a94f709b62b9458c8a00831f130c02f80430032177c30f8a35070e01949de961528720f6a0b2c05f028e130c0328a23003218ac0b2874b031e5ccca62418f8086079a0b2c05f028e03d426180651446010c00c93fb0fa21f545888781298a0344a1c810681eb017c07a80188273177cb4e84c30c3e1ab424482812989047602f80190bbe047434586450c86190428f924d02ce130c0328a230142147c6c8831b2d3a0d64345862b028e07045899371073a42b433881dc823b006402f862b01ea364428f811d05aa59f41b790f2823b059c26180651446187c18d83e7028e07b2084c4c300ca288c04392f706b103d610295fe80bf00642ef810d2d3a187c08e80a10c8603d407b83590366249402f92530d16063cb4e85df0c8602841ac86410c8a03140f1806b0b3613241428afd245a2be487e970f2e19017e07a8019023a190c2ef810d00be0bdc0ff8213060e0314042806b120e166a02fc0f500320474320868b021a130c062805f027103d6086811d0d1603d400c864503d2487408440fb82da03ea084c0c503d6080c0b68d1481eb043408e8b0901e903ee02681091a2a25cc90f8215003e28f207ac019023a190c34580a1021a0314042806b0b3603d40148165145603ec4e24165821a006408e80a10c8603142cd80f52d3a177c8b78359073a1904322868b02da4974a7b86d515d903d6062916f00d60214026856b2e36345407a8944823b05940f4811c850314c42d541fd8a6604aa0c5c4450a8d058e5518534823b0594261861f28ae00642ef810d2d3a0314042806b26560a0407081b3269218bc08e856b02c61f74398867b2d0d047600c810d018a0214261969d0c3e515c14080e10bbe05940d993490c5e0d640df81e503b6062c2f085d103fa0e0408e816315ae2a7cade97130d86208c15b864b12462c6208ecac3023a29cc6984281821a0314035808502ca006414080f10ad50a0630f84c3021a03140b28191146a062c026966f010a079400c8281070e07f2140c04d0986187ca2b85df2d3a193431786d109b6266454d810683fb00642f0813c831705940f481652d3a00642ef84c30c3e515c31585e104a619e43288359146a06cc3278211041e07f4102810d018a076c0f2808500d64cac2cd84c9005e09bc4cc80f30e521f440c58ab505020a0c1fa8d3d1a6630641eb8d3085070a048908f170a0e168a140d0e3160243b20c5d70f153905b600a9532812b497419d809482cb10b400c85df021a0314042806b059e03840b2816d02220bdcaee856b060e048c06c84e30a8905b6167810d003210b406280e102ca249430f84c3146a0214a2b85df2d3a05b40f5818b0c9a18bc368826b09b60a04172418b8986187ca2b85df29522be40c590fd1122409a0c5c1e324620a0c03584c3117e2c5487b852f089e19ec0c5416d859e043400c842d018a03840b2861f098628d42f0883e82cb0214261861f28ae177cb4e9349038e436431794d302da2b5c0b280150052161c0889253244a1f341878b19172d161e10a8343067648943e6830f163225b487e42cf8c3e043406281bf00d610b42619457009a5a2c4ee814b060e0bacb058101020a2b4c51a80d1042a0cec1b782cf21e510b630f84c32d3a00642ef94570ca218ac2f0867906b208440fe810d018a0214035802f151a0434062861f09860064328859b03fa0214108806b005e13a4b4e85df28ae18ac2f0867906b213242b38729299e06fc327820f040a27740a5875528720d1c20a83d5204e13ec22f8459131639ea1b8d0fd2e1e25d4b958d4c86b3021c547434b8a4643ca18bc973146d0c3e47f90fc82e719243238a03042d059654f872b06ae533c93141419a0e339c1b88d3081df0f9c9084019803203bc0aa805f8142043406280f503be45bc02f40ef8032055430f84c328ae006408680c501ea) (q (ReplayFast.packedGroup 6 0x5a84b4e84c30c3e177c448814d0ea60a3432083a72e42515c5a28095042a533c33f86cd06f20094115859b09c205142a2414d8032038401f80fb04ce4fec0a6916f0986101420581e3246219c49d2852f0265053607e80c4827b0cec0df40fd81f60064133803f2d42130c30f868f04c604f207dc03f01f6080c00c82672d42130c30f80fd0cb2197405087650ea6079c10c85670d7a1394aaf814d243e282c10b92b90766113c9b986712b1a031207ec01904ce00fc07d820301fa5a842f083d48433187c969859b13b5080e00c82672d3a187c043937101ee158c2b280e12692531455740fd81f60064133803f2d42130c30f80fd0cb219743b2875303ce080c9b8856709ca557c0a6921f042e4ae41d9844f26e619c406281df2461080e00980251376086492e93f883834da41bc40fd81f60064133803f2d42130c0f780fd0ea60a34320966f298a26749b884e509c21504a6f854281fb006413380fd05de068c1e040fd807e006413396a127f603ec13380fd03825a3406241c1898601acb4394930ce2048c99581658ad60f0207ec013004a246c48e40fb816e5a74261861f0d1e515c1498921007e4c842ef835918fe006413182672d4203ec07e817502ca1a1413f836103820edc17782028383187c34784c304ce5a849908c7f02ea0594342827f2d3a515c14989210bbe0d6413194c515ca4dc42748aef05d2063a0b2c26727f2263c4e88aba81fb00fc00c82672d424ddc1ea80fb0d1e2bfc14989210986187c3479457007e4c8400c8263298a03ec572937103ca053207dc4c30c3e1a3ca2b8293124200fc9908c7f051a006413194c504ce5a8451594f7042a149c0b2403f8032099c261861f01f61d4c32686470ebe00fc1d39721042e533c342833b0556094201fc01901f61d94261861f0c8e515c3a9969d0ebe07049fc830b0d9a0f9c4c782670c9a079c01f8499094211d407e852704ba05bc0c783d517c61ec45df425d83ca151a103d17d0b6e45fa07ec4c30032099c07d875f03824fe41f486470eca187c1f383c3131e19340f3862b01fa0ecc5e78d231a1e308464f8cc502b209720fec98101ba574401d9071205a0a2483740fd86c60edc0f280fd1a8e348c64f8cf1064a331207ecca116da331c6a48d2519e60ca407e41e7945649ec10b41c1803203ec3b284c30c3e191ca2b87532d3a070407086cd0c9a099c0f381bf2572149c22441e781f6193400c84c30c3e191c505876528ae1d4cb4e80e10d9a149c1a041c18c3e03ec32384c30d0a533ca2b80190c9a1d4c3b2969d0526433413f8921270e27b418d418f831e260406e86cb20dd063e10185bb0b7211bc540869881f700fc23a84790032099cb4e84c30c3e03ec050868f0c86063c17882e703ce0e441d280f703fa19d433783df050204cc9c381f7040e070401741fd8c3e03ec3478019031e079c1c880f705ce0bc432180a1094211d4133969d098606fc398934f25721b3405081eb018a078c91881fd2749079e07d868b031e006417382f10c861a3c050803f04ce5a7426181e70e0219d4337898f077a0a04103925d04a204cc5eb819502450a0638084c3257248d4227852f0a4e0c6c3c786cc83cf006413380fb0d1e063c30f84c301420b9c0df86432572288c9a784a102060ef406281e7160d080ea308f5501ba40d20f3c3e32a61040e0f28102831f03ec321868f0d16028400c82670986187c10b818f067606fc4c78af2837f49745ac825123ba08bc344418f8032099c1e080fb0d1e190ca0784a115f5062e2dd9498823306fc2db85bb22a103ee01f847508f20064133969d0986187ca2b86570bbe03ec16982e703fe084c08c8391074a2d140f59387005e063c0c5972111221b0c15b85450383048c0f1816e837f455c2dc914e831f187ca2b94cf0e62109418d41198032099c32b80fb042607fc17382d30ba2130c30f9457007e12642508479031e04640c5c7810f1253149c3802f01aa139c51641198c3e006413384a1093200fc32b85d101f60b9c0ff82130316063c169969d131e28ac1de81950986515c08c81bf0189046623c93870f2e00bc3618123056e036408c8544831f1f44515816283170064133865701f6082417382d30986187ca2b8abb160d058e3e6816281f7006413380e10c3e03ec202840b0822062c4c78acc8317130ca2b94cf0986012207dc01904ce0f040ca83b901f6476c3e840fb92e6006413383c1032a0ee4250803f0cae177c2e884c30c3e515c24c898f0d0a0f840c580fb249a058e912816283174bfc361836081f70c7413383b907c2263c1e080e10cae17441b1814501f505ce6a88d4f0f46348a07dc1db02c603ec08d837e81f71a0c69e86df05c2210492880fa82cf10341dc83e50e56047209ed721055e1a1208ec40d1421046e22f85b92ca103ee610913316d5017ea3b8571194a0cbc6444049a70e4f0c18d403f8032068c00c847908ea00fc177826700be0efc1e083d900921a3c32187451e8a0d845ac833b03e2498a024c04900bf00641778267098619344a040498986187ca2b801905de099c6c083c10092025407d40498032099c17783c1077e0f64384403f85de013426180cf033657f49db86ab0242046c0f792d48033006405880190942020c9b8861f0c5604742f080b70cf203dc024855d007d012608e80490c82) (ReplayFast.packedGroup 6 0x44419c814728950b4e294812a859f05542a342cdae1e0fd40a08d31131e1e84699428588b24432140c28505022a2214dcf6f129e451a07acb0d01ea0a6c15b8221059a232479281bb1e910b360c4845923290ade7c1818922e50abe4598d1485370a6c22c834a855711648b9429ba2e641740c3915c850b329464487a319450a0e1418f931e6a05ec7a4428381ba40f2140d53d052905061fa814084c7010ca25807b06664ada12ed671070e00fa0ebc7010e52075a115c459227108668d28f9b22f62b14836420389ce009a0f0d0b302fa45720b2ce491c69040e22c915c81ef4b0c5d9403fadba4572013c1290a6d00665158891070d004e00c93bd0025006631597330986004c0328a2300325a74013803f0ec61d4495686cd00ca12740f4858509be112202fc1e90b1100fe00c849d0986004c0328a23004e5a740f494fe804f130c00980651446006401387632d3a1d4407b875d007e010c91b83a12c29009e013868b1075009e07b8013267200644b5849d0c3e009c32e865504a6122404280650986569c85692550b0619bc29c897d00be078486991bb203648f483b405f81063da2013c5df01ee017c01f801300325a74261862b01060194511804302aa0534b0a9439123a082410283a11632278c389802681ef004c26180651446006424e861f2d3a476496985590aae531432e896b02a611cc92a95a702450386a38808f02fa42fa02fc0130032127417f403f80321274261861f0d1e4c84a2b805e804b2d141bc4013803212740099321004a0c0c185831301ee09a44b5861f01c25a7401f86b50ec61954ad394ff01b2040a012c01301ee09a400c849d26421bdc30f88f712d618ac0b28301061a0284b3e8dad059a0a94128865521e6274c012857f15c10096134849d0049059600c801301ee25ac30f826901c21274990969d098600fc3b1850b0caa569ca7f8165270e031499581030ce2048c09941658e1a0bb437a403f81c21274990969d007d03de00c861f01c21274990969d0986196432e80a123b202144ed40e1862a0592009c5df0bc2006424e969d0c3e18ac009826904c219e407b803fa55a00962cd80c4802700fc0708019062a5a742ef830b255a597c01280130606017c484925d26bd038607081658986187c18c916f28ae518c347828681c3178400c862b0cf2017c2ef849d2d3a4ab49a2859b0352031202fc5df093a5a74261861f052631fc490875123b24ab4a6283a100464d5201fc0192ce606c46da85df2d3a06ac3b4849d0b124ab48b780c4803300fc9de8019007e0384021826729a23cc42618165049e017c20281be80bf006401f80e111064ce402f81d30845017e01f80e10032220c02f93390845017e01f801904ce038402184c300ca288c02f94d12d3a42b492a82030eca1d4c9d542038cae19bc519405f807e059412780430986019405480bd0032099c05880e129a23cc4441933900e20d8c3158a2b075a079ca1c83c1077205540df86cf135a05d40ca898f07c20f8c92a851d00be074c441842283a7062c0e0d11b0b6e446202fc2b900be43b40e08297169229c45fb41c199723324665831f065d017e15c81c107ee1d0c02f41c1943a3fac8a88f71213e413c25b88a682cb00fc0a9c043029b019492b40f5984e30943cf8c2281c300fc9de801901c2130c01f814d01ea130c05e80a9080a054c0508165049206fe0328a2300910596202804304ce57e40a1415384ce187c0e0865a8287130c0328a2312e6050c03d40f58032099c07096a1007e177c261814d249a019451180432672099cb4e81552c2a03d492a82ef03465a2447080e8829b010c1279283027b093c173840b02a60d1a09cd72d1a99038601f801901c2010c0328b110c9a11d42618a230c3e25cc02492550a4e53143c7895281c3038401f410d9a46327c14d8c4681c30c0c182804300ca2c4423c84c31446043201fc139007e0064133969d0c3e04f407086590cba02843b28753029a03dc366414d898614c42ae85ab25a616a400d8a6281c30064b46813d027200fc30f80e103a606fc07b814d0a3205920dfc4c30c3e515c0df41d3861206fe26480c4829b1574482413d8272128401f8475027a0534062416589864e1c29585ab14c616a20a6d31f0cea5baa09ec019027a04e425080e1007e492c23a82672d3a130c32b87650ea61b3429885ab03a6031209ec0190272038401f924b08ea130c09e87910f1a5314298955f0b56073c18d840b003200fc09c80e1027a1e44925878d298a14c4aaf84c308ea16ac0e7831b05ce50cc32682672bf504f632184750986187ca6797130d0a4c7c4ea4139803200fc261861f0d1e515c14989212d3a04f4131932118fe53142ef81390a62157435683e70b52008c00d84eb14f210340e796272bc104f600c803f0526248423a84c30c3e1a3ca2b82672d3a04f432b90cd0eca1d4c36685312abe16ac54b928e827b130c30f868f28ae099cb4e85df0c9a04f44a68a2106aa1f7209ed4c9081a11d42619457027a103426187910f1a0d8436683bd0a62076c2d5413d88ea11e426197130b5219fc0ed8123088a059207ec4c312e603ee0f78048807f0064b46803e812b20dc3d087ab18c100fe07e80fb0032099c01f96a10986187c07080950cba1d4c1d39721027a085a04ac01901fa038407d8267007e)))) (q (q (ReplayFast.packedGroup 6 0x4ce18a83f0825300fc24e82610cb6188c32b85df0bb2004c66694a905922a940668079244a43f407ad5a714d6160cab183a1070e0c2417b40798dfe28ac93d853f02da0e849aa403f807e0c5c01f8079019a04cc0f181e903d604e496180132aba0dc40798b0d0252080c1a5845505e203d209cc33f1122106435a86e506261bca099c013007e01e413086570bbe536444880d5857e316201fc079064a035403c8013007e1e64b7b879306220c0c35887290bf2493400984cd01e6255423d86511ab100fe03c813901aa09840628043002601e426680cd0dfe28ac96180f30266058c0aa818f03ea093c124927b0d6a1b9401f8543156a14dc18982cc831f0b940624163a58628ac328863d0bbe081401f924d04820c0c23d872f1569035603c80cd02c6031406a80130cae177c2f0818f0f324ca41f5879306260c0c361853704160bdc0a381ed01fe213201fc1dd007d082e1c3825d03bb1154879418f80f2035409cd22501e7445c22a912081ab195c2ef801329ee4934182830302ae035432b94f71456031402182630429035614882c680f30334009807909424dcc0588269016e333432d81e90326195cab185e10bbe0a2c1058019a9ee006487e90dd2e1e0a0203cc0cd00f203cc09c818f02ca09845b8801304a64ce406a955d07de07a40f5837102a608f419d90ad2396592436386b30caa152423a84ed0a3623ec09488851065063e09c821901e504e60798013019a01e41648657017a2dc499390ac81e70b6400980cd00f2035416494a901e6288c00e83150d72004caae81e303d253c47108129961a13ecb8885b9027103ce32b85d9059201e4066801301e648745528407025103ce06280790826101c9c38aa50cae177c2ec94a90026557406680f3042607fc92981eb132e0c7c9b290c481e701e400980cd01aa05b42038413154a195c2ef85d903c607a41238ad9124a48b456740d59456224435985df0cae0594130811d16e248742fa9491242901e6066801301aa0984145818f05a6054c124824f04020594009811d00864ce4032862b00f242b48e596490d8e1acc36086550f2611e423981bf2c2a146c0798d7506be0772169c0d50432063a166c6e324590aee397922d010e11ea08ec21902ca054c93d86b30239086602182050299063e16c80d482cf1e643c983030d6249320b2c4712dad04ce166811881ab004c16486570bb203540a9811da39642b206ac0c50cae177c2f080cd002602f406a927b04120f549129329070e5c3c2f740d58cae177c2ec8013058e507406a8303249a316206ac0130cae0b1ca8b80bd0bbe1784099820a819b047406682670cae17840b284551c19033613386570bb2033455c81ab12f65832066c11d2d1a099c32b85e10ba2059c06282bb080a07ac06a9541019a063c10c40cd819a257a0c7c2bb080a099cb46811d02ce031406a9541002620bc021865703f2137410485df1122178420280132aba195c0f483bf06c21b0c97f818e81ab0aec20582672d1a04740b380c5080a4b04009955d0cae177c44894d90bc21744a5482d303c607a4145923506360354a6992ff0432063e00990270506063c69b8455163e40548d98279229d0aee133968d023a195c2ef85e10ba2004c15d927b04120ee41e093b90346489410c42bb84ce5a3408e8167018a004c32b85df0bc2174415d8313060649341698219244a1e4c24086c30a6e4bfc42642d38346109a15dc2672d1a04740b380c50cae17842e880130f320aec9128155124e086610c84550a690aee133968d02ce031402186570bbe05549268285a9ea098e00f807a82cf099c0b1c6570bc227c2099d5b924990476b46811d04ce0b240f7411d84ce52a408e849d0575047613386570bbe176416480130266122c9b2811d02c6102c202938702ce0a120b1c11d02c5059e8e58ddb09050476099862304ce195c2ef9365091617642f082c90026103405e816702520474af0821305ce50741489387089e139c355413385a61014205938704ce0b2409981bf242a08cc131413382660312169c13302c7099c32b85d90592004c0b183110bea0b4c856925c87c30534062416384ce195c2ef85d90bc2174416480130f320b4c8e5927b04120f040d190ad02c50b4e0a980c48267099c32b85df0bc2103405e813302cf103432b8303249a0b4c163820902ce082a169c3030626103492c820ba44a0f52099c2670cb611e432b85d90592004c09482d32bc104a60fc824b2396589c105812902650b4e148941d00de485206ac0d5028a0b4a1eed56314690f6e23e96d887af02244c5438d8cfa264a110c2570719080e0c88220802b005410143b38e020fea0a7c14f12ad03a638280e8874f129c50b43a5893a1b9a09dc84302750e762ec88aa872f12d496443918952564a1bfc49d23b10d6603f843285c70c8c171434780c617ea1a0c07f10890cce0c48bc483b30c6418a8287072d049609281d8820f150c6f28977020d0cbe3fb8bdd1fb10c9605880f6863f0344280856b020d0c760c49316862f07a49b9430f82aa0e842a44285818a098e0f5826280274b0c4d7801305090bfe184831904a10bc6178910c852b54f414a8c3a850b0a1487f42f18b7616e48cf42ed94363e42078c0f103650ba602192b924ad0b96515815527150b867c885bb1f250b6613080c485ab) (q (ReplayFast.packedGroup 6 0x4642123c61504f212e461f82270c02199a10cc28b1989085e07688070af508563f987f1150a47fc31b421390aa1c5a108c28b18d1082e69f820390020d020eec03b04b2553ca58418f8ee648ac2f1843a8317095c3a084a482db051c4af416382264b720a0cb33075a0d148f04139a58603d2093ca150bba228a07bc88d01ee222207ac0f5223603d4093910508b602a476940f58282077409c818b052603d43bc81270f3a004c0cb80a710a2568c9dc8be7033e43cc1fa8d3304620f6420c8d01067a058c5bb80df1e6d058e8798183207d050607a8127031e05b420d81dd0272062c07a84b50ef200ec10580130f3a1274879825502c60fd403e908f0aa605f404887eb108e184c10193292aba2bdc0a0820f0ca9080e879908f02fa080a105c16d01ea049c3ce801304161e64a8b80a903a248c4a87420b81ea077409c81ab0ef22f9c06e916d207d07760ee80f5031e049a0eec139031603d4093816d03ba43cc12a94cb2231080e5f381e91a6507760ee910d015226a20eec7790f3a004c03584c503ba4d2ca8b91190b6e35420eec1c1223216dc847817f288240fc0d18bce83a705fc85a41c19b6e154c865418f814e3d7a0c5c0f5024e02b4871416da20203d60b681270f3a004c07a87992a2e02a40e8923108b605be22a8ecc82db049c3ce801301ea1e64a8b81d1246229d207ac1390b7203d20b2c4552271058e6668cb082b3530c82541398252004c093910908b602a476b4127824e04e208dc255023504e63ce8e09002d04a6009911e824f1e7408ec62b2cfa005a08dc80328e104361458b9e81ef234c425839681eb1de46a840f38b6e1cf418e40d18b76289a01fc10f024d006608f8890802f006400b937303525a34134803f101a52dc390930e807f005c01f80b107a900fe00b968d00324dcc0c984a1245e02dc009828b0352490c0d081e904d202c457b80e90dfe1b8408893630bc253dc01f80d101e60ffc87940f382360432068c295023626c201fc119066a437200bc019007e1d8c3a8849d002e0474021815501e60534b0a8ec5166615f427e86cd298a4d94167955b088609cc23d403f802e00fc9c78422807f006408e801701a2490c01f92c302aa0562068c019023a005c01f87652586055409c403f80862ccc0a680f2802f00fc4e58019007e1da43a8811d002e004c57b80d101ea01dc07495a503d2078c15992712a3e2cac1898043061e544cace40f5807e00643b187690ea2127408e8043002e004c07a81e916e20acc56a881d073a4ab41e840f5807e0344009801915ee03a6577881f0f621ea46b440d180321da40888b33023a006437f87630086004c1d6830504f6053440e84cd073a4ab41bf862f0c7e079a01fc11d0032004c01f81e903d6058c13580d101d24b0c3a695a515ee1b0439191cb01ee26fc6a686031a9503a60098af704d62cac13580132bfe133409482af140e0bac07a40d183d607a43b2875305de27244af81050bc2176406880e924cd058e01f81eb0032058c921826b258605620b1c03f003207ac08e876508160eb496181398a9227f416741298c9a136c93a403f803200fc094813882b32e342a4413980262bdc0e98aee82530064370811d0086004c599814d04f61334094876f0e46136c317865303cd04a600c8b3304ce074c086403f823a005c00c81290232004c57b8aef0dc21dbc391804300262ccc961814d04f6133401f862f04a6079a094c0170232004c00c8af702522bba099c451227504a600c8267023a010c1d68b3302aa0a1208ec0170189042e0ca961e81ab1b840f340cd832a05ba03cc41b1869005e066933f01aa006406687630ed2098403c8407023a49c42098217269e042c56a80172af1047603c80cd03d207ac762934480f300640668769093a09840098079023a1964310812923963562094c2c7042e4d3c78d88c31335047609985d9051a004c130807902520b1c125811c82671da43a8922f026621aa094c01304c2176414680790ed24d0c78d811d8ec61da40098af7104e2bbcb87811d2822266c2868bff121104761b5836706d9033696180cc81eb085c8e686ed2c59033606680d5817a0f52066c019019a03d4130826b0826103400982bf042e1bb4085922701a903d600c80cd04d61034ad2826100262bdc2ec85df24ea1c8c07a80f783c607a40b784fb175d03d6206924304d6569457b840d104e078c0f480bd02de046c6878c21179e05641b9892521ea24c47a040cd8026006457b826100f2033457b807903162bba066c1c115dd01e6599961b0759017e2dd85b9230d00fe86e885b08aa451c89c8f6f2996452200cc03f2dda00fc24e80cd003201e4159805f093a121c2ac8557298a195203cc019007e127413094a900bd006600c80f300f203dc00c80cd21fa00fc24e80c500ca03d410c81650caa288c3118621061d03d624e86572952196c2ec85df0c4603d203cc01900f203ca00cc0f7007e004c00c922512aa1c043c986c30d621b0429f84cd093a004c9128ccd2dee1954102821107c1006607b803f093a033400986ff00f21334145801925ca1bfc24e85d90bbe081431e92ad048211ea00cc01302ce127432b865b0bbe04e400c4079802603dc01f8079023a031203cc49d0592195ca54865b0bb2177c245862300f103de05e812901ed04e6311835b2ac6) (ReplayFast.packedGroup 6 0x355c44580390fda023c0ba8455029e40f2107c1f5258e11542da910e83eb096402284a9029a08f40fa84d3111622343f68aad011e0a8c0aa81fb993e2dac10282011a8e33c436e82e283eb16d4022814d258e0964124824f1c2207d498994970a2211c408f8a3f215a49ec0d3932683eb4b1c89492c71c2201140a6824f047a02a49638259034e07d4113912683eb019496382591f86407c9ea80390c2a1fcc7fc8a85155a1ccc9d682a30ba20fbc94f8273147d069e0aa8ec500ca4b1c2618a6524aa03f429384090f1209ac41d922304da1c8465883e70b2e2fe20b0c0331aad0186030802708be3b620abc8e504da327a030c061004d0446ae2816080c3018406c41058e82061c3e040d988aa2942030c0c500a24b148b784c500d653b4b43815708ea03640d3814b11ea14445378b03241a1f149958105041e239403040d9ad0e524c06c811082af02140288437086a178c0eb41118a5e53b4262916f02ae29dc11b8b1503ea1c3c51b8111274a20720fac7d5057a1f4a0abc1b3124a239494340d9a92614bc293968729da131420881f501b2071c53b95ab018e055ca7441f5a926149cb4394ed00d645bc04286ab2b3a09ac2fa41c187661f4a0d3c4c314be14440a5897308ee1524234870f0091009e013911c83432b4c52692d8804f009c0e0849b04ca069c87981a10352291c96585d10bb6083c10281f5048a3c3c6c78d8d07f106860138ecf0382069c13290f3093607ec0d09359148e17441078205048a44645c48c390e820deca9241fb8382097481f826521e6069c114911883eb30e45c4837b071254920f9c1d90d9a130c480878109b600943e841d7a2de53b40eb41c1a56a009c0f981f521e6095c0e08e7f1e0e06240fd808e8383009c0f981f503823e9406282451f3a43cca4996870a5e179c1318511029629bc2a485d10e0e55f445e861084c701ac26290f31f3a1d046d78dad04ae148c1368c29172e32bc119932b057a2c544ca41c184ba009c12281f303ea43cc12b883902922b441f787eb04de47a410e80c521e61314035923114ee4cac0da81c109f6432c5cb8b8902ba08041a48978843b05240fdc7f123fe1fcc542818c83eb3b3c02888f522320a440628f5f2926149ca76806b098a45bc042883902922b441f787eb04de47a49188a77036a048c017959d29ba09ac83b930b21a507ce0f980271d9d07ce22b910c82c3058441d418d8312098a0b0d4932976149c89b40ef831203ba084d57521e503bea63821e819b1d840b04061985231a414c8c8c804f02c40aa80450212143c2888ec5004e01940a680610d92092412785db03e64a7c238847908ea1124024959d0246031c13682f70439031e0e48351019901861488045004e05340328155021213fc2878061253e11c458890ad287208cc03284490a5e093c146912080c310f4762851109fe0114038842b086208241028c7714024bdc230826910fa2c0c47395d92a3a14e46564027852207ec94f847708f20424276851109fe143c022806105d2329c127818d03e6556c10e802705ee031c167406183f64a7c23b8479021213b428884ff0a1e01140fa86c903e6556c01382cf04da055476280c700f64e2c031806114560b9c1d183b10bf25b6c18d40c7a07e1c1c23b847908e249ec907824f00ee3d7c01c8411047a0d8c2f3802f018e03bc9ea882d0fe61fbc0ba8aad0fb64abc14e82a30c2203b407583c70652174ca8441f583f60974084826d02aa0a5494f847708f211c46288155052a02a476284ff0a1e0114100824903ea1f8401382cf24f61044704824f047a144481f836309fe143c276804500e24c7489b87d10f0a4924aa092c1077613740178175018e3d7c01c93d50fe61fbc55692af053a0a8c0758b6314e256ba14ac6fb126e47820fdc29102aa176c474810909fe01140fd8cab1402240c0fc80272e12326a0fdc10904ba09b40aa80450bb623a42e892c701521444762903f03f60a54309865f1ebd0a56102807b00c60a520fdc4cd2242382427f931d082244dc0fd418d8c1a17fc6148937195504260aa804504ba10d451f847108f20acc03292f7029a42b40f784491606149c0c688f5029e081408492df21e6076c3c78257057f327c5fc859719610636022843508e201942248527029a28fc8568b03047a07bc23c92f70ba211dc23a81550906042496f81230f1e0d5c342873104de1ccc148818d05390ace51f804502aa0acc2ed88f511d243cc12b81070412083c48142b3947e011421a847708f211c40aa80a9258e09742ed88e90a8600541a38291052b17443f0903f22323d7c0c2829483af131403594932d0e50e429d85c903ae0b0214ad11f0c2a4eb446088cb15b63e442f48b0f095d069e1298257034e291a146c1ef0d9a012458a828c852309647af428d8f0a1f4a00ac02900290a0627c88d884bb09748734263aafa1f8c2e8969084bb446c12e845f1da5097612e826322350976058911b22560114140825d029a093c7b18045029a08f403292c7044e384c70a912f224644b4142925514ca03f487b8527080a09aa142c1890db10a060548fde84e71f54238943884d744dc41d4269a5be019437792550476019429d812309065b7a131c4592209098611e814c84bb115488841d789b61f2c39381d708f5092e3f988d3155a1fac71d90010e2a))) (q (ReplayFast.packedGroup 6 0xc26013845921c50ba66fc81158a9a16d4077406188aa43748a3829b0e821f02013c027022a018488342d995ce550a030c027022a0c2403082cc857b45740c1905c83e326cc0a441d991a6091a030c0b1015207c4184811500c2009c0ec84551eb606ac021825921fe56440a6823d057a20d43f680e720750af60aa8ec500ca0a8c14e83ef16ba130c92a8a650a4e0ba20ecc1f106120454030802703b1084612c93d483b3595422a804303b23e3c6d282d91f05076648c96250ab606aca69965504b207649ea903a83b3115487f825900861fcc55681d916ba098414e41d9808607640a1d541028507c601381150612018412e80a908aa07c415e916104da2804032804300e205540a68b4b0422130c532925507ba149c641830f0736048c5cb802f03b607a40fb8bf9191a31dc1b28a70861f055476281a512b6078c17442bd9f063fec8ae82f1216507c68b080432caa065c2ad94d304da0af45fc81c903c6323410881d92a8230a414c8c6913aa0c1403181f11b223cc44cb956e84232d74108420b8aa606ec1054309804e045488042f1a9361fac71342eb88be3b52174c82d08960c2c2c583e685cb065c90b81ed15821b4a171c155032e485cad6882d2d7a1b4a16cc1fb0299045622c811485a32f3c5e3859317cd0af60da95ad057a263c6588597193d0af60da95ad242e065cb2a8087193e16542cb8c9b196200541f29329105a105407e4115a23a5434890811502af56a47ed411582ae018405881151ebd07ee12481970ab6534caa08b15039220b208ac043029a10f412c82d1022a327c10282bc822b15a42e188b1022a4a2c0fd42d1a8de13b42ea892e83f7096411e803b29621fcc556829d04e20a8c3ed8a85044e43cc1f985d5240a077430b84d50bd618420b0c4512011055e0138061008602c412e815502c2055c0d5876128d610440668bcf2e0e348c3e8882d0e1e0fac4eb944b04b207ea0b0c155016201c42b485c3116222bc525816113ae096401d94b10fe62a142ea8451240a24bc7218e4720ce186430b84f282c3036c0d295792b4e143409a8933002a15145b387b70b262dda030c02704ba01840b082d085a72ee493442d1a3020b44169421984f20862169c45f1ded0b468c0891708aa45dc8c485b5095202c47c584d32986222483196171aea42ea163d4f314e1058622c911d00c30584163802700c202c4166c45f1d950b1e22c8160857b17546a34161804e058488042038836080c9794161aa1a02c4030c02704ba018415e82cd058e0b3c254845522e63bbc2da8160859b0af4030802704ba0b1c16682cf88aa3e0a166c4a904b211548b985b50a9a4fb4a618d5701de222c82e803122ba1fb40a382ef2c16023c0bf90b2858f116415e42c188a2465215ec2bd00c2545215ec0272201018615e845900c10af60138f5b057a018412e80272206000e12c807d095216d42a693ed2986355c445800700061fb4aa1861329e6023c0bf80a9058241948b1891921790b06444884b00ca12a42618fd723be09bc3428777148a167215ed6ad004e3d6c12e8061004e0af422f8ef2857b12a42da8d5700663b2a14bc29706b10186030802704ba4404ad48f5f00ca0964a3887f3150a0af48da8e551ca61754ad881dd236625cc92a8733058d0af60e6814702130964a3887f3150a1754497957d09da04220e6c54d04b251c43f891ff0fd6106c0e68d9b207e09a60c28ac509ee4bea0e6c5d510d10686aa0814c80c3009c12e8061009a0b5c062804d010a56a48b784c500d63e148be8ef104b22b441378a7724624cac85a81b503a207340d041c18c5a20f2030c061089a417a030c0c52b5213147c28ef104b22b441378a772462590c85a4027838201840138455222507060e080b10382012c96281c100c2009c134825c83e7134446886ef09fe020c24d85db03e509a626884ed2cce099487c82691432061c22f8eae84d3117c78941c1a56a09a401380611cb609740e08fa927da22243fb85b501523ca40228155029a2dac15e90f914b23d446ba8f3b030e286427680e5147e082467842bd9f6a05545b58db300e20d8c208826b1a463ecc5388d3e83830af489241a782aa019492a8a65034e149c20a870f0a92070441d426b80ca4954532852704d50af62a685b50952134ca61888b11121fb442594f321f201c40aa82bd11ea421215ec4111a462dac5388135065216849288867280d09a60308027057a09a4160825c858f14bcb5942c1a1f212a4269888b0fda0b047d48f1304aa49a2160d0f929e63d9215ec02704ba12a41348061056723d47b291252986410a134c02700c209742da9124846f1f1c94f81d904d1018611b80b100c1000e001800710110a5e49f85991a7d08de030804b258a0184013823704b90a36abe82d10e8d08de13284a911a2174411b84d31116287c536957d04e7117c76442378b6a29b20fac4551491018612e802700c208dc0fa826388aa3d7211bc1f5015201c42548155046e134c44487f704c6095c4728f691e3a10446918b6b052e29c4a2f4263a58e3d8402284a909a62234556814d047a0a74151815501520fbc7b48d9d1e3a09e40fd8f670f821ccc41d4237a58e16d47b0422984b212a4269888b0fda023c6ab8039041e051c22a94f302fe4234a9090f0841f115481e41f584b212a40fa820f09a6) (q (ReplayFast.packedGroup 6 0x25742e0411d80820ce41a1882480f70bcc56e40178162009c961807b004e005c054811c802f02a4732801680f701ec01382cf02b20cd41678155002605a424e875d05a2272c53580a908b23e347c48f331e460e6c4da8f4682d30b3c00980a908b23e1c7c68f891e4616d410c4159804e18ac03d82cf2cfa055476282a702b212743ae89cb0de229ac05485d1062a13b427e850b26ca196c129892f227e412c7f3923d21350566167801302b23b0422c882b063a44fa0acc2cf00264374163882b02d244fc89e85b5179e05640548d7503b65b3461042c788b20b3a153c02700f60b3c0aa801300e20a9c1b184110ebe1f44994831701520a2c22c8b5d169e330c0ed8a7118050a9e013807b059e18acb3e81551d8a004c1638569093a1d744e586f114d602a42e8831509da13f428593650cb6094c497882b0736023c3f987eb0fda2ab43fb888b068a52e41a382a71c7a38ec85c85bf04f247d469f81b711620a7ca71805b079220a21a3cfd7011e1fac3fb87f311a609e469f94d70b2e181c3354345a00a4644832923d21790c563ae849d1d8a160c2a4847d0912155c38590ad0b9214fa163c02700f60b3c054807b00ca0554013801308b20c541a2835f058e40041a390f686bf0d7c629915e86bf0624b8542c782aa01c4163915f1ffe0d1e12a94d7047a37321a2c82b23224194727918a862b055403895ff1aea08f416c8a5b068a400418a90f6868b0b1c8af8fff062b0954a6b42c78b6a4fb45b58bcf111607a40ed87ed1a460b1c61042d99056401485e9191231642c4a1642cfa1c63d7c880815500260b3c24e875d05a2272c53590f30152274c01d825504ba0242167c01302ca10443af87d126520c5c0ba8195015200ec045825d950e1faa0f9d01921a246ccb0b91b882cb43cc0b2834b01520954009911f0086053411e94d71fb5059687982550076004caff80a91aea08f404687f30fd62ab40b28b630539059680c90d1236629648dc407b80f607cc22a911680f707cc013801310be01ec0b2815505a23b04167845522ea45cc727905c82cb11640f9407b88b2059422c82cf0026217c22a917522ba095403d905d057a00e49e585b522e612743ae8a6b216648f412e407b88aa38d48ba807b2166078404787eb130a09760548ffa83e7009c0f9918508a246720f9c155002607cc12e82d1893a540420881ab0ab24fc4b1b425d83e644048798f5f093a1d7453595a70026274c054825c83e707cc18a82d108221d7c3e89101257a0b440099329062e05d4054801304bb1144804825d232d0b46879892505b245fc05482d0862b004c18a8411032a1d7c3e89329062f099c1de431583e60b648804313a2762a647fe42d980260b6215cc34b057243ca16cc34b21e602a415cd2bd057211448a242b984aa1144804919520ce466c562860d29ad07ce0f9917f08a2465a0f9c1f30152004c76090f309f60ae4168d13b1f0a45c485a8ffd04aa100215cc4fb1fb64af412ed4270fd61fdc4c2909f21822a6486841f3832201ec38287011b5e3954b83875f21e606241688e5880f758240aa8d87019e0104b058087002607cc0f181c5265e0ce4960831b00f608b401741f39b0e033c0c8816b253a56ac39740cda7a2023a013c027019a07cc8a980b1057107ce066802704ba4ad40f9426ba2a611548a5425d84ba009c06681f322a645647bb892104d60ae622f8ee484d711548a590ed0b6a01c40aa80a92dbe3fbc1359055262614446ba949708e228fc852870f029e092410481bb037e076c0f482b907861f945a1426b8b6a12a4a6141f3a2a6075e22c91408223019492a40cd819a009c876825d0222012c87180b103ae4b141a241d7a1c62484135845f00961344041849b11a2143c0eb80b11d1a01fc2da854d05b207cc773426ba1c6069e22a90e08223009c08890df08ba3b1a088c0b1019b0c54135825d0626069c01390ed019a0c5c0668f730b6a15342088921018a04445718346864b117473b40cda8de0334184943900d6031218bc027062a09ac12e8313034e0c5c47a8325068b117c7704325a1da104449080c502220c9218bc02721da09ac0d3841104ba0c4c2548317018a56a418ed13d1c9e412a18bc4a90346052c0f696ad018a071c76d913d213600cc2da817f27950c561358313004e0c5a135c25d0626069c013892121da0c5418e8345258e02a47b98f1f0a9a16d403f8da3082209ac1a3cae72a863de21a2c315066b11647b6431d84ba009c87681a706260c5422a8f6e862b0c749638309019a51bc18a806528710c7618e892111ea0cd418f433d90a621c219ac41102aa3b1413590e5064b01f4254854d0b6a530c16c9056863f115425491471c9e413218ec921062a01f420895c504d611648a1913d0a9a16d416c431588aa08aa189c02721c50c26238847d2a01069e01390ed04ba0c2418981a721c64ad418a431788aa117c76e431588be3b6a189c1a7258e02a47b681a721ba3f9c178909b032e3db46fc80710ad243744318183250d069e8718921095243740d38f730a9a1d042da84d30f82222cb8a81870f6a3cbc2ba84ed208e117c73b41a7a1ba0ba489e845f1dc202a47f690dd05d20bc48508df908aa451c0328d7520a200e49ea88710fe6069c542915b275a17442ff8609253e28fc1c8847128722c8a187d56928e1) (ReplayFast.packedGroup 6 0x40e2058405063500160bf92d9000a2902059c05b0166005c070c455277a445a059c05b0012005c0598455277a51b415540b3802e016c0598455277a04a2059c0b3002e016c22a93bd05d902ce00b93bd0012005c0a381a3082207b40ea81b500b61154b4488ef015201ec07080b308b23fea059c259095a50bc5428455016605fc06640b384b211544b88bcf011e1fac059838b22f1038620895c50152131c3c382d106f1002600b805b020643f407096a900121154b03400988aa586422a8257050a0022070c103002e016c099812701c104ce22a961881c3016c00b810308aa03849de8f9a81c3040c02d801711de051c2c78071277a43f412b80e10fda222c22a80db2192015c8d2817d09a606944b18b40824f016c00b810308aa58642b48775031643f2081c05b002e040c22a81271cb604ca093c12700b6115400b81032d522624093805b08aa005c08196a901524ef408e851120160c5c8d1412780b6040c00b81271cb61154099c14700824ef4989852d292e393423884750e1e1e2c44f412780b611540818017024e04cc22a825700131d0405493bd023a369c79280091f31049e02d8455002e040c14280a9277a04747fa868122d5040e00b805b024e040a099d3bd1ef9040e22a93bd0205049e02d8455002e4ef409480170152016c4778455024e4ef4066814701b6163c03880571436389c0be87f30fda234c44584d30b7e22c4525813516820694251900b0266091c8d141278ad2128c02d8455002e23bc05493bd0266049c87c915d1efa3fd4854916b083650a42a787f5068104ce05484c70f0e0a9c163848b090e1eb40f188cc824f115475d8455024e04a622c9176824f11543a084591c5e3fec0049178819b116485940918baa0c8202dc0b121c6005c02d80cd25864ef44eb405b819a005c02d817501224cc42aa90f32d6a0c4a048c05b019a005c04891b5030a05fc17e4091863a10440ba8091039620b2048c0dd1d8226dc837405b819a005c02d9121258e02a4998849d0eba29ac2aa96b5034a43cc51482550aaa004c9de83a509fa0c5416780390eba5c1c12a80132d2e1fac3fb81330ece38249b2405ba242016c06680170ebe1044b8387d10f06024470481268123005c02d80cd082202a42c78155277a02444de90088123004c048836300e209e414582f28123090c8cd405b819a005c02d92c3277a43cc12a801301520b3c4e787eb0fee0ae4099405ba1e609540669391002e4ef406d80cd002602a40ee805b266e04ca02dd3bd0152163c01d815f01221fcc3f587f111a61fdc8ff812903720cd42a7805b0af658ec2bb85c1115a23e40b082791a7e299c2ff866a866b46541ae901480b702a49de81b9007602443f587f70fe62ab420d807d0a9e13d4277805b108d06e625c84b12011016e9de80a902c2187430d827906ba47d469f8e4700b601640dc86af29c61f62199c49726025232193c1cb02aa56aa0adc4b300ba051c0d181ed036a056c002937e863b13ec477834a862705f40c182fda1a623bc83b41dd862a23bc167416991de40fa099d183062645c2086c5d503b9033600b93bd019a04348a79145258e04ca086c0cd02d2005c9de81550152163c038831d021a0d8c1459121223e104417e431d9f3a4b1c4eb410da1e6095400b93bd01520c740869017233246c41ae92c72301043600b80a9277a43cc18e81550b1e043480a9009258e26f2086c255021a05d4047815983b21fca086c27902b2060c086415980e205640be83271532419c8608d7b23290c9e13c82550ff21ffc50f8aad288a0e0c14f431da33646cc963824388a2460a066c169002e0554054858f00e20a2c89080cd1ee245545b1824306c610441794243a1e6062412140cd802e02a4890816902aa163c03880cd06c61044145911f05fb2d8c179ccc519862d3c2e08329116e506c56482fc819b05a400b8f5f21e602a49de8e0f031203344e782f3223d090e8aa915321e6090c82782fb80724ba2121cdf9277a451420e80a91fd623bc84f854f15b60d02066c255277a02a417d8255277a02a42c78e5d237a39848cd901920ea23bc04780cd21a21fcc3f581b9036e153c55687f701de47b42e08271116220a41f9824305450c5e4078c3e82b32f3c0ac8b40862b43448608fcf06ba42d2066d19b019a406217dc08f05e71fac3fb87f3150a558480b8a9923310b3e83a90671f820d7482f4169802e02a426386d702d2448470487872232561c17d837882d3005c36b84c7277a02a40b491210f0e0b3c20895472cb61c2c3998e0905a20de4163832707ce22d40ba97130a964a7c4eb942b0fe247fc2bd84f722010b46243955112010b3e00b9121161605a406d8569036609b48798569002e0b3c8df8fa50eea0cca167c26d21e615a436b84c701521e1c16386270c4a0b3c23b8045086a4c749158dad2cfe0dda167c0a9098e1e1c1638487119a122c2b484a303c61eb2163c379004a0f9c41641cf839e1b5c26385a7162a1c3caa34169a07e15a400b93bd023a05a4106c1332289047602093bd02aa4c4c2889497087211dc08e811f064e49320b4c01729ce1b5c2638155015244843c381690822068c416968900f60754480837882d3005c89084a311de05542c7807109f643cc13682a702d208341c742a783b607a446684890f5905a65ca8b3b02b3))))) (q (q (q (ReplayFast.packedGroup 6 0x389a031c775056e018a040c459005501ee0c2873925c618143f8846d2bb500ae87180b10055016eaff95a7102e563c104820101a900ae0158157220100ae88e802b0012016c03d8f5f010206ac067910081034ef40ad8259010200e47fc846d0126081c901917c812711b410887f123fe039203dc05b001200ac9de80990f3a43cc1fa82570e7601ec6d68daf1f0a3cdc7cf80b301263d2c06481bb02f24e6440d8a852a91024e2ad819729a600243ce82e30392078c6468093034102ce3ba82ad1a9d01ee00490f30e760fd402d802b277a1e74071808100f603e2040c10d20bd01ee0c180b280b7002401581550f3a35d4aff805b034601ecb4480df1ebe08f404c8259044e020206fc1a302aa01ec020850d2c290206040808f28e2074c8be4081847a4ef403287f30fd62ab40f982a3053a130c92a8a6512e60fbc1378a230a4e14bc36689010d0a263c3c7871f19aa0eea02dcd7500121e74879873b01be205c515958e805744747af802b01c2002402d815500e2096409481ab01021ccc950847702be049c04c905f20ce0b3ca3884b30881057e12c8155039605a410887f3155a0b92040c259207e084401c80810fd63fe40f687f708da06d40e593c52b2d04a607080090252056e39c91188253096481f821100721fc47fc91ff220211b4072c269223100ae070800900b605543ce807121e60fd412b873b01c604a479b811d1e9605e42b4858f00c6056c0f4858116c23234690854901ca00ac673415b82f22efc5a08bcf03c62b542de8b81175222c40db82dd0c1504a600480e121e60fd412b873b0252274c04781358fe62a1455686390c1a0a8a094c00921e61cec02d879d01c20fd4071811d83960b8a071c7750696018a070c05b02aa0384a3f8f5f00b60384004911904b2068c4778739021a42d48b8854f02fe2e5c5f283ab02b50386477804100121e7487983f504ae1cec06f965924da569c40b847124961bb43b6871f1b5607543b880e9191a080416a40df801243cc1fa879d0eea13ec031405b80b64472040c08107562b545a58b9701be31da040cb75195e2f9406f83a319fd016e040805b02aa0024038911901c2038c399873b21e606acac584ed023a049c7a58f851f3e3e4420d803d0376017496d93c50c5a24ea093c7350e76096410880dd0fe62d045e78b97155a1ebc5df829f0546078c1c98275065a2e045db815f069904768388f3720be419c8168259083624bc02e862d25b5038e07181ab207e3d7c3ce825901ba2f3c5f28b97075626945df8a910f522f9a071d0f301c603e47a58f9f0f763e4207cd0f301c6026410889d304b9038e8388f3705e240b2070c05b223244047af8197019f09642ea830e8167065c3ce8bcf01662f943d787a1177e2f9c0f1898f2a3d02ce0cb879d016643ccb1293f917ce1ea45df81e3072a547a059c19707ea2efc0f195a52a3d020602d80090f3a02cc8d880090f3a0204059c04102aa4d82040c04100b605540048f9d22fa46548d7803b296201743f987eb10ba1fdc9a093c5219606d4b058081056a0b6c87983490441016e2b4809902aa002405980e30e72016c6db80cf01c2076c07c8091040e42d4a2e8c2081f341c479b902d20ce096420040cf81320a0c343805d03f9016e02d8195001202cc04c8155019d038e7d09181236e28e483940e18f3a038c8388f3720be1b2c2a689e4819f033c39c80e101c606147af40e38ad21e745a08be501f22f0c27b80e3040e45fc72b8f8481f32e3437595d681c315a48388f37039a417a067d641230102ce02d8569001202040aa81a300f615a43ce80b30ed61b044cf82ef055e49ec75f40b38346036c1b1815500e205b41778023002a033c059873916ea33fc09a83231016264416f40cf96822f945d48bc70db6058a059d6011f4102060d1815500f601043ce953f019e582c3b58a2502a21e5c040924d244902060f182310569016e2b480090f3a43cc3ba873d07ea020402d852300c5020687983f50e7a15a43ce8775046a018e6158be480b700240aa80412c16033c043879d1456016c0ff81f70b99016e017806300ee03e200bc279224d0026058805b002e038400b805b001218acb3e811d0932011421b85d7294e0554762931d0f061d2c3e587d10a72078c2d640098012016c00b8455277a4382004c05b002e002422a93bd2225002602d8017001211549de8f5c8013016c08e8009002e1154054807102aa4ef496381271b8a404c8058fbf050a50ac7fa80b30fd60c9c208901123d23f34040930b126a29c454a4127a77a115488b92c7277a115488784ad277a096422a8071050a049c01c81852856530c3f987eb0fde1fc45428aad11a647a495791ff026605840948b0b1bce02ca094c45502520c9c12390c682c3153c064930b0ff615ec07580ed08060c8c0afc85514965052099c4ed0ada4afc51f412984b211548b58e2b0e2a5112059d42b030a055476292c704b202a42638787161602cc208965b0e661d6c10a82d108ea5c4ca67878b039e4c32093d3bd041d047602d8455002e4ef487f845900b502ce58581b3124a4a1a004c05b002e002405996a9023a11549de9146823b02cc47a8009002e016c0938009002e016c05990dd08aa4ef408e8f6f2e024532093c455277a452a059c009002e016c22a93bd0455002600488f50165) (q (ReplayFast.packedGroup 6 0x3ef4a6185b51485024e001805b012609547608ff28167002480284ab08aa3fec8838259087e18540498fbd007250aca618ff90b6a4ef4125407780c6002403b8a75095a4ef481d8e4f220901de03b804100c60024001805b016629d2066d50329ad02ce9de8d752bfe08f476082d914b624a4a6b4077808201da049c4551ff64ef46ba90011f964fb440892f08083000c03180130012016c020910704b229d49de802b06be023c3f6888b27da4412020c0030012018c00984a300b6441c12c8a75005609b4020408d84b20564046402b882201942618a23008602845328111029a42b4a0f85270a5e5504337802a80ef1a84001404180ca130c5118147008202846ba814d277a2994088824f049242b4293852f01fa2c5403b408191ca383c7b240778ce219bc2618a2301420204289943900ee1b3401690f709b616d44fa40818a921f0c3858b930bca4a8c07881f7005e27bc4fa856d141101de2618a230a2650e4366802d0e4a136c1f689eb13ce076c1b4894880c71164004405f962a1f3a004c0b10011016e35380130d49002688080a91ebe002400980030d4a54549de81650086099c760814d049e092400980030d4a1d7c9de80a1207e44640c28ac5285617443f593fd0f722a1c06381be803351c43f98aad053a2d8c88f400980061a8400491010006028453280650986485435392550e0a149c337941f0a5e25cc58a8043029a550401590f300323d7a015d137005a1c2c366835307da076c1dd82010779006688e911904aa51c43f98a850baa55f2004cf5f22020b040048259223900260aa911d28e21fc48ff87f3150a0424902903f08da09a2001c0092672000a004c019000600249de80f480430fd408d401980064b0c00c81a7041a006600192c30006004c00480f50056006405484551fb2115405880211eba09e422a933113d243c41fa825502360a7ca28905c8043115405893311f3245ac8bc83f50042046a015c0090032000c054801308aa02c40158ffb1e4a402c808803b0b7612ac06893cb29863fd40bf8fbf12323f32015c0030026002407a80a900321154058802b1f320b8410c402b88aa00ac88784ad08aa16eca61903c805712b4015845511de443c22a8c6b111622243f687f723ea0004b4c80cc805711548bc91a3007616ec06893cb298645ac0bf906b1232431a010c27922290066a8a91008007000c9638009003200848a991590b76000c01580a91fde12b40588f772986018c82a873d12964372015c01904d6008600192c700120084001805f0032396c05880a9277a01dc0408fa91e5200ac7d684d3111622243da884b00b602c49de8fad01523ca4022814d049e019492a80fd0a3a149c19b81bb1ea2021c6ba8f3b14ba43e40638475046d02069de80770152020480e902109524fb42a694c311163f143da8579029d0206022814d047a4ef403b84ad09a62234556808121f2095417c408181620aca02dc05b1f6501de2dd85b92381017e00192c7016200240108019000602a422a8f97201e468425685bb1552530c44590690fda252ca7990f88043447400cc0b100064b1c0048021000602a400c805f277a046403187390e763fb47b990dd1296414401c833c80c701140a6879d00c6353c599807680c71dd46a7405f88aa3dbc8a38fe90b7612b4a6184d3209a222c4a587ed053637e40474021a1c600660018021008a00243ce845500321ce402f894b00c6047c887927b0299018e39c8455221e018c04082591ec1020665687ab193d018e022814d0492019409e8155040a4a7c238847908ea2c442a381bf08e6031c091405f8e76399a00cc02108aa000c054815500121e7402f894b00c6020408f876b0e461c9459996df003249345998141060a0c0c369801f050e53d41da81710506221a040c0450102053403bc27b02aa1e7412480772c8a3b142a385490a5e143c081876b0e3e03a2040c455010209647ae408182aa024a031c0a90f3a018c0aa8d670c12357c0408caf04b23d842dd8d4e81030814b6f808080bf00243ce877511ca1292010c0090006017c4a5911905223d7c010903e81271e742a4850f0ed61c7c41394bd01d1020630186090c1e358c6af82a918b5018e00c8d31023e49ec9268c5b060a0c0c14c828719a5017e00480030f3a1dd4879873b07ea038c69881e9029d00ae25684a91e4d008603d92e309da1fcc51f8a850ba24bf2001c0b10056000c0eb8003010200ac004879d004205547b68071095a115489c93bd227e1f24269888b11121fb43fb9727011a4f5404780012096244c9a088628007000c04091068007000c0408f5a80b709e407b40038102016c01580090f3a29d49de800301be44146f780392075000e9de91030006441202dc08122c200ac004805b1ef611547c193bd1f1212a42dc84d3111a010c556814d047a0be202dc08100b6247c02d802b0102458400483f50086017c9de814d015208f480082a3095216e41e2405f80ae018a02dc02b08aa02048b080090f3a12b402f915d277a5c3c43884d30072222c82c87ed1aea016c52d808e80bf00ac256808122c200243ce83f50086018c9de814d047a0a8c41a8aad0fda2234a178e2709a606d402f85b905c642e2031c73b07ea11548b0879d00c602cc04787ed0126222c8ba85b909a502ce0f089670579024e08e90b3026a) (ReplayFast.packedGroup 6 0x3b4a066ceaf1c9e3c62059ce851d0604147384065899e004c76b4007816e248473a8065000e23d405985b51da502ce25594c31d3d01963308060800f001c73a84ab0cc2019406794c3016616d4b8080cc819f3abcb808ea280cb19840308064819b018487b40b3a8561fb444593ed00c23c62032c569071a3b4c50c84ed1019001e0328569241602ccb8083d71d6e153c00385b52dca43da003c07d0956550c00393ca816739e4739874103021f04b728e8280cb482c2558569271e3a6474290f91d8642bc00296e51e310016a4d81bb0fd62264002808b073200041ba83ae80c70d6c39682ba80c3130437e852b25ea07bc008806f264e17d421b86c108ea4b442d481d50f2a570c0a29098808b096c04940439c3a20a2004c4c703de0022017c02b0e9e1d6c2ed92df26924c7429394ac80570144866843701fa11d406340199172035c96f825f0ac2031c6d48a20801325cc261852b25ea2a5c2f681450efe1dea001c02f00124ce4001805b003200ac350402f805e02c41318044805f000c059800300b6006401580030012006402d80a1008600bc00180090032016c0318061008a115418f914880c7028424b830928de540424385590152140c03240618006016c00c802b015200bc02280130006016c004801908aa02840218061074e423403191a101a2469a031c45504b2443c97887ed11164fb488840458006002403180190006011402d802b221901160548003008a02ce35092c30011011600c800300b600240508045092e0c24a3795010a06121c2ac806593464b7c966404581520064001805b00120284032911b008701140aa8ec50d520754b31804280cb00bc001805b00ca3f6c88c908f2d7640fa032c0190012000c0508061832a104402281551d8a20b40e281c92a82010ea25870f027900be00c894b001100660548009258e0024001801926721a8200cc00300b6002403080190026010c03280b121ba4ef40178f731eee3cbc0828f74805f4374707802e80cb051cb6f84c300ca288c92a89730162437405093bd0a5e1444a4b8b15147e00bc3e182050412383c7b183810b6a3dca021c013001202c400c90dd008a453c8a98f710e8237e40c48043209e00e44e794350fe61fc42368a8523fe18e4b26857a8087006486e800900c202c47b881890026454c6fc80650a7a010c84f406180c200240018063a5861a82030c009258e0064001805b0026002405980611616018c05890dd124a11548a591471ede42746fc80438a9e010a031c0b321ba453c8a98063213e153c05890dd00123dc46fc804280c3000c02d80b30162018486e80091ee2453c8a9915100c637e42a68042816705540048ec5008a000c05080b126261444a4b847108ea28fc82387bd0166082416a814f0f1605d4066806188aa452c0309148819b43740048f71229e454c6fc8db70085024e6ef846d01dd018e058852280af0564108401980124b0c00c800900ae02c4001805b0d42018c040802f1eb1018e96393bd00ee00bc87b806321ea12a42da94c32071018e9de90f7258e053c0ba808f0fda222c9f690f4805f01140a6824f014204442978063098642b4338866f02aa3b144b98b150a4e02c403292c7012609b40668a3f0f8e152410481f925be11e43e1802f070e0d5c09140cd8a1e14e417b802d0b8a0fb40ed836e8033002496180b100323d7a049c1550a22525c0a78a3f0f86076c104820506fa15c202bc00925860334049800300b6002402b86a10162055476280a103ea11547cb8f251efa1d04067814f1e6a061c3e08f9516161aa47a481b52cc64c2c8f0881900a64c12067c45502aa3b140ba81db0f821aa47ca40cd81623d7c049c0092586024c00180a10012016c22a92c700ae01dc35080cd01be033c06a916721f216d411440df811211540aa8ec5258e2c2c3548925036a598c04791e10fd6014c3fb91e9013a3f3480594431f7d035622a92c7019e443c22a82e901a316d4a619068819f115496390f7234e0a148cf40cd88aa05549898511292e11c423b8a3f0f7a02cc104814f0bb647840ba829500a6023c34487eb04de0cba059c51126260554022893d020e076cb89409380124b0c00cc00300b600249638089000600641a590f304aa023c3f891ff0fe62a1488e818d2231010e04787f123fe1fcc54287e30266087a00cd0f304aa02240aa8ec5258e011405093130a22525c2388475147e411c3de870f09f6023c3f58a870f165c4ca2581db041224f2004c0190012437a00cc45921c6002605480b100323d6c05980090006016c00c8043019e1a8424e80930eba29ac7eb892908aa43fc03280b102aa4ef4ad3839b019a0d12067c0090006016c00c8013220e033c03284c31446010c05093bd029a00ac0fd8fd721de4414178908a819f006453a80b3a202006622c801901623d7a049c013012500660548018812712743ae80a104ce4cc442b950128ea4ca42ac855727fa1f3c37f94c48033116400c407784aa4592031c0650986288c02181428033018c004951500ca010c00180a100b61a843ae849d003243cc13383092a02288c214401984aa098400c40638012004c001951500b600ac0588081223a51c43f585d5061e4ef40ba8197150d010612c892e801302c405480632206018c7ad800900c611540208077200a3fec25580b30126))) (q (ReplayFast.packedGroup 6 0x4b43bd85470e9228ac51b821a85d350946fa913d21da426c0a287390a9e40ac3bd42e589da1dea168c2d105c7115c87f42e1a85652c489e42df818604d216dc03f00e90b3e16c903b05b244140a982d905b60b7406184b723ce0224b9392690fd61fdc38d908b036a0b3c04c871922061fc48ff81852dfa1fbc3f4826f097e00d402a845721be091441c82711bfe3804701910b21fe01d41f78691256625cc096813107a620ec23b95ab11be1ccc94987e10d0a09b441e87b31b3251f465642cfa11612440389655059e4fac38186bb0dfe0bfc9108c4e85bb0b6c05c82d91eb50b6e09a82d988ba054a16ac0b701c50b3e24884bf010e29ac9f582a909b61efa166c0b70285054e15d8ecb0576054c2288ecc85770aec05f8134857702fcaef8002849b1c3c2a441c1812605320a9c153059a0aec1678ecb1daa3b1c6bf87eb0fee070437e82d100a6026c768824d1d621ce408641c19d3e3b1c16a8ed31afe1fc48ff87eb08363b440c284f7158a070473542d59afe1fcc54282590986124490286131da60aa491e8eb285a31bf400d84912bea52742aa8484859f02fc15d42cd85760b1e05f80b91ce90aee15d81538186054a126c5d51589054e0a6824d02a50b0605e814c804b0cac012410b8bda042a15ec2930577000c0a642b98662062215bc45d02690ad6058814c8567004400e8a7b270d00660e58293124200620d3c003034d0abe01996990292426a156c05513850aae20d92da8553021c2ad847a81ab124425f80d4854f0964071429f88ba042214dc0872d890a660d8820481374acc23b86910f0e235c04d9718831f136c0c742979dc202d40df429583f200ec0834291910203da146d2df21a90a1e13c90e6850b0954b4f428384ae3722139c22100723a92135c2790c2a24fc31a94e3053e50244dc8d8a84d35a9c75a416182f60582066c705019903de25c80f6831f01440c7423b8d8608ea040c293010104e62c781388217121c1ed40238ac6042a00ac0230029098e502801284c31a34009423b8d7208ea12ec4b906b1093e6fc9268849709640eb424981ba022a121c565117100662b08019144108f623a84d8818f4d2406342379dc202347894235a5e60532083c107011a0782118d229128d08ae1ae8ecc84433b6c0468ef680af52c43f987eb11a61fdc25c893f01ee34fc3bb822100ad08a6aef81a0844f577c09a421989220862110c1b529dd087e13c8a99275e5b3a10cc69d09b10016002834a842b00146db420f800a2602106c0050b7908260028d8c840f00148de4205800a43ca100c0051f4507fe0028fa083fb001470441fb800a397a0fcc0051cfd07de0028f4a83eb001473141f3800a17020f0c0051e150776002919883af001488e41d3800a46da0e7c00520e5073600284608393001489d41c5800a45520dfc005229d06e60028f9c836f00148d841b3800a46ba0d3c0051e1106860028ef0833b00148c0419b800a45f20c6c00522fd062e0028ffc8313001481f4187800a41c20c0c00520dd05e60028ea882e300146ec416f800a460a0b6c005237105a60028f0c82cb00148d94163800a38320afc0052169056e002902c82b300148474157800a43420aac005219505460028ebc829f001484f414d800a3b3a0a3c0051c0d050e00290e28283001488c413d800a443209ac005220104ce002911a825300148904127800a3f6a092c005223d048e0028e0a823f00148cd411d800a465a08dc00520cd04660028efa822b00147c84111800a4652084c0051e0d041e0028ede820b00147c24103800a3dc207cc0051b8d03d6002900881e3001474a40ef800a3faa072c4c10aaa11ea071c0051ebd037e318957b085d00b6399802c81b34b7c4594005800a133c049c0bd0005012e3bc80e8800b038c22f84551d9a4ad4049845f000a036407880de800b024c25484670096117c07280f11e22377c87b805111ea1f7c049846708ca1164002804b01ca096431d409388be115476692b5012603c407a40d9a95603d2049c459000a012c22f80e51aae134c01c80d924163aac6bb80e508b200140258d570072096426980d90126021c22f82731d3e3614af540d988b20014072804b04b2222c3f6845f1d664bc453640579d2e015c756404b80960362074c6a1004d012e078845f01de39d402592c501d103de3fb829681d303a407ac45f1da616d476840e988be037c53680e904ca3b22078c45f1b060022077c0a708be39d2074c0e508b20014269888b0f6a287c14640e585d6117c9618aa681c7117c55340e191de422a024c6fd00de004400e84c103de4c0c0cd835102a2012206fc4ad09523a5a06ac55b033a135a068c1ab11b5001622f8ecb08be001495a8ed080c3012c24d84c312a223440f78060819f072cad64005800a2aca066c05125be10da059c5690ce654b2002c45f000a05ba032c3e702490016166845f015a02dc0024061a5be178c11d40078ed60d541db40059242001c0028e751d160024769856927da222c44496171d661fb44c68d851271001603280051cde3a3c74c825b022a002474b4005800a00260048060800b12b42b480b32416001473c8eb721ee0f5ca164005895a02cc90580cd019e06242568f19000a3b0a066ce851d0639cc3a081810f8102ce0598e7921ee393c75140b381660334067c25b022a) (q (ReplayFast.packedGroup 6 0xac9eb87f30fd609bc2338613150a1fdc43b946324fa18e414681b50e721e34976911680c3261c4bf808f0fe62a1497e8ed8806b3b4422b910e801f009400f8007091e12fc26c80a121aa178c028927909fe010427685d1256a002405c80bf012e4efc03f8e7d1ec201847b487391e5a3d0401a817b0192153c10b857b0596228444c889d150a1fdc8f492af0c621fec98580eb08ce11ac30b83cf021e04c404f87d7001e367c8b4402ba7ae119c38c40258106001c00f80c3017e025c9df80c5004a00cc03d8259206e43b401590e680f7007c00393bf012e02fc06184bf091e136404180c5004a014493c84ff21aa176c2f185d10142026493493d70fe61fac2338613150a1fdc4d1863924fa1b3439c8741036a44bc87e82432906425a012c97f00a249e427690d50ba2009403d8ed8804b009475640c5803e001c028927909fe43542ed85e30ba24ad4041848f097e136405080c3017e02644298ed100aa49a49eb87eb0c261fdc4d191232682115c36690910476443a041c01f000e025c05f84bf0172123c26c80a10106014493c90d50bb639d402a84ed0bc63d847b18f691b424d4498e889908ae1fdc7ae934104763d02041d2b5003d018616380078026075c0e0801f000e00bc0fe8008800f04cc0308007040a0bc40794007800e23d400f400781060184003809302b203140c38179055a0602062c09300c205348f381328107007c96380832d52018424b850901a2081412d8007018a1fcc542939f040a096c2aa801300a2145419988f108da06d40ac88eb0311020e00f849714be007c9638061000e020a062c0e724d205e2041c14d026605648f3818880c30184071801f0106126c37c816303fa374a030c2d5003e018424d8a5f018903ce0038158818b007c001800704ca08140ac814d057204ca030c2d50006277a003c0070132018404480c4818f115c0ee4007800e5094085402f88ae04f2015c54d030a1ce44854007803e01441498921112e021c009810b098625cc0f78007082e1a4c017883b031e11d423b802b0872178c2e287730e3a1e0434287d30e1e09f2015c89725261a4c20b8293124213fc28783b30b8a1a143e9871d04fe5702003c10b00c2007c44b920b0026001c102814102660624094854d007203ca003c4c303de0a4c4908897032a001c01580fd0bc6176c063410b817a26ac09e4061803e0184263967703961584a1985af0a4a1e34085849b0199042e16a800300c250944e0811480c3048416a80e30026042c3ce80270142007c030813c8217007c24d84d109fe143c09e84c303de07f404392972692016c085402f882e1a4c017883a813b01543f387f9013a027c0da826f14d2103c0968a52800f097c20690cd05ce178c00394c082430b5400189aa8197225c0a04041898e158491f848c807f06d494d4025918e3ac200fc01f0082130c0a5802529ce14ac0f381a2804b064402082cf003e02640d18263018600940f68055006600fc8c791890512048485d403f859e07b401980550132007c0d18263018600940c880db043607c471d8e3d217244fc8c3817f0a9e5a6412c87f30fd61fbc1228aad0fee47a43f4829d00ea0a8c13a8271019600fc194929b02ba20a4109926083e3086c16781ed0066015404c801f0346098c06180250322036c0f882af05121fcc3f587ef213637846f18aad0fee1fa412c93530e3609c41228075007e0a8a0f8d13d03e242da10dc01f0346048402041ed834602fc0c88eca834704d40c8c01f02960104261819129ce14ac0d181e783da07bcb5192f50a8e11d42af85130bda4acc15286cc809b4ef402682d70a56052cb5192f50dfa151cae18513157a0acc387826d03cd064622e8099003e068c02082630186009405f82cf0242064478c8f131d86261c5174191803e0b3c02081a3017e3b4c09080bf018602641318025043606446bf87eb2c2e3aca10dc0bf1da106467718eb514623b82090c14b1b0e130c0c8812103de086a090c0a1047a048210dc0fd060e2afa0d1c45d059e02240d180032d59068e05e8228821b09848834041859e007c06d8099008209840d1910704361a5434880bf004a04347778e331c5e44e48bd917300aa00cc122814904b21ce43f587ef10722b4446e87f70fd209c416d809c821b086c0d180bf0219086e09a81a380820984167801f01321144a8d86950d2202fc01282dd00760bb412c94b10fe62a142ea845d14aa4bf478240c580060312020c263008243fc02082bb021b115c765404185be0b3c00f82bb0436010422882dc804b052c06a947f0049010622882eb0baa0bb4086845d00821ccc52a84ed0ae61d0444a81a31dd50bb622e8edc85d712fca5942e98112277a170c0bf00050b7e061822685bb117478042d99ade07ca0f6c6fd002200740a5852b0a8e20c498681db14f9069673a845d1eb503560d2850d13ed019622b8f5c804b013425f814b034a205c286849101aa569cabc82f527d253ec2fe876d00521a44012806503d90b3e16780b91eb60b3c05f80b905a3117473a42cf85aa000c10dc2b70299054e28685508137106c975401f84c60b64883801f05b240ea00fc15305ba022401a82cf098e0b6402a8071026a0b7c16882e10fd61fbc3f887f70fd247fc22b90ff0a5650940f786fd12e6026c54b86870022007c174824500ea) (ReplayFast.packedGroup 6 0x4cb2005c03f004a4b0c0128051002a0064091814704f2050c49084b9001600e403f81d70c2a007c3f587f10fda1fdc8ff927d08ae04f400492c5026605048f381bd030a4ba4b7e871102b208140948195081a02744ac82c3046100fe00a8096804b00541138015004a002a00cc00b002a0adc0058019097248cc3fc87ed003f50ac00a80390116032c06e4019807e0054003800b040e2b7c0e295df003e00648f3935302ae1fe444b87ed2856059200cc0152bbe007c00381f5001600e40b68043096647b438c87f904b61fb4102808b00320372021c11f02da07ec004401f803e05ba01fc0150016004c01f8921008a010c3f587f723da4d4c08f816d001211740b74043802a004ca15816500860814728933f02dd011600a800b097248cc3fc87ed2856050400584b924661fe43f680150072010ca40820480874cc400a800b033e05dc06e942702be479c0c6403f80160a4c00a802580e20ba200bd2f50dfa5adc07240158016001c00a8025007e033400b804328561fac3fb804526a644b2022c00b007e005c04c800705264b0c22e8b5c8087001c22e92c32315005e01f80cd000e44c40058045096e001c01f82930132096438c8043002e48e45ae4017808a002c01f84b704b21c640038015002d010e0058045007e12dc12c8719002a001c00b8045001600fc0a487eb0fee1c6c0de84b704b21c6413882750fe247fc0c296fd007e002c0a487ef0fd2096400380cd1c32015401c8245107201d4098821d07fa010c4324045800e00fc0668e190526009400a800b00aa00e48e18e69238a50ac12c87ef0fd2091422b845d15a220e403a91a9232209d4138812f026212ec247884f122a136445b88610d3e1e740f9804507f900fe061800721d600fc061800b097250ac3f587f123fe1fbc3f48185253606d43fa8025000e00e487391e70a9a06f4843809f018a437417d90e914fe115c87040c58f3a1fdc6f98df7097248cc94d81b500aa56ac0ca8411025a01d49148959068243a434b8bbe813f43b452e85b70ef243740ca82430f262f5201fc0c301cd009600580f30972027c01f80c525860092066c0eb00150096062848f265a028401280cd0abe03b2066c0c50186001c247932d0d3e028401284bd0b5e1e0c076409f818a123c99680a1018603cc25e8175030a03740c18943013e50cc86e83550a4a0332062c0c301e60314003809916ba036a079c0c5000e4424003848f265a0284004911508ae002a076c051051a13fc93c40eb813e535497940e7802a439206dc015001612e491987f90fda50ac04f913c802b4ad400a80c505c6002a00ac0070922584c25d81ef01a2031406180150ad2036c04f92b52321036e95a913e81a30284b1492f5293a01040ea88a52b850106b14949d0a56077c50740158186031400a8041112e437a062c45d0015005602096550ad2027c00a40418016479c2b480070082027c84a40418016479c23140158b1e1244003800b0ab629ac0cb93eb112e534c28584fd01a203140cf875d0ea21e4c06d818300821fac3fb871b036a485c00a8b7c81b71244716916326ca0a6c229916a81a312449f5855b032e534c535858f000e002c10882590fd61fdc38d81b52b5a485c9948725002a2df45fa8183073e43ea00ac01d09fa124438294a1002a0e8415485cb14ad03160039130813f002c02a91f50ff21fb404f80c524d20a4c005845d256a02245dc40c5818a002c02a91f50ff21fb401c819f04910316005805523ea1fe43f680410072515487c92c30166002c22e8928816701544d391f4813f00e4005805528aa449400592c3155501060c182848017070405f80411d964b0c005402b830a0f2a005c00b0072027c33082c10055027e0058097800e0492005c0bf0016016402080db01864ad4139400b808200e406d807f0186020c0c2805904e6027c7728d931b2e365404587eb0fde1fdc9578a9923ea3c040e6800d001221e443f8f19102639ac1d4800b0c36025a04fc0db008209cc4bf8615030a23b42e890d4812f13c41404083846e001c78a4059800e3b5a020c04101860702020c04100f63b1a020c07b008210ac00f803901b6026402c862b2962096401587f30fd6015c5428aad11a608dc07b956104d50166020827900f612e40418059029a29fc76c80211d92025ca1387f30fd6234c3fb809f00a6295c37e85e71b763b4a02cc04100f608ac041804100f63b344b28059012f061406e819f1da1020e76a807b817a0b82030c5d5187d0166b328a988083010405f842b003e0492020c42b003e3b5a01ac00302d1002e005805901d60d3c076402b8006041c0b4400f830a05fc0ad4007803e001c028927909fe43542ed85e3001e123c25f84d90142098c05f80971daa00ac00480250d9a1be42af878d0b5e16a40f185391376115c8d6402b803e001c9df8263097e003c0289279005602fc24784d91daa13fc86a85db0bc6028401a81ef0d9a08ec821912b23ce424a01ac457222500ae003800f0172098c7b240259d8a077cabf400f804a007c003848f097e136405090d50bc6014493c84ff008213b495a80090172030c05f8097277e003c01a802b04b240dc8769087016650ac39c89a08057007c0038097017e030c25f848f09b243542e880250142178c028927909fe01040078009256a00d4030805524d2)))) (q (q (ReplayFast.packedGroup 6 0x9401fc00b01c500961668457004a396c00481dc804b0a4c29080090279008602a82790cd1006e0058f5a8033002c7ad80b90269002e03d801b004a002c0108033007e4efc022804925e61fe43f680192d32038200cc045001600fc9df801900f6006c249926d2205012600580c3008a002c01f93bf21bd00fe01f804588ba008201fc01925860312010c07b007e006403d801b0016009433080210a5629fc37e92f52d46052c00e80110a26151c515924d020247bc0ed85b08043008422880448043002c9df806c8017002c0c4807b00420532014c4c10b65008600c938f056d006600c802100f6006c0058029039e078402496a90339012672d845300ae0772014c0190052008403d801b00161244936804d20a900660108019009201ec00d8555121a05d411f873300c2096c0a98df9092212f4012866113f2086416190fd048211ec26d862880c3009430a8aeb011d006603d814d004a018403d801b004218540248033026a14342aa8497252a226c9cf85d102ea06bc399808b040a00643f9406180f6006c010802912420124a8d80578a1a01cc2aa852b0dfa4b44a4e854300de0fac09f4049801606240248021256a002c22e903a809301ec00d8021256a1244012866100163a9400b88928053008401284b900f6002c04c829304f200a412c8719009205e495a8057007609ca024c029004a12e413c82590e3230fc2e8829300f6006c010855501124a5402482950341012612c890d047e05d4399808f23ca5112014c02100f6006c005802903c2035475740298042002c01492b5011900a6010802500f6006c22e802902a601dc6e44029833a2a8406340218052026403d80250042012403092f30ff21fb44e693bf0112117416940618042050c01493bf0092008422e90de805300840059037009200cc0128055001600a2024c021004a01ec00581c100923abc7508c3f00c2174486a827280930704012807b277e01240418001007647d477b81d90ffd020e02481c1277e0084012807b0442018476a404983824efc03d801b0042009425c8edb1bea3b94770803b0c2a11449748edd21ba0124134402180f6020c010800b013a440c22e8ed0813b4efc82040838282008603d802101860532036c07b1d95011603d8ecc804301140eb845d00424efc022910680430114010404d8186073a022c0c3008a0a4c49095df00f6006c012803300fe23bc0618135001201343f581590a9e36f409e404dad320562012c00700f6016422e807b0036002c0268ddd20ca0024012404d812e4efc88440438a56052c2a396a30dfa01b4037804d2922075407f9571145500de12581428053515482140218016410a00dc01b0086002c01093bf006e40da010c0830036010c06190de803700a4021802100364bcc3fc87ed0106027404f80b3277e49a40a59521125102ce04180b3018b002c81d40b38036008402180832586027204fc00b013e4b0c814409fa77e422a04ec055006651540059043277e441a041c45d004100a60108033003600a404190f7013a4bcc8f59696813b00a404190f702fa00dc0218021003612e40059053277e44fca1387eb0fee0a1c9194083803600840218029006e020ca4187f90fda00cc1c2800b013a027c95a89290165027e95a90de813b00cc04e969721c902768af93bf20b5020ea4187f90fda093c3ff88d310de00cc1c28055083649a4a1392db02ea05f430990f921ea124c86e82530016020c050869710b236ec2f3809d0cba1d8c1ce90391bfa4ab4486409d8ba219042c6842e8107124c32c85d1085e13b496784d8805300a401bc0c3008500a6010801b00521fac3fb948325e6439a014c0430186008401996990016020c820801b004200ccb4c8083013a1fe44378043277e440c0a5802124d2094cabb895f09da00a44b48036813b4bcca4191568107010c010800b03564ad4b118083011a1da4b4282672ce6575427e855927fa531422e8dd4811b11748314083804200cc02a801b00161854a2a90530556412a021c00b031204cc0218021010600cc0ac83850281020e02181590a1a04cc021802129061fe43f68083011a55dc102408d9c4e075a041c50d271e020c102817d284e04d2041c49d035e243c3b48c36808b002c0c4404380160624010920b056d00c62a68a8a8043053476980431d9a011476a803f029600c401d801b018629fc4e58ec704f23b4476c838500423acca908ec8808b002c74f8ed300361854018803b008a577cad3873320923b1a022c6150c5600ec25c807f2bbe020c04d83850fea51c475989611bf100c6022809d0036002c752848f01863a840468c3f00624be204ec00b008a3abc9618ea4808b4efc76540438016010c22880451dee4efc757404588a201149df8ef50036185402e841d013a3bcca4392db1d7102769df8615083a12e403f854d1092233c12380c31db5011600d861508a2017420e84b9001601fc7568ea5008a3aac2a68849119e091c0618ea0808b002c44b92db1d39010e22892c31d9500fe0058e9e8037016400d800708ba442201cc45d2321006e02c800700660154005801b00720a2484093bf02d900e60038039277e013c96281648073002c95a907c804b115c835401b8016006c0ab93bf2065006e905800b2089005e37e801b002d007e9da844880332a14b254015891e) (q (ReplayFast.packedGroup 6 0x155400584bd247e001c01a400b8062006c01292b5002e004400180070016080402681f90c2a09e43348777293a114c08a403180364ef4010d2b5002e11440088030803700440008072802f002c00880011f1204140018025000e3e3405f8e7b0446179c97a869a802302e40088017093e000c01280b103524a84399801b04ae0a6200dc0250006185431a88c10fee08d2008c01b0172005c00380108037001c092845d0035005e0008007225a000400b81b121ed005e00b877d0042000401c80b51de900e6001802504ae000c01282790972185490288c11102560c46588150c0e0a72010c003000200940d890f705060004003877d0071005e00081328007005c0a180b70005005e05c800380060004003800b002e040c6d18f7500423dbc01ac0d12be90086005801700064ad42288f6c802f00fc000800b1ec6030400b8451002e000c95a800b08ae39ea00bc00b000e000c248801680235bec0b7400380ba006402f80568003000405c80028003000c01a8001000e00640108165008e1e94ad382050e660162001c00308ba000c01a829300e200040258045277e0174008946d01010116000804b0043000c01a80250c2a00843bc82930b1e01ba01ac003000200640058035008a01540dc81051542115c08a404b800e002c10093bf1f1901160258035000e002c02280c30401011601a80010032002c02280550372259c0fb40558186012a022c0450049012e01a800300aa000401280070032002c0818f731ef24efca4386151eda0aac7a140358172006401a80b7037d011630a8079000500d6001805500020094003850d125602dc02581c5008a053a001c003056a00d2001c0350006000425b8025000e01fc24a93bf017601840d680470a1a02d41298ee71db6185420d93ee80c300d405d800300320a5a01ac0350006002c05f80c31ced00d6001800b03f202f40814003800200640058003277e00d40dc92c703f100d628893bf003252d408482090a09000e0008025000e002c001803500ba521c05f8e7b1d0e39cc20d820a806b000c149800b05c207e2001c0b90579000600080b90002000c02b8035016e012e3be81c8806b000400182b500aa019401280070836020c0e296c9029d000e2c78025000e18ac14982e100060184074400385260094315858f000e019401a804b004a0a4c49f88d51002000a01ac00705260194000806d006a055c198829880cb00042c78025000e18ac032808305c21a8c0a1802700c2127c535873305c2018402c829880c30094003801900c1020e05b800080c30594084861500c101be003862b01d101962c780010f3a0094003862b016e03a202cc025000e095c09280252aae0a4446040298baa4fac53584ed0e6610bc4628028808b18541554001807e0004061804500163d5c0058f5d043e0092008c025000e002c7c68f6d0c2a0192000c0c305c20174afa806d0b1e0094003862b00161a7c0008e8708ba3e34284889728de0162000c025000e18ac02e95f50d3e0b8400580011cee00447b68509112e51bc7a1833121b90046170800b06490006012861505c2017400582790022179c1119447119e235450f886f100247d49b592b5000239cc73d81970baa037a008c279004a1854003862b00ba57d434f82e1014212ec0f784b700fe026452b844728a60044029806f258a19a48fa8b150eee1fe494c8081083621242c8826d051623946324081804a002c73d82831ef501b603680b9031101b60058f2c80bf02ec872405d8032002c7b0405980163e047438f3d1ea60cc47d7404d8016015402e804c80af00640a04025804a075c01f80192dda0502024c6771505009605c8025017e012200bc0171eb90126961806c803702d402c4019803602e400c403180163d7200dc019017e006a012c00b1ec9006e0058e7508ba006c0128057001600c474280190186012424784bb0016001c7d98f7725e61ffc5568279010e36c46d98dc9048a094c15083ef01da136c040819506aa0ef2024c00b00ae115c7cb402580ae002c0188e8500324efc79d85691ea2032415880251c363eb2018c045004a0064061800b1cea00c40398049003212ec0f7854d0c2a123c0058223004209742f387770ef223042238a5728a6584c008806f014249e421b85390ba218c4399805f1ed100c60058f5d0062002c73e80730a9a01fc16287f908ae002c8fa8e7680e7002c7b1406d80160692032c00b1f1e39ec030c7790041015e961800b1eb600c4170800b05a100c60618019807e02dc00c40298baa574a00cc0290032015c0eb819926e500660188019026500c60ac800700c2163c04b814300061ff445484b9037600c4074400384f24bcc9b5800302a101863ac80578052075c04b8143031209e402b944f004a04ca02bc15903264dca014c057040a050c00180972ac223043fb888104ba03dc9798a991a7e24fc2a581a7023206d43bb802880af015cb4681d680af050c00182650032018402b813480c315340994057812e080c0a6404d83f24ef408a4025801600940718019803200941664019809a117400c404d85260b840a680258172006422e80248093002c7ab4045800e002c7b34025817e002c73a40198016009405f80b91cea006401280b9002a0284004800b00c9009600c81c1007e02dc012809704ca08141418142804b) (ReplayFast.packedGroup 6 0x1e400380090016000c3488025003200540c2942b0fe247fc22e804d021a5bf4032401588ba01ca004c00b08ba0052001c01b00060344004401980aa008401280290032002c24792b3008a15342db8057001602e403c803304c6061498b8739007100a6005800900e2089404040258036000a010c0210015006e95a801a803f115c003401b802e022a00cc00b017e001a00bc0d108ba001a006c5f101f605141264009801a002200ac0c909b1003603680190c2a036c03c8007006601f425a8015029209646ef8ff90fe61fac3f787f50e7e1cdc39c8a8511a61c443f4809b0c661994210800d083e174400b802521aa00c200bc03311b221841228ad1107201d413b832907f90056003806d01b6006403c845d002a005c02f801b0fe62a1486a85d1019a4eb200dc017277e027406692e280330064003845d011500669618038802b030c005400980020152003c0190299000601a8007010612f4004800101b601e400a801b007a00cc12280290096509453f86fd0a564bd404c826300ca014c00f854f02fe5a6435987ef0fe21fa48ff8075025a1dec2a389d909da045c92693e50af6229439987a101bd006e01a8083017e117401f40018002005601a801b0012017c04180bf08ba02ca000c0350002018c03c88ef0012020c00380bf284a00ec00a80b680770964020803b10ea1fd40a480e08083031c01e403b8baa11746f48046802b017422980ba8003000401a8096800300ec01a8083002a02e403880090036117404f80010296115c025852b25ea5a8c37e85470a2608e451b8abd008500ee01a8083002a02e403c803b04b2001c0bf8009007a052c2ea84512c760b94040403d817e018201dc0350076020a00ac083006a005401dc009016e117402e4015802a00ec041803501ca001c2a780090036020c01a845704b22b4447581b508ba012c29592f5106216c423a932d0cde2d7201dc03500ad00560418035002a02fc0234015800e153c004808302f602fc76584f7007a02442ea8741085e21b443991e9100a47fc0b04009810602fc00c8457010600d400a800900b100a60418021817e115c00c401b8186020a003c083006a03940438049006a006c041849100424864061804100be001c959806e800f00ec86e8029000e05f40474041a56a021a010c01b006a030c04680b4803700d4054801b0042017400d80bf004202a404380490036124490c8077006a01fc06a92b5008e3b2c0c1964f25660302010c087256a1174043801b009200d422b89f90082012a00dc0350126006c043845708ba0084b5280b0815300d4005808d810e01242aa96b50eba28a425e869703d2076c92387d4810f00d40014049806a000c01a804901b601e2031c0b90105012604180c3011a01242aa8089006a018c13681ab2baa09ec0224063806a018c04180c3019a023425e8555010e077c0f285ab0a7653ea043c9f5097a124426c80c30b1e244410688b1115a292c41080a91086238c4f389e1079a02ac4c181e3010e0ca44f540ab821e02f2043c087149e076c4f989490226037409b40a9810e15542c794ef03aa076c0f195d52da227d450689e713d61ea416c408d8106124425e855508f602a431284d9014219b4a7785a903b60232054c0830922012425e94af09b102362aa84bd247e02aa031c035009200e202ec0bf018901260249331006a023404180c300ba095403180cf012e05f402283f50aaa032c0f489eb15262ac4adb891d0dca02fc05440cbabaa25bc3248948815727dc26f858a8093020c25e8555247e15bc0244063892212f409d806307c653ba054c24104f649ec90e891c80930e9400a8491097a155423d80490dd1020e01a800a806f10ec2e7931c801f083c06e800f0301004601b8010806b02bc054814d295600ba00cc0af007d005605080ab002a584c057803508ae020a00ac9210156028400c801501ce0c3418080ab0526094435b84930d92028400c80150bca52ac2fb80a118a102ae00c80a1097a02ac06584d88033006425f80a101d6123c26c40eb817e02bc073c03508ba027a072c0b900f1006649080af05260c2c186828f00321b143cd80a1060202fc01a86bf04a2091462e8c550cc630ca070d2e3008d020605f8080818302fc06040df9882318c3d78c4c814f029c06dc0b90015034605f800a819702fc065803e819b096402e40cb88ba0326247808a818f115c02540018002370a062c0011d3103060008e9a817b00040e140bb8002403a05bc001200502d60008fee8167000474640b18002062a04fc0011b8102760008fb8813300047e5409780023f1a047c0011f9102360008fd4811700047eb408380023712040c0011d2501fe0008e8e80f3000478e407380023ef2037c0011fe101b60008fe280cb0004803406180023a4202fc0011fcd01760008fd280b300047ec405780023eda02ac0011fbd01360009000809700047fd404780023a22022c0011fc900fe0008e8a807300047f04035800235ca018c0011b7d009600080f88043000407a401b800203c200cc0011b95005e00080ee8023040c15381fe8017000409340079bf2593a001cfdd0003004405c80010022002c0018025000e00640b28109053e066c1418265040900060058003000200940038019002e06cc0b293bd043e044200bc0b500230174005c0210036))) (q (ReplayFast.packedGroup 5 0x50aa004c79d0002002c09980390271001600680210f3a000400580a7003a012400a81e903c6001c002833b00a200c403e803f06320c34116823300120104021847108fe557401a800f00de035c96f803680431e7400a8007000a0cec010401d802a001c002833b0f3a0074010c0590061007600a81e3001600143ce8267003a00fc117807b0081007600a800700ee001200ac02100161e7401c80050002001c00e80148043002c3ce8084803b0d0c93d80310d620c443cb40058046003400380a700160004010879d02ea0014007802900de02044c787930f2e05ac00e805a8047002c3ce8039004200540f490268043008c0f1800d0046008400580330f3a029c0ed8029001e00e4443402380161e740118001004a004c0b34025814e002c0718011000e01e4012879d0016000401180430072012c01f803d067e0f7cb69404b80e2018400340258f3a00040b380238002002c3ce80a700720034005804b004a1bfc0f48049026604e40088035057e001400783a30726014c037802301b205aa025c07f004a003400580a7009200ec37f833f03d207ac0418005001e101402980570096534c06980730a724e4a041c1e9010601fe005807e810b00e401240358f3a00d4041cbcf17ca1e845f3407180e2311a040c061012a2c7203fc79d007101ee01c82c880d706140354025804a05cc3d787a91ad500960b98d330f4234c2006d2b500f5000e0068025000501f6117803080f7002c024407984de005a008c0a7002101de19d80308023002c0084071987a1ebc62d403180e200c2003c07b000d003601d800c80eb20e4027401795a2013a002c0170009003e00b800e8037006ca1c4073807a04aa037c029048501b600b81ce80d7005c0c44069802e061a033c0170301019600b811a80c7005c0b84061848a013e0058032802f005c09e80a700c2007c0248511009e10e42e880550bce052c0088093000e00cc93482450fe61f6cac4861080c34e3c024405f80260042024c0490269007e05380e2802f024c00f4011802e004202ec01701d1009e00b8026800754c4001405b90f6000a02cc01716e1015e2d28002801300242f94055ad0e000a029d675000501369a5800280974e940014049ab52000a023d16f0005011691880028087475c0014041814a000a01fc069000500f603380028077132c0014039802e016a01ac0170d4500ce00b81428063005c1284029838e000a012c1d100050086051800280371314001401980d6000a00bc0ad000500562f780150f5e1eac69740159a621ec46b3400b815e000a004c0850007005c0058003277e022a001c0010016000c25f80b9017e) (q (ReplayFast.packedGroup 3 0x19c00081b3036a00a494281548007000c00440058112017a001c005001a0fbc0008013004e00e4050803b011200cc003801500da01a403182590292115c00b87f100ca09bc8ff8019009a0154007800309da006c016883c802b0014019800707de000400980270072028401d801d03a6096422b8017023a09bc00c8015009a085200ec005000e0004009802700720fbc050854d005e005600c804700aa000c276801b005a00aa004c049000a0004961805c800b002c05380e3001a002c0a08001001600240028733000e013c12c813324d21fc48ff806b24fd0026006800b001200040028733036e01b40e9818527be) (ReplayFast.packedGroup 1 0x5804925860004008800700ea007a000c00b003e0034004800500060004007811108ae001a007c04504de005c0034001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39651 : (runProg 6 (evenMask 217) (s39651,get4 s39651 0) p39651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,Z7132,(R u1 Z3 1)⟩,⟨(R u82 Z920 82),(R Z4354 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1631 u16 16),(R Z5228 u112 112),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2651 52),(R (R Z6410 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3661,Z7285,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,Z4518,Z1184,Z1184⟩,⟨(R u101 Z1897 101),(R Z5447 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2854,Z6725,Z2854,Z2854⟩⟩,⟨⟨Z506,Z3888,(R (R Z7589 u21 21) u85 85),Z506⟩,⟨(R u91 Z1378 91),(R Z4680 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),(R Z5649 u56 56),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6853,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4190,Z7745,Z681⟩,⟨Z1515,(R Z5069 u56 56),Z1515,Z1515⟩,⟨Z2374,(R (R Z5977 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3239,Z6990,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,Z7164,(R u65 Z27 65)⟩,⟨Z936,(R Z4394 u112 112),Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5294 u56 56) u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z6448 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3747,Z7337,(R Z324 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4550,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z5491 u112 112),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2908 u116 116),Z6752,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4086,(R (R Z7611 u21 21) u85 85),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),(R Z4710 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2194 u44 44),(R Z5721 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3136 121),Z6890,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4238 u56 56),Z7784,(R u80 Z708 80)⟩,⟨Z1536,Z5115,Z1536,Z1536⟩,⟨Z2406,(R (R Z6052 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3267,Z7013,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R (R Z7221 u21 21) u85 85),(R u65 Z63 65)⟩,⟨(R u52 Z999 52),Z4436,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1791,Z5372,Z1791,Z1791⟩,⟨Z2790,Z6564,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z398 72),Z3810,Z7362,(R u72 Z398 72)⟩,⟨Z1245,(R Z4622 u112 112),Z1245,Z1245⟩,⟨(R u101 Z1995 101),(R Z5535 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2939 121),Z6774,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,Z4122,Z7649,Z593⟩,⟨(R u91 Z1428 91),(R Z4917 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z5814,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3178,(R (R Z6919 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R Z747 u16 16),Z4280,Z7834,(R Z747 u16 16)⟩,⟨Z1552,Z5146,Z1552,Z1552⟩,⟨(R (R Z2460 u16 16) u44 44),Z6130,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3299,Z7045,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7251,(R u65 Z116 65)⟩,⟨(R u82 Z1134 82),Z4478,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5416,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2806,Z6623,Z2806,Z2806⟩⟩,⟨⟨Z472,Z3859,(R (R Z7569 u21 21) u85 85),Z472⟩,⟨(R Z1329 u18 18),(R Z4656 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u121 Z2096 121),Z5596,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),Z6823,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4160,Z7694,Z647⟩,⟨(R Z1499 u85 85),(R Z5008 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2317 101),(R Z5863 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,(R (R Z6965 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z809 80),Z4314,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1590 91),Z5184,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2586 82),Z6253,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3337,(R (R Z7104 u21 21) u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7137,(R u1 Z8 1)⟩,⟨(R u82 Z924 82),Z4362,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u80 Z1642 80),(R Z5243 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R (R Z6418 u21 21) u85 85),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩⟩,⟨⟨Z247,Z3689,(R (R Z7321 u21 21) u85 85),Z247⟩,⟨(R Z1196 u85 85),(R Z4528 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1902 101),(R Z5457 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z6731,Z2858,Z2858⟩⟩,⟨⟨Z510,Z4054,(R (R Z7595 u21 21) u85 85),Z510⟩,⟨(R u91 Z1382 91),Z4688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2154 108),Z5661,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z3075 u44 44),Z6858,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z691,Z4202,Z7756,Z691⟩,⟨Z1519,(R Z5084 u56 56),Z1519,Z1519⟩,⟨(R Z2379 u112 112),Z5990,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3246,Z6996,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3483,Z7178,(R u65 Z31 65)⟩,⟨(R u27 Z953 27),Z4402,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5323 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2748 u85 85),Z6494,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3754,Z7344,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1231,Z4598,Z1231,Z1231⟩,⟨(R u37 Z1960 37),Z5497,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),Z6756,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4096 u112 112),(R (R Z7622 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),(R Z4716 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2200 108),(R Z5737 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3143 121),Z6898,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4248,Z7789,(R u80 Z712 80)⟩,⟨Z1540,(R Z5123 u56 56),Z1540,Z1540⟩,⟨(R Z2429 u112 112),Z6066,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3274,Z7024,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3575,Z7227,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1018 82),Z4448,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1813 u100 100),(R Z5400 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2794,Z6572,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3816,Z7369,(R u1 Z411 1)⟩,⟨Z1254,Z4630,Z1254,Z1254⟩,⟨(R u101 Z1999 101),(R Z5570 u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2943 121),(R (R Z6807 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4130,Z7655,(R u80 Z603 80)⟩,⟨Z1447,(R Z4959 u112 112),Z1447,Z1447⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R Z5840 u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3184,Z6923,Z3184,Z3184⟩⟩,⟨⟨(R u80 Z753 80),Z4290,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1559 27),Z5171,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6158,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3308,Z7056,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7262,(R u65 Z126 65)⟩,⟨(R u82 Z1140 82),(R Z4488 u112 112),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1881 37),(R Z5427 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2830 u56 56),Z6683,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z480,Z3864,(R (R Z7575 u21 21) u85 85),Z480⟩,⟨Z1345,(R (R Z4660 u56 56) u112 112),Z1345,Z1345⟩,⟨(R u121 Z2109 121),Z5606,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),Z6829,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z663,Z4168,Z7702,Z663⟩,⟨Z1503,Z5034,Z1503,Z1503⟩,⟨Z2329,(R Z5870 u56 56),Z2329,Z2329⟩,⟨Z3204,(R (R Z6970 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4324,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1597 91),Z5190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2600 52),Z6261,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3353,Z7109,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7143,(R u65 Z19 65)⟩,⟨(R u82 Z928 82),Z4372,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u80 Z1648 80),Z5253,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6426 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3716,(R (R Z7326 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),Z4536,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1933 101),Z5462,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2893,Z6738,Z2893,Z2893⟩⟩,⟨⟨(R u27 Z520 27),Z4062,(R (R Z7600 u21 21) u85 85),(R u27 Z520 27)⟩,⟨(R u91 Z1387 91),(R Z4694 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2158 108),(R Z5690 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z3100 u116 116),Z6869,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z698 80),Z4218,Z7761,(R u80 Z698 80)⟩,⟨Z1527,Z5091,Z1527,Z1527⟩,⟨Z2385,Z6005,Z2385,Z2385⟩,⟨Z3257,Z7001,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7185,Z35⟩,⟨(R u91 Z970 91),Z4412,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1755,Z5335,Z1755,Z1755⟩,⟨(R (R Z2774 u38 38) u56 56),Z6534,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3760,Z7351,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1236,(R Z4606 u56 56),Z1236,Z1236⟩,⟨(R u37 Z1970 37),(R Z5505 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),Z6763,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z579,Z4104,(R (R Z7630 u21 21) u85 85),Z579⟩,⟨(R u27 Z1404 27),Z4724,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,(R Z5748 u56 56),Z2207,Z2207⟩,⟨Z3155,Z6906,Z3155,Z3155⟩⟩,⟨⟨Z717,Z4256,Z7805,Z717⟩,⟨Z1544,(R Z5131 u112 112),Z1544,Z1544⟩,⟨(R Z2433 u112 112),Z6090,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3283,Z7030,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3589,Z7232,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1040 u116 116),(R Z4456 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5404 u56 56),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2798,Z6605,Z2798,Z2798⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7375,(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4638,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u36 Z2016 36),Z5578,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u57 Z2947 57),(R (R Z6812 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4138,Z7662,(R u108 Z607 108)⟩,⟨Z1476,Z4979,Z1476,Z1476⟩,⟨(R u37 Z2290 37),(R (R Z5849 u56 56) u112 112),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z6929,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z758 80),(R Z4298 u56 56),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1566 27),(R Z5175 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R (R Z6181 u21 21) u85 85),Z2541,Z2541⟩,⟨(R Z3314 u112 112),Z7062,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7267,Z141⟩,⟨Z1154,(R Z4498 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1889 101),Z5434,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2839,Z6714,Z2839,Z2839⟩⟩,⟨⟨Z491,Z3874,(R (R Z7579 u21 21) u85 85),Z491⟩,⟨(R u82 Z1351 82),(R Z4666 u112 112),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2124,(R (R Z5634 u56 56) u112 112),Z2124,Z2124⟩,⟨(R u121 Z2981 121),Z6840,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z669,(R Z4175 u56 56),Z7733,Z669⟩,⟨Z1507,(R Z5047 u56 56),Z1507,Z1507⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨Z3208,Z6974,Z3208,Z3208⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4336,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1608,Z5209,Z1608,Z1608⟩,⟨Z2639,Z6271,Z2639,Z2639⟩,⟨Z3376,Z7116,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,Z7150,(R u65 Z23 65)⟩,⟨(R u82 Z932 82),Z4380,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1654,(R Z5264 u56 56),Z1654,Z1654⟩,⟨(R u37 Z2708 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z300,Z3742,Z7332,Z300⟩,⟨Z1206,Z4542,Z1206,Z1206⟩,⟨(R u101 Z1937 101),(R Z5481 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2900,Z6745,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z541 91),Z4074,(R (R Z7606 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z4702,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2163,(R Z5702 u56 56),Z2163,Z2163⟩,⟨(R u57 Z3117 57),Z6875,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z702,(R Z4228 u112 112),Z7773,Z702⟩,⟨Z1532,Z5099,Z1532,Z1532⟩,⟨Z2398,Z6022,Z2398,Z2398⟩,⟨Z3262,Z7007,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R (R Z7216 u21 21) u85 85),(R u1 Z40 1)⟩,⟨(R u91 Z982 91),Z4424,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1762 u100 100),(R Z5348 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6540,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3784,Z7357,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u72 Z1241 72),Z4614,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z1974 37),(R Z5514 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),Z6769,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4112,Z7643,(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),Z4732,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2252 108),(R Z5800 u112 112),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3172,Z6911,Z3172,Z3172⟩⟩,⟨⟨Z738,Z4266,Z7810,Z738⟩,⟨Z1548,Z5135,Z1548,Z1548⟩,⟨Z2443,(R (R Z6118 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3292,Z7041,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,Z7238,(R u1 Z99 1)⟩,⟨Z1111,Z4464,Z1111,Z1111⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5412 u56 56),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2802,Z6612,Z2802,Z2802⟩⟩,⟨⟨Z455,Z3833,Z7386,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4648,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2058 u100 100) u112 112),Z5592,(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,⟨(R u57 Z2952 57),(R (R Z6817 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4147,Z7675,Z621⟩,⟨(R Z1494 u85 85),Z4997,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2310 101),(R Z5853 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3196,(R (R Z6960 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z776,Z4306,Z776,Z776⟩,⟨(R u91 Z1580 91),(R Z5179 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2574 82),Z6204,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3321,(R (R Z7098 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3652,Z7278,(R u72 Z184 72)⟩,⟨Z1158,Z4506,Z1158,Z1158⟩,⟨(R u101 Z1893 101),Z5440,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2849,Z6720,Z2849,Z2849⟩⟩,⟨⟨Z498,Z3880,(R (R Z7585 u21 21) u85 85),Z498⟩,⟨(R u27 Z1363 27),(R Z4672 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2136,(R Z5643 u56 56),Z2136,Z2136⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6847,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,Z4182,Z7739,Z677⟩,⟨Z1511,Z5054,Z1511,Z1511⟩,⟨(R Z2353 u38 38),Z5963,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,Z6980,Z3219,Z3219⟩⟩,⟨⟨(R u82 Z913 82),Z4346,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1627 u16 16),(R Z5218 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2645 u116 116),(R (R Z6405 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3384,Z7127,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,Z7134,(R u1 Z4 1)⟩,⟨(R u82 Z921 82),(R Z4356 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1632 u16 16),(R Z5231 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 (R u36 Z2655 36) 52),(R (R Z6411 u21 21) u85 85),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3663,Z7286,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z4520,Z1193,Z1193⟩,⟨(R u101 Z1898 101),(R Z5450 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2855,Z6726,Z2855,Z2855⟩⟩,⟨⟨Z507,Z3892,(R (R Z7591 u21 21) u85 85),Z507⟩,⟨(R u91 Z1379 91),Z4682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,Z5650,Z2148,Z2148⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6854,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z688,Z4194,Z7746,Z688⟩,⟨Z1516,Z5072,Z1516,Z1516⟩,⟨(R Z2376 u112 112),(R (R Z5978 u21 21) u85 85),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3240,Z6992,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7175 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R Z4396 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5295 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),Z6454,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3749,Z7338,(R u72 Z334 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4552,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1957,(R Z5492 u112 112),Z1957,Z1957⟩,⟨Z2909,Z6753,Z2909,Z2909⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R (R Z7618 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z4711 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2195 u44 44),(R (R Z5734 u56 56) u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3137 121),Z6891,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4242,Z7785,(R u80 Z709 80)⟩,⟨Z1537,Z5116,Z1537,Z1537⟩,⟨Z2420,Z6056,Z2420,Z2420⟩,⟨Z3268,Z7014,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3570,(R (R Z7224 u21 21) u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u52 Z1007 52),(R Z4442 u112 112),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1808,(R Z5386 u56 56),Z1808,Z1808⟩,⟨Z2791,Z6569,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3811,Z7364,(R u80 (R u72 Z399 72) 80)⟩,⟨(R u72 Z1246 72),(R Z4624 u112 112),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z1996 101),(R Z5538 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2940 121),Z6776,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4124,Z7650,(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),(R Z4930 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),(R Z5828 u56 56),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3180,Z6920,Z3180,Z3180⟩⟩,⟨⟨(R Z749 u16 16),Z4282,Z7835,(R Z749 u16 16)⟩,⟨Z1553,(R Z5161 u56 56),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u44 44),Z6132,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3301,Z7047,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7254,(R u65 Z117 65)⟩,⟨Z1136,Z4480,Z1136,Z1136⟩,⟨(R u37 Z1878 37),Z5417,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2824,Z6624,Z2824,Z2824⟩⟩,⟨⟨Z474,Z3860,(R (R Z7570 u21 21) u85 85),Z474⟩,⟨Z1330,(R (R Z4657 u56 56) u112 112),Z1330,Z1330⟩,⟨(R u121 Z2100 121),(R Z5601 u112 112),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),Z6824,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z650,(R Z4162 u112 112),Z7695,Z650⟩,⟨Z1500,Z5027,Z1500,Z1500⟩,⟨(R u101 Z2320 101),(R Z5864 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R (R Z6966 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4318,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1591 91),(R Z5187 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2587 82),Z6255,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3339,(R (R Z7105 u21 21) u85 85),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7139,(R u1 Z9 1)⟩,⟨(R u82 Z925 82),Z4364,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1644 80),Z5249,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2662 52),(R (R Z6419 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3690,(R (R Z7322 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z4530,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1903 101),Z5458,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2887,(R (R Z6735 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z511,Z4056,(R (R Z7596 u21 21) u85 85),Z511⟩,⟨(R u91 Z1383 91),Z4690,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2155 108),Z5674,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3090 108),Z6860,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z692 u16 16),Z4204,Z7757,(R Z692 u16 16)⟩,⟨Z1520,Z5085,Z1520,Z1520⟩,⟨Z2380,Z5993,Z2380,Z2380⟩,⟨Z3247,Z6998,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7179,(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z4406 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z5327,Z1712,Z1712⟩,⟨Z2753,Z6497,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z386 72),Z3756,Z7347,(R u72 Z386 72)⟩,⟨Z1232,Z4600,Z1232,Z1232⟩,⟨(R u37 Z1961 37),(R Z5499 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2918 57),Z6758,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z560,Z4098,(R (R Z7624 u21 21) u85 85),Z560⟩,⟨(R u27 Z1401 27),(R Z4718 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),(R Z5739 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3144 121),Z6901,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4250,Z7790,(R u80 Z713 80)⟩,⟨Z1541,Z5124,Z1541,Z1541⟩,⟨(R Z2430 u112 112),Z6068,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3276,Z7026,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z7228,(R u65 Z68 65)⟩,⟨(R u82 Z1026 82),Z4450,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1814 u100 100),(R Z5401 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2795,Z6590,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z417 1),Z3817,Z7371,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4632,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2000 101),(R Z5571 u112 112),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),(R (R Z6808 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4132,Z7657,(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1468 u21 21),(R Z4962 u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2276,(R (R Z5843 u56 56) u112 112),Z2276,Z2276⟩,⟨Z3186,Z6924,Z3186,Z3186⟩⟩,⟨⟨(R u80 Z754 80),Z4292,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1560 27),(R Z5172 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z6162,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3311 u112 112),Z7058,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7263,(R u65 Z127 65)⟩,⟨Z1141,Z4490,Z1141,Z1141⟩,⟨(R u37 Z1883 37),Z5428,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2831 u56 56),Z6702,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z481,Z3866,(R (R Z7576 u21 21) u85 85),Z481⟩,⟨(R u82 Z1347 82),(R Z4662 u112 112),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2112,(R Z5618 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z6830,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z665,Z4170,Z7703,Z665⟩,⟨Z1504,(R (R Z5038 u56 56) u112 112),Z1504,Z1504⟩,⟨Z2332,(R Z5871 u56 56),Z2332,Z2332⟩,⟨Z3205,Z6971,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4326,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1598 91),Z5191,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2620,Z6262,Z2620,Z2620⟩,⟨Z3372,Z7110,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7144,(R u65 Z20 65)⟩,⟨(R u82 Z929 82),Z4374,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u80 Z1649 80),Z5255,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2700,(R (R Z6430 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z285 72),Z3718,(R (R Z7329 u21 21) u85 85),(R u72 Z285 72)⟩,⟨Z1201,(R Z4538 u56 56),Z1201,Z1201⟩,⟨(R u101 Z1934 101),Z5463,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2894,Z6739,Z2894,Z2894⟩⟩,⟨⟨(R u27 Z522 27),Z4066,(R (R Z7602 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z4696 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2159 108),(R Z5691 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3105,Z6871,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z699 80),Z4220,Z7762,(R u80 Z699 80)⟩,⟨Z1528,Z5093,Z1528,Z1528⟩,⟨Z2388,Z6017,Z2388,Z2388⟩,⟨Z3258,Z7003,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7186,(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z4414,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1759 u100 100),(R Z5336 u56 56),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6535,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z391 72),Z3762,Z7353,(R u72 Z391 72)⟩,⟨(R u72 Z1237 72),(R Z4608 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4106 u56 56),(R (R Z7631 u21 21) u85 85),(R Z586 u16 16)⟩,⟨(R u91 Z1421 91),Z4726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2211,(R Z5749 u56 56),Z2211,Z2211⟩,⟨Z3158,Z6907,Z3158,Z3158⟩⟩,⟨⟨Z722,Z4258,Z7806,Z722⟩,⟨Z1545,Z5132,Z1545,Z1545⟩,⟨Z2434,Z6092,Z2434,Z2434⟩,⟨(R Z3288 u56 56),Z7034,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7233,Z88⟩,⟨Z1095,Z4458,Z1095,Z1095⟩,⟨(R u36 Z1822 36),Z5405,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2799,Z6606,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z443 65),Z3824,Z7376,(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4640,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5582 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4140,Z7664,(R u80 Z608 80)⟩,⟨Z1477,(R Z4984 u112 112),Z1477,Z1477⟩,⟨(R u37 Z2291 37),(R Z5850 u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3193,Z6930,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z759 80),(R Z4300 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1570 27),(R Z5176 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2552 52),(R (R Z6182 u21 21) u85 85),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨(R Z3315 u112 112),(R (R Z7095 u21 21) u85 85),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3637,Z7269,(R u36 Z161 36)⟩,⟨Z1155,(R Z4500 u56 56),Z1155,Z1155⟩,⟨(R u101 Z1890 101),(R Z5436 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2840,Z6715,Z2840,Z2840⟩⟩,⟨⟨Z492,Z3875,(R (R Z7580 u21 21) u85 85),Z492⟩,⟨Z1352,(R Z4667 u112 112),Z1352,Z1352⟩,⟨Z2126,(R Z5635 u112 112),Z2126,Z2126⟩,⟨(R u121 Z2982 121),Z6842,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z670,(R Z4176 u56 56),Z7735,Z670⟩,⟨Z1508,Z5049,Z1508,Z1508⟩,⟨Z2348,Z5958,Z2348,Z2348⟩,⟨Z3209,Z6976,Z3209,Z3209⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4338,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1617,Z5211,Z1617,Z1617⟩,⟨(R Z2641 u116 116),(R (R Z6401 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3378,Z7118,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3447,Z7151,(R u65 Z24 65)⟩,⟨(R u82 Z933 82),Z4386,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5278 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2712 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3743,Z7333,(R Z321 u8 8)⟩,⟨Z1212,Z4544,Z1212,Z1212⟩,⟨(R u101 Z1938 101),(R Z5484 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2901,Z6746,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z544 91),Z4076,(R (R Z7607 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z4704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2168,(R Z5703 u56 56),Z2168,Z2168⟩,⟨(R u57 Z3118 57),Z6877,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z703,Z4230,Z7774,Z703⟩,⟨Z1533,Z5100,Z1533,Z1533⟩,⟨Z2401,Z6030,Z2401,Z2401⟩,⟨Z3263,Z7008,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R (R Z7217 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z985,Z4426,Z985,Z985⟩,⟨Z1763,(R Z5366 u112 112),Z1763,Z1763⟩,⟨Z2784,Z6549,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z395 72),Z3787,Z7359,(R u72 Z395 72)⟩,⟨Z1242,Z4616,Z1242,Z1242⟩,⟨(R u101 Z1985 101),Z5519,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2936 121),Z6770,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4114,Z7644,(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z4906,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2253 108),(R Z5807 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3173,Z6914,Z3173,Z3173⟩⟩,⟨⟨Z739,Z4270,Z7811,Z739⟩,⟨Z1549,Z5136,Z1549,Z1549⟩,⟨Z2449,Z6126,Z2449,Z2449⟩,⟨Z3294,Z7042,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,Z7242,(R u1 Z100 1)⟩,⟨Z1115,Z4466,Z1115,Z1115⟩,⟨(R u36 Z1831 36),(R Z5413 u56 56),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2803,Z6618,Z2803,Z2803⟩⟩,⟨⟨Z459,Z3835,Z7387,Z459⟩,⟨Z1307,(R Z4650 u112 112),Z1307,Z1307⟩,⟨Z2064,Z5593,Z2064,Z2064⟩,⟨(R u57 Z2953 57),Z6819,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z640,Z4148,Z7676,Z640⟩,⟨(R Z1495 u85 85),Z4999,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2311 101),Z5854,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3197,(R (R Z6961 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4308,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1584 91),Z5180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2577 82),Z6222,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3326,(R (R Z7099 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3656,Z7280,(R Z191 u100 100)⟩,⟨(R Z1170 u21 21),Z4508,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1894 101),Z5441,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,Z6721,Z2850,Z2850⟩⟩,⟨⟨Z499,Z3881,(R (R Z7586 u21 21) u85 85),Z499⟩,⟨(R u27 Z1365 27),Z4674,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2137,Z5645,Z2137,Z2137⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6848,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,Z4184,Z7740,Z678⟩,⟨Z1512,Z5061,Z1512,Z1512⟩,⟨(R Z2354 u38 38),Z5965,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3232,Z6982,Z3232,Z3232⟩⟩,⟨⟨(R u82 Z914 82),Z4348,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1628,Z5220,Z1628,Z1628⟩,⟨Z2646,(R (R Z6406 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3385,Z7128,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7135,(R u1 Z5 1)⟩,⟨(R u82 Z922 82),Z4358,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1635 80),Z5235,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2656 52),(R (R Z6414 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3666,Z7291,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z4522,Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z5452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2856,Z6728,Z2856,Z2856⟩⟩,⟨⟨Z508,Z4050,(R (R Z7592 u21 21) u85 85),Z508⟩,⟨(R u91 Z1380 91),Z4684,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,(R Z5656 u112 112),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6855,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z689,Z4198,Z7747,Z689⟩,⟨Z1517,Z5082,Z1517,Z1517⟩,⟨(R Z2377 u112 112),(R (R Z5980 u21 21) u85 85),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3241,Z6993,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7176,(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z4398,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5296 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),Z6458,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,Z3750,Z7340,Z352⟩,⟨Z1228,(R Z4594 u112 112),Z1228,Z1228⟩,⟨Z1958,(R Z5493 u112 112),Z1958,Z1958⟩,⟨(R Z2910 u116 116),Z6754,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,(R (R Z7620 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),(R Z4712 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2197 108),(R Z5735 u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),Z6892,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4244,Z7786,(R u80 Z710 80)⟩,⟨Z1538,(R Z5120 u112 112),Z1538,Z1538⟩,⟨Z2425,Z6064,Z2425,Z2425⟩,⟨Z3270,Z7015,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7225 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R u52 Z1008 52),(R Z4444 u112 112),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1811,(R Z5393 u56 56),Z1811,Z1811⟩,⟨Z2792,Z6570,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z402 72),Z3813,Z7367,(R u72 Z402 72)⟩,⟨(R u72 Z1247 72),Z4626,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z1997 101),(R (R Z5568 u56 56) u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2941 121),Z6778,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4126,Z7652,(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1430 91),Z4940,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5832 u56 56),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3181,Z6921,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z751 80),(R Z4286 u112 112),Z7846,(R u80 Z751 80)⟩,⟨(R u27 Z1554 27),(R Z5165 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6134,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,Z7050,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7255,(R u65 Z118 65)⟩,⟨(R u82 Z1138 82),Z4482,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1879 37),(R Z5424 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2827 u56 56),Z6626,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z475,Z3861,(R (R Z7572 u21 21) u85 85),Z475⟩,⟨(R Z1331 u18 18),(R (R Z4658 u56 56) u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2102 121),Z5602,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z6826,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z651,(R Z4164 u112 112),Z7696,Z651⟩,⟨Z1501,(R Z5029 u112 112),Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R Z5865 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3202,(R (R Z6968 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4320,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1592 91),(R Z5188 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),Z6257,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,(R (R Z7106 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,Z7140,(R u1 Z11 1)⟩,⟨(R u82 Z926 82),Z4366,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u80 Z1646 80),(R Z5251 u112 112),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R (R Z6420 u21 21) u85 85),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3694,(R (R Z7323 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z4532,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1904 101),(R Z5460 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2888,Z6736,Z2888,Z2888⟩⟩,⟨⟨Z512,Z4058,(R (R Z7597 u21 21) u85 85),Z512⟩,⟨(R u91 Z1384 91),Z4692,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2156 108),Z5675,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u108 Z3094 108),Z6861,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z694 u16 16),Z4208,Z7758,(R Z694 u16 16)⟩,⟨Z1522,Z5089,Z1522,Z1522⟩,⟨(R Z2381 u112 112),Z5998,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3251,Z6999,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,Z7180,(R u65 Z33 65)⟩,⟨(R u91 Z964 91),(R Z4408 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 Z1726 36),Z5328,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2758,Z6528,Z2758,Z2758⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3758,Z7348,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u72 Z1233 72),Z4602,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u37 Z1962 37),(R Z5503 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2924 57),Z6759,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z565,Z4100,(R (R Z7625 u21 21) u85 85),Z565⟩,⟨(R u27 Z1402 27),(R Z4720 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),(R Z5743 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3149 121),(R (R Z6904 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z715,Z4252,Z7795,Z715⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨(R Z2431 u112 112),Z6070,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3277,Z7028,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3578,Z7229,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1027 82),Z4452,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1815 u100 100),(R Z5402 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2796,Z6592,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z3818,Z7372,(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4634 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2009,Z5572,Z2009,Z2009⟩,⟨(R u121 Z2945 121),(R (R Z6809 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,Z4134,Z7658,Z605⟩,⟨(R Z1469 u21 21),Z4964,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),(R (R Z5847 u56 56) u112 112),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3187,Z6926,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z755 80),Z4294,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1564 27),(R Z5173 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z6166,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3312,Z7059,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7264,(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),Z4492,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1885 37),Z5431,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2834,Z6704,Z2834,Z2834⟩⟩,⟨⟨Z484,Z3868,(R (R Z7577 u21 21) u85 85),Z484⟩,⟨(R u82 Z1348 82),(R Z4664 u112 112),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2117,(R Z5621 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z6833,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4172,Z7720,Z666⟩,⟨Z1505,(R Z5039 u112 112),Z1505,Z1505⟩,⟨Z2341,Z5874,Z2341,Z2341⟩,⟨Z3206,Z6972,Z3206,Z3206⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4328,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1603,Z5192,Z1603,Z1603⟩,⟨Z2632,Z6264,Z2632,Z2632⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,Z7146,(R u65 Z21 65)⟩,⟨(R u82 Z930 82),Z4376,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u80 Z1651 80),Z5256,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2703 37),(R (R Z6432 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z289 72),Z3719,(R (R Z7330 u21 21) u85 85),(R u72 Z289 72)⟩,⟨Z1202,(R Z4539 u56 56),Z1202,Z1202⟩,⟨(R u101 Z1935 101),(R Z5474 u112 112),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2895,Z6740,Z2895,Z2895⟩⟩,⟨⟨(R u27 Z524 27),Z4070,(R (R Z7603 u21 21) u85 85),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),Z4698,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2160,(R Z5694 u56 56),Z2160,Z2160⟩,⟨(R u57 Z3106 57),Z6872,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4224,Z7770,(R u80 Z700 80)⟩,⟨Z1530,(R Z5095 u112 112),Z1530,Z1530⟩,⟨Z2389,Z6018,Z2389,Z2389⟩,⟨Z3259,Z7004,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7187,(R u1 Z37 1)⟩,⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1760 u100 100),Z5337,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6536,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3763,Z7354,(R u72 Z392 72)⟩,⟨Z1238,Z4610,Z1238,Z1238⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),Z6767,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4107 u56 56),Z7633,(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z4728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2214,(R (R Z5798 u56 56) u112 112),Z2214,Z2214⟩,⟨Z3160,Z6908,Z3160,Z3160⟩⟩,⟨⟨Z724,Z4262,Z7807,Z724⟩,⟨Z1546,Z5133,Z1546,Z1546⟩,⟨Z2437,Z6094,Z2437,Z2437⟩,⟨(R Z3290 u56 56),Z7035,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z7235,(R u1 Z89 1)⟩,⟨Z1109,Z4460,Z1109,Z1109⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5408 u56 56),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2800,Z6608,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z447 65),Z3825,Z7383,(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4642,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u72 Z2047 72),Z5587,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2950 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4142,Z7665,(R u108 (R u80 Z609 80) 108)⟩,⟨Z1483,Z4993,Z1483,Z1483⟩,⟨(R u101 Z2304 101),(R Z5851 u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3194,Z6931,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z760 80),Z4302,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1571 27),(R Z5177 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2553 52),Z6196,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨(R Z3316 u112 112),(R (R Z7096 u21 21) u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3641,Z7270,(R Z162 u8 8)⟩,⟨Z1156,Z4502,Z1156,Z1156⟩,⟨(R u101 Z1891 101),Z5437,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,(R (R Z6718 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z495,Z3876,(R (R Z7582 u21 21) u85 85),Z495⟩,⟨(R u82 Z1353 82),(R Z4668 u112 112),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2134,(R Z5636 u112 112),Z2134,Z2134⟩,⟨Z2998,Z6843,Z2998,Z2998⟩⟩,⟨⟨Z671,Z4178,Z7736,Z671⟩,⟨Z1509,(R Z5052 u56 56),Z1509,Z1509⟩,⟨(R Z2350 u38 38),Z5961,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3210,Z6977,Z3210,Z3210⟩⟩,⟨⟨(R u82 Z910 82),(R Z4342 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1621,Z5214,Z1621,Z1621⟩,⟨(R Z2642 u116 116),(R (R Z6402 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3380,Z7119,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z7160,(R u65 Z25 65)⟩,⟨(R u82 Z934 82),Z4388,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5285 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2714 37),(R (R Z6443 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3745,Z7334,(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4546,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),Z5487,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2905,Z6748,Z2905,Z2905⟩⟩,⟨⟨(R u91 Z546 91),Z4078,(R (R Z7609 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1394,Z4706,Z1394,Z1394⟩,⟨Z2170,Z5705,Z2170,Z2170⟩,⟨(R u57 Z3123 57),(R (R Z6888 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z704,Z4232,Z7775,Z704⟩,⟨Z1534,(R Z5108 u112 112),Z1534,Z1534⟩,⟨Z2403,(R (R Z6050 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3264,Z7010,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R Z7218 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z989,Z4428,Z989,Z989⟩,⟨Z1765,(R Z5369 u56 56),Z1765,Z1765⟩,⟨Z2786,Z6551,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3794,Z7360,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u72 Z1243 72),Z4618,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u101 Z1986 101),Z5526,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2937 121),Z6771,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4116,Z7646,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),Z4909,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),(R Z5812 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3174,Z6915,Z3174,Z3174⟩⟩,⟨⟨Z742,Z4272,Z7815,Z742⟩,⟨Z1550,(R Z5141 u112 112),Z1550,Z1550⟩,⟨(R (R Z2457 u16 16) u44 44),Z6128,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3295,Z7043,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,Z7248,(R u1 Z101 1)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4468,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z5414 u56 56),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2804,Z6621,Z2804,Z2804⟩⟩,⟨⟨Z460,Z3854,(R (R Z7567 u21 21) u85 85),Z460⟩,⟨Z1319,(R Z4652 u112 112),Z1319,Z1319⟩,⟨(R u57 Z2067 57),(R Z5594 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z642,Z4154,Z7688,Z642⟩,⟨Z1496,Z5000,Z1496,Z1496⟩,⟨(R u101 Z2313 101),(R Z5857 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3198,(R (R Z6962 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z806 80),Z4310,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z6226,Z2584,Z2584⟩,⟨Z3331,(R (R Z7101 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3658,Z7281,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1181,Z4510,Z1181,Z1181⟩,⟨(R u101 Z1895 101),Z5442,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2852,Z6722,Z2852,Z2852⟩⟩,⟨⟨Z501,Z3883,(R (R Z7587 u21 21) u85 85),Z501⟩,⟨(R u27 Z1372 27),Z4676,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2144 108),(R Z5647 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6850,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,Z4186,Z7742,Z679⟩,⟨Z1513,Z5065,Z1513,Z1513⟩,⟨Z2361,Z5966,Z2361,Z2361⟩,⟨Z3233,Z6983,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z916 82),Z4350,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1629 u16 16),Z5221,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2649 52),(R (R Z6408 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3386,Z7129,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z7136,(R u1 Z7 1)⟩,⟨(R u82 Z923 82),Z4360,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u80 Z1640 80),(R Z5240 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 (R u36 Z2657 36) 52),(R (R Z6417 u21 21) u85 85),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3670,(R (R Z7320 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R Z4526 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z5455,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2857,Z6729,Z2857,Z2857⟩⟩,⟨⟨Z509,Z4052,(R (R Z7594 u21 21) u85 85),Z509⟩,⟨(R u91 Z1381 91),Z4686,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2152,(R Z5659 u56 56),Z2152,Z2152⟩,⟨Z3052,Z6857,Z3052,Z3052⟩⟩,⟨⟨Z690,Z4200,Z7754,Z690⟩,⟨Z1518,Z5083,Z1518,Z1518⟩,⟨(R Z2378 u112 112),Z5985,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3245,Z6995,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7177,(R u65 Z30 65)⟩,⟨(R u27 Z947 27),Z4400,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5297 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),Z6461,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3752,Z7343,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1229,(R Z4596 u112 112),Z1229,Z1229⟩,⟨(R u37 Z1959 37),(R Z5495 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2911 u116 116),Z6755,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4094 u112 112),(R (R Z7621 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z4714 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2198 108),(R Z5736 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),Z6896,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4246,Z7788,(R u80 Z711 80)⟩,⟨Z1539,Z5121,Z1539,Z1539⟩,⟨Z2427,Z6065,Z2427,Z2427⟩,⟨Z3271,Z7022,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R (R Z7226 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R u82 Z1016 82),Z4446,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1812 u100 100),(R (R Z5399 u56 56) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2793,Z6571,Z2793,Z2793⟩⟩,⟨⟨Z406,Z3814,Z7368,Z406⟩,⟨Z1249,Z4628,Z1249,Z1249⟩,⟨(R u101 Z1998 101),(R Z5569 u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2942 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4127,Z7654,(R u80 Z602 80)⟩,⟨Z1446,(R Z4948 u56 56),Z1446,Z1446⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R Z5839 u56 56) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3182,Z6922,Z3182,Z3182⟩⟩,⟨⟨(R u80 Z752 80),(R Z4288 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1558 27),(R Z5168 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2497 57),Z6137,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3305,(R (R Z7055 u21 21) u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,Z7257,(R u65 Z125 65)⟩,⟨(R u82 Z1139 82),(R Z4486 u112 112),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1880 37),Z5426,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u56 56),Z6662,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z478,Z3863,(R (R Z7573 u21 21) u85 85),Z478⟩,⟨(R u82 Z1344 82),(R (R Z4659 u56 56) u112 112),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2106 121),(R Z5604 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z6827,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z656,Z4166,Z7699,Z656⟩,⟨Z1502,(R Z5032 u56 56),Z1502,Z1502⟩,⟨Z2325,(R Z5869 u56 56),Z2325,Z2325⟩,⟨Z3203,(R (R Z6969 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z815 80),Z4322,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1596 91),(R Z5189 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,Z6258,Z2594,Z2594⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7142,(R u1 Z18 1)⟩,⟨(R u82 Z927 82),Z4370,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1647,Z5252,Z1647,Z1647⟩,⟨(R u52 (R u36 Z2667 36) 52),(R (R Z6425 u21 21) u85 85),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3696,(R (R Z7324 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,Z4534,Z1199,Z1199⟩,⟨(R u101 Z1932 101),Z5461,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2889,Z6737,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R (R Z7599 u21 21) u85 85),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),(R Z4693 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2157 108),(R (R Z5689 u56 56) u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3097 108),Z6862,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4210,Z7760,(R Z695 u16 16)⟩,⟨Z1526,Z5090,Z1526,Z1526⟩,⟨Z2382,Z6000,Z2382,Z2382⟩,⟨Z3252,Z7000,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7182,(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4410,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),(R Z5333 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2771,Z6533,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3759,Z7350,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1235 72),Z4604,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z1969 37),(R Z5504 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2929 57),Z6761,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z567,Z4102,(R (R Z7626 u21 21) u85 85),Z567⟩,⟨(R u27 Z1403 27),Z4722,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2205 108),(R Z5747 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3150 121),Z6905,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z716,Z4254,Z7803,Z716⟩,⟨Z1543,Z5127,Z1543,Z1543⟩,⟨(R Z2432 u112 112),Z6072,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3280,Z7029,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7230,(R u65 Z70 65)⟩,⟨(R u82 Z1029 82),(R Z4454 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨Z2797,Z6594,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z437 65),Z3820,Z7374,(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4636 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2011,Z5574,Z2011,Z2011⟩,⟨Z2946,(R (R Z6810 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z606 108),Z4136,Z7661,(R u108 Z606 108)⟩,⟨Z1470,(R Z4975 u56 56),Z1470,Z1470⟩,⟨(R u37 Z2285 37),(R (R Z5848 u56 56) u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3188,Z6927,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z757 80),Z4296,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1565 27),(R (R Z5174 u56 56) u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z6171,Z2537,Z2537⟩,⟨(R Z3313 u112 112),Z7060,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7266,(R u65 Z130 65)⟩,⟨Z1148,Z4494,Z1148,Z1148⟩,⟨(R (R u37 Z1888 37) u38 38),Z5432,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2837,Z6713,Z2837,Z2837⟩⟩,⟨⟨Z488,Z3873,(R (R Z7578 u21 21) u85 85),Z488⟩,⟨(R u82 Z1350 82),(R Z4665 u112 112),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2122,Z5630,Z2122,Z2122⟩,⟨(R u121 Z2980 121),Z6839,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z668,(R Z4174 u56 56),Z7721,Z668⟩,⟨Z1506,(R Z5040 u112 112),Z1506,Z1506⟩,⟨Z2342,Z5918,Z2342,Z2342⟩,⟨Z3207,Z6973,Z3207,Z3207⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4334,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1606,(R Z5201 u112 112),Z1606,Z1606⟩,⟨Z2636,Z6269,Z2636,Z2636⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7149,(R u65 Z22 65)⟩,⟨(R u82 Z931 82),Z4378,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u80 Z1652 80),(R Z5261 u112 112),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2706 37),(R (R Z6438 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z298,Z3722,(R (R Z7331 u21 21) u85 85),Z298⟩,⟨Z1203,(R Z4540 u56 56),Z1203,Z1203⟩,⟨(R u101 Z1936 101),Z5479,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2899,Z6743,Z2899,Z2899⟩⟩,⟨⟨(R u27 Z531 27),Z4072,(R (R Z7604 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z4700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2161,Z5699,Z2161,Z2161⟩,⟨(R u57 Z3112 57),Z6873,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4226 u112 112),Z7771,(R u80 Z701 80)⟩,⟨Z1531,(R Z5098 u56 56),Z1531,Z1531⟩,⟨Z2392,Z6019,Z2392,Z2392⟩,⟨Z3260,Z7006,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R (R Z7215 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),Z4422,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u100 100),Z5339,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2778 u38 38),Z6538,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3764,Z7356,(R u80 (R u72 Z393 72) 80)⟩,⟨Z1240,Z4612,Z1240,Z1240⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),Z6768,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4110,Z7637,(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),Z4730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2222,(R Z5799 u112 112),Z2222,Z2222⟩,⟨Z3166,Z6909,Z3166,Z3166⟩⟩,⟨⟨Z735,Z4264,Z7809,Z735⟩,⟨Z1547,(R Z5134 u56 56),Z1547,Z1547⟩,⟨Z2438,(R (R Z6117 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3291,(R (R Z7040 u21 21) u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z7236,(R u1 Z92 1)⟩,⟨Z1110,Z4462,Z1110,Z1110⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5409,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2801,Z6610,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),Z3830,Z7385,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4646,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2053 72),(R Z5591 u112 112),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u57 Z2951 57),(R (R Z6816 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4144,Z7673,(R u108 (R u80 Z610 80) 108)⟩,⟨Z1489,(R Z4995 u112 112),Z1489,Z1489⟩,⟨(R u101 Z2307 101),(R Z5852 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3195,(R (R Z6959 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z765,Z4304,Z765,Z765⟩,⟨(R u27 Z1572 27),Z5178,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,Z6202,Z2573,Z2573⟩,⟨Z3317,(R (R Z7097 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3642,Z7271,(R u72 Z173 72)⟩,⟨Z1157,Z4504,Z1157,Z1157⟩,⟨(R u101 Z1892 101),(R Z5439 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2847,Z6719,Z2847,Z2847⟩⟩,⟨⟨Z497,Z3879,(R (R Z7583 u21 21) u85 85),Z497⟩,⟨Z1356,(R Z4670 u112 112),Z1356,Z1356⟩,⟨Z2135,(R Z5639 u56 56),Z2135,Z2135⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6845,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z676,Z4180,Z7738,Z676⟩,⟨Z1510,(R Z5053 u56 56),Z1510,Z1510⟩,⟨(R Z2351 u38 38),Z5962,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z911 82),(R Z4344 u112 112),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1624,(R Z5215 u112 112),Z1624,Z1624⟩,⟨(R Z2644 u116 116),(R (R Z6403 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3382,Z7122,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7161,(R u65 Z26 65)⟩,⟨(R u82 Z935 82),Z4390,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5292 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z6446 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3746,Z7335,(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4548,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),(R (R Z5490 u56 56) u112 112),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2907 u116 116),(R (R Z6751 u21 21) u85 85),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z4080,(R (R Z7610 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z4708,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2193 u44 44),(R Z5718 u112 112),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3132 121),Z6889,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z707,Z4234,Z7782,Z707⟩,⟨Z1535,(R Z5111 u56 56),Z1535,Z1535⟩,⟨Z2404,(R (R Z6051 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3265,Z7011,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R (R Z7219 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z995,Z4434,Z995,Z995⟩,⟨(R u36 Z1773 36),Z5371,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2788,Z6562,Z2788,Z2788⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3799,Z7361,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u72 Z1244 72),Z4620,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1987 101),Z5529,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2938 121),Z6773,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4118,Z7647,(R u80 Z592 80)⟩,⟨(R u91 Z1427 91),(R Z4914 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),(R Z5813 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3175,Z6916,Z3175,Z3175⟩⟩,⟨⟨(R Z745 u16 16),Z4278,Z7816,(R Z745 u16 16)⟩,⟨Z1551,(R Z5144 u56 56),Z1551,Z1551⟩,⟨(R (R Z2458 u16 16) u44 44),Z6129,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3297,Z7044,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7249,(R u65 Z115 65)⟩,⟨(R u82 Z1132 82),Z4470,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5415,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2805,Z6622,Z2805,Z2805⟩⟩,⟨⟨Z471,Z3858,(R (R Z7568 u21 21) u85 85),Z471⟩,⟨(R Z1328 u18 18),(R Z4654 u112 112),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u121 Z2093 121),Z5595,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),Z6821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z643,Z4156,Z7691,Z643⟩,⟨(R Z1498 u85 85),(R Z5005 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2316 101),(R Z5858 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3199,(R (R Z6963 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4312,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1586 91),(R Z5183 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2585 82),Z6246,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3333,(R (R Z7102 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3660,Z7282,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1183,Z4512,Z1183,Z1183⟩,⟨(R u101 Z1896 101),Z5443,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2853,Z6723,Z2853,Z2853⟩⟩,⟨⟨Z504,Z3885,(R (R Z7588 u21 21) u85 85),Z504⟩,⟨(R u27 Z1377 27),(R Z4678 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),(R Z5648 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6851,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4188,Z7743,Z680⟩,⟨Z1514,(R Z5066 u112 112),Z1514,Z1514⟩,⟨Z2365,Z5968,Z2365,Z2365⟩,⟨Z3234,Z6986,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z918 82),Z4352,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1630 u16 16),Z5223,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 (R u36 Z2650 36) 52),(R (R Z6409 u21 21) u85 85),(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,⟨Z3388,Z7131,Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39651 ok39651)
