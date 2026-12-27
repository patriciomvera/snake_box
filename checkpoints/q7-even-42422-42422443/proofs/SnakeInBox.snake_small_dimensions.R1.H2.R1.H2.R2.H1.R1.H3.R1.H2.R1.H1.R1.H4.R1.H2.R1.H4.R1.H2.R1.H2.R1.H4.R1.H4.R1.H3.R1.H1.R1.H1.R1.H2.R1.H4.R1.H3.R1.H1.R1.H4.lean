import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s34851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 1144050657881211000) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1112497969947000858) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7305604288900155785236) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 1695887) (lf 5239505895649074839560) (lf 1695887) (lf 1695887)) (node (lf 16174948529) (lf 9445723842328297963546) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 8855446056262632734764) (lf 16711622809) (lf 16711622809)) (node (lf 16711868569) (lf 9445615746041636225032) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 9445669822222513602628) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 1135014320561684532) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 999897532694511624) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938719) (lf 8117459182130410602508) (lf 52232909938719) (lf 52232909938719)) (lf 141304358904001))) (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 163831125213218) (lf 98967589650476) (lf 163831125213218) (lf 163831125213218)) (node (lf 114912455614601) (lf 14765416540) (lf 114912455614601) (lf 114912455614601)) (node (lf 8120999977) (lf 8191147083631627206676) (lf 8120999977) (lf 8120999977))) (node (node (lf 918820095354028164) (lf 3449251) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482931) (lf 8855464061865049227292) (lf 1482931) (lf 1482931)) (node (lf 1080987069898653896) (lf 6936615357632695353352) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859795) (lf 114362363281476) (lf 1859795) (lf 1859795))) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 8412616123096857378880) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867118911640) (lf 7231763265011608305676) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153060609606975708)) (node (node (lf 52231030431759) (lf 1144021520621748288) (lf 52231030431759) (lf 52231030431759)) (node (lf 96718788228421268288241712) (lf 882803942651101196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332690051153) (lf 8191020979543525720078) (lf 53332690051153) (lf 53332690051153)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 103365905588364) (lf 136351925076026) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695939) (lf 891816092325429308) (lf 1695939) (lf 1695939)) (node (lf 200118633267244) (lf 9445669795834234535956) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 8486403086197690269736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 9445399573259522048008) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 7305793455477668479024) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404368998033204142098) (lf 963877533915988008) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187765) (lf 8855473093253559795784) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810525) (lf 6493947545257412608012) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 10671595673) (lf 1026937276360065108) (lf 10671595673) (lf 10671595673)) (node (lf 1597507) (lf 882783596854009870) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 120955809267726) (lf 17248821471) (lf 17248821471)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1112503470458011718) (lf 1695823) (lf 1695823)) (node (lf 1080992568866095278) (lf 7305757414586021543962) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 83418980840616371454885892) (lf 15302418532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856248573974) (lf 122054918258696) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8117450201319434911804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569883) (lf 1116999921515298860) (lf 51131384569883) (lf 51131384569883)) (node (lf 7084401006900703232156) (lf 806221308240166920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709890928797) (lf 7305703363693911605260) (lf 123709890928797) (lf 123709890928797)) (lf 70926889525313)) (node (node (lf 124256760676515) (lf 1117015865977405536) (lf 124256760676515) (lf 124256760676515)) (node (lf 8412670172896167502018) (lf 882803943187972116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 8191237152325639897102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 94568469331996) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416071) (lf 1112503467505221658) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 9445426601454356086804) (lf 6913040457) (lf 6913040457))) (node (node (lf 900812294652502150) (lf 3260781) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607917) (lf 9297915703657241051164) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 6493884492663606050824) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 756690503801831452) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 8855473077860397006892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711852233) (lf 9445624753240890982408) (lf 16711852233) (lf 16711852233)) (node (lf 8658067549) (lf 8117504250012521594950) (lf 8658067549) (lf 8658067549))) (node (node (lf 14832345237) (lf 1008913531397734458) (lf 14832345237) (lf 14832345237)) (node (lf 12819325103) (lf 806222408020246540) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664121374) (lf 8191291194421656813580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686305))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 401453) (lf 123156845821996) (lf 401453) (lf 401453)) (node (lf 13490495625) (lf 882803945067020336) (lf 13490495625) (lf 13490495625)) (node (lf 7583899689) (lf 8117414150532183326740) (lf 7583899689) (lf 7583899689))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 7895981169550786134046) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586323) (lf 8117206978352254140424) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 114362497499206) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 878307491057238046) (lf 1253525) (lf 1253525)) (node (lf 68723570860085) (lf 8855464081656258527296) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087579) (lf 8190993956846249820172) (lf 6376087579) (lf 6376087579)) (lf 1139548161054572732)) (node (node (lf 10671579287) (lf 1008916280780783688) (lf 10671579287) (lf 10671579287)) (node (lf 11806492703664571351088) (lf 936847138179645452) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585320401457348688) (lf 6936669404126758780942) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (node (lf 1794243) (lf 891820490371940420) (lf 1794243) (lf 1794243)) (node (lf 17114734827) (lf 103364428267546) (lf 17114734827) (lf 17114734827))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 9298113868637915480104) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 7231817306008113594376) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 9445615768031868780592) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 1116999921246863400) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021037) (lf 9298185957018279116896) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 7674539165976971395084) (lf 68725718605853) (lf 68725718605853)) (lf 70927023841377)) (node (node (lf 15100797081) (lf 1135023667417153620) (lf 15100797081) (lf 15100797081)) (node (lf 1630403) (lf 891811142040076302) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 7674638246268285353998) (lf 141302345474257) (lf 141302345474257)) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 1153030368271532102) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 7674728324857902694426) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 16107724912) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 7084387488397454164012) (lf 8120705081) (lf 8120705081)) (node (lf 14967038103) (lf 7305703361494888349704) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 8117459208518689669180) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 878307492130979886) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298010295745849426076) (lf 1112470480947937288) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976811344076) (lf 9445525676248111906828) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926620958785)) (node (node (lf 6912598055) (lf 1080989267981631588) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 1112503467102568468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958565) (lf 8191246159524894654478) (lf 958565) (lf 958565)) (lf 3359007)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 101166412513416) (lf 131951865233436) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535120437257) (lf 16577331248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145449) (lf 108861583835156) (lf 7584145449) (lf 7584145449))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 1080961229026328744) (lf 8855211860285916020764) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1513271053890756686) (lf 7674476113383164837896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007251) (lf 140749300564016) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 878307490923020316) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221082) (lf 9298276000423524368428) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101141145) (lf 8191345235418162102280) (lf 15101141145) (lf 15101141145)) (node (lf 114852675792889672658288700) (lf 9445723866517553774662) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 900827140743299136) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 12013633548) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579551) (lf 9445732841830971326476) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250817))) (node (node (node (lf 1597603) (lf 3293509) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 138550008840236) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 936847140595564592) (lf 745551) (lf 745551)) (node (lf 13282160192310947151912) (lf 8191237155624174780436) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1216014783430770703) (lf 3383707) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460757) (lf 6862963506918730334248) (lf 134702859460757) (lf 134702859460757)) (node (lf 8043744303020015894674) (lf 81372987424776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 120960238452816) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253513) (lf 1116999920575774750) (lf 1253513) (lf 1253513)) (node (lf 35738221977629) (lf 9372026958916594040896) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853203) (lf 6493920523659648335884) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634616894)) (node (node (lf 10671546511) (lf 1080973869248479299) (lf 10671546511) (lf 10671546511)) (node (lf 12953559225) (lf 1112511163147206668) (lf 12953559225) (lf 12953559225)) (node (lf 123710025212113) (lf 8117261024846317568014) (lf 123710025212113) (lf 123710025212113)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 116561655005256) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478226382986) (lf 990899682174271556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114734799) (lf 120956614574106) (lf 17114734799) (lf 17114734799))) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 8486529186987256873000) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 8191047997842755108872) (lf 14295802005) (lf 14295802005)) (node (lf 1040503) (lf 9445624775231123537968) (lf 1040503) (lf 1040503))) (node (node (lf 8043618171440365453450) (lf 878307491996762156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472885) (lf 9372026976508780085344) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725718556701) (lf 103363488743436) (lf 68725718556701) (lf 68725718556701)) (lf 70927023808577)) (node (node (lf 15101075613) (lf 1080981571400237142) (lf 15101075613) (lf 15101075613)) (node (lf 55531042054213) (lf 990890333842407438) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843409) (lf 7305757407988951777294) (lf 1843409) (lf 1843409)) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966989007) (lf 990906275217506384) (lf 14966989007) (lf 14966989007)) (node (lf 8657969233) (lf 7674737332057157451802) (lf 8657969233) (lf 8657969233))) (node (node (lf 7822230218758660702340) (lf 878287699444989976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 9150449846254446313516) (lf 12416622761) (lf 12416622761)) (node (lf 15101255893) (lf 7231970428395444469768) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 8191291220809935880252) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361557) (lf 878304193998700596) (lf 10537361557) (lf 10537361557)) (node (lf 4362592303) (lf 806241099449761800) (lf 4362592303) (lf 4362592303)) (node (lf 9298154428528259072156) (lf 8117414146134136815628) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 116061638510497148122693696)) (node (node (lf 15503532199) (lf 1080990367493259366) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1153057304226037780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369781444) (lf 9445669792535699652622) (lf 15369781444) (lf 15369781444)) (lf 3195179)))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1138821) (lf 1138821)) (node (lf 3959808035) (lf 131952670539816) (lf 3959808035) (lf 3959808035)) (node (lf 114912455614661) (lf 16577495108) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098341) (lf 7231916391796985692180) (lf 8121098341) (lf 8121098341))) (node (node (lf 147337511141389) (lf 3252619) (lf 147337511141389) (lf 147337511141389)) (node (lf 434227) (lf 8855392004271011168284) (lf 434227) (lf 434227)) (node (lf 1008921229322191048) (lf 5460875831733246869512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 120958896275516) (lf 2023635) (lf 2023635))) (node (node (lf 1261038683667218440) (lf 1008913529384468508) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126004372998078618) (lf 9298185932829023305780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008923978503880856) (lf 5682236762817187397644) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224719069) (lf 9445732879214366670928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414155484147122316) (lf 1035935129564659776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356260913) (lf 806241099718197260) (lf 35738356260913) (lf 35738356260913)) (node (lf 9371954918371161129118) (lf 7231790287708884205582) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506746634698944))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 136351522422836) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 999897535378866224) (lf 1679555) (lf 1679555)) (node (lf 8389533797) (lf 8191246162823429537812) (lf 8389533797) (lf 8389533797))) (node (node (lf 927837190347636870) (lf 13087473688) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098979476296319124) (lf 9371720700947792756776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995510293) (lf 7305577260705321746440) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 140752253354076) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859676187) (lf 878307491728326696) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810909) (lf 8486529204579442917448) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846151899) (lf 7674512144379207122956) (lf 16846151899) (lf 16846151899)) (lf 17249067199)) (node (node (lf 14966841503) (lf 1135017070347386952) (lf 14966841503) (lf 14966841503)) (node (lf 12953526449) (lf 12013649934) (lf 12953526449) (lf 12953526449)) (node (lf 17248821471) (lf 103363622961166) (lf 17248821471) (lf 17248821471)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3391829) (lf 4764852231) (lf 4764852231)) (node (lf 11879702671) (lf 125359358771296) (lf 11879702671) (lf 11879702671)) (node (lf 14832738501) (lf 1112511166905303108) (lf 14832738501) (lf 14832738501)) (node (lf 17114652847) (lf 7674638252865355120666) (lf 17114652847) (lf 17114652847))) (node (node (lf 46732801187861) (lf 15033524320) (lf 46732801187861) (lf 46732801187861)) (node (lf 1368215) (lf 9150620980841263448104) (lf 1368215) (lf 1368215)) (node (lf 9003002017000365523092) (lf 107761266884616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089207) (lf 9445723854422925869104) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025429) (lf 1026927928967725100) (lf 33537051025429) (lf 33537051025429)) (node (lf 103915996946589) (lf 9150666049822886068324) (lf 103915996946589) (lf 103915996946589)) (node (lf 12839492372788973043740) (lf 120955675049996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889590897)) (node (node (lf 1008911880251736216) (lf 1026943873429831776) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11953940565910645915652) (lf 12013699092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 9445579720543152078862) (lf 15772459235) (lf 15772459235)) (lf 3490073))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11216124835161333661736) (lf 6346436649659320827928) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1695943) (lf 1112511167710609488) (lf 1695943) (lf 1695943)) (node (lf 7583965233) (lf 8117504225823265783834) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838675991) (lf 900827138058944536) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 9298059827641410191404) (lf 12953526425) (lf 12953526425)) (node (lf 16711950551) (lf 7305793433487435923464) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 8191246189211708604484) (lf 17114816747) (lf 17114816747))) (node (node (lf 86322065875085) (lf 1008913530995081268) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341883) (lf 1112497968739041288) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 8117450174931155845132) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002305)) (node (node (lf 15503581351) (lf 1117024662070427760) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 882790193923776538) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913024071) (lf 84672327663636) (lf 6913024071) (lf 6913024071)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 1144052856904466556) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 936833390257528858) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 7674539170375017906196) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 900803497552822404) (lf 3178861) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607919) (lf 8264898035527627112476) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 9445732849527552720922) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546515) (lf 1116999920173121560) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 9298167914032467279916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101239497) (lf 7674737322161552801800) (lf 15101239497) (lf 15101239497)) (node (lf 9372081034554964132026) (lf 8191345268403510935620) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 1112511162878771208) (lf 12953575599) (lf 12953575599)) (node (lf 69825364418591) (lf 8191246158425383026700) (lf 69825364418591) (lf 69825364418591)) (lf 141304358772929))) (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 17181335680) (lf 13490512009) (lf 13490512009)) (node (lf 6778593321) (lf 7231970434992514236436) (lf 6778593321) (lf 6778593321))) (node (node (lf 918828891447050372) (lf 3506553) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1532083) (lf 9298239962830412316700) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 7231763262812585050120) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 120959433146436) (lf 1859763) (lf 1859763))) (node (node (lf 1253527) (lf 1144021518205829148) (lf 1253527) (lf 1253527)) (node (lf 68723839311931) (lf 8855446067257749012544) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 7305550241306580729868) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 10551960965571011592206) (lf 954873085252239432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601592) (lf 882782500765073420) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329693) (lf 9445399576558056931342) (lf 70925010329693) (lf 70925010329693)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 12617883788) (lf 138550948364346) (lf 12617883788) (lf 12617883788)) (node (lf 1794255) (lf 1112497972228702268) (lf 1794255) (lf 1794255)) (node (lf 200119438671916) (lf 9445723839029763080212) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 1515699) (lf 8855337967672552390696) (lf 1515699) (lf 1515699)) (node (lf 14295916693) (lf 84671522357256) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 7674728336952530599984) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501156891) (lf 1008913530189774888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187757) (lf 9150620998433449492552) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725987057755) (lf 6936669403027247153164) (lf 68725987057755) (lf 68725987057755)) (lf 2105473)) (node (node (lf 12953313437) (lf 1035944475614822484) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 882803942785318926) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 122055320911886) (lf 15101305041) (lf 15101305041)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 131956697071716) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 990900781685899334) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262452601006) (lf 7674692296060883664922) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 7084360466799689891884) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 140746616209416) (lf 14967038163) (lf 14967038163)) (node (lf 17249018101) (lf 8191237177614407335996) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 1135001672419401772) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401697964) (lf 1112466082901360648) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103322218653) (lf 7674638245168773726220) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 882786898811584532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 9445615749340171108366) (lf 1876069) (lf 1876069)) (lf 3293467)))) (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 98966515908636) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 999897533902471194) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040425) (lf 96766955749396) (lf 6913040425) (lf 6913040425))) (node (node (lf 900812294652502148) (lf 3309933) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 6641602571436743295004) (lf 132504104607913) (lf 132504104607913)) (node (lf 12396716473473078771784) (lf 6936606350433440595976) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023669) (lf 114361021104176) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 878296495806578716) (lf 14429642887) (lf 14429642887)) (node (lf 105016045559963) (lf 9150666019036560490540) (lf 105016045559963) (lf 105016045559963)) (node (lf 14295834777) (lf 8117504215927661133832) (lf 14295834777) (lf 14295834777)) (node (lf 8658067517) (lf 8191291226307494019142) (lf 8658067517) (lf 8658067517))) (node (node (lf 12684861581) (lf 1080971125435793466) (lf 12684861581) (lf 12684861581)) (node (lf 12819325087) (lf 1112467182681440268) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862871) (lf 9445669791436188024844) (lf 140202833862871) (lf 140202833862871)) (lf 141304224686273))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 4094009357) (lf 125355869110316) (lf 4094009357) (lf 4094009357)) (node (lf 14027399305) (lf 1112496871911751728) (lf 14027399305) (lf 14027399305)) (node (lf 8120770601) (lf 7305793440084505690132) (lf 8120770601) (lf 8120770601))) (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8190993954647226564616) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 120959567364166) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860077) (lf 9298185939426093072448) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107586587) (lf 9445372553860781031436) (lf 6107586587) (lf 6107586587)) (lf 1153060609204125884)) (node (node (lf 10671579279) (lf 1026930679290298440) (lf 10671579279) (lf 10671579279)) (node (lf 12953575613) (lf 1112503466565697548) (lf 12953575613) (lf 12953575613)) (node (lf 1585337444088922204) (lf 7231817309306648477710) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (node (lf 1925315) (lf 1112497972765573188) (lf 1925315) (lf 1925315)) (node (lf 16175161519) (lf 107762474844186) (lf 16175161519) (lf 16175161519))) (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 8412724196293774934056) (lf 2023609) (lf 2023609)) (node (lf 16443482325) (lf 7305604282303086018568) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 7674737344151785357360) (lf 16443547829) (lf 16443547829))) (node (node (lf 6862900449933387776138) (lf 1135014319756378152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021021) (lf 8855473106447699329120) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 8117261023746805940236) (lf 68725987057749) (lf 68725987057749)) (lf 70927023841345)) (node (node (lf 15101075615) (lf 1144030866671910996) (lf 15101075615) (lf 15101075615)) (node (lf 1728707) (lf 891790799531458574) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 8117360104038119899150) (lf 15101305041) (lf 15101305041)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302181903) (lf 1153057307581481030) (lf 5302181903) (lf 5302181903)) (node (lf 1056881) (lf 8117450182627737239578) (lf 1056881) (lf 1056881))) (node (node (lf 6641530511650192507012) (lf 16644595832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 8855274919476792344620) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 7674638242969750470664) (lf 14430036119) (lf 14430036119)) (node (lf 8523849851) (lf 8191246184813662093372) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478020865789331144716) (lf 1008913530592428078) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9298023808193998979228) (lf 806229004821676040) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265136760400524181660) (lf 7231970430594467725324) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926084087873)) (node (node (lf 11342766243) (lf 1117018065000661092) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 990873288056397844) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 9445624756539425865742) (lf 827461) (lf 827461)) (lf 3440927)))) (node (node (node (node (lf 548899) (lf 3440955) (lf 548899) (lf 548899)) (node (lf 828759099802173576) (lf 94569274638376) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4899512329) (lf 12617932860) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 114359142055956) (lf 8121016393) (lf 8121016393))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 9297933718055750565916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756680) (lf 8117197971152999383048) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007219) (lf 107764756545596) (lf 2007219) (lf 2007219))) (node (node (lf 1261021641035644936) (lf 900827138327379996) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1126004373065261234) (lf 9372062976718496792620) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711950489) (lf 9445723832432693313544) (lf 16711950489) (lf 16711950489)) (node (lf 141304224768221) (lf 9445732873716808532038) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 9396215820) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194702) (lf 81373390077966) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303419248833))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042157) (lf 139649520484396) (lf 4094042157) (lf 4094042157)) (node (lf 745539) (lf 1112503468981616688) (lf 745539) (lf 745539)) (node (lf 13282196226605524254760) (lf 9445615752638705991700) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 9961593105864873598982) (lf 3408255) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 846777897163571348) (lf 8264916056523206393896) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1744981) (lf 6493920521460625080328) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 122059750096976) (lf 8389566517) (lf 8389566517))) (node (node (lf 1515673) (lf 1144021518340046878) (lf 1515673) (lf 1515673)) (node (lf 68723839311925) (lf 9372062987713613070400) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846135515) (lf 6936642381429482881036) (lf 16846135515) (lf 16846135515)) (lf 14093889002893308837950)) (node (node (lf 14966579351) (lf 1080973874818842696) (lf 14966579351) (lf 14966579351)) (node (lf 141300197728441) (lf 806225706689396750) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490653) (lf 8191048001141289992206) (lf 141302345490653) (lf 141302345490653)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3260753) (lf 1543577607) (lf 1543577607)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 14027432133) (lf 999906875724562483) (lf 14027432133) (lf 14027432133)) (node (lf 17114734767) (lf 140747824168986) (lf 17114734767) (lf 17114734767))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 8855464068462118993960) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 9445426594857286320136) (lf 16443416725) (lf 16443416725)) (node (lf 974951) (lf 8117504237917893689392) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 900827139401121836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557073053) (lf 9372063005305799114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492374438441861204) (lf 107761535320076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023743073)) (node (node (lf 15101075609) (lf 1117010368419266646) (lf 15101075609) (lf 15101075609)) (node (lf 11953940565910847266882) (lf 1112510063769780238) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2105569) (lf 7674692289463813898254) (lf 2105569) (lf 2105569)) (lf 3408153))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91882494649641645491191848) (lf 139654889193596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1712335) (lf 1112510068198965328) (lf 1712335) (lf 1712335)) (node (lf 8657969201) (lf 8117459189826991996954) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822230220957683957892) (lf 878296495538143256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 9298023798844391161900) (lf 12416622745) (lf 12416622745)) (node (lf 14430150857) (lf 7305757404690416893960) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 9445669817824467091516) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361549) (lf 878307492533633076) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 1112485874110955528) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 9445579719443640451084) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002361)) (node (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 12013748250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370116) (lf 8191345238716696985614) (lf 134155788370116) (lf 134155788370116)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1342104577880981538) (lf 136350717116456) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490512069) (lf 13289021510) (lf 13490512069) (lf 13490512069)) (node (lf 7584129097) (lf 7305703368091958116372) (lf 7584129097) (lf 7584129097))) (node (node (lf 1206988891270258692) (lf 3375481) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 483379) (lf 9298113862040845713436) (lf 483379) (lf 483379)) (node (lf 1080978823360118984) (lf 5682236760618164142088) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 1261038683667202056) (lf 1026927927893983260) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548349) (lf 9298239976024551850036) (lf 1548349) (lf 1548349)) (node (lf 1117015867253227672) (lf 78074720927756) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224719037) (lf 9445732885811436437596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 35738222010417) (lf 792710508217499660) (lf 35738222010417) (lf 35738222010417)) (node (lf 9371954918370892693662) (lf 7305577264003856629774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770504547611443392))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 103365905588364) (lf 109963645616186) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794253) (lf 1112511165563125808) (lf 1794253) (lf 1794253)) (node (lf 7584129069) (lf 9445624759837960749076) (lf 7584129069) (lf 7584129069))) (node (node (lf 927837191354310794) (lf 10469531676) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516153) (lf 8855301938875533361192) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 7674512142180183867400) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980582645) (lf 140752387571806) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738724379) (lf 900812289283219496) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 8855464086054305038408) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070875) (lf 8117234002149041668108) (lf 14967070875) (lf 14967070875)) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 1144024269602144328) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559289) (lf 806241099852414990) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 107761669537806) (lf 1843423) (lf 1843423)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 131956428636256) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 1153029268759904324) (lf 13758931085) (lf 13758931085)) (node (lf 17114456239) (lf 8117360110635189665818) (lf 17114456239) (lf 17114456239))) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (node (lf 2023591) (lf 9150666016837537234984) (lf 2023591) (lf 2023591)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 9445732861622180626480) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069845) (lf 1035935128222482476) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971885) (lf 9298240002412830916708) (lf 139100905971885) (lf 139100905971885)) (node (lf 121510733455517) (lf 122055186694156) (lf 121510733455517) (lf 121510733455517)) (lf 70926889590881)) (node (node (lf 123158188507292) (lf 1035951072684589152) (lf 123158188507292) (lf 123158188507292)) (node (lf 125908377215173) (lf 806241100255068180) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 7305793436785970806798) (lf 15369789603) (lf 15369789603)) (lf 3522841))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524526761) (lf 8855211858086892765208) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 1153035862406725683) (lf 13893165199) (lf 13893165199)) (node (lf 70926083956785) (lf 8191291202118238208026) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2080563219) (lf 954870333587488792) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 15101255833) (lf 7674728314962298044424) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 9445624786226239815748) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186389) (lf 1026927929504596020) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228243487) (lf 936847137911209992) (lf 4228243487) (lf 4228243487)) (node (lf 53332690001951) (lf 8191237151226128269324) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969585)) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 882803943590625306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 6493947549655459119124) (lf 6912794663) (lf 6912794663)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 3288670217) (lf 131951596797976) (lf 3288670217) (lf 3288670217)) (node (lf 4899528773) (lf 936847139119169562) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 8117261028144852451348) (lf 7584145509) (lf 7584145509))) (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 8412471988117571960860) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 5682227753418909384712) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663295664) (lf 103365904662576) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 8117459179931387346952) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 9445723865418042146884) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 878307492936286266) (lf 10537312397) (lf 10537312397)) (node (lf 12953575583) (lf 1153019920025387016) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664186958) (lf 9445624755439914237964) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751857))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 4094042157) (lf 105564659515436) (lf 4094042157) (lf 4094042157)) (node (lf 14027399365) (lf 17181892736) (lf 14027399365) (lf 14027399365)) (node (lf 8121098313) (lf 7305757411287486660628) (lf 8121098313) (lf 8121098313))) (node (node (lf 918828892453707914) (lf 3539321) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466531) (lf 9372026939125384740892) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 7305550239107557474312) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 122058944790596) (lf 1728691) (lf 1728691))) (node (node (lf 10268876937) (lf 878296495940796446) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504365) (lf 9150593972437638709312) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376104027) (lf 7674485122781442850828) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345000124)) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705601584) (lf 1112496869495832588) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 70925010329681) (lf 84671925010446) (lf 70925010329681) (lf 70925010329681)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 103365905588364) (lf 123158187999296) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925327) (lf 936852088599216188) (lf 1925327) (lf 1925327)) (node (lf 200119438573612) (lf 9445732846229017837588) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 9150485872852442087464) (lf 1564857) (lf 1564857)) (node (lf 121510330785989) (lf 6493947543058389352456) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549845) (lf 8117450194722365145136) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404369013426366930962) (lf 1026927928699289640) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472891) (lf 9150666034429723279432) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555816989) (lf 7231817308207136849932) (lf 53332555816989) (lf 53332555816989)) (lf 70927023841401)) (node (node (lf 15100797085) (lf 1080980471888609364) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 882783600276701198) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 7231916388498450808846) (lf 17248821469) (lf 17248821469)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 136354743648356) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 1112510067527876678) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262184165550) (lf 8117414153830718210074) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 117108525703317) (lf 16107266160) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543145) (lf 8855247897879028072492) (lf 4362543145) (lf 4362543145)) (node (lf 14430134471) (lf 6936768480020026228744) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 9445615774628938547260) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 1135014320024813612) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401697948) (lf 806222407751811080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139103053717661) (lf 8117360102938608271372) (lf 139103053717661) (lf 139103053717661)) (lf 70926621089889)) (node (node (lf 3154452519) (lf 1144037463741677664) (lf 3154452519) (lf 3154452519)) (node (lf 8412634141899923931268) (lf 1112496870032703508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778806341) (lf 7674737325460087685134) (lf 6778806341) (lf 6778806341)) (lf 3326235)))) (node (node (node (node (lf 548871) (lf 3506487) (lf 548871) (lf 548871)) (node (lf 101166882300070) (lf 102265050841116) (lf 101166882300070) (lf 101166882300070)) (node (lf 4899528713) (lf 1112511164086730778) (lf 4899528713) (lf 4899528713)) (node (lf 8121098343) (lf 103364025614356) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 3342701) (lf 1155211) (lf 1155211)) (node (lf 864788446912544936) (lf 6862963500321660567580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513262256791076936) (lf 7231754255613330292744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 120958090969136) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528627387) (lf 9298239971626505338924) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711852185) (lf 8191291192222633558024) (lf 16711852185) (lf 16711852185)) (node (lf 70926889361469) (lf 9445669823322025230406) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345229) (lf 1116999922454822970) (lf 14832345229) (lf 14832345229)) (node (lf 17114325179) (lf 806229005090111500) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 8191345237617185357836) (lf 140202833862815) (lf 140202833862815)) (lf 141304224555201))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 499757) (lf 131952938975276) (lf 499757) (lf 499757)) (node (lf 936859236700815496) (lf 891811144321777712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196226605658701896) (lf 7674728321559367811092) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1216014782356905990) (lf 3539325) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716797751741530132) (lf 8855211861385427648542) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698602707) (lf 9445372551661757775880) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 122059079008326) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 1008913529518686238) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860061) (lf 9150666030031676768320) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255135771) (lf 5682263784414951669772) (lf 8255135771) (lf 8255135771)) (lf 2089087)) (node (node (lf 12819095707) (lf 1035937878545055816) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 990890333708189708) (lf 12953575601) (lf 12953575601)) (node (lf 1585337444088922192) (lf 7305604285601620901902) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 3288719375) (lf 138551351017536) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 936856486645727300) (lf 1925339) (lf 1925339)) (node (lf 17114734823) (lf 108861986488346) (lf 17114734823) (lf 17114734823))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 8855446054063609479208) (lf 1564851) (lf 1564851)) (node (lf 14832803989) (lf 7674539163777948139528) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 8117459201921619902512) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043492070650799079562) (lf 878300894926897196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138605) (lf 9150666047623862812768) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555767837) (lf 8191048000041778364428) (lf 53332555767837) (lf 53332555767837)) (lf 70927023808625)) (node (node (lf 12953297049) (lf 1008923977362178134) (lf 12953297049) (lf 12953297049)) (node (lf 1859779) (lf 1112497969141694478) (lf 1859779) (lf 1859779)) (node (lf 17248821469) (lf 8191147080333092323342) (lf 17248821469) (lf 17248821469)) (lf 3227925))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989263) (lf 990906273405468723) (lf 6375989263) (lf 6375989263)) (node (lf 925777) (lf 8191237158922709663770) (lf 925777) (lf 925777))) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 9297996777246626889772) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 8117360100739585015816) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615675) (lf 9445624781828193304636) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606868) (lf 1116999921649516590) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 12013600776) (lf 1564735) (lf 1564735)) (node (lf 9298167940976811344028) (lf 7305757406889440149516) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 116061638510497148659695712)) (node (node (lf 11745435815) (lf 1135032463510175844) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 990873289868673044) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788370116) (lf 8117504219226196017166) (lf 134155788370116) (lf 134155788370116)) (lf 3522847)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506491) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101166882300040) (lf 109962437656616) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436416009) (lf 16577429564) (lf 5436416009) (lf 5436416009)) (node (lf 8121016361) (lf 120956211920916) (lf 8121016361) (lf 8121016361))) (node (node (lf 147336437276676) (lf 3506547) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080969475564880040) (lf 8855301932278463594524) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353737) (lf 8190984947447971807240) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056439) (lf 108864268189756) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667218452) (lf 954870333855924252) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9224227824150620029082) (lf 9372080991117006307372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711753881) (lf 9445732839631948070920) (lf 16711753881) (lf 16711753881)) (node (lf 141304224768189) (lf 8191345275000580702288) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730837) (lf 1008913531800387648) (lf 121508719730837) (lf 121508719730837)) (node (lf 9371810785588751483038) (lf 16577036300) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8265145767599913156766) (lf 6493920524759159963662) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770506747171700960))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 125356405981236) (lf 3288702989) (lf 3288702989)) (node (lf 181425459019842) (lf 990890336124108848) (lf 181425459019842) (lf 181425459019842)) (node (lf 1925347) (lf 7674737328758622568468) (lf 1925347) (lf 1925347))) (node (node (lf 96217938911367) (lf 3211649) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675520925874) (lf 8412490009113151242280) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995625029) (lf 6936642379230459625480) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 140751448047696) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 878296496611885096) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 8855446071655795523656) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853147) (lf 7231790286609372577804) (lf 14832853147) (lf 14832853147)) (lf 17249067259)) (node (node (lf 12819095695) (lf 1117002668079775816) (lf 12819095695) (lf 12819095695)) (node (lf 12953559217) (lf 806229005224329230) (lf 12953559217) (lf 12953559217)) (node (lf 15101321437) (lf 9445426598155821203470) (lf 15101321437) (lf 15101321437)) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3293521) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 131954818023496) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832771277) (lf 999906881429028932) (lf 14832771277) (lf 14832771277)) (node (lf 17114685671) (lf 7231916395095520575514) (lf 17114685671) (lf 17114685671))) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564823) (lf 9150611973642008690728) (lf 1564823) (lf 1564823)) (node (lf 134705007206597) (lf 96766150443016) (lf 134705007206597) (lf 134705007206597)) (node (lf 974935) (lf 8191291214212866113584) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 8855473108646722584676) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839366271999406669852) (lf 108861046964236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023743041)) (node (node (lf 105563720745112) (lf 1135024766928781398) (lf 105563720745112) (lf 105563720745112)) (node (lf 11953868501719538221060) (lf 999897533097164814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17248821457) (lf 8117414147233648443406) (lf 17248821457) (lf 17248821457)) (lf 3424537))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124826914795126824) (lf 6346382606463792283672) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027448463) (lf 999913472794427443) (lf 14027448463) (lf 14027448463)) (node (lf 7583965233) (lf 8191246166121964421146) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309060) (lf 878300893584719896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 16711868629) (lf 7674692286165279014920) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 7674737355146901635140) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861595) (lf 900827139937992756) (lf 12684861595) (lf 12684861595)) (node (lf 8523358271) (lf 882803942382665736) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 806241100657721370) (lf 127008023060679) (lf 127008023060679)) (node (lf 16376438980) (lf 9445723835731228196878) (lf 16376438980) (lf 16376438980)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 163830319906850) (lf 138549740404776) (lf 163830319906850) (lf 163830319906850)) (node (lf 110514274869385) (lf 13960110160) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584129065) (lf 7674638249566820237332) (lf 7584129065) (lf 7584129065))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 417827) (lf 8855401011470265925660) (lf 417827) (lf 417827)) (node (lf 1080987069898670284) (lf 78074452492296) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056403) (lf 140750105870396) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1080949681804935196) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 8855464078357723643962) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117010369560772760) (lf 6493893502061884063756) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224522429)) (node (node (lf 52228882915343) (lf 1116999922857476160) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567473) (lf 1112485874379390988) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371950412022486253726) (lf 7674512145478718750734) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482761497348356702400))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 12617908397) (lf 125356808634426) (lf 12617908397) (lf 12617908397)) (node (lf 1925325) (lf 1153019922709741616) (lf 1925325) (lf 1925325)) (node (lf 8389435437) (lf 8117504222524730900500) (lf 8389435437) (lf 8389435437))) (node (node (lf 7600842271574514024582) (lf 13087506460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466967) (lf 8265042157312772997160) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 8117233999950018412552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 7305757426680649449520) (lf 16712114405) (lf 16712114405))) (node (node (lf 50031738740763) (lf 900827139132686376) (lf 50031738740763) (lf 50031738740763)) (node (lf 95509714830349899919622172) (lf 9150611991234194735176) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846119067) (lf 8191020978444014092300) (lf 16846119067) (lf 16846119067)) (lf 17114816735)) (node (node (lf 122608365592731) (lf 963886881576763476) (lf 122608365592731) (lf 122608365592731)) (node (lf 17248559281) (lf 1112485874513608718) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490641) (lf 108861181181966) (lf 141302345490641) (lf 141302345490641)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 12819226767) (lf 136354475212896) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 1153057307447263300) (lf 14832738445) (lf 14832738445)) (node (lf 1144046262452797646) (lf 8191147086930162090010) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 9298239969427482083368) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248672278) (lf 114358336749576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 7305793462074738245692) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 1080958477897957420) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 9150666050922397696102) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766813) (lf 140746884644876) (lf 139103053766813) (lf 139103053766813)) (lf 70926889590849)) (node (node (lf 123158188507288) (lf 1080987063388209219) (lf 123158188507288) (lf 123158188507288)) (node (lf 125907571875973) (lf 1112485874916261908) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772475619) (lf 7674728318260832927758) (lf 15772475619) (lf 15772475619)) (lf 3162395))) (node (node (node (lf 9740205152083657170948) (lf 3539297) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751783085) (lf 8855446045267516456984) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827023) (lf 1153035865829670992) (lf 1827023) (lf 1827023)) (node (lf 17248952529) (lf 9445669799132769419290) (lf 17248952529) (lf 17248952529))) (node (node (lf 5838725143) (lf 1008913529116033048) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 8855401020266358947884) (lf 12416524441) (lf 12416524441)) (node (lf 16711868617) (lf 8117450172732132589576) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 8117504248913009967172) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230805) (lf 1080971125033140276) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341871) (lf 1112503466297262088) (lf 8523341871) (lf 8523341871)) (node (lf 53332689936415) (lf 9445615748240659480588) (lf 53332689936415) (lf 53332689936415)) (lf 141304358969537)) (node (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 882790197346467866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007367) (lf 6936669407425293664276) (lf 15504007367) (lf 15504007367)) (lf 3244337))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 3825541129) (lf 92369446043676) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 936833392875012122) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 8191048004439824875540) (lf 8121016421) (lf 8121016421))) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 8855193845887406506012) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 76974940848136) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 107763951239216) (lf 958547) (lf 958547))) (node (node (lf 10671546503) (lf 878288799225069596) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 8855464070661142249516) (lf 4094124059) (lf 4094124059)) (node (lf 15101239449) (lf 8191246156226359771144) (lf 15101239449) (lf 15101239449)) (node (lf 8658067579) (lf 9445732872617296904260) (lf 8658067579) (lf 8658067579))) (node (node (lf 12684861589) (lf 954870335869190202) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 1153057303420731400) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 8117504218126684389388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751809))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 3288702989) (lf 109962706092076) (lf 3288702989) (lf 3288702989)) (node (lf 114912455598217) (lf 846775148047990832) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098281) (lf 7674692292762348781588) (lf 8121098281) (lf 8121098281))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 6346436652957855711262) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 7674485120582419595272) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 140750642741316) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 878300893987373086) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 9371954901322555981888) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869851) (lf 8117206980551277395980) (lf 6241869851) (lf 6241869851)) (lf 1153060609606779068)) (node (node (lf 10551960982613777367054) (lf 1008916274136809539) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806492703664705568816) (lf 891811141905858572) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010313297) (lf 6493947546356924235790) (lf 70925010313297) (lf 70925010313297)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 1112503469786923068) (lf 1695883) (lf 1695883)) (node (lf 1639378441600794668) (lf 96767358402586) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 10403094675) (lf 13087653934) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 8265096200508301541416) (lf 1515687) (lf 1515687)) (node (lf 121510330785941) (lf 6936669400828223897608) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 8191237171017337569328) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501148690) (lf 1080971124227833896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021045) (lf 9298185950421209350228) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 7305604284502109274124) (lf 68725718605909) (lf 68725718605909)) (lf 70927023841393)) (node (node (lf 12953313433) (lf 1117009268907638868) (lf 12953313433) (lf 12953313433)) (node (lf 1614019) (lf 891790796242968590) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 7305703364793423233038) (lf 1843421) (lf 1843421)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3195229) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465167) (lf 999907980940656710) (lf 5436465167) (lf 5436465167)) (node (lf 1144042963649282222) (lf 7305793443383040573466) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 9297969755648862617644) (lf 4362543129) (lf 4362543129)) (node (lf 14967038151) (lf 7231916385199915925512) (lf 14967038151) (lf 14967038151)) (node (lf 1153058410315284664) (lf 7674737350748855124028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 1144021519279570988) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401632412) (lf 1112467182413004808) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139103053652125) (lf 8191147079233580695564) (lf 139103053652125) (lf 139103053652125)) (lf 70926621089857)) (node (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 936847138716516372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778806341) (lf 8117459183229922230286) (lf 6778806341) (lf 6778806341)) (lf 3490077)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 96768366002312) (lf 125354795368476) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436416069) (lf 12013928496) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 107762072190996) (lf 7584145481) (lf 7584145481))) (node (node (lf 1171595) (lf 3285391) (lf 1171595) (lf 1171595)) (node (lf 8855301943827497320616) (lf 8264916049926136627228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271052884099144) (lf 7305541231908302716936) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007267) (lf 122057602613296) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 9372026947921477763116) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950537) (lf 9445669789237164769288) (lf 16711950537) (lf 16711950537)) (node (lf 8389369917) (lf 8191345269503022563398) (lf 8389369917) (lf 8389369917))) (node (node (lf 14832607389) (lf 1144021520219095098) (lf 14832607389) (lf 14832607389)) (node (lf 12819226783) (lf 9395658764) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612319) (lf 9445723834631716569100) (lf 140202699612319) (lf 140202699612319)) (lf 141303956250849))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 368653) (lf 136350985551916) (lf 368653) (lf 368653)) (node (lf 647235) (lf 1112497971423395888) (lf 647235) (lf 647235)) (node (lf 13282196226605658701864) (lf 8117450179329202356244) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 1216014783430647814) (lf 3359103) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916265447573) (lf 9371720695450234617886) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 140750776959046) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393353) (lf 1080971123556745246) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 9298239982621621616704) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967087323) (lf 81373255860236) (lf 14967087323) (lf 14967087323)) (lf 14093889002893577470014)) (node (node (lf 14966579355) (lf 1080973871060746312) (lf 14966579355) (lf 14966579355)) (node (lf 17248559295) (lf 999897532962947084) (lf 17248559295) (lf 17248559295)) (node (lf 15101321437) (lf 7674539167076483022862) (lf 15101321437) (lf 15101321437)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 139650862661696) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925259) (lf 1112503470323793988) (lf 1925259) (lf 1925259)) (node (lf 16175128751) (lf 114359544709146) (lf 16175128751) (lf 16175128751))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 9298167911833444024360) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 8117261021547782684680) (lf 16443416773) (lf 16443416773)) (node (lf 991351) (lf 8191246178216592326704) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 878304193461829676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138589) (lf 9298240000213807661152) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725987057693) (lf 96766418878476) (lf 68725987057693) (lf 68725987057693)) (lf 70927023808609)) (node (node (lf 15100780697) (lf 1026938375871692886) (lf 15100780697) (lf 15100780697)) (node (lf 1613893) (lf 936847138313863182) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 7231970431693979353102) (lf 17248821457) (lf 17248821457)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 990906279244038224) (lf 14027448519) (lf 14027448519)) (node (lf 925745) (lf 9445615755937240875034) (lf 925745) (lf 925745))) (node (node (lf 7822230220957885309074) (lf 17047249022) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 8191147077034557440008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 8117504244514963456060) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164998020038606860) (lf 1135014320159031342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592315) (lf 16577003528) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811278492) (lf 7674692288364302270476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 116061638510497148659695680)) (node (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 1153019920830693396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16376439010) (lf 8191291195521168441358) (lf 16376439010) (lf 16376439010)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (node (lf 3154485283) (lf 125355600674856) (lf 3154485283) (lf 3154485283)) (node (lf 12101424440460528091144) (lf 13154803780) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912811049) (lf 122055723565076) (lf 6912811049) (lf 6912811049))) (node (node (lf 147337511018500) (lf 3539315) (lf 147337511018500) (lf 147337511018500)) (node (lf 1080969475564863656) (lf 8412616103305648078876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906966728) (lf 9445363544462503018504) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023651) (lf 114361826410556) (lf 2023651) (lf 2023651))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126003273486450842) (lf 8265105214304626065460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1117015867253227720) (lf 5460875833932270125068) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139105067049149) (lf 9445723872015111913552) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 1026927930309902400) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 792710503654096908) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194654) (lf 6936642382528994508814) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506747171569856))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 131953475846196) (lf 4094009357) (lf 4094009357)) (node (lf 1695949) (lf 1112510066051481648) (lf 1695949) (lf 1695949)) (node (lf 2056427) (lf 8117459186528457113620) (lf 2056427) (lf 2056427))) (node (node (lf 927828394254614662) (lf 3309953) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002857885867424759956) (lf 8855211866882985787432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045637) (lf 7231790284410349322248) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 122060555403356) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 9371954905720602493000) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070931) (lf 7305577262904345001996) (lf 14967070931) (lf 14967070931)) (lf 17249067231)) (node (node (lf 14966579343) (lf 1117002671837872200) (lf 14966579343) (lf 14966579343)) (node (lf 17248559293) (lf 1112473779885522958) (lf 17248559293) (lf 17248559293)) (node (lf 15101321425) (lf 96766553096206) (lf 15101321425) (lf 15101321425)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (node (lf 12819243183) (lf 131955623329876) (lf 12819243183) (lf 12819243183)) (node (lf 14027432077) (lf 999906877402497092) (lf 14027432077) (lf 14027432077)) (node (lf 17114685615) (lf 7305703371390492999706) (lf 17114685615) (lf 17114685615))) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023615) (lf 8855473075661373751336) (lf 2023615) (lf 2023615)) (node (lf 121510330671253) (lf 103363220307976) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040055) (lf 8191345257408394657840) (lf 2040055) (lf 2040055))) (node (node (lf 15944730714125) (lf 1008913530458210348) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 9150621013826612281444) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492374438441861148) (lf 114358605185036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023611969)) (node (node (lf 123155906789528) (lf 1144031966183538774) (lf 123155906789528) (lf 123155906789528)) (node (lf 11953940559313576148996) (lf 1153019920428040206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 8191201123528620867598) (lf 15504023779) (lf 15504023779)) (lf 3473689))) (node (node (node (lf 9740205152082650513412) (lf 3375457) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333678124) (lf 8855139800492854706200) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972615) (lf 999913474472263760) (lf 14966972615) (lf 14966972615)) (node (lf 8657969233) (lf 9445624763136495632410) (lf 8657969233) (lf 8657969233))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8855337969871575646252) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 8117414143935113560072) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 8117459212916736180292) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345243) (lf 954870335466537012) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 891811141637423112) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034719) (lf 7674728317161321299980) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002337)) (node (node (lf 11745419399) (lf 1117024658312331376) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 1112485875318915098) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 9445732842930482954254) (lf 1892455) (lf 1892455)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 163831125229612) (lf 95669054717996) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027399367) (lf 16577593424) (lf 14027399367) (lf 14027399367)) (node (lf 8121000009) (lf 8117360107336654782484) (lf 8121000009) (lf 8121000009))) (node (node (lf 774704907278172292) (lf 3424633) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 417811) (lf 8855446047466539712540) (lf 417811) (lf 417811)) (node (lf 1080987069898670280) (lf 6493893499862860808200) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056371) (lf 108864805060676) (lf 2056371) (lf 2056371))) (node (node (lf 84122774184073) (lf 1116999920441557020) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026797) (lf 9298185936127558189114) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867253129368) (lf 6936615359831718608908) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104664395965)) (node (node (lf 52228882882575) (lf 1135014321366990912) (lf 52228882882575) (lf 52228882882575)) (node (lf 11806208975238779568176) (lf 882782497342382092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 8117234003248553295886) (lf 1843297) (lf 1843297)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 11812577420) (lf 131953878499386) (lf 11812577420) (lf 11812577420)) (node (lf 1679499) (lf 882808893070671932) (lf 1679499) (lf 1679499)) (node (lf 200119438671972) (lf 8191291198819703324692) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 516119) (lf 8412616109902717845544) (lf 516119) (lf 516119)) (node (lf 14832804051) (lf 8191020976244990836744) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 8117414165925346115632) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404224882845128286226) (lf 954870334661230632) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 95509714830349899516968988) (lf 9298185943824139583560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114587327)) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545776) (lf 846775145766289422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321425) (lf 114358739402766) (lf 15101321425) (lf 15101321425)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 138553498501216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990906280989720716) (lf 936857586157355078) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262452797614) (lf 7231970438291049119770) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 83418980732527781374738436) (lf 15301959780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 8855220876281263800364) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 120955406614536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 7674728343549600366652) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 1080971124496269356) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905906333) (lf 9372063014101892137072) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218709) (lf 7231916387398939181068) (lf 139103322218709) (lf 139103322218709)) (lf 70926889525345)) (node (node (lf 123158188490904) (lf 1080987068958376032) (lf 123158188490904) (lf 123158188490904)) (node (lf 117111747289221) (lf 882786895388893204) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8117450176030667472910) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783081) (lf 9298239960631389061144) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 1153035862407045200) (lf 14966972559) (lf 14966972559)) (node (lf 17248952497) (lf 8191345245313766752282) (lf 17248952497) (lf 17248952497))) (node (node (lf 10671562903) (lf 1026927927625547800) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 9371909854331165917228) (lf 16711622825) (lf 16711622825)) (node (lf 14430052505) (lf 8191237149027105013768) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 8191291225207982391364) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 1116999922052169780) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 990890333439754248) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701855) (lf 7674737324360576057356) (lf 69825498701855) (lf 69825498701855)) (lf 141304358904033)) (node (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 891811142845382682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007335) (lf 7231817312605183361044) (lf 15504007335) (lf 15504007335)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p34851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2be679b8642861b167c21c843708360fe427584e50dba0fec22c845b0bfa1804186905b17a90c3621e843f086e417c7c686e50dc6417416e86a71be634a41d7830d0cc61e6412b87151b9a090411a8af6861b34a421e843b0cfe1e146e68703046a0c346eb82410e1e2be27c6c521026604c416e83af0f3619fc3278f8d20c232ac6e68205142941868248f26a0bf1cd439c86a705ba1b8c0998520a0bb10f421f84370dca0b7439c825d1e4e198c21e843b0f0a1b9437182dd0d4e0e2c381505b9ee6193c52a4f6f806e08147b7409d88ca118c77c84671bc2019c21f8437013a02e282ac1ff04f10276232809d08ba35ec2318ef908ce3784243848520b6415452a505b80ce10dc3278f7720ab41542118cfe9dc71e743298796862339b46bd8ec7046a31541208310813b11942318ef908ce37840338c5518b2167c241843f086e117c7b980b7071e096c12c81ab20923b1c7368133077608a40ef818b013a0c467718311060e288a827c46308ce167c21d84370b4e378c8278efaa0b33c1c2d38f02a0af1b9428d5055806e091c12c8ec7040a089c7b7505390e61ffa828c7370b25413e273904d836e1652808c03f2021412e026845909ae0f8a824c1b1036a0b72823c03d0136411679b8640a08721cc445459b88b6029a2cbc59b0886165a328c6510c9211427dec6d9071a3ef23a0c6d90e814106023842907cd038e15080e305e60ada817c2a3205d40fe33e849ca07b174c0ef47c38f86229c3d7503b8252077a162c2c9058a06fa81cc5b50add40de3e0881b1097212c21a50359056213a819c7c11036215a818c5c70add40be1c583109fb70e1c1df47b391321eca457cfdb115d40b63e2902b91522212814c6bf0dcd0c2614d81370611409e14d8308a04b22c445750238a5206740a050218182050280fd00f012d407604a80030281406e3e2882b915220aa80ccf8107ad405e0a090159e7a1eda808d0110129404e266856aa0230f54807c7c1103620ca806c83911321f1a805c18f0add40267a180aca00f04b4041500581ae0aaa408c8b110213f9e1628fe6a00707b412f82c5041940060af8dfe9fff07c43014ffd805200647e94ffb87063fea2c5c6d90b161d0416a84ee8f4f1e9c1554ffb83da09fc12f4ff9804200647fbc13101053eee36b8fba888f111c21f8ff5885612627f9c4e70b293fc609881d89fdf12fc35342b585420bc436382b49fdb1b5c17f8fba87230e443304feb85ee0e1c14583be9fd315943934fe785a60832373c6d705fe1b9a7f2c6d70dcd3f8e09480ea9fc31b143914f7981ce15aa42fcfdb10bd06960d287eb85823de43f5480782ce352a3d5c7ab100d0aae14c82aa9fbf22ac42c4fdd85420d4417786c7056d3efe36d8fbe9fb722c444d4fd985461bf418c4fd785de0efa410c821113f228444f4fd585420bbc15b4e298de21c8a44ec803113916a63ed85a90f5621f26fecdfd02be38a2412c7ab10493f4e09480ec9fa304c40404fcf8b8615aa3eac7d502313f3636b86bd1f7e0b1c3734fcb8dae1b0417a86e69f93035c08a47d391561f4a3d6c85f0f5a3f1e3e881149f8b3eb43e84fc390061f4a7e0c5eb19b13efe2eb8602900722ac4014fbd8dfa1d02404c7ad10120b023d3c8030f4e1f4c08a4cb780e232dc2028cb89e9704541608f4b0fa11f563ea88a110413eee35d86e68fb31bc435347a98f521f627dcccdd08063362795c2a31e553ede15186d90dfa1a9a7dac2a105690ae615082b89f6704b40434f2b8dfa3caa7d8c22f1a9d3ebe11786429f5b22c442f4fab992232342018c8e9f53171c094818903bd1f3e44787ce8e5714d40a642b385420aca393c72b0d1a1c9a7d3c2a30dee0c5a7d2c6c30e523e8e34d85ee9f430a8c1884f9f8d8a1ca27cec371074f0e9c2fac2c11e9620722f8c5f10d1e17d25a8cb2716a21d9c5a94f9b858a0b4c1084f999a5237cc0b48dd69f2f062426b856a9f2b05540b2815f1b3636b40d78f93818e05327c8c18d009602827c7c6c90bd91e0e3c183870e813e3617e82129f1706147c4c08d009202827c3c4e707f13e167b085eb110320c431887a38f4622027c1cf5f1ec23e064438f7f913220b27bec2d3077d138636a84e09ef71174024819301413c960258f249ef322844054f7787920fea7bac08d0096116c051421585ee0bf40ee420f841e0b1c10a4f73811e02e27b8c5bf0b353dbe04b8f6d84ea3dae3dc88a90ff53da604780b7017202140418109071e0bf47964f51881a3d427b3c66f1ebd3cd60468f349ecb229c3f74f63840a09d27b0c3c30bd600ec1eb47a1812e1eec3d0882d07ad3d7e2f586409ebb155c7adc7bd1eb3223c4344f578f461fd27aac12501d51fc645487f09ea702bc79ccf390fe13d4602b80769e9f0bf41064835914e20d27a6c2c110023d2e45888089e931fbc45387b69e8f01640574f4588e6126a797c3930de23cba7a1c7b71e83229c3e14f3f82420b7279ec8a70fb93cee3ef8f3991521f1279bc88b10e61efa79ac45701453cce23a80b8894310f42228498893f127c21b84a09e63128c26e4f2f8db216343bb87409e5b1b6c0f882dc9e570e3418c4f29871a1bf418a4f27890202f2792c45b07c93c8e1b983a69e433c845ae861d15b13c86302860b15b53c7e302860916893c7627781010a410e8616f831d0741) (ReplayFast.packedGroup 6 0x3b747128427200d42ce24282332166431c86181ab2196351c841830d02c6332c01a803f1c02016c0928083084e399a865c15d1aa943266c1815d1ce9430e24282332166431c0aa808f04c2118480e90c3017622a42e582470ff643240ed50c788c235fc863815d210e06ac73850c9872e09da863cd7f2106340a84fd09f1a1143161208a2ca18709045168a310cfa1c9a860cd832106341a85fc155217542f622b90bb847a029285cc67d1ced2f36119808f08c22f3285bc3c7084e412a85ac3df1afd42ce11986430466222c43987bf01323552855c08f210202ec8558cf2979b190c05d8bcd11093d8e3fd8f62a0e70c1c19e486790361f02242c467045212144338dd10c86222c43987bf1106229c3ee846708ca37a40d78dad2142348c046907302c205646f38f7b1b3541ce23384651bd206bc6d6819b086241ca858c10f00e942860ae8098a0eb13242b54867890a066c2328431036e06ac77590591cea220c45387dd20ea219c6c15075811e10c4183814302c205647878f7b1c71297e52f8642979b22a412387fb04ed297e83a888290cf057457c46319152219a242c46704521194230843114be42846f48deb1ba2421439b86431bce221444388891152226444787fb10fe20b443485c10b32165c224843b089a14ec6d681610aae156424284b309d22f345e484610e6a348c3188ca5008604c40ee839720c209e402f90af83fe0202318cf63048e199c2fb8f61040a376c318804b215b178c1f450a18452297c2328461011e42847758eed1886310483d90850b8242a2850c08f0452297c2328461210e42846838b7716f2342484785c10e6e42a62cc85970a7202dc05d806500c6097483090a4a143023c114846508c242848549059110a22a43fd80bb2157091c7b150a188ca08a452f90a109060984393868514d542a6232822914be428404784610b8202dc05d806500c61cdc12e85990b2e14e429d86dd1f424294830869317fe1ca4853c3071485429636e81dd0a0204cc3cb82dd0d261ca2851c20500ed4286230909d213e42148418d82a13f420c6c2509d811e41e400b80b6a137222484ccf590aad425e1239095860e087a849c52f0b31423e6838d09210b14bc39b85b30b31297e842908f14bd42462da909094bf119c2328de90e8611842dd90911bce1c9c52f509188ba063429785990ad615bc39e8fe0a1030234840508fa10a0234321888511521fec3a1846508c202dc05d8017048e41e413b8727073a3bac77485bb14bf169c52f508d840a09e2842c643111621cc3df8467210a348c6e8830d01321cd40ae803d02aa379c6d68d9b2117024484450858c86222c43987bf08c2023c8429087191e33cc18680990e6a057401e81551a0a332c65c9089818e1caa843c08f210142166aa9083806e0c32840c05b016d41fe063907d8a76053283dc7371dd9416682c8eeaa0f31174047905b831a028282cc2330c85407644286429f2700dc04b4c59a0a62152528c6dd0db21672440c43b086e121e36e86d90b250fee44083d6862302543db87b9114e22a43ee87b10282002403b409d813a0c445288487090a167c21d8439086e3e4a04ec31108b20fec528809d08ca121c2428467090637cc033841b20b61a1452a431194a2027423284670b3e10fc21b901d20b2378403380b720b6117462a8c59087e10dc0d581b50172096c824831102660ec4838c18f03bd416e21f843704b202e2827c157204140762cf843b086e139c2ca81b71b750fee528809d08ca121c24284670a82169c1fd904f20b10fee2cf901d00ce10e421b841b20b60fea80ec43b087210dc6fb8f9389ce106c2c983f70c9a2952528c09d08c61194243859f087610dc5288f930b4e3bec6358f1318d2116c0db8d850b32165439a873f09d240747764f9388c63a7c528809d08c61194243859f087610dc22d84591e1e31946c08c63045e3c440db85990b2a1cfc2748f931dd24076831806505ba04cc1d881dc9f2b00dc03b4f93887610fc3858643111621cc3df809902aa05740b18e731f2638da528c09d08c6119c6ed8deb08b2169c6f3409d88c6121c233809d203a41e422d845914a23e548388de70e6a348a838c59f20f93e5623184670b3e10ec21b90711ba1294622d8463090e1214233859f087610dc83d8a5120e2348a528c59f14a23e5483ec43b086e41c27cac43b087e3e54117809894a308bc21d84370b3e1cdc2c987bf10e6222c32187050a960edc3cb84fd09ea294283dc45908c6119c2cf843b086e41c46f35079a03a027423184670b3e10ec21b90711bb51f8644787e0a0ef02643db9075914e1f74839c30702851fae0db81af1b6103ee0a1814501f61fac0d35071836e41be39b8598a03b407404e506d8e2a1c6c353506b80c210747bb501d8b3e10ec21b84e720a12be6441888b114e21cc3ee87bf20390c3657c8096813b118c2328487090a119c218809d061a3ab40338dc2a0d304a4833c4d101d90c361868eac8e6b1c3c39a5063887e10dc05b4735846e05a41efc6431e6e0262186c45908b6167c21c843708360fe41fd86dd09ca13ac18684b307be13d426785fd0c02417c353873520c21e5c3cd87050e2a418c33f8dd71f3237cc6e682330ab2190c832d04310d5418e21b905aa0c30ebc1dd82dca0bf10e421f905d854e0a940194f8d812a)) (q (ReplayFast.packedGroup 6 0x15bc2b48155031243c46c28c6918d638ec82385eb09aa3bea878c45508c240fa860c205048e0c440cd80ba89ab0f1c262c4d5098a425a847c30108aa121438285b10a5e15bc0c68485060208cc38285b108aa14bc2b484c9211d42c61028310a11f16c422a87050a5e15bc2b4870b02ee0624259815508c242c40cd8a1f093a100433e908ea16316c429784550e0a15bc385818902aa43046c28efb216238ea860c461203942c62f59046913f03040a24879913e21e2847c42f1cee3bec71d804120420f54846c7dd114e20a2632c2a30625156e879809886031214130855b060242c45e6c45d17990c062ad848508c2119c23290c1211e4234385808d0e0a06dc05d80b700ca018c38781b718c63194788906104ba170439b879703ba0c0416e508d8e1e3c3a3ffc8730ffe4232870c05b1ee543062ad90b5811a098422e90b4a07314bc81c509788a239ce31b86350d4d156e24284610466156c57c90b108ce1194847870b218243840db90d7210e14ec8788037012e1efc3dc887311521fd43d88735011e11847399097017a013c87ac4152145435e0db901ca1631c3c784508f8e1e379a57cc70f1b01156e119848515f2423c87a8d7f1e1611b42ad8de48fe7425418387f30fc2050a2adc70b1e1a1734382846121ae14d487c8e711dea057485087bf0f6e1ee443988a71152222c3ff87f50fba1ec432090ff0bc6156c0cd90211c6a062426b85728ab7112404785cd18be318484380bd1a06005c027806500c600dc1f483e520c2156c20090b103b1435e38284310ade15a40aa818902ee12cc86b50f584661c142328d830e163c4c2e690f50a6a432473a80990f6e229c3ee90fd1c7206242668572a1fb10c406090fb860e051287ac705086215bc2b48155031205dc25980991c7243d473a508f84661c14218852f0b6a15bc2b48155031205dc259908f1afe435e71a90fb1ce1423e297823308c2119c8478d231b5a366c38580991bd61edc80e88a70336435a847c2330e16423a87dc09921eb00f406087b70f76229c44c87dd0f9a0382847c461036e421c2978575086243d48478099006e1edc3dd88a711321f743e690851c7639dc06080e1828a0ca40704af98466116457c90fd21f543fe12382770646087a87ec23308ca360c87c8ef895f311641198af921f735fc77a90f9807e3abe879809695f3119c22c843b0466121423084310e163abc6918deb1bb640740cd81af1b5a057457c8f5ea1eb40746c24eaf88c2121438581b7210a3aba42cc3c7008e10a41f247d38fa62162879c7bf10e6222c7af4485890a3a5283ec01b035e41f282cc2290c8512161198484979b023485a4a1f88aa172c24c4485979a11842188a1f090a115c7c58dbd08da43cc87a90591e1e38e44448167111e21a42ab85590b3e12e424c84251df143d62428a1f08ae11842df90f5093943de1028cdaa1eb287c24290f30cfa1c9c5188261047943ce22b808d04c242d60c690ba890b1214754509f805e1142837c1730a76053a80ec5c120dd287e5e6848508c242d480e909f08da287a877c73f0b31439e347869b0e51287e1308241143e28c43a1872708aa438e2e58ff4a1c31cd478750c19b0a1cd47884a1f84c2090446188c5145a28c433e8f130e4e09342978455143e42de3258450a13f348c1868735007e00f46f38ddb216e366a80ecbcd203a22a43fd90ef090a2f3485a90e108da43042df901d11521f148718461072e0e7484f867d21ce12740cd843d0156091c87650efa1de09da878cc8f0e6a3412877c24d21c1438e000805121c52bae1208fa115d543b633e90eb8e6e198a874c2411521439e33e8737210a1e642cc879b0dea439635d8728a1c70c3464750e19a46420c65250b59afe42d46f2830d0e6a05740b1846d007e3c247388e351e163bd429a85b51f2f11647cb50df82a205342b7838b21bb1bdc18950db879a1a9a86cc24d04ed435e3ee9020a1ab109476e50c782e6431c05050d3a12a42ac32150d1860e425419e87ef114e205a867c5a30aad42fe26b80eca17b10c4441888b114e21cc3ee87bf0282000c04d50b3a0c20772855cf6511052f36047848504c242cc5e68ee708ae42fc5e690b3090a3b9c22b8f8b1c4a42ac0cd81ab1cc2408411487e50c86206c44650ab811e118405b80171e6a088c321888511521fec8554bcda166023c242826108c22f340aa90bd011e433c0d58e7102c205647848f7b1c69433e0aa808f213a02dc7848023002e05840508e71218f10ec0a64bcd84662f3432150c38baa40fa5e6d0b3090a08cc5e6819b0356430c22b8f8b110a22a43fd90c7219b115c0478743073a09dc1238f33002e41e4050872703862932863c883114e1f7423090c7204242e48658e76a04310c481050c7a18e38ec865c5d50939431e33e8e3aa18710c452f8e70979b12148598233011e1184840909d016e02ec00b8247179a115c05081850c8610c444288891152223c3fd886904ee0e74861859f0baa155c78850c388c212642188885111222a444787fb10d209d41028cb91a0a156425c842519f12f36230909d210208cc2188bcd1a063c2432183971106221c44488a71132223c3ee87cd10d2155c2cf81db03ba06140b9810f1c6a39c406ec0c10072051418e80dca16712148598d6d1dce08d4841830d19e600d401f803d00b6) (ReplayFast.packedGroup 6 0x36bc0cd82330736349206ec07d08d6118c07d84691bde118406e81550732349404686331bda05840b38daf20fe36721ccc15502ba058c0b48daf1b3a422c6f640dd80fa11ac23180fb046611a46f7846108620e6469286331bda1c3c3218883110e22244538899111e1f743e6881910d2155c2cf8c731b5e03746538c7b072e41ca63ec12503ad31ee09881dc81bb118c235846108d237bc6398daf0b3e03748394c75830a04a40eb40dd88d6118c218839703b607740c2810f01ba3672639c08d02e614ec0a7901d060a37c452fc39d067918ce8429090873308cc1cc87351bd90e662309085073237c207dc07d08d2118c13080fb14be18cc0db81ab1cf62f340b08f1494bf03ec03e846908c609842188633033606dc0d58e7b179a089478a87f58e1e297a319c0fb011e01f4234846308c2427484380b70176008c00b8247218e08943198c730fea434c66646339e2a18cc73d47f58fea31d243fc08f016e018c032873710fe165c36e906098eb01f42318225011e03ec23080bb048e427413b87fb115222143218c73811e02dc03180650e161c3c6398c6f1e2e418443f47f5811e03ec23080b7002e008c86380bb04ba08943fa487f811e02ec12e80b700c601942e0873721ae165c29c90a48feb3e8412382610fea190c44288a91ec51fd6191823d144518ce38790d281f701f4234846301f6066c0db81ab1cf608946c4815d073710c483b40fb80fa023c234846308c2421c07d81550c660e6c648815d02c633348448cba8c6718cc78a81691b1118ce0aa86331b0e05840b38d4920fe34e2319c15502ba058c0b490b487370554047839b1b1205740b18e7b211238fa1cdc08f08c242141cd82250e1618ca17cc1db03ae0be41df439b82aa362c0ae81631dd903ee230908700fa118c112846901f63244686839b08c2421c8428d0f07331c2c1ef40fb81f601f4231822508d20e643fa8f151b121ffe38790828feb01f407d839908c608943198463044a1184218870b0e1e361c78b809921ae1efc3db853b10e6229c73c90a90fea1f7486a439988c6089423483991b1202643ff87be873311848428463044a0e64319d0831aad0e66231870b1d6903ee230908700fa118c112808f01f60e64648839b8e6a342a1ccc07d011e118c1128461210e03ec234904700fa023c1128461210e03ec1ce8397073201f423184610862190c4428887111222a444c888f0f6221fc41688692106361c2ac84b31b16170439b90d7089210ec29c839b0e521b0c102840d1ec23d446bb803507d10e6e3cb86df040a10347b08f510c6635dc01a90ac87331c3c2318d87040300dc04c87b911521ec487e40fb873a11a4231846101f634348428d0e81f70e641cd839d072e11a42318c7b1b123c6484180370b9a026438283230f6e1ee43dd88a7115222643ee87b10f9a03ec73d81770a6a15b439581d9096602fc063810f01be38fa07dc46308d231dc63a805708d610c407d81450402030403991011c7d31ee02b839907360e74235846908c61184218842f0b6a14bc8428a511b1631fc63d8c7d210600dc04c870506461f043db87b9098a206c45388a91e0220cc3ee87b1080e0f5403b84b3040215b407d81771cf9440e25386a6a203043c0c481d8a1ff16bc809509ba136190a87ec2051ea143ce37287969127224c34450f1860e310e2188c42a1ab0514864c00f044143060ff8272a16b39e483f8e3ca1530c1c73c50479e2a1cd46c44eed9c82422473e4c43867a050c57ccf3d102d121620383d480fb1184242807d15f2411c77487091dda17546218d6d08ae40fa83dc7370cfa10ec21e901d21da19740d981f920c1310e3848eed0baa118481f82350e123bb42ea84531dba19f424f8401007e025c8078c42a08f2be403e8261208e2f346b6504788c210bc50f8401046a4354773c03f0bd61e82621c42f208d2be603e84851dce11947758af91dd21c2477685b900fa3b9c2328eeb090a2be4774870920f63bb42338dd1011e31046218461036e42a2757c8851152213a57cc261179a01f477384651dd616bc03e8ee71ada1194775852f08ce374404782291882310c242870508c2131457c8edc898b11642624af988c2119477584671ba206dc8438cf3006e3aba26ac5bd207d0c0604881af20fd01f6180848509aa2be403e508f885e3d7c2f58883110e229c44c87ef105a087400283d695f31c3c38585cf1e2101f624284d50602118457c8457093a1c2c387867d1e2101ee03e800100f5411e1ea854b14b5406608781dc95f3121426a870b060211843878f110cfa2be477b8f1388a6127257cc70b0e1e3c4433e8af9046600fc217849f080231a226ad0b509a931a67af85eb203113568478301090a08cc26a870b18d217246f5846d1e2531a6382870b18d2115423090c108da37ac33e9046a183118481f8f1298d343c4860853518d243240ae846d1b5931a68788c6908da156c6ed50c1a1e211542b7856902aa12cc86050f19a4611b46c150c188c210bc878846d1bd643046ed50f188c210bc7898ef9218319f48088401092d42e62128a1e898b0f1c262856889ab0c042e18485046613541805047884a125a634c55b1df11356385808f08aa11842188a1f093a100426a85350cfa42e46c2815d0ab63bec2138d09006e43047b744d588aa1184385808f0e0a))) (q (q (ReplayFast.packedGroup 6 0x11841898499090a157638290390f8103860d7819b046609840e180e11a5634641ce870b0c86220c45387dd2042345c0c48727048a2bca070c2330b7e1184189849901c212163219083217a326c213855b1b55038611985bf0f8214bc0c480e08627115422987c10c86222c85e88731b561efc01f809a85f316fc13084610626075c17c873f21de3dc421d84ff09310c4e11985bf08d609842308431062634ac1ce870b0c862224447881910d20cf42428d270ab212cc2ae8c81085604c424c852103ba10ec17d90ef077d15763218887113220b423584610aba126420084251f0634822aec46b08a634842038f60890b05dc2424313846616fc23083130f82190c841888b10e61efc04d803d007e15747fa82330f82190c444888f10d2221445488b50b7e1184218843b08a616646ef8d991bc61cb42ac8125073a1dbc25986df085614822aec461216a328a07dc07d08d6037413985bf08c21cdc33e84d5093e10ec22a8881203a164c67a819b035e13cc0e1907b15322a7c5e88bb51712152c11980fa862708cc2df843108aa14bc0c4817701c234ac68c8d170e1603043218883114e1f7487d40e1886202643df87b70f7621cc453889911161f743e686430e0a1c2c2b48db51b4612cc060803d01c109ce06e807d08d20984230827302aa15745758d6f062611840d587ef0b96287c2008155011e08cc6058f330046005c02d8065181a2ebc5d88c951a9a41240ac8f831a7a35ec09390be981b08cc0ae8cd11d061c2c8414c0b846606ac0aa824704b639fc0ae81631ba6302c6068e07024a3b7c8248eed85ee077a73fcd911a9a1c2c8694dd382ba3dbc668431382aa023c05d80b704ba008c17c85cb0fde052c0a682a30a7a0c4a575c155011e09842308d6f218610ec22a87ef0356053401180b68fdf1fbc6c681611a991fbe0ae81691cfd157604785bf036e02ec0eb81db07060be42ae849d09321e04847455d8b7e10ec2cc85950f0213fc24f427381ba01f484584690aba0984230823315d6115c7c58d6f02e6430c77686431106221445388a90fba1fbc3fd827300b6420402190e1033607041238dd301020e74860427388c2115c86182611ade05cc7c5808f04e602ec0cd90cd1ba5391637d87409ba73a0c8108e4484e7091c6e9839d04e6081484a8cd09ba742547414aeb846611a42ae808f04c211847b5805b210e02e40cd81b5035609046e9872715d6194c777870b214a07145494eef9e363644741870f01f52bae1208aeb15222c340e1832315dd374e230808f00b602e412390870356066c2ea867d093a127c6e98453080242a477790a38e1e190a7b5c23308d215742308f6b215a34448518c7f08a6167c85850ad846611a423090ad1b1a31fc2068f830b3e35ec85ac4532163109424c50ad8466420c39a870b1e35428e64a855b19fd3dae33e823304c24312783c037040a025c7b582788abb11842e58455093a19f450f8261179a023c119855d00b6421c21380b9033606ac1238f07073a1c2c32190a32153222c43987bf217a026c01f8e6c9e0f36442ad8f068abb08cc23085cb08aa127433e8a1f080209845e6855d033606ac8548c951a2a334438580faa15308cc854839d0e16420c8788d4ca15310c46c88e83006e42c2851d0d11a991576119846104c22f3404780bb10fe091c12e865304820be42ae90a521463452852c23304c20e743858af3162a2c0c1df874f05f62c42851cf6f1b210c4601b8310a1170374047826108c206dc05b80172116426e11e8f34a12304cc16e508f89fe3dc2845c46101ba09841209089044a28b2844c5bf011e06dc05d825d20e60be477880b7002e008c6228653087614ec7b88499033213cc09481dd1fae03c2839d0d708761352823c727202709045864f63800a0872779c0f103313bc604781b70b7e11542978c4509393bbe8478f029ddb1c2c3878f1a9dbf016c731c0450101389e86e856e90ff023c43f431585460e2c18a4dd39a9a09741838aea9adf115c04690ba99eb19f439b87990f361aec394853909fa164a63fc4310e1e426a639c69b0c6e180c3334c47949e29143a78a4a988b02ec329859890ff02dc05d8027216d1fd615183148f831c2c3878df4890b0c1c68c4399878e114c21383e281f742f432140dd80fa11ac234846304c2118406e8c451ba63bc404781b701f605542428d6f179a02ec1cc825d0b760be2242c15508c611842358dd308d23bc40db908719ea023c11a80372106025c38287c1103620cc2428eef02be0594731907f1c4d1216231846108d6374c2348ef1036e421c67a808f188e311421785b50a5e13142b68edf0966121207dc07d08c60374230846b1ba611a477881b7210e33d40478c47188a098421880fb1ade2f3405b80bb1dde0194031824704ba0b7411483991de61c243218885111222a444787fb10d2155c2cf813303ba0e5c1028272873306dc2e0887e81f7118c230846b1ba611a477881b7210e33d402b8235006e02643dc88a90f62103485140dd80fa11ac234846301f637bc06e81af1b5e0e640aa815d02b205846928d9d1bda11742da852f20250e6e39e85928733118c23584691bde06bc6d7819b046610c41cc87f51bd90e66231846b08d237bc1cc808d035e36bc0cd823308ba063481c87050c86220c45387dd20423dec6ce4399835e) (ReplayFast.packedGroup 6 0x11cc86148a188fa41ca26ac47d09a9226623e90ec912f11f480e489588fa43ba449c4771f0d22462388f7087ab0f0c1ea43d987860f621e9c3c307a50f5e1e183d689bb1b5426e487b8daa3cc2370c6cf0dc1137e36a84de8e631b4439847338da21cca397c6d10e5d0fce1e283f287e30f141f848738c0e3c7a154c29905510ab614c82ac87df0f141f743a186de0e82413c2a321b9206e23e90848fdb209c3f647db904e1f6a3d2c8a10f49005640d80148fef206c3fb47e590361f923e4c81b0f91210e454884290c721ec431485b90f6216a41fc87b107d1f9e43d87e6907b224441e486f9156224a3f4c8b10fd1212643988b69073226441c480b914e202a3cfc8a70f3d211e453886e8d13225c3444845912a1a2221ac8470869210e4228434901b212421a480b908610d2160c80d05811e9640582c0802b1e9400a479f8f3e0052820c3c3082617ac01d888aa02f05cc050843b02993d1e2358f4687cb011c1f24fff878e4102223c5d1088d166e046859a9feb1b6c7ff4feb8f023faa3c1c6d90f051cae048872a829f02440a7414b8122052a0a8c09102a1054e04881529ec3104c7b043ff87920ffa1fbc3c907ed3c9e0478f26817b023c05e431985460c6218bc2a3062d0536048814c89630f2c25840a5811a0292053c08d014d027e046809e87c70f1c1f140cd854e033215bc2a1056d180e36d860287fb0f241fe43f987920fe22f0c3cd0bc10f861e383e087d30f1c1f443e7878e0f9a1f2c3c707c9078615281e08177023c05d40b7811e02da799c08f1e65028e04680a28143023405044ef8dba13ba05cc48101713fb61e3904a9f331e147f64f7b811a3dea792c3c71e493e460ab80c1202e026a7c1c061024a01147b5c42301053ca641587b09e3714d4777c5c71bb13b9623c8450873714cc1cd4d198786346273fc3c90836412a703c20b041206b40d482dc9bb3116483a4dd78a5e16d46e9c4771fe536ce21b84430ad536c612882dc9b2f11fc29785b5209935ce24082590cc135be09881de9a7b011c22c83c7099210a41f147b991521ee2447c125111d347e1dc8c429a3308bc77347b98f72328267ac7b10f8a01d4056810f0336075a621c05d18853286117809698fb0eb412b82949887017c16e488f911e03b2606c08d08ba416a416c82d11321eec5d84c0b8e0a178c3234bb1845e026a575c47d0a5e16d42ca488f80460202445c3d7110b3e043204869811a11740c680430141203e01b880e8f6b206c3da480f901e022a40cc459011a3e42407c84f0ede02523f9c409091d022e205848e8113022400b808a8fd711542e4849c8fbf1c3c2ab47dd80ae3e523e6c5b90f35096e12d82691885096e21887f28173023c032825b017118ce3618728890b0bc4075439b8a621a9a1ccc21f1eae1f8a189c2c1104e203a06dc79921ca1e6a03ec8a90fbd01e6337846100fa11a423580dd00f2036c6eb83131baa0e6468f808d08ae13546ec87090b7e3e2c24c8d97073605540ad80a120fa36a21cdc40105f210946e7439980fa11ac03c80db062637545df84691bae03742308431046a16fc2428dd90e12420c3218ca11112222c447887310d21efc1cd8559013612cc01a803f0732373a2adc3c708a60f8a1cdc15502be05946d48d97035e31f2189c07d08d601e406d84691bae037423084550b62127424c831300fa11ac03c80db01ba118422a84691bae16c424c8d1f046a0e6c0aa81890ab6365c6e7803d084e026c3198ca081b701e403e846901b63a6a3e0c7b10edf22a43dc40db811e0374130846101b606dc05b80172135036e03c80dd04c2118406d907321121c9c120876f1ae235cc114870916191dbe1138a2c8c671ee445487b104e515762db849686033b843848ee484e700dc87e40db81ba1184778407981ba01f4235846904c209cc06d807902aa35bc0aa8bd51a523e640ae816308aa172c6d98da1012214d406390de80f308cc234846b08c210c41808df318fe1c3c2cf86431112223c43485590966157469484571f16126486180788abb190c44588730f7e420c04d8cab006a00fc1cc8de0860308cc234846b08c211541808d29011a3e440c68a1f1bc2028420080431f0632aa180c455046611a42358461143e430c6fb839d0ab63c1c6f084271955036e06e826101b605546b780db02aa09cc06e807d08d611841cd855d02d205840b38d190602345a2aec1551a4e05740b187eb1b62367c048907e890b16fc33e84d5093e220483d8cf4873716fc22a852f143e40e42b584d50d8a13cc1cd8722885f0a8c794433f932a26843a7899c85f30104218842f097215641ea80e190d2223c41740db81ba01f4235827301c211842df8457093a126426a8f8b0466036c0cd82f90c86220c45387dd062601e43f590211b3d0c4e046852f031a02842b5801f09e619442c942f98f8206342ae40db846611842df8457093213547c5808d08d618cc3e086431112223c40c886905f20e7419e830500f241bc1894079846611ac3e086431112223c40c886905f20e7419f888511521ec42188559084a100421584851b32328c06b80db00ae081403c448589723e0c64c4313860e36c217cc4311bea368c2ac84b9084a378a07dc52f0ad5038607d807d08d60374139823305f2066c0d780e1062634ac68c839d0e1643c2189c2330b7e)) (q (ReplayFast.packedGroup 6 0x47de0b881af211d47d60d581d6a2ff14ec8bf51f388fe06dc05b51f1848e02ea8f7c1af03b512961de81de852f0ef414b4207840e3e2c25251eda262213242bc7c910ad47a6405884c894b3a542528cd6a3bb1ed442b44a59d2e10042528e0d0072203a75ec7370b2d203e336805708c61fcc427884d10a240ac41a87b30c8215168ee83f0894b10b410382231ee9081e21691ef0802354474b8cd71d7a3a5401b83c5040e47a48f987bb10a2025424685451085081e02b83c5006e033c40787f302aa213442888350f660fbc3ee8075040e03e408a87d11f5a202c29184a51dde13742928e98a3d3118c8f64ebd88ce3af28c0c463006e47a48c091f2a3df47bc6a84839907221428f7ce95085a10048f88cd71d2e118c01b91f30ede02548f78e0d02ae059474c85351c9147b602b87b3107247b22a2c59f02aa148c2a28dd91d3147ce02b87b1106e47b28f8ccd71d2e118c1e2880f0fe6213c421842d0a4647be0aa8eef1d32059470651ed87e218443ee51eb806e190479bcf37012d47a601b87f323cf40cc04b51e5909e40ac32051438a4e210a775c0c122853af623184651d7a374477591e3836e41ca8a2c1b72289478601e8096a3bf00e48eec60b1ea1476e7a087f8a3b3002c8e050978792425a445c3c30bd619bc44551d78046021a7a9c22908d63d4a8eac7c91095474e33790408feb1bdc3fa4edf825a3b7a8ddc84b0fca1fdc8dd51d188b644e2454c2050cde22a27b3c2291ecd473e3da8076a20308a488051cd804603c28ddd1bb0281472e11488b3a21a1902437c86f11661cba8e4c05908d602b28e3c4eb07f147167e5851aa1ff14bc0c990fea36713448d951c39016219284bc479212d4706114821ca32b05448ca814ca37f108c78ec47b00c23ddc78e83f8a37b01841e48423112546ee007821ca37311740c080a08cab14bc27385af07fe19542c951b7871605428a9c04122a546d626491b388360f8a8d8c5af0ad146be36185ee9b6302dc6d88f72a35b0bcc15b51aba30a026a8d4c52f234f16bc2b54db1871e36c28d2c0c702a1468e3d8876f211546861178867012d3f7e3dd8f7f1ec1216e2948140908b120405b452d80c6019416e452b8a5614b425e885b1089218625184dd097a3f7c4304f49845e08847a480989f6701147d9519f80d60b728ced0210159466e0638045099a04b4076519989c612c28c8c4052321465e0568f43012946561c58826a327014403a5191807e17ac8c28094a31f168c2a9518d808602828c5c19d116d460e8c18f46a31306dc23f9086a30f120405c9049210d42162409084a30b403c1eb51838f8a46063b78096a2e300fc12691711e8d42a607590a901d945fe0d7814ca2fb03040ab9022a2f70fc48bcc2470bee19828bbc46d20b5419e0269066a2eb14340ef515d88da4572806c4431ddd03d61f8900d1e8d03be07a801b01dd45ce7c987c11f2945c63e2916f8ede45b61138096a2d704cc0ef5169835602f28b3c1ab21ad45961c48826a2c709cc3e08f92a2c3059425c9010a2bf0134834515d833a02b2840c4812101456e17f820ca26b011c89a51598852020a8abcf8701013da63df87b71eae3d047b45155808e04c489a515389720f52798cf310f8a1dbc04c51518f6e026a8a7c24704e945361078a12a29702dc03182dca29313441f45147840a104c03b8f2907a9451623f8598a28714a442587e50281450626084cf0d4d3cfe0978f3ea27f219c04a513d88023fda89dc0610846021289cc04709a2447a392c6c50e4944de11e809ea25744ac083510580824412892c041224944d620e8061010544ce20d8f24820f03040ad81408207040c0838032a2633d04056512f831a1174052512d8e1219cc323512ba11a42da894c0230105449e4148527101544962f590b6a2470f8c890c6c90bdd447e21483e2a23b01840194897889a225a88dc7090ce6190a88bc229222d446627383f6a0330e5c80c5117849a44543e280aea22b1fc41268843002608727a9c24d1ea61bf2889c4370141444620383d4a21f04c4044510d9016220a885c017016d4426877821ca20f310c04051058c823e0485b5101901643ee4418f66a1e3087400690ef8fee212a876c45b00960282872c15f0131437e1de81dca1bb186c30e8076a1af05c484750d38b761652868c6670b2e43362fb90c789b60fca862c25518c9430e1de867f052943060b2803d013542f60b8904aa17714ec44b45f58bea0e8a85bc4b907b142d635e90b18bae17ba090c1211f0d42b60238061083a0212854c6cd1f694296293889ea12b0c14110508f818e053268fc3ad1a3d422e01b80949cc70494731508988b2013426b83e8a10b09647b9507f8a5222da83ec051015941ee11a8f92823b047409382dca0eb11e41fc507384b2120405d506f8e7a319282dc051015d413623d80670179412e06380ec8dfb093410f438d8dfa0e34632501d833a408c00480ac827b04f44054f918b6a14bc23e85989f0f082410582dc9f0b11ec03380b69ee301443db8f41015d3da6057800b04393cc61268f469e3f09340574e278546389a622c48118890fee1e183fa9e3b016c7b44c738d2a31ca3d0c03f0f413b9e36e8f1c916f00f47c8480f88c6203a3f9c4630fe5022e231808a90ff120443f48b187863b9a455c235210522a62098f84914f) (q (ReplayFast.packedGroup 6 0xca88cc47722314bee27392faa6bf075428881daa6bb0964917535ba3d2122a8fed1fd00e94d660cd810f03b14d5e237842126ab01847bb532588de4c929a9c10f0b3e07729a8c46700a2123c9a7d1dd00ed4d3620a848f23ba3e529a5c0171e694d2602d8f329edb3db404c5071876a41c2219c1ad03a90046219801103520c1c3f193479eae08829a2c18b0472027a0d4c30702c20512065c0cb035205329a1c2f105654d060c5809ea67f061c1db836aa67b057c0a0533b9eb6026299cd25524a14cde2d0846509214cd602383e68e670dfc39953338902019c996c5fd1eed151601d884f109a214441588350f6615141eb530f8cf2124a84fc0910a7a0c3c84f52ef88d64cb295bc5d118f548ae20792b725a545ee02c8f41106a45ec0574435845a0c1c21a880d0fc23d5c86a51f18b6e4bba88fc42b008611bc915930e8437010c22d911e82873cf47b281430436066c8f85331807610441ea532f807e0f52996c8351e82016493580ad2657136c944532988aa170c24b532788de170c992c41f09314c8e02b83f0a64309347b7531f8b62126298dc5eb26354c7605b81dd00c60194830531b9062410c31f53198b9e127a98bc68f09b14c567a6922ca627174424c531183563e12987c4570842126289fc557227e21b2986c43b0931224e1e4841b11254c2e1e48892a61306dc7c24fc98cf23dba15ec2e11f91046e07e887a8227046c15e8112a60f0b8c370519f88ae4632034c069233d4c16360930385ea3ed2980c45b07c548260c09208a5ff40743db52fd88de11c427752fb8a5e11dc2c952f982ba40721f4c04b07d1480e0288467240601d297bc12d0a4112f625184bc9dcb0f2477247c380a2119c83e87c325c54bd6033847b07f1427e84f8150a5e7106c1f052f188221232977c4710931227644e82aca5db11641f452eb88d649aa974c46709194b9e0ce907ca5cb11641f052cd832a03ba958c6ab0dc12bb62af86c50e412b9e2f58dba8f4b1b3c17680f70f4912265148489144d2b169588ac50c1a2b02570c0c1007a4b340a24a8b85422b845768ae7065a2a2a576cae106520c9c5494ae185460a845768ae106722a3296cc2a305424b62574d2b51f612b8e1168ae315e62b9c18e8aec95c74b94574832915c54b96191833315c121862bd8860a597039c96552e3882200ec03a52e1807e025a96fc467015d4afe95e92bf19f54b760c792db8e3a15b296cc18f076e1c741b252d7909a123a80ecf3d1e8211b480e52d58ede213c24752d38bd6103c1eb52d180a201646474f299e523d42967c10500654b363f087bd01354b2e36682b8a59308dc74252c780a202aa344c7ab0d114b162bc887a87bb0f742f84f9d84ca07947ce52c388ce02c2960c05908d602ca95fc413081a3bd295ec40f0812105467c52bb84624ab295cc467091d4ade81a848ea52f01041ea5295a52e4a5295ac23504663542959c23525594ac6313861116854abe30786250c522b62956c03f203e0f52955c463091d4aa62338dc6a54f113422192a58db61b6432e52a380b2014467452a180a201da94fc41500a2486a8a3c03b228d4a763378f6e8f430f0c3d0529b8bd6305a94ccf3b20454a5e94b92990c52186c56a5299a52e2b6c3118b58a52f1894315861f15a54a5694a9297167618845a252978c3a189c59e529595862b1430c8abea52719e43f952918036005c08643f589de0fd4290528f88e619f424b528d8cea1242945c05120114a260cd8594a50f057c2938140a50b010c041528382ca49447ad8554a503149c2ab527f8a4a1194421527d877a35ba93dc4f507f115ce02c83f08adb15b421d8572a4f3115c0505099a13210d293bc22f1f1949d623a8498a4e7065c11c80a4a4e3006c050526f85fa0842936c1770e5549ae02c83eea4d314ec0d785949e3b011c20e8f1ca4cf1c3c2ac41078a4e041a932c481210d498e0708558a4c3174c1db81dea4bf049c1dc81dea4bb0f5492dc0e10aa949660928045075a0ed41dc90a9188603148ab5257835602da92ad033092104ae0959253855e03aa928c03d02ca0252927c05707dd493681a83d4a497057c924c03f0129444e021911321c1491e24090e0a48b07b410652438fb621f2920c53b029d07ce019905d03e60b7237ac6f30dea11421bec37d0e5d48fe12e81b5017548f6292880ca477100c2465239878e1164228523788ba06342b552358de21ddc390523388aa172c24e52318dde409a917c06708f63dca916c6b105ce0ccc802522b80c20fe427d8082a4530dd41d1522786e60e8a912c45307c9038e1ae80e2a44703dc7e45221a4422b145608607157d488691086210c2a2ce2910cb430c162cf290fc75d05d21b84410c8210745487633a808aa437119c2478857015d48663788740a19f149486751d5833a14a48ea80aca42f14bc23e8450a09704a4825521590ae3d1a909c5a1091541a60639068a42320e404545438916150c31f51ff82e647fa907c56b0ae6148c38291b79016220c321508fa36e423a906c1b703b9482e0bb92098a6a15aa903c44d0ad548162d99050832701240c980a6a407477424652018266048c16e51ff835e075a828c47d20a147f689887aea12b1fc43b7822f1086025c2918005212a054209dc7f10ede08bc4218099012e04ec0028220a3f710d48fccf590aa5) (ReplayFast.packedGroup 6 0x47c06280eca8ff05ec0a840ff81fe0b72a3ed441109951ee12390ab8bd608a48558005110951e62938161086942ae7b390ab2381097612e904ca8af11eca2b54338466428a0ddc47f037650cc0a95477882633aaa3ac2290c81519e2079466a8e720c4a38d0431ecd51be123922ea8db101462f44fb8b3a13ec2cc546b8a6a053aa34c4050826340aa33c4051afd0e6ea32856b0e3e0e6aa32c56f0ada132c1cd5461807e057ca3094639eb6026aa30c52702be155aa2fc6d90dba06dc2ce545d879210b4469545b876a0daa6d8c0651b6151660338f85036236c2a2bc6db0dba019c1ff525b8972496c8a9545582ba058c65754538136403c1ea545184aa06d4793544f8a4e1494668544da2a64234083544b8b42169c68a5449807e511e8f3848ea88b1b6c1ff544380ae1512a20c465279b14a440547dd8f761ecc3db883508d24f343ee4e7b8a4e149473d543f854e0a8c0a8543d8806123aa1dc82702a14e162079384a87316942465437809e4212a1ac17703561caca19c023016d50c6200942f8ba249d2a16c76f285140d681a8492a85710049855429909e4cdaa13cf59219d50962379232a847495404a542188fe06dc05d514ba092452aa0fc6dd02120b72148c29105260bdc108541d880a0f5a91ec3d7206a4f527cec2e51f39475623691d4a2570104895511584524452622c08f188940560af9014a31714a48c54ae182ae2b82911c2e124453d4e02c8f528cab119491e447788ee1952935c46b24d5432e22b90caa69b19e49a6473b8b821cea008c01300214b2611491d2a14308dc85052af846a4b22562d2af158904ae022812aa30310348c0541b85fe49128b0c3c322c11bf611486fca16f010485b449b88a6126a2b9c46b0ae54e261bc9388a5bb173496e527388ba49caa0cc457014948c61bc9230a47f120491f51998a6e466287fc45d21fd46ce02691b2a17706bc85d50a582b64292442c88507ad064e22e81929fab0d3c7ea539986a24e62980c04b26010fa622d83e8a5970bcc96540e38d8e038a539ca71149e1d745395417891e40d41eb519b82fa466aa0ac53502ee15baa09c8830c89151e2a3863ea82314942c353b9883e4ee2a07c171035a196c1c081d8a81b0ec40ef540b8d9617b2210c421200d10ce0229007024a05c40908d1f08655026022812521790e461c8865ca80f20a41eb5405835a0eb40ed540388de108450f5401823a494a9ffc5c7026241c29fec4231f6548ae336922aa7f7119c9f15011878640429fcc043013d166e025859aa7ef01240c2809ea7eb10741f25225884e48929f9c46308164c8a9f8c4550b8649d28d8c52f23613cfe81a848a82433cfc041812101093cfe02f805d1e7e3e1c04453ef835e14ec0ba814ca7db109c22991f0a507149494153eb90da219c928532788aa4c9a9f4c5b109394f9e34093aaa18f17dc8638594911f011444753e580863fde02d8ff6a7c719b424753e1847a3dd29efc05d25fa147a8ecc84d1e82213c3f8824d23b23c7a9eec14d27b7110c05b53d99e864b9a67ac05119e94f5e86e848ea7ab11942d0848ca7a7104c9e8c2351161436e1e590daa79f00ec1178fdf012d4f2e20993caa79b182c99153cb840a473c7b053c9800e003403b449b88de106424d53c780ce224a9e2c40b045e46027a2c6811e8909ce01b82730f8245b29e1c3c527831494234880aa18b14f405d90c50cb54efe2c68740a29301348a451f78a7647da9dec53502ee3bba9ddc5250ab14ee6237849aa76f011c20e83e2a36b11648da4267905220cc7bf8f410f6a2144057807704ce123a904c45d241149ae203926aa76b012c2649300a767139c28c53b188da02b29d7c24d0439473e8e78832a75b11c424e53ab8ba2127a634c3c318d14ea633687f2a74f016c84246658692459232fc665088a197a885d27908ea442a32dc0c70295195e32b865b08a11c46376871085571adc15551ad8af6046a073c6cd01ce46b29d2c2ed25614e8e0378210a44f04240df47d581ee0b9c3ea9226a743174424e539f8a1a03aa9cec0f9022937ee6fd815f1a614e6e35982aaa7330bbc7dac6c71f694e5e0c7938aa60f1ab498350278dda409a9cac6eb0e610e261c48318a7270e243315157836606e48ab528ba516422a397d0250e5d4e467b2821ea43f1aa490f538fa0da1e5a9c6c5b503b14cf620092aca02b149c99e901501314e2e38e856ea17f006401490bea7131bbc39851a3806e01448d18076a70f1034977537fa6fe05029c2c679091d4e0e17a82b6a2f711ac8bd53818d0248ca9bfc43101593f5636680e91fa9418e75786429e63089c79848d991ba23640194fdb85f61df47ed5017835605cc80b80a10046418a9bec41f093d401e02290068e771cec0dc8598a6f71af4373537983e208329bbc24d24294dd60d59080a683010c9a05215a42a1fca9b9c23102d202628b7d16f109d4d362338051040a4d329b4c71926d14dc638f86a68187030c07b8140a6df019c019536d89d6180416e4f8982f23e2296bcf1f1e824b5a973c46d25cd476e1268f1f23b609d20d4c6a71ce60f3490b414388ae3e2a007c527060e06a40078142a6d7112c3334e279c4e05429b4c7130d4d4d3e02b840b269d4d9e22b91f0a69f4d3c045536388fe4d8a9b2c78b03bd4d8e0db909ca6c3093413a41e183c2))))) (q (q (q (ReplayFast.packedGroup 6 0x51c61db817503b1209e2e384cd0ad90d161c08345104d4f760c4856ca66304a42e381890ada07649cc80eea5b304a426694cca5570594948c7091f19479e1aa81d8a2df11a49e6512b816a08d41e785f10bd6024c11f8a2a8f4317ac20287a09d7b16e475e50e1a2da4196a3887be89d313a49484f29881e3ca2810c5c703ad405e11794a89e53346405a4edba3ce4aaa76cc18f0ad93b468b7848e99cb19b45314c398276213a60fc66d18d1211601f922a8cab066c810457d807e45b48199384843f149c89540b59872087c05a840127ca104c66e44b5896a405a061c5b50a5e225205ac21f187202d406184b51c9d030e05a8c39043e405c72740b5816a030c00b8844818730e483c80b5043e02a424080b700463ac40618e130252061404f81d501d60d3411e40c387860104061944d0caa454c2be8543a79a20a205ac21f016a06ac72740b5833630e410f80b50092150ca268e128a87087c7588c39043e307c60e8542816b066c61c821f01723394a2680b500763b447098185013e08f460f8527036a066c8249201055e0ec407580ef03be02fc259859f07aa20a44178f3d1eb2051c2a983050e0a0d92768c2a705422f9c75fc129030a03aa05acce50336513405c8ebf048e02d476890ab19d53b460988ff701023b4476c904905e20bdca5b90ab1c393b668558c329da342ac6184ebf8902438466e4ce5a0f23b4ca4a92c91a1530f623f81b7017930e610f8d56948700ec7b082051e51087e207821e90df4194323421fa992087c67246ef8b4219568a980e10aa9179e26d819b282112de28581de896b005c00d81ab02e64f7210fc03b09024b2425a801723e602dc7b9819b0356091c25b8e8f0ce2087c746912f047a179c60885428bcf4b6461e4543817248fc24094de896f3a3ca62846507863a34897845d0b8e0634111920f0966391c9989441105112d696484b50cda41e480b94c529c512d625a8063017248fc25b8c3b187248042a186711db642cc0cd94d48a8712d4033948500c602e491f90791dae405c72e8527187630e490083c329aa210c0cd884f2166122c2d38eda896f19b40db85bb29b6120491f80b9202e41e425a8063096e019c1e18543240242cc0eb818b047a028c21d859509b6179c2318e888bcf179c41b884f249e122c2d38ed08bcf210c2938e468a8730b423183c31ec217ac41888291efe410c40588510a8512de61b8c351cb6480485981d71db2062c7d08ebf0e4e0c1c3858a42896b02e491f8481007647cc05b8f73033606c412394d529ca087ca624379830a077a10fc6710a4a168423283c328f6210c32a880b096e12d44388f57105216241eb86d10bce18ec884821f053a0de4377886ea9cb41e480b94e38786396ca2094aaa9ab41e480b8c3b18723b5c72e9201289a38840c2809f044641043388edb0ba6534e83081dea94702dc01180eb05de07522aac5270972056c2aa50b38ba642caa3dc3c31086202c8fd884f1052122c31c83d2a89f3abc2454ce5a992513c67253758be2298a672c481247e02e49ba8b7316e248048a594d319da339400b8049016e32cc0cd81ab289a3312672d23f01724dd480b8cc50a4e2dc45b992010786339467784650b42528ca3d4ce5836e4c242dd81d719d205540c58463086a33929bad189008621a47fb8423290a4dd474685a10a4a52f6a5e884f28f719b42455375a102066c9ba8869231230ec61c8ed71cba5134a6a488b8452222aa27d44f292a336ca3d922ea9c3210c41b54db8dba1b642cb5491817248fc24082a105de452aa27c481289e005ca48544fa9c2525433a84630786405ca2794c70786536c667544f8cea5394a7183c3289e535aa72cd1129c751eca1054e1a92a02e491f848116da2dbca6fd14b2402534aa6ec2330e1e191aa6dc52929ad53661e194d78bd6472aa6ac05b0262010c0408ff72312461c17b82f1296e385aa69d12f0b8e06340ef83b1047952de0c294b6a9a3140c0ef54c9881e5322a67c52910855316292846507865312a64d4c91a9d124e2d38492a99b062407654c9a5925322a65c70f02c2155aa64d495190d531e29294c5a3d2484aa61c4650a4a53068f493d4a97f47a4247521388ca484aa5ec3c3108552ee0d5926ca97320ac1e954b783be140c07754b59d5e191aa59c527086952c61c183bea95f1b5c28f51018be21a14a434fb59f6a03ba43ec3d71f0219123f6c7050ad9030e8a9882f1eb21f3c4148f3d0972056c0608527289a429406f85550ab2030c1bb8709034e16b43f6887c97d70f0c88044c389862faaa56c525108506a638987190351003e0b0800ea95720a47b054a98cda4102a53c03b2455529638e823ca9472134427927f279a33b48dc8cc4a9431bfc18b549f8ad213d43ca43ff8c020ffa5f6c4652455227e0ac889e97d703248cc452b97da2fac2958e04a93b138c828549b80ce139c1ff54998082222a23bc0670792023c23b51a58e7a1c0a23bc45d08ee485a0bcc1792349525e231922aa92b51ec92350ab8cde42aaa49c72d0ccd52467b9947b8cde51eaa39c5eb008251cc1eb548f906252368218646a917220c00294899eca4702a43c5eb14c50e661cc813ea90b118c2328ecea907010491554818bd6191a0cbc04308ba4634051819704791f3639b87cc98b3123c62c8274823f064404f40c5808a) (ReplayFast.packedGroup 6 0x4ae4427909502762fcaabbcfaf1f1a43be44180051eca088209ec005000e04f4110413988ce04ec3e2822f194202640028001000e02b409b813921de088284ac76f08ce08bc6508099000e055484a413b8ede3284003813aaaeb019c23d8f76aae70624094955e828301f40a05515808a5452ab8c45b1f15052e15182a7035605c40a5551585420a9c0929514aadf0a841538fe29eab01147aa555f899a03ba9b7c53b05460a9caaf50eb88fa43aa75fc2a1054e012475f52d780a24b5a152c08f054a0a9c1e4936eaadb05dcaa1556ba74e02d2ab1c2a3054208e4ab1556988b6559e0b9918caacb05547aa5563876a0d82ab0c04b1721557e0d78152aabb005c842552f811e54baaadc0390cf208149a753778cf24ddaaacc4291e49553e046954eaaaf02341e3804b20b955561179553806e10543369446aaa317bc792554f80864472aa6d1bd16c1552e02591b4aa931cdc2dc8798aa8f10545b0511d854a0a9c1e4911caa8b0604aa141bb8a7606eaa97c05b2a5d550e29a943ea8ff181c31f430f818e0c3ca3f55418f6e328208fc049023d54fe93f884f242554f611c8f74aa771664278859caa1f543c3dd5539806e01d43e091e0aa6f0bfc1085199a362466438b5535880a3462a99d44d190954c69e18efea113178c8444ff7808e10a47fb485988b617bc42c552f878e011c82e552d833641fa090c0470852048243ac7e510e954ae1178d52aa531a74391552784563a4aa92c03d1c1d047e11c811ea80f17aca03550f9efe0f62732c1571cc951560d5950ea7af14c427753718dba146a6fecdfd02ba05a470247178e2e4dc2244c4891459495692a8096a193054c0cc44c7881e101475440c9898e03240764b45958a2d145a08615158532d6a2a8cc702ae32d23e3c7c50f8e3d0441587b3109a4f5c1eb413fa19204faa91c5d10d024df21acc35901e154860c394fca6a710ac529523b899a1e827e7c4550a6a1f3e2668fce8aab454c4178f590f9e12e4a2680c10aaa066c9a980de83ef118c91d41f383e607dc16e442180c21082a8fc5d10856127aa8ec0610846021ca77c6e70a41416e23885b129dd3d2e175805120b602b40f28f4aaa37031c0b88150a897512c68885a51a25518e21890d4a34f14bc0c491a68e1b00fc0b494630e191f4e0c383b503bd12f625e80f90fa51c3638690cea76716ec9d94ff38b6e11bc7f94f4b81ee0dec7a547d38fa60452a28d2a528a103ee2d880faaa2f031ca8ac17101d540d681a83d6851f091c0ff828ea7fb01849fe41bd837a2252a28c2dd04ae0a549f4c3870cc5095e1298256a41b066c8e4425784ae0b7252ec45527d11a663968c470ea21d5c52e421f879e087c68c84012a2e48bc906805b200e4d24a288f27036251b4098910f1f0e1b7434586990dae147428f85c709b1483610f9517245e3464200920d081e51a4a629514aa33546478684071a1d546620184111a11545e12c821ea8db103ca3655158826544e2028d08aa1f05d40ea53e782d2057473c520daa1e483420093e6aa23107c7bb550f843e4e9c90691a1043e4d74a34520d845e00fc2f583d71062410c335864084ab508412a85bb036e536c8f9806508fe48048a583b92419543643290ceaa171694245421f9a3210049f3821ea01f430480790b69ba706bc6e955099f020f62a64d4c90c8d541ea648640a84f509c3de550588da202a8c5c2471ed1087e10f91a11d6a541c9e79505041608248d085eb079e17c41178d19231619ac142828b160d462e09885eb080236fc202866b1d5211e403091bd1f060fe4709918b220a07742e38eb0aa0f346420093cf221e54168d08cdca91b52343df5503804a007404143fd80c20ff2a80c69d0e41523ea4783d6a9ff091c9605127a24e454aa7ec5d1207553ee2e584550add47f602891fca9f31b6432f45538a4a154aa7bc68108e64e82a7acdaf02ae36729c0c473270153ce6d18ae11b6953c62e38ed89f6b04a40c484cd1f6a209aa1dc01b287553be29792eea9db16fc24f54eb8e16058c7c654e9818e4b62a73c16301352df67c987c12325087e1de8b7d1a321004a6294e7046e17ac2078e970ba604c40ef90df20e2061c0ba819b1c263ac410f8e4ea9cf34645be94e7080253141de803f0bd6103c20285d30262077c86f815501361eec7bf8ea9026200fc1ec84b30a3202241058209237a3e0c8c5cc1d1d66384ca0f918b035a393aa73cd19080253142078dbea9cb1b5c36c879aa9c7119ca2350f98e0a3e325becb7d0cd208bc87c54df8bd608bc44254d59066219ca66c22f1f252df68d083bd1a3210042098405298a340c11785d329922df45bd85eb0c8a1c149b654c9807e3cda9b6c4790f3a1e64372873900d20fe49b68f76a98b1a0c98c54b78dca0b72a4ac03f290b119c9154a21866628828d0c03f290a46844195485807e4b4a7b4cf69012d4936926848ea263066c898547784ae1ce432f53918336076296dc30702ba4e448a840ab848e066c055514f888210e424e4fef89963fba895c5b527b93ca60ff914e8f43065496d40b5816a08bc3d08f29225602d4a428e1d00ce22c4200900728ed52163d08f29225602d423d806711621004a3b930b210e3b540cd81ab20fe3962a0ec03f0bd650723d0c0b5045e3ca48958ecb0f4202d2a35c17728d551ee25c852524cd)) (q (ReplayFast.packedGroup 6 0x2b44309861715a92b46568862b16ad183e59c860f16aa18945ab460f8c26183c5ac4b39967a2ce43068b3aabe7186c30f8b5cabe3188430c8946929325244fc861d13d53c86af88f2116b257cc5ab4ad38aa2153c4df4ac1806e2df2314c62915822b4c56b860915852b4e305862316812b063148ad31676185c5aa4629958258443088629167158465608abf0c1e2b42560c6050c3a186c5604a93846e1c3c549560f8702319254dc70f02ce12e454d560d846e08cc6b3560b89fe3ddc27741eb83de07aab04c4090fe620e497555c3826210a40444f6b80c204c47b54485811244a424295c2ac0f454c9e18828ac0b04c403084232509580e38490ce8a7b0fdc2eb86a70a7a18dc77256018a5e06347774fdf9fbe55f2944cf41101602b42919288abff11d491955fd88d64bacae384db089a4142afdc4b32ba1461623995aca12b00ec8c28f9281eb016423580f49aa3119c8ec928c99e3119c4148f7f1e8220d442891c925d615ec2464c399d2e19b4afd95fd1aa235ac9e28cf1274e373c95c884f0ede30e46509095007a031c711480d901a4d6c4059043105218fc2a583d29aa33a5cafd8d191aa157f676e8d191ad957ee204840f1db907ae0f58032a5ef134497b4d1f807e05a48d5455582b61552104c131221e082c1048d1f037206cca0f94af1f0d347e887813129b6077468f83ad010613a47c34c399a32373c76e8e5f08ce4ae41e28c38a40f10f490355f99d1a081466f55f79d260c1c7254fa38d1a3e8a29fc6a10d3614faafac68d0d3617caaf9c61115a957c6af895f315a6181c56b55f38c4218545aa55f18c4e183430c8ad0abdf14942368051222d4f2e028803b279557b63fb888cabd7472442b81f6abd313348d355e788264042af2c6630cba07e430155838356421a9efc41f285d49167e58520a38b05c40eb40c983124912062d573099a06242e380c5019213bc8e25245825255cc41385c71f52075c1a882ef22fb0e141df44ab884e12ac9124f3ba2fa3cec9734dd38b7614ec6e94875820e21d4a0851e9a3d24ea2810c453084a47c2582ce732b052bfe226917a95f711c424b4aaf82624082555c405265d156e2f5950e8957011c2ad84c10ba204c4ad6808922b24dec9ef43a9895612a40a843a78ca6165a172c1ed2489079e36982e503ce0e9a1d2c2a105e20b7215dc3a905760e92554caa915f62aac2c18b0495532bfc5548579155d2bfe2bd857f15fd578e1178d50abc3019c61e531f88b24c7a8b5c5d322d550169399404a37f0a948df55df878a45ba998c4cd266151a62079468a53f19b494f55d18b6a5742ab1c18b2ac5423e22b8f448d73031c84742ad8d720ab26b8c4551ae129762388a5caa4b00fca924f1daa5e3c72061c1b90185209e0c48826a8bf11fca2f50d188fa4342407c415101d577637c8450a6930a049a455db88a649d2aecc41322c1575e9be864d0b2551662e8932483c305cc93c40cd8096023c25a83c708f6019ca2c841b07f23ddc1638f25019a175c0f055d582e643b2ae9c41b025213449d953db80b606ac9ed9166a17b013409484d121790de60948378aba314bc91b55cf8252573602490bcab97119c02891ed25e157262bd8e9aab8f016439b847d01eb198c32e82470bee03d2ae2c5bf2875570e89490a8ab83120405c923f229545ae1dd916aab7f00149d755bda3ee397aaddc40f1d2d56e601f84031db50696098915882230dec17581e5022206928eec48f23ba464aadbc41527f556d623394a6ab671a842f7503f88e640fa947c5d5251d56c61f295af8bc6191282ac39720a94c4e23a84572625565e0269596ab5b114c98955ab88de106450f55a9806e08bc5be543588ea50d2a21c407288545660239158ab4f1c243878e9c8aab01042aa5129803644a2ad2c2a105e24122ad1c125030e07527aec1651eba4302764c66f0cd63b22995c43b086e4b0499592eaab433954763819d1b89509e0b290c10e12509aacdc383071e0772922c38f283d09fe13f82f7296120fe41f88a2850304c421585d10112127c92282c905fe148428f84a725fa0a048c4805b09de193c7bb42818ba210ac0988089093e0a040f6959b04bd543e01f950f0135567e11a8e86ab3b17ac6a95245826210ac04485d1248a127aacdc383071e4ada922c2812489565e2129596a62710949895599833a041c79d91c8ab2f13442ad55958a6a05f42b5430f8a7a0c3aac9cfa9031255cc9cc8826ab23178c1f4547b82ce51eaac7c1292179563612c90c2ab1717f4890549f8bae3dda2ecc04707ca0f8c36485d90bdd4ede2eb91409ed308d41268f68a63f135c8d34d7188e24c7a0d4c5b30a5e414439b84e30352527a6a1c893002e46d25a9c4251e892cce2de928e964f4fd489093b68bbf07d42ef8602855b0b8406b82ac964b2c9c5998b250eaa2d4a599c7530ed62cca593c7670eca1d345934d339ae234cc0ad8d42949b1d1452655898d32298293dc50924f5561e3388e9cab0b0ef474e454580ae118c20885452709560e1e38459242d56067b9838f016d55fe0c2918ca8b311eca2c557d82be0252a1dc457275903362578105019950160c0853508ba171c606856f280a50ea9c5c5c527154fce23a849ca76301449d850d588764e823fbc7e50fee4352908d21127e555ee2048c1aaaf30a9c5dc84670cda) (q (ReplayFast.packedGroup 6 0x31546248c5117c230fc23383c50b4214940b3870f21312996607869f2ac61a4c0218c0d0e52126c75f86a509b21a8c2f9929b14c9126e607849b027b01b49d38b47008e3dac09e4b478272547a2aec4710ab92c9e2df93ac947b06ac8394a399e824b9a42cc73701b5126e607849b027228e45cc806c8937303c09c86a30d3e0b3c16682c304b2478c91786030cbe1d04108958c85a31424281879c80db21640368ba9084a21640368ba902724eaa036c45b2aae126c60e85d102720b3c168849f093a109c23a806c94731744212849e893704e424d8c1c90b31a8c3498859147a3dd4025845b2ac62064050822302aa05cc5938a391792318c6208bff08ce5882593c04b054a306a51ec859174e2c9c5b08859174e28f4336841b0272295251ec06f14792166ab088591722116c25a90792ac602840aa8c211657118c1e28c1329662fca42cc3eb0d461a4c16782d11722555c42c806c96334f0c3db4a47839602da09cca47027208a46074a478272291c34986a30bde088c34f86a52ac63dd4897929b182e3afc26c872914cb304c5ec8c210e1e12e45a34a47827208bc5c84a419ee23e4a51ec6a30d261004aa89546947317bc8994a35843e2e4250ec41f2ae9284e27b83e2854f0a841538f54915f136454d413985861a4c509867f1fca22bc09c86a30d3e0b3cab18723042217bc51a8a391846304c3858a1c946b0a8c1508a35147a28ac5338a6505120ca458c8a4694730a8c1508621148228e4537832918252c7ea3a902d1e3d284e4578b6d0cd204e44578b1f05860b3c10982051426081435186930bde285cb0f823c963f1a7c34982a316e2410461490ed1032062c0b98c350e52309c5fa870f214d2c663ae8e9c915f04e435186932a9e22bc58c8681165630b42f68c29080a17ac9a94b19827219a458c8c1d0d461a4c2f7955927524a6c8f24b19aa9e306a457c139163222bcaa78c1b08d630748ec93a8915f04e434982c30cfa3f94595826105860b3c10686930d4617b435182cf115d2c6609c8b81163e19f48cf93491656098435186930bda062c58c4b8d91de2e263a888ea963f2c7c5e74b81aa9e010c046848310d22ee4840924700b654bcab584b50336091c82e8c4917f63afc62883c108c62f84293815b237504e63348b81171a04e45dd8b89175e2f3c6338bc9176611948de8bd49767319c5e48061108a2f0c023905f27ea178ca3a888d10ce478489c8bb298cf0a8415395b908c610249d48bc3288e213c023803d0ede2eccab28098975f04e43348b81171a2eec5c48c1d049a119c7b480050002087479c92de97132ea45c48467049a48545d391d900de4e145d0954d1a7a2ebc99b8bac9863093494f4bdb88ce2efe20a9616827304e45ddcb8d17022e445cccc1d2af210545b64139971a2e04334813917222e6410f8c17164f011c5934b99971a2e0409ecc1d2af655e209ccc3117762e642338845185204e4616840927523b6c427884d007a1fc47a08bdb2392545409e8bf48273011c030841d223a417c1f280910bc62fd48228138971b1a046078b8d0cfa11cc35186930bde48946118b9118ce1efc8218bbf143e10044588c1698cf45b401f8c16977f4a6c8968c20971b2e043348bbf17192f5e8219474977f2ee45b6932117212e065eb8b81171b1a046074b8197ae2efc5eb8c1d181e19a412c91e320e648bc0d58b8116c22e9c5d78b8d078a51f40454b8198ce2ddc5c08b6b078a51f49d44c67806e460420a8c672c471194a23561b8c0e23aa5ebc6930d462f5c2f68261047e4a6c5154bd7aa5e0b0c16782610426586c11f8a1296332f5c58c8bc2964f1a8c593843f22392efe9d3962296571a8c34985ef24492c665df85eb16312c7eab5952f18992c6634f8693059a0b0c15182a106361c2c1df872316562c6418e8b1eac4755aca978c28ac430044a59561fa53658760c590ecac3708145b656198a463bbab0bc037288d1fb63df901f208612cc3f686468d3b16441c981090e821a74277561586f603dc404561399da32240b28cb2ac2308a41178d5ea03f00fc80f83d8abe70f2c1e384390ade1362af8c70321b5561e2cd85f0a8932a6454f854b15454e266a28d7902b634d26b4c7091ad14afea3492bea3bb056c6a04fb184523ec2567c7930d092b265638e8c9513119ca414a8388ce4772540ca891506153c2a58a8095132b24567854d15112b1e11a8d5895072b1c5414db185b636c29b5c065016d4b6e208944886130ddc184437f8afe0dfc9ca487990f216aa48dc91b11be00ca910c44126d5447e5ab8afa9ccb016c7934dfd84523a12457d11f0856180c56c4873915e4e22307c8730c1d34ce00591089a5b16846a84cf79d2e059c0b08e0296bb333c649815d19ed2d66742816902c23502563cac70aa22b3a5abc437087616623f7c7ef1d352d5674e8e9b0b4a3a5a5a2c22b25b50ffe035847907fd2d0e0948807900e2d0c6fe81651cc92d0e4038d3295b70594711411b8b06046a56bd5871d2d2b163858300957b2cd43088abc8c572b6c5a28ac50c2618ac56b4b41878e17b259ec3c90c052b6e5a28ac516ba185c56d487390e657cc5a18619168125262f195f112912ce61168d6a900f2ce44038d2d02c234ea403c159100d2ce60b18dfc95b32b449104ad582c638ba568cad10c12188c30f8ad895a3) (ReplayFast.packedGroup 6 0x3bbe1db95489b5355ac600cd3d1ca92c560ab8165162a39425dbc473143d2ed605c8eda962b055c1478cc31623115423990e2851f055c01e816302aa2a0c58a828f0b9611545888da908ea4c94ad68e611cbe09cc10f8e84962311542e58c01176e2ed41cd8b111b4e087c5898daa962345b43dd8f7f04e63d846d68dab08de46d420f84c9002e2c449724c0188aa172c23a95ff264a04e49c0923f0172300476dd14b24025032600cc0104e62fda147c28f16fb055c7274b15851e055c58a8e4e873751941cd84bf0e2d2c56541845502ae172c0aa8b151c963bbc212844309312c56209815700a22a0c9c08e47044e4ab4069953896274034ad64b118bae54421fbc6dd0db60fda57fc24d25392a0e0b281571ca10a3e0ab81651ca2055c0b18e4902ae0a3c26492dd150619c47294a83851e1324a788705210608d40ab803d082a055414784c929e21c148418e470b8e0ed4541822316223692147c4150b8e0a3c0ab803d1626055457f82351caa52146d34aff9626025c3b78aff116236aa589c483016a395433a82351db6511c7338465261239b2147c157007a05541da828f0446025c3dd87b3082a171c5898b1520e2043ca1b8074962b34646d54b13812e1edc7a0846700a22df49ac80ac851f0a3c20a8669076a171c5888d191b562a0e233805115064ae4087884d22620762588c3b504b24214146804f03fe08bc8b9428f96221c741da8415162634647378dab0ce20a3a588cb11082a0ed45898d191b5619b4147c05124360a3c9a84b1384b20a4a588c3b528b619a420a8b1104b24214839828d245e01940ff95a5269e3002588cd191b5608bca714af385fa0bfc28f4af196222bcc3a28af096231d443a58b1095eb2c5457a875d16250d661ac80ec9f8746547d34f71880a222a7aac83120861c3c31f4ebf8a4a1c248c742b78d8e0ada678c6f51fc10406080960a8aef213c42688431e8215dc0564c6786e2487a60fd4bb0356008c79343e188a60f8260ac31906c9304e297939695ff119c67a480d881e307a066c5252a0900566338e97019a335c9d38db908ce005422d8e931d7e3a640989605098e17ac33683c3298e3a6c2dd86ef0a4e47fc72446ef87862032066c01508b63a4c6338e971d7e3a647b0803b0822304c7bf885127aa3a6c12a94851b7100566338e971d7e3a647aa8cd71f16383400a8e9308221bbc8a98db9105220cc7bf805108ce3d043da8851015a4b8c978819b021e167c2d3958503b900567c58e0d002a3a547aa8cd7182a304c876841b019a05540b98f25260236e472486c9018230d474d90b1223100567aa8cd718ce3a5c20580151d262bfc6dc86ef98ce3a5c75f8e9918263e2c12a84b51c1a3a6c3778e4895ff319c74b840b08c63afc74c8f8b1c1a454c7bf8cf110a23a6ca1e866915fd3d5675f8e9918ce3a5c9d38db908ce3dc474d91bd1d2a0f1400a8e9308063d5440585272ace39227aacebf1d3220a48a98f549ee33dc4b028e949ee33afc74c8c671d2e005474984032c0e3d567c58e0c98cf319c66b842b211d319e22b8c671d363cfe23885b70d021272633c1431c1a3afc74c8c671d2612e401c845708260f5441483c30a4a3cfc0ad8e49096a54146dc4f3f8a4a104c92e85a31e6f229c74e4ebf9d7e4e0474b4ebf9d7e36e42338819181a06344348e93006a335c1e1841100a250142e38e4919ea47544158e9b2bf60f5275fd55d1819339629d814c802b005474b8c67884a423a3f2c70910de580a00ac463078a2064ab88f751d3243b4706822302aa05cc72485271086212c3e287e50fee041c0cd801520e636e200ac7e50182098424d90231d36005466b8c638852082200ac059078a00e47a38219002908262dd820895ff11f44148aff03ed3156292913e84cf0144233803b0822099a628d167035605c422190c4988321349ea4857a392215c9d44c35a5324b9a616d2e7033a14a4060814182821f120fbc40310523dfc97788510b3e07da613c03f1e6e3d9a611c67d0fd5308612690aa983711ac8ed406b80d618047bb4bff881e4f425fac67908ce47642474bf38a4a44b438485a323f2222242fc22d2145177632f86630bba180a355c66d1e7e3d8208dc6ab0236217c3704bd985d21aac9118fc3200920863b4882097ab0bec7f2482185d2208495840ff871e03fa5ddc6b306660aa25d9c2ad1f860af25d7c5390b252e9e07c811897331de41a883be97031b049c147f58d820bd415c410b82164b3a26fc3510f0e0efa08bc0f90946035c26f8fc5022d0d2e1a587f496db12ccac84a8d877a552251aca8d2bfe0662457c5f30936305a352c407264517ce53286a5146a126c22b82cf0586084435186930be604e49dc8603115e3c842878473093922be09c8b8125291a9660e8c0f043e2e44607849b1d7e558c53282a316da304c5ec84110d4a2fcc183815905f230840c68a0c85f305641e1870f05f2449a352cbd918261a7c34986a52a8a05cc39488af184128d651a8c0e970304e434982c326323f92532ca65168e2e02595d17b0f6d29965328139165610aca764b2b94ca303c9b7821f1722303c021954f2ac6303460e8c1b1842304c595816117e529965a38c0f14ca2e4410f8b8189362dc609c86a30d2631342f9929b19c9299660793a70936010caa78ebf2ac630345328c4d1786)))) (q (q (ReplayFast.packedGroup 6 0xf24a8c945c84030784130868483c308047488df503c2174421c8441093210049e84201887253da0f0c1eb1bea10e422085d1093a12642008201003e1a0474888df028607846068b151d3a1c9c1188031003e009c01783c911aa2364476854b14863c42100c5d108720804a7b8e908463330466982f91a2508066fa820103d6007c1188e9d11be2c560c5927884630c6c6fa820103d610e41e683c70882126424e84010cd23e3c11888df003e050c6068e430e4e17acad389ec8463080425981eb003e237c60682311557454c2f58f5491bf0f246c28a43192d08c61e48f111a26015c8a342018966007c0178c2525b22c5474e88df04024e04748420183d60f1c68083c91df62e14118820091bf00bc00f92d9162a3a745c281eb079200fc9c088df2bce026c68487bb1efe2aaa5c2c15517e12c56224818f29f6316c8048449031e53ec62d81eb079a0f2c1e48b150e2e31ac5c3840725652c56224818f29f6316c0f59543170a2fbc58a95e698b70f341e383cb18b6317438b4c25984a37d61e38ea6984b37d40f58e271d023ae40aa816502be394c259844b089210e40138441005e0f24a1f814d24ae427c0cd8c251c76368c20391c920364cba612c4d3184a436a740c155089610e42208d13170e2e140b2815f1982334c269909f21b5389e25995e71c4e40426face811bea3a72740ce9d09660f1c1e581551d02136436290e31e0a1c3c47650e39d3a08dc2ad4e8182aa12cc0b88e811d3a07ac1e38d011e0a39bc01b8527046e1c3c04d8f5b9eb61562740ce9d096607acaf38d1319a6149c713932f105e3d649334e2783d60f24a894e098d8617b26fac8bd17e30c6c22483c7005e0f240b1815d02d2389c6fa8e09029a066c5f88f051e2201642358e812013087c7484e81807e08c4804809697e300bc224816302ba05a47048151287e10e400f94fb0b961bdc2b586c521b64b645f84e09803e00bc74092d91c11389e0b4815d089210e41e380270882495c7378e81143e172c200856b0966087c95d8e909beb112421c802f1bea368c6da85cb0d72389a862c911130a0cb44cf50b19a9234e40ad8d868bb310f42ec50ab88b2132497950a38d2254a284cc5ab2107490c089508182ea40a60d792409f6747347d9502788ca542a800c46528712a0e72085a31c7d27de54190011c5d26d60fc8fbf0cb926be9f585588963498c85b43f9802e006c27284b108860fe228bc6d70a2d237e74e82311d210d6607883592609186e46f89af0c3618644da49af935e187c4fb500788da149488b486fa6023c9425985e310de15627f3d02b22353f3e3c2872681ff0bf407f4f698de21aec3b98722857f15e48128fad272a0afc9624f63950647746b247258aca1c9279cc0d715e93cc637b872892df1af42f6496d92de1d744b64f2d845e3d8c6504f1f870a0e0c05d437381ee0dcc40446a98d521d6c37047a785c2034435983390f4d0e2e3c38bd4857b03e415e434b8aca3e7a0a4c14907160d2a3c7c78f1f9538161ad82b4890b01142424d4b8a5e15ba431c4c90ad91a1e96a809889bb0bb43a780f9273a1f443ed8fad114a137434386e082db409c0b687e71029138635f8bd485831b54160886309c131ce70281571a9505be0b6815702dd14b629680bc95eb0b849cd4af18aa23812515c0d901a623d23e7c6d303d258520fcc65d03f2198a347c7370cfe414427e879a8bbf177c30183cd006512ae21295da82fb05f47e744a188aa1f3a215c235049a3da40028001043a3ce478f41eb826217442159071011207ac10a849f027212ac8418c4322b24a140ee828b1f621282255c5d10856127c098808903d60774145821526f24d5a250c5d1026207ac0eb81550856127c04481dd0516085409c90712692420c62192850be208fc51585eb15ce56747438f311d3d07ae2e8842b093e04c404481eb0cfa40a2223c22d1bf907ae0f585d108560a06340849e83d717442158131011207ac348810925fa1a3c25082811fce111c25581090ba210ac24f8139026202249a49357237a3cb491382f702ea077a223c1eb0d1a04c42e8842b02121a4497e849908ae022424f8139088e08fc7d88a1f15ea4d5c7c1864d1e5a4d0c33e82ff05ee1c9c5718af095eb174408481eb0d224bf4215813101120a04250868f095713bc7fa85910ccd111e8408c6483d71744215849f0cfa07aa18ac03f01361eec7bf941c83d704242e8842b093e04e40988089225241c4140844709561b9c29084a725fa426450f84990d3a13bc26c843908ae08240d781b9008a401c0f58c43074a0bdc63980eb0e42061c18a824515c62ba4578ce9d15e22bd284cd4031f061362841c5d120be0b4c16682d705aa077485983872052420c34884a729dd420e27792fd0b3140a628c90290a3d42061c0838b256d41c636e94aea0bf110c98640ff83da03fa82ec4011161411601f916ca05b14cc37a8570a01b06dc0ec4c01a85a025a5bec46724a90a3e26494f082af0a3c0ab8cc3162a30045be4d6f884617f49aa4c019802055c54181631add3f865958e669adf4ffc7244c0198022ffc6008a8302ae00f40b181551fc234f42e68e5f076e35ba802c64d0f2d3f8669e8ec91cde45b43b7884f0fe6399c8de8e6d1f8b11942d28da9a2da40cc9464c0195062c540ab803d1b52369c233922b1801) (ReplayFast.packedGroup 6 0x72449847ab88720f1c00f835b014e1eaa490c155003e00bc07989209283271c1548155078e007c01787210d8e25fc079893781b2383a490c3c702aa112421c801f005e054442ec0a113ed20060aa844908720f1c00f802f0c7a278436c86f1100204e486d86c50d8e15ac07989c712fe15342b1c0d91c5d15861e683c7281512ee2b0876b0eaa2792154c2a9117a12ec2b19305032a1fd22b1c4bb116a0aa445e81e111d61d7447681e10ac60d743638e290c791eaea95896089770aa445e81e1078e12ec3d5885d13fe1c2c0c78e9290bb1eac0f088b50eba23b23d5c4bb116a0aa445e81e10ac61eac4008c5d13bd20063b5876913f11eae0f088b5097622f415485630c7a1b642b291dd079a0f2c09c87170f561da44bf863d08720f1c749831d131a482c21747ab93c21eac31089428f570f341e48ff50c0e276a31ec63d13ca1d444f0463d8ed21d5c500456193fa1d5c4ef44bb897622f41548563116a07841e38c170d761b5c1e683c707961c5c86d8f690dee3404749831d13121d5c4c744bba3ba178c25d856117de15844dc83cd07923fd440045618552112421c85090a1e15a225dd1dd116a0aa445e81e1089210e42b084bb0c7a44c42b4860b0c46193428489ac8c7b143c469862323b912ee35787630ec2150425d4561a3ba1abc45a81e10ec61d841548541117a18f425dc97d13be13e42b089d1138a128c25d885d0f5648b428989008c7b477435788b503c21d8c1548541117a18f449089371286158427c893f1282128c25d885d0f562eea490c3c7089210e400f802707921b9c35f85690a1e144c2e18685050e24844a980832579477647083c70be13f6e3a789a0916b09fc46742a9917a0aa413f88b5133e1c9c1af91e512a10aa645a82a897b307843ae88ea916b07841e387091d450aa645e82a911da1c9c1af835d063607841e388b52a5625844a687690ea2255c4b38f2f246a2494362895517b2073c47948b583161c9a154c2a911d9200630489f4855322f40f083c707961c9c35d87210dee0d741af91dd168222d4154897b13b22564289952b11fe064426c8e0f01ae2702154c35d06be0f1c1548fdb12990aa63aa835f06360f1c16f86b723ca253c75182a91002190c408888924623d6494051e5878e3f6a45ac8bd0e4e0d7c35d8b410e421bc44b388b50c7627ba5a0c3cd168122d635d87210de222f4393835f12ce1b7c0f083c70eda22d4318952b02fe392c9408ea2a3bb1aec390872706be1bc40f083c70eae259c7edc18b2a553eee22486bf2be5389e5f087169333078400f802f01d603cc0e9850d1c4d2596225844107070e0c9f44921878e10e400f80a31aee08bc462491f8872007c05049198872007c051427f83c211241e3801f005e09fc1338fbb23020ed4342896513320d341a1835502a253ec48c81d301d63f6a48cc44929f60f1c00f802f12323f8c4fb49199242247c3ad891892cb0ed41e3835306ae0744b08896112ca1d6c4ab493592c224d43108958a3b316347de51cd878e459c8ddc5c713ed459e00f802f01d6141c0794fbb85f63eec13f899906a60f1c5ea86bf087211242b88267005e0d0c0a8801f1f9603cc7edc9f71179266613f8267078e54ac462427f878e460413f8439003e0a240518b39118909fe8c08fdb0ca652c417d916704fe0f341e489990c060f1c1208b391ca5459e0f08439003e028460681d10e4e459a7edc3cd07922664301918104fe112c22086671fb6463e49c88e284ff0f341e48ff504fd46060f0866b11d12ce61178b3897df252c4dc862313d925264a48bee93ef27dc9c45167a2ce46044f2874513c546063a7875b1405459e4ff8a010e922782523c0270882291a8a3c6c509b144f609b8e5ea26744c4501875713c544c63b1874b13c93df67be89ff0ed2278a893ca010e9627fa88ecec5049a377a871c75b13293df63ae876313c123de481875d11ed26661638f7c92230f341e48911133143261e683c913ce3fd44a2501b8db21bc486d5011933a181c4cb4bbb85be2eea13fc27f1fd64882804c9610c0e25627e1c9a30c1227024b6c8ed0e8a23aa4b4c96d12d124e649c88c092df0f341e3896e9d7314540404e8185861a4c7f247838b761e0a4f9c9f313e9394e4b0895b0c2a24d24f9c9f30eba2662721c991136e1d744dc4c6b98d627ec4fc875d1335389e71389e113c61d644ef4e3b889200bc0e090c89c4f389c4fd876513fd389e3af875b13f137d64d489b90ebe26ca689c12901e134064bc87571305330666087550ece2802660c9a10e9a2672635cc6b133e1d644ce4c6b8ece1d844ff4c5d8ece278262dc463288650f2612c46b08552fc67fa88e29273185447544fb8892110427d49119fea24e219cc449005e244419c8fc3133d2fbe4f489450c4e27aa5c2c60b1359237e18f831d129909ee31388ea84cf10e400f80a306a60282100c03b04ce0f5c33a860b242107861e38ea704023a440f0844b08720f341e3801f004e11041e48b8511be2fbc60680a3268a1c9c74e8eb917e210b47e88ff504f60a1c3304bf18e1e26e25f7cd5d170a237c68c4b8583c23ad246fc1e1078e0f2446f95191df6102c68048df803e009c89e4231878e0f2495f945c84030f1c75381e1079a007c01383c904623f441008ff511d2238c302860d11c24dec4754231878e)) (q (ReplayFast.packedGroup 6 0x1ac43268e3713e610142fc8e43092a38f4231852b26b50aae0f0875d1efa171c13f84f112fe141c4e9890301f21e9a154c9e907a227120b5c2a901b23f2c0aa816b014e0f2415e850f05561014209840f1a6e32e48cf8e34857b055419c816b15a63852154c0d902aa0ce40b582a91c290aae19a81e10ec626a44ba89a30a260b7c9cd84f911f220144d287a905790aa60aa80a707922b4c2a8815f1396143c4fe89a3080a380206cc0d91f962f6213fc3c707961b3426c40d982aa07843b1827f02d60724289897901b226fa13fc75d072e3df44bf80d101b223dc28389c6839328ac4bb80d111f505ae2828fba814f07841e3827f05520554053830103920c2c19f8339068e05ac50187091c5e14144a9416b814e078419f88b512de0f1c154815506160ce40e48449005e0f243a58375130227b416f833106ca24140688e2b0556201440187e7103e24bc1cf8135029a06ac0b58c251b310d9605381e106020cfc13f8513068f44cc4d0899f0e92265219fc30b0602029c36b82a902aa09fc0f0844908720f341e3801f079600bc35d833f06ca10bc86d87170dee05440508346885f04e425d871e86cb171c19f4347868e055c6b581591a890d1e7118dff02ba34d219fc0a70d760c2c1548155089610e41e3801f08821c9c390909f10b90c2e0e480a70552055400f802f06150c060538fcb014e0aa40aa801f005e0c04185d39f01e50c0613f830b060225cc4cf80a7055205540f083cd078e0f2c19c8ac506ca3edc35f89930aa2158a185c0a70d763a0480d4301814e0aa40aa84490872007c01781c9061614342b880f306020aa40aa801f039200bc053830b0a1a03cc21c84490ae20f1c4c089c901b238bc2a689e313fa24ba185c30b0552055405381c9003e00bc07583010673112421c856f0a0a15c2180c2a9066a0f1c4c3830086170aa40aa81c9003e00bc075827f08720f1c482898101a20cc471183651f7a4fbc81c892e83933f2c053416f82de27ec3b589e282df1d843b189de814f23ac0b78339014e072418582a10d8e406a053c16f03c21d7419c802f0552055422480a702a209fc6358f7d0c9a18f44f9860713da15848e6416f867200bc15481550892029c0a8827f03c20f341e3899d067e31ac4cf90c50c9a1c1c384875b13e626540b78929072616343a0868d0bda404219fc27f133a0ce40f0871f20361b0c4cb86210c0e24420e4c2a902aa007c01781c913350ce601782a902aa1124053815104fe07841e38347133a26843a2899f0c7a1eac19c842f13ed0ce613f83470f5625cc4ce81e113421d144cf833f0552055400f802f0abe03cc19c47ab83c209fc1a3863d133a26843a2899f0392254231ec9ad05510d1e0f0827f067e27841a385c70c7a10bc185463d805e0aa40aa8449014e05441e389ad039227da1a3c1e113c209fc19f8cc105520554053898d13f20c8409c83470c7a1eac0aa83c707962484362916709b118f61548155079a0f1c00f83cb005e20042af871712fe03cc4e380d917c90d1e1548155078e007c01787271002157c4bf80f3138e036471140a78552055413f81e1078e007c01780a7067e18f44f086f7068e2bb4079830b138e25fc06c8331128224c4711463d83c209fc053833f055205541e3801f005e26744d08745133e1bdc1a38aed12e603cc49b8992867f18f419f40a784fe07841e683cb1f6e3ef440a80a71efa2674871899e814f0aa40aa844908720f1c00f802f068e1b14079856b0e4e0d2405393ef13ed2056154815513fa3caa0b7c985026e0c2440a87e702dd27f6224802f02a247640a649e1a24e1d743a88a02935b055448f495184fe078415086c7203626843a78995005e0aa40aa8449068e05441e391ba83930d1c154815504fe078421c83c7003e0724393835b135a029ca95875112a107260e488ce9313443482c41c985421b1c80d802f02aa11240a883c7003e1d4431e898f0abe03b44d68989039224ca4d6c2a10d8e406c21c83c7003e0d6c053952b12cd266e07984cd085d262e36c86f10272436a217c2a902aa007c01780f30d8a09fc0f0872122ce1bc431e8fdb13290ce60f0827f05521c7c0aa83c7085e26843a789950abe264c06c89311c460c9c19c89848e3f04e44cd8673115d10be37886d902aa112421c83cd078e0f2c017871721b61b144c9856b01b23cbc711814d064e10bc4c2430b83c20f341e383cb0ed21d443b3830b0d8a13642af863d13be1b6437881391fdd0c2e154871f0e4e0c2c4a9898785520554224802f125e05444b8d3ef1f790c2e154815508720f1c00f885d078e1c9c1548155089210e400f802f02a20c2c1a480a71a6a4fbc117921912cd24be1e381550872007c42e471f855205542248439078e15ac38f892f1c460cc4190898312e216d47de492f82aa11241e3802f12a63cbc0a6842f125e26244b880d9130d2626190913c925f249c06c892a8e3f112421c81550ad60f341e383cb005e1c7c49889530db23cbc7db8717029a04e45fd892f026e262a4a9c9cb01b2260a498c3cd078e0f2c5f28e2690030784154827f133a20042af89c7079a0f1c1e582a1068e2634190893112a6240c0698be50e2e388a4a9c6c705e60ae2498c155003e00bc49880ec868f1b1c37b83470e4524c6400815508920f1c0178151131a0c843d58e5f026e) (q (ReplayFast.packedGroup 6 0xb5e9d38cd6857b00fc1eb42ad8e920dfa155c4791add0a0e237951083fb11d492b40fb88aa03ea0f4c6bb071501ae23c806a83c717cc61440718e0a01c20e9c4150f8d072ea72936c839311acae341c788864352093c1272945003e79e800e82df00f4a754151807a4aaa08bc40d0fb90436a8a843281e70f341e48ff481b3029c069c8e111a60f4446a407180e20364467407183d2112421c80f30a0a07442b8811700e2034c34f878280e301c447740d387560c6c0e8802f0a0a074c22481cb029a0bec36b802709f2043416e81e31fb2232c7e5802f003e03b4224814d02a2249c47a890d12ee04dc0698af082a30a6c017801f01da10e40508449029a05bc0e481c70aa223ec49589bd05c203dc57a837702a1071e6398137117d05be14d8915120e23c448b837705c203dc79c81518daa3d3208bc1d1005e007c0e980ed0872028422481cb029a167c40382a881e707a40388449079611041e480f305aa0b341c383850702045c1d589e5131e24cc2cc86c109de260c4eb83292b9103ce07981e905f60efc0e3815102de03cc00f81fd162a1a120fec0f3047d071e2248439201505be0f480f3123225bc0538027088205bc0aa81cd03860d3c0c380b71f62255c4a6895911e6249435980f7038e255406b854b07a20f246ac803f01361edc41a88611b3e4bac71b41c7878e0f2c35f84d882df01c40f480f302de3f2c1b4416f923200bc7d8896712e205ba0a8c1e9014e07845ea86bd02a21d7c2f589e882a3277c31c89d881e7029c0f083c7003e009c1e483b501e6054448c891f031a0a140e6914f0102071c2168df482a305441da8242838f1c2c74b8709080610446824151876a07a40388449005e4c14155838d02a207340e1815309c2112421c801f005e0ab20a8c3b500e210e407981e9260a0aac1c684490ade26640a840f3814e09842f983b5075a07a417d86d700e2112421c8031003e009c017828905060a2c48c930501e6071c0e182ab0c9a0e340fe815305ba043427a82ad81e215a40cc42ab92ce260c19b95e2838f112421c801f005e15bc8548151071a259c491833b2bc50546224802f02a20aac15640f383d20ed4144930512320eb40e381cd03d2112421c801f005e05340eb856f1f42143415580f3055b578c403890a85570aac485832d129d0aae19d832b121d07a606c88cf03c223ac3ad80710062007c013802f11b207843ad82a902aa112401781cb03a6053445f88ef117207a40b788ca83d307843ac88e905361bb419683770612204c3d2864d0ca6238c0f488c685530aa40e888bc855300c400f8027005e23620e7c38105de0d041df416f870e3f62038c1e100e225b208bc44b08920b5c1c095f080e31cb40f081cf02de0aac28282ad0552045c4c080a7079213e4287851313aa26e448283d105c227b49bd8fcd129601c44fa42a98a0a0a8415e411783c21d1c0b782ab0a0a0ab405383c912fa13e4287851313a226cc48082a905c24dec7e6894713e201c603883ed022d0ab64e4874713890aae15587470e92277a155c9fb0ea6278a0b7c2ab02de14542878509120a13f44f18fcb139227544c0857901f2035c17087ad10f505be4b782ab02de26e2155c96f0272073c39681e10e920aac4ec8505057a144c4b7897b0a1e141400f802f01e214144e088ff01ae0b844d580a709f2273c15690c907da104c08b42ad878e007c01383c903fe021c65b42ab8dd607843a486d1014e1abc15685150a1e142447e84fd1f9626fc4e682ab12f10ab60f08749039e0ab4180833909c226fa19cc505079a0f24311893f1fea18244e14301935214144d142ad8dd607843a486d1014e0f4415689a8857b1b5c2258449003e00bc28986c121b61c0c1a081d101da2e02156c0a707a21abc2898fcb09f223e44ba89a50557128c14c85e50d120ab20e7c72d01b2029c0f083470a0a264c4b7850f132e0f444c840d9814e07841cb80d90e5a1d2c1a389e10a1e14144b789b913920f444f640d981b223b20b7c9ed014e10041e889c90d7e1b9c5f740d983c2073c06c91330ca605ba0e7cbd9014e0af418085050556073c287896f0615073e0f08761014e143c4b78339136624f40e789aa86730aa4326833907a2251430b89e686733f0c4e142ab814e4dec287830b05561a34373430b937627bc1e889ca860307843b180a7079a0f24899896b0d3a0dc44e686d506024dec7e586e71fea27644bc86bf13b60a6416f89bf03d20f444d4851511fa03e498a430183c205bc1809132857b2f640f0876301b244cc0b7896b125a0af4180c30112de2762180c9430c9a182c4ed42bd86e207843b180a7079a0f249bd8fcb0dce3fd44ec89790d7e276c14c82df137e1b4c0f483d11352145447e922d01ee3d320e7c64d1709036606c8bd9014e00c400f8027005e143c0e7891312de246c1e885051229073e5ec850f003e009c0e78083014e0f2446985d128d105ae17383cd07920dcc3e781e511c63fd446040d981b2055400f802f02d60af47e5939e857b05ac06781e10eba0e5c1e683cb18d63df44f0864d13e61b4c269850709e23edc48189d3131a0b9c07c829b06de04543e8880903d2194c4b442ab87264efa0b5c155003e00bc7e940d982aa07843b1875d0ec20e5c053844908720f041e480d902d631ac7be89e113fa0aac2b889c70aa2) (ReplayFast.packedGroup 6 0xa2c0f094e500e20f341e381e320da3a1446f80f30d7625bc7988101129d03ce13783cb00fe0784a728071079a0f1c0f1906d1d0a1e6c80d86c301e604044af861912b10406197897d0c7625ea079c97f065e2582072c28b03c2039c03883cd07921e143ba827f01e63fd4156807f00e211241e58027088202140a481dd0b32039408088eb11de22fc46a82bf11ad0216018801f004e00bc46c88eb11de232c04288c910e64c1a156c07106ba0ad2079c327051603cc03886c703c21e145a082b281e70a2c19381e100e21e1409c82ad01e61b0c15942bf85d2046a159cfb112690ab60f083cd079641b47d886db1ca503ce073828b01e60afc0f080710eea1e140cc82ad1e62039c0cc8449005e38ec0a982b30a350afe00f802f1a2503ce0f080710f0a1b1407980cf11d60afc464432780e2039c1af824081d303a4079431f86ea226c81280850e610a2e03f831f119e0a2c46e431f80e21aec17742fb86be1c9a177c2e511b909be462826f11d10b5674288c5063e232a154c03f1f19039e03f80e703bd09fe03f88ce81cf039c22483c7003e22f413f813903c650fc474914f2ade19d4858815717cd09fe018802f003e009c46c82d505ca078403f88cf063601c41e683cb20da406c36b88ef11d60dd441088d5025209fc15442e580fe233c038876b0eae23a4171c98b11dd0b5603f88cf00e21c6c35d81e105171da447540e780e21124017919501cd09b6018802f003e009c46c807108920f341e5844120361a9c4778487010a3a6a133c0b51aed039e5a188bc80ff0a2c03f80710062007c013802f11aa0b8c13680e71fba0bbc19b88b9019e23bc133832b077e23ac3c5878d11d2236404284dd11ae13cc31288d284cf0a2c038826d05de0cdc4778fdd05c601fc46a80e704ce22f421c801f014211241e5844107920b541c286b92a76075c45f84ef0abe0b9446b426d85c601c403f88d50d8a099c45e828b0872007c0508031004e00bc46482a90abe236413682fb0702232c12083271bfa2312136c031005e007c013807100fe235413386c50552157c46c854111921d0c3bc88ef010a21e413642fb85c601c403f88d50d8a0a2c0f083bf05860bec80d88eb0e9e23ba171c071051610e400f826701420d547d888c485530f1c00f83cb005e3f8c26c428b877a098403880a70be60aa4362901b11de0b8c2208261014e17cc03882a90d8a406c14581e1003e099c1e683cb005e1d3c47586d70a1a13d43538baf273203ac45c8085119222f40688e1685c72374145c26700e20f1c1e582a90abe1b1426c939922cd0396072828a855301fc46a428b8d8a03ca133c26703860734038835702aa01fc46a82a9117222fc4748fd50d8a03cc07b88c9019e0b8408a87db114a09b43a187530e4a1bc4477426d80e20784983878711d5099e038835700fe1e2c7f488d481e70f1c1e5856509b101fe03f8071079a00c400f83cb004e00bc07981e104ce1b6437883870516236417188e904da1d9435383338d7623aa171c0710de21b640ff83cd079604e432686a711c61aec49c428b84ce03cc03f81ff09660a2c474827b0c9a463a145c07104ce0e1c07986f10db201fc0ff83cd079619a413686a70d861aec4a4426d814e01c416185f304c209b41df83551189099e4778071079a0f1c70484b301e6099c46e827b11d601fc31088e084f7029c4b7850f01a5099e0f080710e9e07a447540f380fe01c43c5878704f623a2042c33301e501fe4608071079a0f2404281391fea1e2c7cc81e111d6099c03f901a84cf23bc910874f1ff6291c46e4085918200ac4b2807108960f34013844107921de490c91f31ff60b8a03fc0710d863e6414583cd07923fd47f5826706aa3ec4804895a80e301fc00f80271fa2021447680710cfa08c2199c5750af20acc46b42ed807e46aa15fc6ad057d021647482ed010a23aa176c07f0c4e2302079c57f117d00ae225801f0056009c220802f079207e42ef865c810b23b403f807106820214118407f80fe0f341e480f312de23a4475860d17e103ce07981ed00fe238417688e90c0a238a176c3cd16790b962c187ee85c73fd433040f380fe110422580f30cc101fe03f88ec857f0b8c44e930685670f2c1e4810909dd0ab62248441035e166207fc2ed0dc101fe038867d00e21d0c018801f004e00bc159872d00fe03fc2e987970a1213f446c88d511ae15e42a582bf10ee16aa07fc2b3079a0f247fa81390e5a112c00f80270882238c469823101060ab417280ff0ccd0b96471872d078e0f2c0138441079222fc27d810111ae0fb42c18ef9081e3c2a156c6d7069d01fe03883cd07923fd43c8836500e21e4c3c882f705661bac3a183c902720f1c018801f004e00bc216807f00de23ac46c88b905da1aa444d88a3204a1ea4156837d117e231c1728ba711ad0ace0388347056501fe1e383c900fe10b2159c8ef00e20f1c1e4877b0efe194c1b4842d00fe01bc018801f004e00bc47588cf11b2231c45c82e918ce1aa418d8333114623243d482f10566033c089436980e21dec1e683c91fea0d9647188d3069f184c47543478f0223ba042c01f004e3ae404243418b9e453a19fcd6b0e1e35e219dc2a724b105be11b816e857f1d2415f4339831e4e2a19bc38717310cae17a84de865319fc54643098b66304a180c42925ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c45298a15040a3f020c8c191079255c475144038bc619021f8c33b03bd0f46384947f0ed906461ec8190879b0a2c1c241918792118c9bb8e870cda4ea422d9149109e178c815828b1d0a19040c882232b0d0f2624183c907a255ac1e6866d2752213c8158f671b963d7c08f822d1ba90f461e883d9823e118c145801487a30f341e4818527f2088c23184832ad60f3c2f88db715ce4ea41748a0f109e1544a5c43cd87920f440c2957f024a4fe421b843d07b206141e643d187920614abf8125086e10f41e883d98b3e075c0cd885687a3118c241848d2bd621340cd81d703aa2b3c8bd43cd88c61234af5884d033645ec14481d4879719b41e3c5eb07a640ac1e343c989060fac1be43c78a8e210a132c05909060f3c1f5842d0be2083c66a866d0bd6486c0188b3b157e09942fb868516421e4456c42bb88fa0aea1d0c47d07410f061118f28874314e431b832e873f0e0466c4399860e28ea0bdc12d018e05ec833438ba95a356a1c2c0151d090e066dd93a71d0d0dfe752956b1b8505fe11c817f27f10df61e785eb0be210b4529429b853608821bac47d254e121a1b7c01b23ad0da633c803f081e511a1b2c6710b4e508a1abc429025a44a4833434f8336091c868401f803e40b21a3c01f19e1040e00f810283e7007c0f9410b803e042a1a0c01f0cad0cde00f86f48667007c90b4331803e1942197c01f08a10cae42693368497163c08d421d8d0e213c002803d02db1fc481590590276210c10e82210a92092c0b643278cea511a191d29922b90a2e336840905150ba633a82e8863f12e4020840f24990c762078bf486171c3c43742fba03a2132177c6750e1e0ba62f594b527090b9618380c107310b8e380831680230044a3c408b8ce21c2c831808a85bf1b6ca7c42d582b230b215fc3870ef2486215dc737136906a6227843d03510ae6297920485670c8c11042ad82d21f7a151c67109250a86387864318fe513a0fac52103ea147a14fc055049617d214cc66d0517123c427827fa056217a13dc1710cb509be14e829f0f3d09b636682f1057109a60f88fbe8463448c1f241fb833a11b40af919683eb1b2488141e380760f620f0cec7016a37320b5c74b0ea229ba0a4c35b259900ce00f81f503f600ca08dc01f1c8a57743a0410185ce0dcc7e340f3882a4c3a018c46300621fca074c6bd099e4cd2073c6e51885038e94a8fbf0c55036601e81570135034e2298425251d029e802879c810b0814747407f84663a4a038c6dd0a2d00c641c83f0805f4c140c387f4805700fc8c14027876e1e7200fc02b005e009c00f88d5006204e403886c5203609fc0158b8d03c1009e282827a803f09fc01581e1003e009c4b7807e804f00bc0188495096600ac06c401f896600ac053801f005e009c289808501a5009e00f802f004e13e40718085096609fc01580a703c2238418583d10ea226da071c02b005e01c41e583c90de2162a042c27f0056078403fcb89006201c436182e2804f007c259802b005e09ec28e401f805e143c2888071003e009c36188e0804f09fc01581e1079a0f1c01387510bda27aa013c031027201c480d8b4113dd007e1e683c7003e009c1e4842d01023fd4b0d88e280634604015c02f00e21ddc3c4802a805f01fc4678031003e009c01788d9010a01c4172876906650216042807101d2159446a83cd0796078438c871301c6232416f80e7063a232c15181491f6e1a9c45f88ef0dba1b5c46b811b11d5039e03880850e261c6438e83c701cd03a60428071089210e41e388bd0ad61b1417781e10e3a1c4c07188c90662039e1368c3f027217cc8a7826e81c701c404287130e321c741e683cb05421a9c16582b701c61334072c6d726e1038e224843901c63de2042c071003e10e407280a301420d7c03f844900620f2c0138441005e0f2446788d901ce03cc7e782fb11d61d0c3ba86cf01d223240428299260e1bdc0a4866511360d2c45f8599118e3eb446a91ad02d6235c45c84ff1dcd03a607280e701e601c421c801f0142028c17d877511de01fc467835f1f9e23ac3a18031005e009c46c86c701c603a439488b911aa1ba418f93a481e700c4017801f004e236403f88cf0872028c0508071229e23a43b581e129ca03cc46480e31c0a020411840f380fe233c4748071003e10e405180a106be078c07986bb0201078e038801f0872028c050835f04d20c7433a8e96820301fc4678071079a0f1c1e581e31d0a1a9c18e86f71195039e03f88cf00e2007c21c80e5014602841af826102024c143938f690d7623243a188ef1e621ca41ba88cb0dd2039a072c07f00e20f341e580e504c2233c08086d70d760bbc0f0877311de22bc1ba86a720da1ba437b88cb01ce4c0c4644101806200bc00f802711b201fc467826100e223ac3b481e101e6232415086c7203619fc3cd40f380fe233c47582e90ed201c498388a5104a3c8c1d088bf1196052445e83310575039e1d0872f1039039603f88cf01ca453c073807101e60d7c0808e8504df3a5c33a88e88203039c07980e5020201c41af88cb11d21bdc79886330d76238430c88ea84d301c446588e90cca09a4463410181ca23a403880f3063a232470285611182187447040f380fe0a2c0f080e529ca01c41e683c7079609bc0f1906d01e61b1c79882d481e7039413783cb00fe) (ReplayFast.packedGroup 6 0x353c0978f7301023ec479440338066177a26fc47d0b3a113433343ef8356499210ecfb1288d00c69e2803082f7383c72591f71d4900c60bd8031043a1024231866d2752213c3b7925119621344026822f0d0e057cac78cc282f708bc0bd821d08521024336910f144e0a1c52a4031845e00c466f866d043a1324204846309d21fca018c21d02f634f427d866d00b210a469e840908c6511c34392152c1200c401e8155048e136c2fb8e15025a134489c80ef0a3a146421b843d09bd05ee0bd808b1f6105ee1f7821d0812118c0bd8cd50cf2511c3438035007a05540af8cb120d2330a0bdc40908c6141c33694470d0e00f40b4815f1c163a140bd8e468a0f102423186792526511c343884f000a00f40b4815f0fe23fdc9d78d931b7205ec6d243ef843a0fbc2838509844e3352283c08b1a7a2b221f7c21d0812118c1f78cd519be19e494984c909d3511c4278035007a40ac9768cb10bc6191c382882687df10242318d3d08523a3433c9293288e1a1c4268001007a055441a80311c2a0fbc2fb812d09a2419c89c84db0a3a03bc1b785d9086e1464a0d84df8f1e198210ec463108a0872252c5d309490e7e2e9927c843b137c2318845043a0984274839f1d463364204808b08c6120c1f5866d10ae511c343819b2a4a05a461c83b52b45141609683b7030e40f210ec463043a2114acf421d89d2102423183c5108a3a1c2828679252605fc18d821c8a0b3a1c7518e930cf205a434344e98116118c42284e92a561412274c463108a19b4045952b0812118c3f994470d0e56e442680012a4a055466c8ea7106a0fbc09684cd2abe171427445058cee1fcc42688350e86102423194470d0e56e4000952502aa33641f7812d099a557c26d8fcb0b8e146a274c4db0a361e84982414182824722091c123036613a218bc0c1062d13ee6e093a719bd04ae0958c428243098424d812089c3431c33044df811654aa219cf411e950f361218292878f5024723434fa4fe50a2193c7b708fa01647a08835015e4724123819b0cc24334575428b912e43aa132c0591e8220d4057834f239108062d3928d1fce213a0c0c70909b63afc2c184b30eda1b7c28e417f846a0c9a045c17f01160604204820082ff05fc045845d231a099424194050402102c7dc42658116012c20491b9040105fe204817e8407213c0fbd02b20b105fe0458869040212d40fb828b011621a404582010406099466c81811e35022e204808b02fe080425a8dc0811707dc0bf820101164ea4427882b096a36ec8a98d92851736ec6db8545193907deaea820082ff07dc02c820102e643b42f8808b0cda00c4145820102e643b4045846302fe3854a418ea282ff4ea4427882b0cda080423183c5078e43b4130846319b205fc1e6428ba75221443d9846309060fac0379443085a383c8ef8a5283ef08041018bf503ee55a466a4203a75208040b9808b08c6510c5fa8e0b1d0e00e421941f79d1a08040458e0b1d0e33548a996072ace3a3c21b843b03ed0806100828b08c6080c9d494431032392a101c2010516080c69e8cc28407022c2318df92906392a100c20304020a2c939845d031a118c1e2801502b20c1c21a8a0d0a463e9c81844dd82b210d2100c28b1032080225ec6351fdd12ee2e38eda8867166c111880e840310cc10182011d0e00e4a4b44a38c6a0e6a219c203051621a410084632906339a101c28b011610cc33688572c12066c0ce84db040510ce14582010116120c2198c0d002e42146c944339b2a206405a8e18885f081465842018516118c1e2818d04025864225420395d6385a100c203085e015c2318675091e21443d982610906392c05a803b1b4a080403b442f84060a2c43482610906332405a8bf51935080e1458541011610bcaad82031c1d10be231828b031a21a422e808b078a19d4247884f105640ac426844b20b2510429187050ae240e465f84b3252e33fa18bc15906450a2e1458e5101160a2c219842f1c2a030425190ed0316055422d808d08c60f1474c8e8d274e37041918307086a3adc291847d07420c5c33688572c1228fc0cd84db06621672251c4330927098421c442f88660a2c7ba8223085e337c01c880e88a30e8442c442f851610ba219c4331d460a2e22884a30926012c9a2846305163922251c4330926392a24ac5d3090202e491f9201263911462288e470927149c23183c523d1114621984510872392a228c3c508c6149c225c675297d1126b0e823c887358749f042fb85f64f52219c463011610cca418e1485d31c3c11982e88867118ca5384632906022c21984391bf1110665893a71b2510e61e2808b08c632c40219479268a3832219c08b087210cc6fc4439890602d46c944338a4e022c2318059222e382a217c08b1c290f666da82551d050c8e02c832287930be42aa83bd076a3a721e0c2232951064e0c9845d2ae6209c1ad83c0840700ec02b84630cea48749a7924d282e213442882030d6a20d43d9924f097a4b8a045cf7b01150f06af482c5a6620b147da419182e645fa045c409079206441e083d901164e9c8e88dde811755c41e483c107b2120c1f5842d19fa047c770866d045a022c52a867f1e090f061e481912ae210bc74386792526213c42a902b20a610cc02481851dbe444c1e0809e88672b9ca3a442f9d0e120c1f5842d041e)) (q (ReplayFast.packedGroup 6 0xb841f68119082e20f43eb47838b3e174c6c587831e2d1e3e0238f6b0f1d1e468038d248f1b1e346c347878f0e34e23c7cfff0852011c1f1843f026213c428c852101d217bc35085db021513c62e98eb4895311ec03392f52aea49ec27884f70bae12a40fa4547844608cc2a3859a8f1b10ac6f6478784da36723c1d2831c811e060df842a84db11b42154087a59609b4043477f847e2bda257c02d095d1dee11a8d568ed73d548a947659d1e1d9475986790ed51de611f8ab68eef39d445b8e388ecb3acc3b286750ee317c43b88a628ecb3acc3b296050df11d963b28eb28eeb119c21547658cea011c7fb8dc30eca44ec11f8fb12006093456f47718bd63a923b5c20f0ed628623b6c41b1e4a4c04aba85d722411dae0428ce08ed317ac9ba40f381e641ea3b2c46700621d923b3d4331d351be60188eac89530cdc27887950df212a419745c58b8a48ea3b2c42b1b051d863df90432b611d7e11f8a2c8eb700fc11a948d22d91d6611a9059049a522c1864755a08641623a9c2330e1e404a2a5c54b203d1d4601d8411282d04fe0ae822b060e2d1404d82470f7e1edc7328f571e7a066c09f474d886244fa3a5c03119d11d1e0188ec08e8b149c7ae410181ee040230fcaf7160e187c585468d964a1a343a287690eae2d7a3a2c68d164a2cc43a78b2c864b282c50683251411053e0ba814e8e7b362c6f891711e01138e2dc949c895b138c38f4105895a04140ab8e368e5f1cbc78485a31e150e1e1c392188d9b5284366424b8886092a1c5c23307150cb6049832c8e3f11fc38f44af803612ba354c6d90d510b6616782d88a7318dc29c47318cfe51da2ecc4630bb103a621480e88a7b024429e457788da15da347c5b90d1d1aae20986aa8c371d0c562437385ce0dca16cc2d91b61183e0b48a92837f1764785846d1bc9040e08181be820b12b40af81571c0100ce30d851f0c1e041401942db85960b6c109472f8b4e169478747259ada39840af8ee88e3f06dc86947078b76451237dc1310a3d14760ae81631c0112b66c08d3702b6351a112c2251d0a089c6b64225844a08ac6b044a98db21bec35384ad09521472257c4af0217042c2774703a5c202640ae8e6e87070e0c35746f58076010401f8c828ddb11e403586e187ee1b8234ccc470d3256243b48a708dd73bf42d18efe8dd3081450c46e7948a296c3aa8a608dc301a48e382dc8dab0b440e546d388264252359c6b30da61d9c3aa8a708d3b1a7474b46d394d21d4453646d1944a288451846cf807e44fa344c1ad0d111b361c693931f4105ae539816b149a292a360c1d722fa077a1c9c39302351af601f94528a7314e48d246bb89a603ba35ac6dd28891ace5248a4b0e9a293a358d41f244e16440fc46af83f2097c33146ad8ae23a5a1c7c393071e198a354c6c50fb11a7634e8d8702ce34e234ec16902c638f22b8d3e70ae2361a2a2cd870a8a3622346cb2516a22d343a88b228d13507c03490748cef104c8a9466582b2283232dc70118c9195e2d38eba8117022c9ea465399da3a140b38cb28ca3103c673463d83721cfc2cb463b82e6166a31cc393243118ae08e80ee8c4f17f432e4625830e5002310c06722d1074e01d81d28afb119c2be461d841e081420a841b142903ce81980f28c33108caba46159f0634c2306ce671df241fc715460b9a7a3602303c009232d18166f6900f1b3912c625c84b08bf7103c8b08d928bf3057c97f924a8beb0ca469545e5883a44d4856806b1e9d177e38283288bb311942338de88b67168c292925a8b5704c4930408b909e18c4045459da8ce35da2c7c5a70cee122a2c6c2f91d09162e25c8d9c8b0700f470943238646407400191508ac714a42b1457182c235222b5c15702ba380a2b2c03d29cd158e1838ae0886710cc3db4561835609ea2afc0c702e242a22a9c1b91129151e0c58e968a8b168c6c5452d9f961472295c031044e458c66e435f86be479a28bc4df190d144e2408187247e17445da450f890256b2286c4e919b9141e25c840524c6454a274c2051d15137e1028d4e87a3101c01d91cf07ad0b4e1698fbf07210cb6661815f16b908860af8cc283e707cc296416d846a1dbc04b80050fe240ac82c8221065a05b21c5c70b14bd0a7626083e2825b134409680ee853705a40b2815f1d3656f47114181853a0a6a097d1410e7a2eba07ed2ef0f5e43f2045c5a10aa5020629394ca8063022c01893a910a21ecc426883510aa2124427866d171e2e4c20484630102321c02b9211249e17dc2fd84db025e356c0c08d1b10ae486c0cd80fd048e2bac26f8d590e5a1cdc6ae85a70e121db43b8861526a201ec01c81008303118c1e28d9723c635646a7955b1a5e47dc8a18d3e825f022c018866d0102321c62d8d532752213c23183c5025e35649de94cf1a7d04be2ba8463078a0e2a040c08b00624ea4426883510aa2124427902b0cda10240408d5b2312346c02c8857243658242b9819b048e136c2fb84df15d61cb439b8d591aba169c1e84081811600c49d4884d1e82213c415840908c6120c0408d53245655ac2f594830002346c1e98d2f22ba12cca048d3e8103022c01893a910aa2124829884f0c6219b420480470102346c42b96090b0615ec26d81311a7a10a46ac81811aba174c59a851f0ef62cda040cb95172212049d3805b230e) (q (ReplayFast.packedGroup 6 0x1ba411780311d9a19b47c18e1f007a0d645be40999d86358c7428ed302d21c3c11780990f7a3d649dd84b30f7e410c3118ceb048a13a48a647ad881a493a311d5af1ffd046601987650c4604623d5c04102b20304969908d2045188e3118d4e82331d940198d63045e3a4408c92e10f763dfc3d58f6119d51eae74280b51b92358c3d38e5902ee08bc97087bb1efe17343d58061186622bc2f588b1203e100425990750ada139415593688f57507476546898fda4b8208cc0330eca046433686888dd308bc07fc5250b4203fa344c3c30c460d3c6b2462388ca211208cc0b507863a147698d631b9214940b4803f045e11b481b809a80671a2401981190c4619d437447a9a7b241ea3afc23523c1065e2158dda823304640cb86890c4600cc3d486750ebd1ea611a8d528f4f4be43db90a08f4b1c7436a47a18062348a1b7c17724da076482a836e8af32a7c54e85791549052641384cd02910d9e11f8f2b06cd1e6e2f595091ecd1e4e7a98e348f23519c445478f88da19bc2f58f67049a1de658f888300165222311c0330c450466019877902323a8a3c1cd511bb512a6200921282331d9425481188dd3083c3748cd88ef3046401983fc8d6f1c9c53543fd8cea1da208cc03302323a82085c5210216147a08cc119006602d41fe80b502321adc9648ca681c351ec07091528d6f1adc3b241198066046475046fb9e121bce2028c208983059c25841198982581408c46b788da14945f544c1816a1d942608ded1e120164236866f0bd62c7a260c4c11d5102c688a824d0f8a02c2131c66f04c513063b2866f08d21494a6c426394d6439c70494868217129c08541198232098c01984c10afd1a460188d748aff00c474f44c182321d9413180b517fe0f0c0188d810b4215fa08cc2630eca1a4405a8119046a1a4413192e10f763dfc26086a9a83a3c22260c6910eca08d49708263078602d43db886709811a460198ea0898314949e181bf1095098e26082630d1200cc21186750b1317c42f5840f1675130613186890cea1d9401985891af24cdc42684c1001a3482260c6751af24cdc4268847109e168423287f10a4a210c00991c1048e108c260458984c61a243b280331d4601bc33a84650b42149499b9339109e21347078ea70ede211c09293730b123a4a131c6890cea1d9413180b517fe1a446498d2708222fd2348c5a108ca296c2e986ab192d098e34487650066098c6bc84a98cea4cdc427852508ca12a2131c7650d1200cc11a867508ca098c5df8cfc8d1300cc75086238cde1da230fc5eb0786361c2928d2508da472a302c525046a4b843db83c32a0a10762f5860487fb3bf468593cb1bd90d66098859f083a018423c907505560d6483584e509d60eec37283f507fa072a309d05307d90ab603090750556139415645898ba60edc5918a7d0faa044c17385890f52208c914460b8836174c59a45e7a2d61a240ed457f806219d46a8834f1bcd0f6e0c6859b044610041ed848f1d5e15fa019c4390065176e003834e8baf081420a93c88aff0fa4605856c84c719d423285a10a4a4cdc6d4884f02ff001c421416d8062182a019c765006605fc131816d1fee34f40188d810a8f34b469142639e3a05b4037867508ca04c42a3928d109a3d042bf8233256a35741318d1a8aff3c7433a823f1602174c6a88d2a8a8f011c89d81311a7a10740b686750b3e16845638bad1b1e151c1dd8af30dca1394290879d0f360aac3544263876e174c5918a7d04c61f5496145479a7a2eb41ac416d846a19d4232816d22aa3fdc69e803108ca16841d7c42b1bcd05b69468da9109e001c01e876f02da02621acc1310852167c83880611a7a11e415590750dda13941d78739055a072c06d82410de62c3c1c7857f155905fe1ac817f1ab913c61078a1882ff0d64019876519c6119401b841502fd130697a85e7209912a6473884286b300cc3b28359041e174c33a80310952132496e8245256a43dc55b442f830e457a1acc7650066106c2e9835909924b7412292b509110d6633a85d30836130411a842f009a04a48d984d10a4210dc1f390b51eee008c1ac8a2c885f19d42e9842f0983083c28b8ac3159a168420a8c92885f083c33a842f2bf22862217c4650b424ce42178acc895319d42328031095216844ee834e895334146c08235177d11262e6818f076e009c8ba92dc87fb1aa43cd43ed844e4d82006c525200e0034a8242a5a8ae0a9425442ada0da072a10dc46d0f1900ce33780330436151c107850d08922ada10dc0330a1a083c3bd8778806719bc01940ff82d24cec15640278b9a1c7401340878d2256ca019c047085204c4019808d2c0a086c94295c32a06130402f810b22b613c428f40338066021c030878f08521dec07f93f5086e49ec11f861e81ff1dec21485d707fa13d411f8af71612184c58540878452011c019806107d610a4098878f09a201bc1e7912127ea10dc93d8087047e2b945838af714f62c2c35b8417107e03fa08ccd251afe01643c88d8680671d9469e878f096613443c184c1026210a4023877b023208fc5838af70066188c3048ab716122bcc9bc403389ea13bc02e803282331dec170878f02324482170c23f12b904662eb85db0eca34f425984d10f0613040988429008e01bc1e7810b0df61fd411f8afd15ee29ec5728b0901f2) (ReplayFast.packedGroup 6 0xc041ab9129005e03c2131c263004e06a40189189237a35846e394951d810eae1d883ab05b904b62dd83011f9604b2001c15f202a000c30342638352098c0138031231246f46c287751bd50a9e5ff8dde84c70a9c131455788ce465a153c027024a17040c383b703b206e415382a50b820edca72918908fa1cdc22786ae84c7009c07485570352009c13180310ace46f46c2456784c606a401391f7024a15d403791bd1d3a08cc381876f109e19d401880cf1cee0374788815d0922062484c8a768aaf06a413185410e4e3a7433a875284c7009c0748263004e17040d485750cf20494067806f140a426452d4263804e47dc0d482630062155c2a08235006219d48de87251dba0374add868684c706a42b3870f0a82009c8de803104c635d22b3c6750e69155e8de8d6c835306a474544e38b8204940c281df076e0f920d4c1a91d6913661e2846b28f112c62f584b0835306a421c81a906b206a44348027231258141f284d91bda1bec77e44d99d42581474b84d91c6a19bc2f58f55216d136674b8e13080a19bc55543e58086061489b414188d60164092818703b2066c0a08003232d0e0e0ba81da864b42048fb83050f250bb62f582ec856f19bc12fc5eb0eb506a601385bb237a462423e837504be0adc19287370576030c0d486ae85773b4c7848ded08d61e32156c81b0666070c2b3954884bf009c2dd837508fa46f48c4825f056e1cdc15683b70f9a55243718705064a113c357838305760e3c44a863d02aa2d5c29184fd07ca138c92884d90f6e3b2c6e4826588d60992271cd251afe16740e444d9a4a21ef47ac85590972133e77a8451984a3772227c44d07c7138c739432598be29945e78c2517510ab60139189237a0adc85d825f019e15040cc82ac856f3a447868d8b184a37c2156c2411d2e097c2a08027055a362c393860e855b090474b85410b760dd423e91890e6e0e0c31b8635055a10f4023842907c645047cf8ba904562a2a156c5bb231211f439b8383089a138c31b844f21761b341208e97019e150434e837508be11441dd82ad1ce61b8c3ca82b706490e0e3578383071e3fc21edc1b30b760dd423e86b105ff418437287cc855b3a5c06785410d26313426c87291535097e01391bd2312097c69c8e1d1c6a30946ce425f8a82009c8de91f701d2097c6b18ecb1cb23b0c0af919081d301142dd91bd026210a489c84d106020f9c21e82ad01d20aec7f2425f804e130c2dd837508fa46f4098918905fe1cdc12f83b7030e3fc415382a503720ac673986ae84bf009c8c491bd05fe117c8fb80450b7604c42ba806f0d5a3a5c120825f045a0ac212fc5bb06ea04c48c483db2b36097c16782c703da441a1edc28b21d6070c227845085ff1cf478642b1951e29d484185ac855b011417a82ff1f650a9615886ba82ff149c2928e7482d305a456a8ee082d305a456d408b8b1637b2019c22d0021009e01380331d221d94045804b08b63a2c232808d0ba617940bf82ad236a106c6768f252602133c1528dcb00a219b420a8557091e26c42bb42ad88ca00c476684c9276a0fa433683da82ff3a2c156817e8aaf19b420a860a8a7f14fc84b42ad8bca106c9808f250b42174c15689a729850ab610791210cda2b342fe8617169505fe3ec8e8a81170ab43b280331d22009c4578747011605fc7628557179905fe0bf8e8a8aaf0edc2e987a482ff1194a538cd481171d940198e91004e0ab43a38e8b0116155c67387d70ba60edca72818b0a4a119445793d5109e21344288f410f6605fc05c86aa82ff37149d8819b2b4251c4087817f23251f5e20a8ce68d573e148b590488aaf3a2c2ab86518786530a2abc4110ca1022e74286ab19ce105438785a10a4a4f54045884f096618c404085571caa05540b38e190092412a355ce85081e038438785a108ca4f54045884f096618c404086ab0fad1d1e74584650e8e00c4a538ce88fb300c474447d79966573c66242ad8eca00cc74882ad004d12160c2812509090ab62e98e8b2c0a21a415647d58812103c76042ad80620ab476647cf8cda1da23e3d0dd0c891e963d292dc8e2b3d0441a91c924d61ba62c0880a8bcb1794021808d0ba604c4ae1842922b2540c02f915b0215188e405882886b3062c2d540998bb63282013c76506b202640198e910892009c22486231ac9009e01980270eca0d6423286e92aaa33b2374ce910c47174c15644e98836061c8d9804d025213448af843707ce148401190b51eed0ab62d0866d14b5009e3b28359013200cc74884e9004e22bc5ce83b70ba6108c15644e98eca00cc748809906b2009c08cc0311ac1009e3118d3d0232009c96e84e900c249ea1c4c3b72b4606ac76f805b030e02e4240823f041a3dcc157933f06c21c541c446238c46011c7b586e9006211947668e1b0b4219b499c46e9830e04942e9842909a2419c7fe84af0a31188e45784e9076e174c21194e5055913a60188465108a3b02244c129030e077a1acc0331d15046621b8443067102660198e910eca04641ac80991d163a142748623045a00c42448d608c4708bc31184898b9a106c12284888c4708bc01884652aa633a2274c4651abe55546734359813234f47458031013217346af8ec1045e09142118488813302644578d4f00621194742822f0dd23b14766866d177e33b478e8dcb1d0a)))) (q (q (ReplayFast.packedGroup 6 0x57ca308aa3123a168c39083a11bdd03c69ed8dbe81af099c69240d581d23a5c38582330ce600ac06a91bd01ae03c40f7813f016a3e147168e692a5a3bfa09fc70b1bba36742b281f70f7d03c69fe8827056a55ca06bc0e90e86411a06ac0e91d2e1c2c119839d0ce600ac3a180d501ae03c42b582a91bba38b4734803d027d03c62e381310a6a05dc06591f502823a5c6f78d9d02c62a8c54a90a3070e13bc2bc40d79d2e03a43a180c50312466c8c48daf02ba43a206ac0e91d2e1d0c39380d70d3a035435640d78e162cbc55181d1169e035c8c48ddd062a379206bc72f062a1baa06ad1f727b637bc6ee870d1bd900ae01580e901aa035c6ab86730352171c0c791bd01e209b477f41a9a37a02a40d4870904363c520d4c2350ce606a401e830c81af03540748673005646f43a18e97073a08cc38580d71aee34e46c481d903de3524060819d02b2216c3f181f7a08652020f7c5c7084604c4074874302ee1b04776808883b31c9c34e8545165e2a8c0e88b4e8353097c71640d59f0600aa058c18702620a9402285c7099a5472015c22901aa06a469c802b016235fc23580e91aee07bc02085bb03b21c14a7884b3031e16ec6a5843d086e0c8c6bb41d9831e34e4339813101a207640cd91c903ee1f120f7c6731b0e1c241148d87078634e42dd813103de3524293898883df06bc0ba80d103b106a605880d501d219cc01585bb046a06a40c787590e0a352ca788437087a07bc18b8e2d1c6a4b84235832683df08d42dd8131035e0c94934875f09e61efc829836e835303a433980a90eb21c2415d41498e120342058c0d501d219cc01581310e863a5c1ce82330e161adc06b8d771a720104058808902920bdc06183be8293091457741418b7604c40d7817703ad02c620080b081af03a43398e970e161d6206ac0e90ce600ac2dd8575026201bc06780d501ae15040a4877b14f62c042d4811281af00ac8fb80e90ce6035c6a48d771b0e35fc29383c30e1211ac4c440d78056035405480e9057608d40c391f70ce616ec384825f1cd23bd4293815f15222a8c1aa814081ab47dc07486730b761d0c74b870b01aa57a44139573086e1b1c39186f1212606e47eb93050d19035607487430d5a0c3a068c0d506aa3f7453d8a9101a22b9206aca7f161a2a8c068834d163502c62f5948e805700ac06a813101d2035c2e381ef01621c2c74b818f05160c5c6a48d771b1206a46bf43178ce608d43af81570f7e2a7c829876321b10a2e71f8e2d1c6a380c0d4c3c300b24752058c5c70516063c0d483171a9236240ce852908da02c218bc6730e8608d40ab8a9f15462a441aa835f152a18e43ab8aa485173a5c14583571a92362418b8d7e86af19cc3ac428b9c7e34e43d38e0283df03a406a802b01ae19cc0f78705051635dc6128ef48517171c0bb856d096614d42b7843d086e06a4020828b064735fc2ce83d522f620a2145c1770b8e15b425980a9026208d43af92ad0f7e1edc20090531e820dbc0cd91c90f0107be07480d50056035c33981ef0eb235da0f7c1a900821e440bb85c701e308d407841a981521e1c71f40f18bd61a2206bc0a9057500ae074867301aa03a43a180c51dfa361c01f8f0918da31c4067813100de08d48b6802b140a1efc3db824f0226414c7a087d123920dccb0a82eb04f103160228131018903560748673051602a409880e901aa055407840d581d21c24145854102621d0c5028a6b01aa0c8c393835d035207bc51b80d714ad0c8e2a0874314d603540ba8726851703a433980cf0a82117c09880e90e8601bc384828b1cf60c8c0aa86ad0ae20a944728a0514d6044c39087d1066e1bc437b881108c229b451f9231026e02c2191c7090a821d0c187ca1114d6061c393428b8e1215043a1940909a629ac393830f0e4107be71f8d391c0638d411a832281ab1d0c06a8e3f1a7238b454185250d9d03c62a0870901e203540b28d770c3e362206ac5410e8629dc55181a9153212e406a86eb1dfe31546bb41a9a28e1b14a8040f18a8238fc69c86051c5903a6074843901e23a4407481a92c0a00c41fe8efa81e3009c8c481a901d2581443484e303de03c41ac85c1026247fc1ab8ddb1b56373c1e2846305150d5e0188dad1bce366c17c8dd0851751e46ef40f1881203c20f7c02701d221a427181a90b8204c48ff960503de1f540188ec11d9a395c70d82f90aaa0edc74241ef8352009c074803117ea04c4b028401250a02240f7805d051651b4624428b8b820dd48599061037252dc3e6419780623552078c40f1bb503a607880e90352009c0188197237a35820cbc0311d2246248de8e1b1b8e119c0cb91bd1a7a3b3492887b71e7a00f48c48dc72176395c083819b045e462c1454197806246248de8dc708ce386ca418ec081e306a40cb802701e200c48c491bd02da348c6c28467231246f469190bb1a8e149c114824d222e002c87840f18352065c0748027006219d48c491bd1a7a1dd45e48deb1bce366c92885bb026210a48388d3d046a462423e8737217603c41db95490e0a1c6c3b0844f08762d5c0fc873b07b641420cbc027237a03a40d4918900620d5c0d48031004e46f48c483df1bb6119c0cb43df97fe06a21abcd371aea0c065448d2284c71c141ef40f1a176066440390e881d3009c0748262805f0494022842909a2) (ReplayFast.packedGroup 6 0xdc117866d0619020e11784672aa50186380832e805f00c4766402b8056022c01791bd01060354b0e81968057039c015868500c200ba073c0d5011600bcb0e80830232022c7fb808301aa00bcb0e816d0062151c6c14083811600bcb0e802b0d0a020c03080e70fb20352041c3b70105039e06a8031046a00ac342808b005e5874023866901ce016c24083ef071208fc7b99087020a282412381c1215e3db2073c0d500621dd46de408388b2063c38e85cd282a020c07340d581aa00bc015868500c23aa206ac08b005e587406a8d568227202c3db8bb081cf0d9c11f87970fea0daa06ace8b01aa30946df40d59fee022a041c4d727b9017e3e4920c805f022c0238f6b00561a142e9808b1a7a10a40988047005e023422d8f250bca020c1d086330e6e0eec879402f827210a409885d320e234f402381a51ff2540c017805f00ba418485981df033206bc0d680e70215022e04580d52ad63a1a06bc463255103560458e8701ae00c4045811301aa581474440d581aa3472089c11301163a1a089c02b0d0a022c33480d70292044c74292dd096600fc207924d08ce36da089c02b0cd208ac01f840f0225052601586690116035c01f8093081e36dca7192b908ce2b24427924d22c21dbc2598e0b24960f1a089d4e31b6d035e0458e8a813f1c14771408b811621a404f8d53013e035c0458869029211ec7c281132b0640bc11d95272bee288a0a4c09f02921dd46dd41499d42027e0458869016a027c6ab831d1a35035e045811301ad050696585331829035e06b857f1d41035e045886901ae065c6ab40d7811621a40158669016a035c0188225007e36f426394e2822700ac0c785ab0d0903a611a901e8117044cb0280e90afe022a074c08b027e044c074802b01161a14334835901ba0c7c01882e91c49044e089802b028248bc32786188283022c2bf80b50227022c08981411bbe119c2158d788283022c08981411a4200c46ba91bd1a5a35ea0a0c08b022600c401586690282376c0a48d9924a21dbc8de884f266e37820a4c0311f06376a0a0c7750115044e0a081130116052469d8a891a4d05260a0808b054e119c563836882830504089808b02920c7468b9483237a03b20a4c031060234da0a0c08b022615f42fd406182720182089c11300561414342413f80623aaa089c045011600ac7b5813f008a3dac089413f806219a406e83af1b01044e045802b0cd2044a096d0610f2d044e01880dd022621146b6411384660374177408b9d4202d404540f18f124d92045c08b1d4103a6015868506b20f92041c0830112017c106408b8116581406bcdbf098e3082045c08b016a3a82045c0d7237a022c77a84511aed022e6ab80d70b7646f401586690be2022a06bc0d700561a1409c80611aae00ac33480e91d410186030842320ea1b74275806b20c2174c27284791eee0aac098906d014e1b94106808881d308d474b92e10f7e410c75885eb29b9035e015866901d2035c6bf8d871b1235dc1e2846b0a4a535a074c4cf013f089c613408b807e1dec8b687bb1efe1aa42f58a590bd6152ca64402b805610e40159155013e022c3ec409f9d16022e04580e900563fdc69e809f1a3635642338fb1040103b623384651a5103ae2338d22813f00ac69e8ff7011603a411a915500623aac6de84670401022e3bd80e90ce600ac214877f005634f4758802b02621dec0748673079e01bc04583eb082e027c075408b81d21d0c339877b005634f4384904705c2022a075c8410fb601bc089823f14f5022e3bd86730e86022c709809f82a2355a045c4290262011c268818701da03bc09684af0a5900ae0758e872ad603ac6db802b08ce00ac07480eb013e21a40458e8d2682088cb0280e90bd61f54068408b8ce221a43a18e850e4e1c2c04540eb81d200ac04f80eb01e219ec434813f27ca4624200837f204e213c8158ea30e12416209fd6050cf621a46ef8ddb0b4e1c24231813f0406122a09fd6050812376a078c8692c0a00c40548ef70b4e1e0a075c67b0ed103562338031290618546b040d18ce21c24a5a858e818b17ac81a409f813e3a1c04f8d4f2ad600ac04f94951b6d027e04f8d530056027c07480c5006219ec74f91bd1b7646fc3b880351f8903163ba802a813f00ac074809f084619ec2c4409f813e55ac015946700622fd4691409f97fe00ae74580e90ce600ac43496050262031477e8ef50e12027c71680d503164d0411180d120b2077c44185bb2a6103564348efd0e1219cc3a186b6813f00ac43480c51dfa03a438481310ce6010c7c5843b01aa027c53540d5830a3bf43a18e970e4e0e745518b2f02c239a4a8b81cf02f1031607486730ed102c62029472813f010c0c2809f02620d6c1aa80ef01d612242819128811717ac2f88b5a805700ac06b80e90e8608d406a808b031e02c46df85c7026202d48c491f51c5a39a477f952d155d02c60c785c70262209cab980b106a203148068dbe811700ac06b80d5046a03a4339845f011601147b580f0811703a409f808b016a46243758efd1c5a39a43848744811737746f68d9d1b5e53d404587090a4e3d6c860413f826203a40ba813f016a3bf4716814928a904fe20e8ddc81e308d407486730262061c15280f1027e02d48c48efd1cd23bd477f870902be4f0ca86413f8e8637746f68daf0e12)) (q (ReplayFast.packedGroup 6 0x1ac1fb8017006a0fe40388cb520ea3ddc27585fd216a0fd48d78133240249bc12b83ad014e0a54334864d28461a645aa8d150f4e334a08cc2370ac90066057801902d604620ccc6c31f461c8a0b5c0af003206647518f7b08ba0234939818d280a05ac7258e0f1d2657dc3324199915e012c8da81d882d70b8ca508ee4823315fc40c813e811700e4707401982d600c400c808b26ba04640cc8ef88233478c00c408b803205ac0578031006e4d748f1819f1e1e1054336822f2c4500660b580af003200c404580831bb5022e01b80831bbe08bc650808b2aa61edc38284651e7a209c6f08d991ba6375c0ab86551b5500660b580af115e073c00c8083023100669de85c708f2106c8558e7f236a01ac1fb8fa3002e00647bb90750bfa42d427591af03ea13144318133240249bc0e6844d0a46070412b9451014e0a34334864d04461a641ca830517b653ca0e7c031039e020c6f341cf825e020c0cc8df282d702bc6a9816b1ab24d740cfd085002e02e422c84c90b8e4bb47df819f089a18d48d78568833f48fc839845904b2120404792391ae6199c33f824a82d705ac6ac819f0bb21e849de84c90062360c6a392e71e8221340e78d37018230d40ac8d6d25ba361420a9000839f3fb420093e2833f132422c91b123521c140c787a108ce00c46b6822d082a19b4831848e82d722bc23c8d59236a106c85585c7002e01ac1fb8f771f4617f485a91af03ea218c0e6920124de029c63e864d02d635720bcc18f097505362d792fa823300c46de40d5835e51aa038c18f0b8e01c41cd8db3293d02be06a80af19ce05343a588af16e6047c0cf8cef040e05e408c8cc4833f12d40bcc17916e622bc018811f19d105e667785a1040e327c233845b00621244674884f00fa05e4662819d020e46cc6594179840e327c2338cef0b421244427902b0c76088c0188ce9040e106c2018f24829b02bc06a8ce7029a32240cf8cc502be327c0bc8cef040e4074195414d991200c4674866d013205320cfcc89033e15048fb90bb2c2632cc748803d039d067e0cf8cee823300c46749571023232ca0bcc8af006204bc674414da78e33ba073d3ef02f102be05780d50fb102be05780d51d0d02be06a80af083601ac97a9575278e3e1421c88af28ae06ac0cd84eb09b6039c1d5814c84031a1432686e5271d0536241922f0c9e196401385a7029904662328118829b1acc27c86e681cf3a140738871029a359cb06866d0ffd070e2a08f631bf5039e5ac8e850ede18c48458d671a82168404040af81aa36dc05780e70a8222bc04340e7815e22bc097820700a211e4025845b011a22bc20d81c31e4a4c041fb86c9224239cc84b853d0bfa148c26d8e8f08ce168499b8203109902be05780e701060802057c0af0aea067e1038098815f14942d084650aea34740288207266e213c4268f41015e4ec40cf88430bb6236c4738b9b172e120c3428acf082a1d0c4668f9d26a1081e24186690ce2009a101cf41108e02bc2c2824729250806457812f1b99039e457812f1acd035607380d503a107de6458033190907be4418fae82070e3c08141d18062336a06ac0d501ce22bc0e8854103b3575404341d18cda22bc643812f03a104ee09d8cc283a3338404cd337109e1dbc04c40119d36004466840618dfe01820e2c36105e6077a0e1c41b053906ee0f6821082f314ec0dd838d0e0d05266aa8f752baa587411181791c99039e06a80e70291053623285a12821039e0a6907323c64d74240808f0a8207bc7ba961d21da088c0aa81c5038606b40ec81d11d36195c07341d18906168429280e703a107be6ad866d082a484c42693c31aa9076605c867f2b1a54dc3ce41d188b63a741038ad70e1221ba0d6c45b066e0d2c0b6cfa507d105368f1935d045e3e4c3b7884f082a4f5437c414981aa05b40418148825f11f4097841b07ed05260a481ad006235546ad841b08ce19b420a814c835b0524457846700a219b420a848f109a3d04056819b006216eca6d812f1aa905b606a814902d906a638287090be905b60b681a90359073e2d387090e9a0d920d6c037006219b41179553061a17643828709065237aa0d4c8af083611e41fb812f1b860666232955482db00c44578d231716106c20a866d025e03b4694814d891e149442788d1108504be20d806b08f216ec27391190c7a17f4900812f276505264578f750446012c9a295d5029200c40b6803108ce05340bcc0111d2905b6726814d8a82021a0a4cda50a82021c6de8463002236e2043c47908b6023420d8f2526020fdc04386c9224214fc08fc41b26023c9422d808d22320e849db41198b423e140cd810710ea1f8426d885309524bd2082ce67278639b206accd902320354082857f1ba636ec233811f1c9600cc749411f88ce4d140c5811f002e00d47258e0f02b622ec2dd9143285633d206ac105029236ec7528467029a0354749414d82e64d1411c801b014a10ec0a6819b27623d0420a8c4082930524725816d08ca00cc00a416d9d3637840b1c22d08ce00420a4c11f1c1e36ec7528e4b02b630b2082c10526ba421400b8cf9078a118c25a9345199251e416b4105896a04141e284630816392c8f1852729823a9208ccd5319b20464a958f930ede213cadb8dba823300c4082d35d1d3d039e20a866d0541035620a82988117) (q (ReplayFast.packedGroup 6 0x9847d8823f040a453206bc261040a13c206ac0371da100be336848f109e20ac1e183ca8003103c0008bf50906000413080b5193a00bc01d84111115030e05b8017024d020ea378c588003000401781d08023119c06a40018022020c0178019115e000420793450472062c93983b5002e029421b86b5006a0f3c9ae81a90bd617c41eb8a531efe4d7c42880c328964ba424680d588ca32aa061c5bb09ce048c0dc81df07fe4242000c083005e0064000840f2622346464080c3023a035401a94e90de9030e23380c303c2035a000c019081e22bc00c802f0106004407081f7076a34646428c8108ce000406b8529297a167c2d28c970e3a4b7433f86d4800300bc45780190106004407081f71a3232042338dd701aa19b40cd800123da123a0fbc47b00ce48bcac0825104050386041802f00324d7408e840f078634646428c810a4e119c421884f27c5035668c948519010046041802f0032004406a9405081e346464340d7843e325206ac02f19ae00bc00880d501ae3dec6708cc308ca00bc00c83c30a52137465840d7810600bc00c821f190d035600885b501c2035c0bb81af01aa0e345ab85972416505427b8345271903860178cd681af004445781f50032020c017821f045a3214183866d101a43bc7af401b996a32140ac8c82802300bc66b80d7010600bc00c801b0022337c38780e119c211942d08525078632c425c91fa83a7202ca0940e182e60f3c7c580c708764654a8d86b918ca57d467085a1081e17ac59f8b490a061444ae6401199be103c00880e105f200cc2328cbe8023330c9fb8223030a0f3c2418161002232749ae842d0bd617c454b401182c2119c17d801081c332bc0708cd08037035c0e98173035e40a4672801b01420e342dd8b5683a700bc457808319be09540e941d9845a010440641d3993a119c0198cc281af020c0178019023a035c0e981d92342325407681e18b42149420794bc83b30064017808303a606ec1e784832622076464a8fab01c2314464141d98106087c00c41d3843e030e01880c28377087c64540d7803200bc041811d115e035c0e9821f0375074e017808326ba07420ddc0ed03ed047610f8c9281af09542078d191902119c0fb40c582e240ea061cdd3191d020e66a802f8032120c041802f1d220f3c3389100805f1d0c0418483003203141e7802f018606ec01386690bd61d42061c45d115e0c240fa402f818a17343a180830906006405a803b08220f3c06181bb004e19a4926848f0966213c96e876f1d0a04743c581d901ae00bc68e81d325b5035e24180b501ad07667d480c4823b120c05a93dd0ada035e0aa81772492359c68e8d310f563502061c0190906020c05a80c500761044457811d09660ae40618669249a139c06b40c38572129c29785cd08fa121c39b881b0186076438c82b083b3129c85d873708fa55243ca83bb0d7e39cc358411d818a00642418083016a00ec96e8e85023a206c15c90bb033607840ec81e5831204a407841e1818a006404192dd1036066c85d82b91d0a120c05a803b2256076627381e4823b020c06292dd1d0a006424185cd016a00ec45781e10e321c4c23e881b05721cdc85d8375033604740ec81e5806235846e3851d00a2155a08ec81b036617341ba8737018611f48d38189087a07e408e94d283c314bc2e6856d0ad210fc21e82ac83a708bc68e40c581063a340628083003200ec1e781bb245503160418019090602d406280d7294d03162dd80310aea00ec20883c3090622bc27383ff0c7a0314233805103a63a4434285a706ea4bc490195cb109e213442880f710563d0413787b307aa4b7c95084b303ca0dec1758bb30582480428d8fcb162d074e028846703a63af2062c5bb09ce18f41ff8483016a22bc5de80c51ec217ac33685a710623a4482187371d7a18fc0d9870505ba418487941bb8906119c23281e0805f076c01781de810706ec0414203831e11eca2b84ba839f0c1c11694628107073c0418019078244ba0fac45d031a40e4ae886c50b6a14bc046847d0666121c1f1834683a7066c0e9907c839f006480b81cf1a35076627686a71ce6189a041c08303770064208848326ba0df20d4c67f052e45ac0dd82928107073c0d48019010600ec20883cf15ce0f5c91e8f7f10a219b415187690cfe37da041c8af003206a40e780830aea120c01d8411079e2b9c2f883d714a63dfc21688511ba60a8c0ec867f0f9d07661ec83c91b45020e041801907824fda0e7d5b5003106a600c95b51b8102be0b991ee810700642088d190032020c8f180af26ba06a2062c03b082219b406241a9806210443288d82815f00ec5f68d8c8107006404180ed294d020e00c8083294e119c0d48f610cda4c6a041c01900765214693402f8336043c3e140198032335400c8e870106073c0259079003202bc0178019015e020c0e784152c3a12d47c28e85205e106c1cc8e5a839f006404187d91a9e3ec49e3955308ca3a3a041c0190106073c018954b1d11073e00c80af1d19020e00c80831b6e119c01881cf2aaa35820e7cd4f1a861054103803708ce08720b5c18f2351020e00c80af1b96020c6b240198032336400c81d1003202bc0b5804b236a337a0cfc22d002905ae00c80af115e4d7464e84790906337c22c8467190e106c8d991b5099242ac6a185c7277a) (ReplayFast.packedGroup 6 0x385203fc5eb081e000402193451d3621a4241956b1ed6176403f8e17030a4fdc1cf82231d6e034475d407f8bd6103c336807e8107082c14281d5050e157c594902f15420c8458e407f8ed63ada038c66d00aa103c000802f00aa120cab585eb00e2356c0768d590a4a1bba038c66d00aa17ac00385f10002120cab5802f01da564c20780310002294ca0b84230082384202ec001090609840154055805e015403f866d01060004b02800700ba01c474f4083800e3a9203fc869000101560038d52805f120c000802b00fe00bc02a80010b7604c48ff826114ca08242008043268a17ac1c2866d0ed602649fb8082813309840008043268a0e142f5866d0ed61c3c09882232902221c7bf83d309660394041818507e1020e000806f0882058c6fc4055800246f402a813e80ff00c40008007237a3a7a02ec0071d4500be018800104c229949d3805500ba08248de840100fe00bc6c0407f88c603aa03dd2b51a9d017600091bd00b9015600091bd00a90176003869080ab00044348196808f0ef434740118e0a029a003c0010906001c015400b876a568c0c38125037201748ab4007800245540038001274e36f4023866d00024e9c003813d078a102421482092a7e370a003c00b000204f41178047000e1004018866d00020264008400788ce19b49fd94470d0e213c003902b108615247d7404780620154755400b8016015400080472a7a10a46ac813d0412356c03d80550002011ca9e84291ab24e9c09e82090bb2052203dc66d00e30f14204953e80bb008c09540478002011c7b5800100aa04f40238031032e116c7ba9567231a088c0aa8429034a443c1048f250462017413486971f0e1cc479285e3090619b4755817f06163a7456b87e51d35015669e800080a74e9c0154019890600ac000401184123ab2005d15500030004008800b19b10046005803119b60044232800b19c2350c0088465001633849e3807e8023014c0008019002208d404982610906106c23c805508b246d426490ab1a86005c01a8f771b5217f485a859f235e17bc29088630d261b2c03881cd048a029c3688b5480ab000400c80110016015403d8083085632a2041c05500f601fc041801080ff000400c8011046a002c09788931ba62d945bf824d16d6013c96f8f4321c901ee2cf847908360fdc03580010032004411a800b0cea09842418067278e4bd4aba9333289613ac2728743004e04e4327864d20c245a482690490dca08043cb832d04c5015600080190022002c6d4928d00f600f402a90bd197a000400c800b002236a401e928d00aa01fc041c0010032002c33a842b013232aa02ac0010032004411a884f0ede002c66190e500a901fe8fb842b193101ee000801900224a34427876f0fe2002c09d84810c42091c79640118022014e00581d08023002c00080190cea014c03d80110106320404e8c9300fe42aa04ec07b0016014c0418c951902000469680188107002c0088001003219d4041841b1e4a01fe2f1807e8107002c64e407f849a1de4a3a407b8016014c03d8b61025d01ee03d841b26163c9402785e3010501ee0058b6516ce047a02ac00b000200646a88ca880a7002c3b68c868017000400c8675090600c403f809d001635d495f8235040a2efc9a68fc922e611946ed8247009e30f477c400b813a000400c8675017a08d401b907b0f7e1eec7ab87b301aa081420a8f07269a03cc7e490f500f60b9c1868bc517820dc4005805300aa20243b1881d05660e8a06ac001003202f483d87bb0f661edc79e87bf208600dc11a809d0cea11ec10284151e0e2efc0798fc921ea01ec173843108ca0c3412383710012014c02a86410ec64134af086210bd2066c6298c571cda0c440a38313250e0cd44568710817b027403f8001003202f46188d20817b01fc04e8001082a0064102867504c211ec05e80d51af6119424788510f66584462c82470c42351429485d70895035623d95e1293619640a640bd88f601fc04e8001082a00641028b9f174619d41308d79017a35ec23293370b4214944278855109a214403e9053108e1ecc03d961118b209e4123837105ce4134310819b1a8a161c08380f9022a1f441248808817b027403f80011af211ec00c82050cea0984af0949b048e193cb0882750ff640aca19911b20b235ac6be87051ddd02760008019006219d408e809d024e08d401b907b0f761dbc3d98205082a3c1c9a680f321ea035403d830d17962f1c029831b05ce1d8c091409d823a000400c80310cea081420a8127046a41ec5df80f31f9245cc3df843108c2119404e8247009e410c32080bd0bc6066c8a481b722d21dda093c07f0062355408ec0010032098430e407f800200c403f8e9f0002124c00c407f80fe000408e801880ff01fc09380011b75049e02591b5082a000400c807f17ea000400c8261041e105410286751772370420d812f12760d3c6e140838002006433a8467163d01fe09381a90eda10540008019040a19d403f847703c2119404141e180023a920d4c76d082a000400c82050cea049c1149309245e091c13a8c590ff6119481587671e05049e000801928ae19d41308483031602e406b81390d561a12091c001003208a410286750f621fec87a8275053e09e206ec0171879035624180dd01a9047633c841508ce000496b801881c3))))) (q (q (q (ReplayFast.packedGroup 6 0x33466c40d18656482431b84bc819b033401f90e101a10ccea0e8f8106b90346066800701a254d410f8ce8819b001c06880cd06660fe41f88cb919d219bc2f583fd1a0a42dc5eb883087fb2ddc5bc81f487f3033400380d107e233a43c78d0687e30fc406680070de632ca1f8c0cd000e02c466a4333819a001c06886f5191e3dc464440cd87e2001c06880cd05cf115ca7b40cd8d0211cc37a8c8f1906033464a85b70666324c79f849f087a10048a98829105620d417343f58b6e11cc977840107bd0cce994840120b6501a066d381019a324a0fac5bb08ba06340fa84a306650fc6003808887df10048bd4007800e07ac05e43e9845e0d121f2d1c32c05001e0f5800687bf16dc239855d087610f41ef40078056087c0f5800687c71b9429043df80b211ac7a0883523923d1c0cd824709c10f6e2f5866b1016220c31f41838656060c2514007805603441ed807100fe17ac1ef80070532020c85b8f55023a131c41486690cd620d404c85b92bf90f7e2f580070532020c38780a70a4a13021edc86900e10dd6053837502c503461f28cd907b603441f283df196217ac66a83e319bd034699380d087cb07ac06843e3897203a2068c3db07c608441f280d086c317c4158836087cb0f8c1ef821087c702f401583df843e0f6e1ed83cf07b607ac64343db81125814038414d8cfa4c62010c41f2616008422a9425029a14bc19840d183b20344832875e87b3446482f95d6879f115ca2c43cb845217ac3379104819b0f0c066882922490f1e102834c85c75284171832e87834f2c0cb43bf84c200ac0444333811a117419943af8cd219cc01343ada3aa049a1d1c70b0e1e08ea1d0c16306ea01fa193c5eb017909361268326869b08a41a6439f840a0e1a18bc31704a90e7600b80230c4a01a209bcf651e82093437e8137258d0e6e23583c510150e6611b83072aed0e5601580d0871f00ac10d43898eaa21aa1c3c22923b50e162138a1e8703401c125430d845e0c321bfc22f0e1219ac186437d8cd61f921bdcf9b18f90dd61838529045a11b40608159204610d43f18013268d0dceb088f9286e300dcabe907b1ca90dbe6738c2519f10dae3db88350ede10f4173c2e722f215ca175d38105d50da62ba957d02f50d9e6128e90863b0c74762436586ca339a170c2e103bd0d961368cfe869b09341a64361841e285a1afc43d08d60b9c8bc86a486bb3d7c3348a5c86b311541994357830e494a02fc67d00bd0d4601b907b040a1f04950405f88e61cdc2de805e869f08bc68f8e84869b09d43fd87fd0fe21eccadf92a086971c24335863e868f00dc38787c70e690d16335815086871a04a1d43358cd605ba195c0910a6a0cba169c9b505a64862193c46d0a5234cc8ea4325991a57bc6bd4323a7960392190c3432c1d0c7e33782050452306a18ecc251ded0c5e61280fe81572ccc21e867d0b7a1cdc44c80ab223d0726116870b10f902160428cee80bf0724afe844d1076017c2cc43158cfa1cdc2de8798862707e416e4311831608e4a0c430f858209ba0d6c08d03590ad623882b481af01bc06b41c587620712045c03b01150b6629b84ac858f0b1c16c4029805212ba185c03305310c2684481d8860335b40198d4685f710ec24b42f38e1238ca177cf0f08423442175c21f1d450ba610f8ef685cf1f1441b932a85c3043c0cd803723f90b0610f8210857708dc04d42b98b62352a159c18b05650ad62d880fb068e352a159c2230149000600086ac8563000428642ad8002160a155c0011cf50aa600090b0854f000467b42a38002301a150c00118050a7e0008b7a853b0004604429980023a5a14bc00117510a4e0008c76851700046384287800231b2142c00118bd09be0008c9084d300046a44267800231e2131c0010b59097e0008ec284ab00047694251800230ca125c0011b0d09260008c6e8477000478b423180023c52112c0011b1108760008f18843700046864211800233ea106c0011de9082e0008efc8413000477f420780023c02101c0011c5908060008c4e83ef000471f41e1800238f20ecc001197507560008d3883a3000472041cd80022fa20d4c0011c3906960008ed4832f0004734417f8002380a0b1c0011c9d05260008c04827f000473c413b800239f2098c001199904ae0008e70824f000472c412580023c2a091c0011c69047e0008d02823b00047544115800235fa07fc0011e1103ce0008eca81db000463040eb80023c32072c0011a1503560008d0e81a3000467540bd80023a82053c0011d6502760008e8a8133000475a408980023372041c0011d6101fe0008e1280e300046ab405d8002307202ac0011aed00c60008d62805f00045d54019800236fa00ac0011bd9001e0219344800300548d0805d0002001c1c080150eea120c000802b002a119c422802f0062006400a8055000e0004752866d1ed64ffc01a8c011d45015600c8001002a00c40178a65000e000460c8e931d4a03fc3d3813108463a8c7259129011205dc703872a806300048de8018805f005404980072a5500660188e89002a00c4003821f1d3d0056017805500e200642f5866d0002010c9a280070be201fc242818527ee0264041801481330004092888f1cc6140c011925f2151020e092808280ff01fc0008043268a0054000840f0cda21a41e181d92a7e) (ReplayFast.packedGroup 6 0x3462dd847d00a201bc06887b71e823cf40a3820b02ca03f42738dd3032e46740cd8ebd07d2081a07ec03900de083407e83c508d6148c08941479e7a3d042dd852f01fa374c6eb819702ae066c8ce40fd841a4afc97740d180723282059c47d07ea0f7c22683ee815f001c009805f0b7602cc0a383432b8a0f3c09c80af26ce1004ae2866901a211ac1e38ec081a357143348216815f16ec23e80ae8167017c6a94091881a03f2009c05f000e01440098be317be38c40488d35006e02cc70c907b046a08143378f070f6e1eec7b78f410f66093c9d8810100e502ce009805f1c62024469a8007006e080c028938101a207ec717409180be004c718846d040611cc003805108ae174424e86690d020e7c70c4013800e017c00980911af602cc763823515fd02ce10485d108e64e043408f0326fa127c24e92511df2100421e8b2a812308242e8847300a2115c1e7849d1df219a4340846b073e3b1a009c0070072017c0a380b31e76034423680910126014405496111f2629043df87b70f761ef488e90431e821ecc7ac852502ca4ec4b01819b0386053c1a88013083e4f0c760414f88da024cb088f930f6e3d049d881c3033602440548a41223a1ef47ac81652c0614943dd87b30f7e410c02884010856004e04996111d22202c9478347002610ec7428f49060a053a048c09102ae070c945409188aa1744037956d0122482c36d86970dae0b6c6158f8f15a20d420e1c0a908565682068c0930ba211cc236805f000e4e04340937d093e1274200843d01a205a459c91a303fe11b47c98a410f6e1ef4123917b1eb2430c17496031df503461da80d102aa05d47f0809481a30b840ed40b3828e001c02f80b30386034422b88a71d9211b410bc051042e062c0b9839f1caa3a140198ec4842f115c0528223042d03460e180b300be034400341c38166051c236800700be070c897822308e648cc33482179d0e07d6028820523b5070e23680511abe081433783868167051c2e8847300be001c9c08681093e4df424e8401087a115c6ba83c51af214949528261115e11b402888430f8a20dc3d693230bee0e44330865d048e094c0599201033615ec0ee83b504fa0afc59c833f1605051e02f80bc82771f1c7d740db88020d32068c06f1af20c946af405f81b6034402f8007279e04ec9e58e0a827716fc23e8f3f0d020d0c9be849f1a6e10041288f6081b7017c03f40ad883e139c1ec405f800e4f3c05680d108fa001c2db805f01b6107c2739119261601ac1fb83cf0c7a17dc9e58f610bd6104c2f9883100d248043d1851f0dbe1b94316866b1ab9036e2db93cb1ec217ac20988312086036c22b83432b8a13543348e910ed61c2474282b30c8d036e7b08829106a104c9e585b708fa036c6b0926b09b649a46a081c30a4e5134283819b1d7a35a206dcf61105220d441890431056104c2f585b708fa3cfc340843b093e0d7c023834b1b09017e2db805f083e00841e793cb0502359202fc5b708fa4f2c2f9805f06863a34057c52f090e07d202fcf61105220d47a08831208620ac9e585f3082616dc01d83c300a202bc6b08d65173a49ac04884db00be35045758e910182066c335879f2582085c7af40af88fa4e0479f868106be3602056c0d1000e02b405784e707fe374c20993cb01b6049c293815b289a12c40cd87091d7a3a4206dc5f30a82051c1e485bb0c7a11f4134829d0276480433f8737077a12945d7818b01b502be00380d1015a01bc95f85bb043204549e580f3015e04ac0a383c8815f11f429d81af02e602bc2a9859920520ed4837421988fa0d720a3c5eb22a620c4821834a815b0b9c04185bb1ba611f401d83c300a214bc6eb848703364f2c7b085f3105207d47a08f3d04d203043cf8051015a4b1c2188219028d0b9e03792bf07420b9c08a43a1810616ec23e852f25de52aa1aec40722a620a441a926b09b611ac02883c325110b9e076828503ea03fa128c829105620d41af4111a3923d1c8c981112541034606882e71c2d034600393cf05ce094406880071d6e0d741d0845708e6174481f849908024f2c8a9883120863a442f5834a87434f2c6b3435d800e034412882e71d6e09842f9868108e6174424f849d26fa100421e84571b06454c952846b106220a42f590431e8220d435285f70cc20e44123825324024b041a5819b21be3642173c007279e0944068800706ba0e8417393cb1d190d76128800701a20d741d0c52508da0dd61e1833686bb11cc9e58f611aca20a434085d1093a4df40668d80866f188c7b04251814e0344003846d07863d8441480830a4a202a068c0d1279e001a068c0072796001c19b80d12702094476783cf1acd094612883cf1d1109462f98b9d1ec202444148a391a81034603f83370be60f0c003835d0062069412880f308ba11e42e380d100a20eb21aec071280a49cc1ba8298866f001c1ae93811d1e11cc203803b066e48cc8978669044631a219bc46b0be60f0c5ce8f61105202449e68d408123170c22a847301225054905832b066e12f21aec00707e20e840d285c7078601441d6845d080e11ac01d83c306b90e86053940524e60e8414c43f1800e0f0c1128f61105220d49358f4108d61ba49d8435da41612cc1ea87151051033621e843708d60f0c7a0883510161a9493585f70b0253fc3304007800e)) (q (ReplayFast.packedGroup 6 0x8143378073020209e2066cec50f5239aa057c0b3000e01ec2e8800b0042003409480cf026a02bca0794cd0f6e3d040bd93b1033609ec32d90d68167001c03d85d10016107c1408021084200341b2407b801a02f2022cac10866468a006c00b001a02ac022400d80424f3c003802100160114006842119c1003603d8421083e174414080a9019603340599045001a1eda066c421016608d41e183eb199e093417740b399de33142fc8cec815f1744094940f08f2107c0b880b307ee1bb4140806b08420e741d882af01de083c93d830280f711e420f85d102e202cc03d80ae816704e417d943e80f71744094940f02e2107c37685eb00f603a2057c5d1083e0a042108cd480f712cc0778521055e4c12022c021279e002c0108093000e011401580ae808b3e0c187400b8042001c054807b0cd202cc00586810cfa07ac065804519f23b0477d8ef70e1222aa022c02100f6002c34080b303d602a400380cb02121a0433e8ce71d223b1401b837e8017008403d80b3000e08340058211008a082c06680370cfe0dfc103404582520624ab985c7099a209c02280f10191011633f842d2489002e059820d08d60f14100802100f604e43348007008a00ac33f959301a2081c10581970e12057c07d800b07320a6207dc52702be0f9410440cd984a097a059c07b0042001c05480b3019a1a0433e81eb019600fc0a3823522da1efc82185eb27a24f2c063912d1a1103360598021043e03cc01593cb023d02cea9a802080f7008403d80cd01f602cc0a88cf881670084059807b019a03ec084c27306dd02ce054800700f6008404980cd01f604240658ec51d82339c0a78ec701661edc1b9414f804214941cd87b72999042621692bf04be19bc52a40db8c120fca066c07b0042001c07d810901b5032e2e884cd019a1154aca80cb05890426a9a85d1021217ac0a382b727a219bc9e580e90e0a031c25985510e1e51240c38cf2828f4f3c6744109aa6a11cc99484010bd64f4415e94d519d1036e0108007085a4afc0848a55026e47dc06d814723224f440af8126826f19ac0134109823e4f2c07940fb80f603d60f5802a80f7008410f8e9f00f603d42e88473093a10f424f8401000e04a43e98021043e549c66c8b2b1f2503d6010821f0179036e09481892ae6171c2668827240e36cc29080f50ee63f2a03dc021043e001c0f58201041a034423581972b26082c0af830b03d6061c28285f1064e01ec55040c78826341203dc66b040d0126054846b037d008602480c7015601240f580070286008406d868100f5036e010804903d6001c0a180db00f7091410785170be201ecace8ab481b7001c02480c70ba207ac0a184731e7e127c2008c871aa617ac01d83d7105220ac41a835f1aa900860038129009217443e981eb0286321c6a981eb0a2e4b442f58020819b062426680fa818f012400381431aa6001c063804903d6050c2f8820f0bd6033420f8517157e104c64340cd8bd64b4464384df00430f4401040cb830e17440949573099a128499885c51f9614c428d85210212107c27740c7800e012423985d10d024df424e81eb038e04a43e9938102860dec6a9843d254a098445780c702e2546c065925f071a0c4a063c0c701b6033409b84d91b0611b418041378e1e0f0c6a6822d08da14942f581d2819b3a6c6b680cd2955036e1e18c95037611b429285eb0e1e08b40e940c7992636347b08d81019a20a2024c0c70092036c05e800721fe061401585bb23ee0ac42f8820f0bd62b2c54281470a9a02240f18829013a04dc1e0414786460952086c11d08d6445a06dc0490056015401893cb04dd012600380c7098616ec8fb847d0252098445780710092061487f93f71f164d142528c7524be077c21e8881205e1c9c0d981b904ae0cec144853905ba198c33085910bfe1804353842d09a61462063c0db021a02a400380c70326051a063c0070092031c96c81478056020c0448051013a401c053410d81b600ac0038225006209bc02895930701036e05e800700e2012460693450532036c023c083014e11b402340db809230349a28129030a129439382991f1610eca8d86b918ca57d41d185eb14cd03460b8812906760434a68940880bf33b46628e85045a0c1c2f585270e1e017a057c5eb06c102b614c8233013902ae2db847d015901a60e7803280bf1fdc4468644808f00cc0b14021a7963582009c4572741001e02f80070026011c1018be517c216dc0558d35006e008471780af1c56107c2738dd3261601ac31e89f71bfe01a490080950a4e4ecc28f87bd09661b947ac82f30ab102be02f8047004238bc00380ab1a6a00dc00982030b6e11f4139840d1c323cfc340836b06d10086003804700be02ac69a80370026080c2db852f0042051c715868107ea5502055c01300be011c10185b7000e0d0c70c866f040a036c9b34047800e02bc009805f0b7603440238147029e02aa07ec4b3276502ae01c80fd0f6e3d043df905300a208bc0a8841f01563b240e1820507d9070e76283451d2105461178aff1d81053e01c80fd0f6e02cc334867d07d608bc18e815106cd051e049847d0a5e0084b088f930f7e414c0a38ec1040a19bc1f64147812658447c993870f6d03f6928916d1d89011e06885bb08fa3cfc340849f08764df4200804705d649441b583e91df5) (q (ReplayFast.packedGroup 6 0x1ee0008bd080a7014c00c406d845200c2035ca1b04d628ba00cc001003101760008dc080b311d422b849c80a3172419c926125ba142c82f400d884a0032026c46f083e0fda025c4252989012614c85d309d1011e0b992710321011620f9118805b0f0c405402b88a610942ae402982ca26ba010c22f116500362e5905f298a11542648dd907c215a40c78198801705940af817e800f023c0f94003805611cc1c24001800e461400380030092574c067804700420a6411b800d012600a4000802d008a012c7c987bf0f6e3d5c79e80691f261eec3d987b71e8200dc145828701fe11ac206800b1ea1012e072811f0a4e0f142358434808b0a8c150813102563e4c235840d008900860038003005a16ec0148047001a012409495d3030e10bc05f822f0106058c0af85270112008480a83b527210126023822f0006001c023805d025e00a4041802d001a012c0b1852702be1eec3d987bf208602240248021806e008457f80f2809300dc02880210276177c075402d805604f46314003808e08bc053806d033a11b401480470006020a014c0071a7a00a498f804708b213240b58299046e0034025807f02c603043db8f3d1e8246a40aa808900a24dfc0cd881b066a0262014c0070992171c22c800d01520124026812923663e5c9ee957303124b6485f8443089a00b4014851b26623f2c3c28102809703647c981d8809300340238163055a01fc0ab80950f6e40740534047800e011c01580490b760164b00804b09a204a40c2859b01de083c158808315020d6c0b6404b808e012402c800701565804025806d0a4e02741df80510219012e2dd847d0056001c0f0824904aa039401c812f01fe103404890fd089a1ebc025917a80b30124023802b000e0a5c018826f025e014418f81148097099439b86848093011c00380592ae200ac00680070096012414c80ad00d60aac153816300fe1c3c015809d075e21bc20d80af014d0126015820f0562001c025800d0316166c111808300da01ec3348139010e012403f815b1212025c05781f5071d02be0ad80c12b3230d408f4097834a4a8c1d6407b841e0ac409b8a8702b601fa036c00d02c501ae035813e8097012c2e384c9031a46d49768db30b36481c2b694a50d0a0b4a035c1e104620b540724059808e00ac006800704d20894018826f25ce0ebc3e2902b00d607540949593049650cc14c818724c20162035c031005609bc97387c500fa067416a81070532092c147871d00b31a1406b4047801a001c023847d00e20234025845b10324d1487682e3053206b419483a3214e058a023c00700da00340358047010e001c023806b001a092c134822508da016418584d1083601341f3812908f2061c21782a500464cb42f74059800e011c8aa826f044a0034134806b03aa0aa46164047800e011cab88070808f01ac003800d00b2012c9a280470531016602c824a80d7001c40c807080b3075413482252b320452006c06b0b7611f493484db0a7642ec6e980af001a001c9de90bd00b201ec05987b7106a03ac23587ac80f7001c9de80af001a01ac6e9831680b300ac1ca80e503b2047c06a82350ebe11ac02c87bf0f6e410c41a92ef01b644b2035c00d000e42f405780cd00f603443a18027027219a405987bf2086025c20d806b10be0a62035c47907ee01ac2e98175076e179a04bc037012d034601b8685004e04dc384830c80f702bc0068007277a01ea066c0af001a0e54136838e816741ec92881a8812f01242158ca1034a2c64079407b846209b412a400d800e003405793bd00f6020c85d803701e101ee006847d035e16ec29d8a51000e01ec090926909b642ec6e980af277a42f407280d503b208bc08f8709218211ac02c87bf0f6e410c41a92eb07e619ac3048646801b001c04b841b0852100405793bd217a00343a185d3077a19fc07c80b3009200dc028822f194256a43df87b70f76043c8218f410f6641f40cd9471068e0a62059c03704c203fc14382310f720332006c049016600dc00680e901fd02ce07d80e4812f02bc11780070202174c1de867f29ca034485e8261093602cc0e587050112014415680970f761ecc3df9043027502ce05780070202174c1de867f29ca03449de90bd026a03e4156822f19421efc7ab818101660472068c26109360342080c007015e4ef485e8083055a03c61bf8098801b03ac1e2800d0a4a03c40fb400d8226059400681d081f7086c0ec822f284e0352059cf930f761ecc3db8f41006e02cc9e1829303ee103408840f981ca047c10d81d90a4a00f40b280208167078411880e5007a47843b780b281e30fa410e40eb81d6048c1f480fe81d308bc0f0823101ca08ec8f081170cd647aa068d5c31c0e31ea066c05908d61ec43e28837254201d49d887ad0ae603e40d0857b03ce184459140b38f8a4ec441b87b108d610347a887ad0ae607fc2bd8abc815f001caea80708157106c88c93012b163c9203dc53b037900861e2846b02250036335880b0e1207ba005cf4b1581001e0058007015601ea003c021016600dc054800700f61744005841f0502032c00680af019a39b47638f032afa1efc102866f0c2503360578021016600dc02880a9000e01ec2e8800b083e0a04065800d019e03341b881fb0f7e1edc3dd8e5517f22ff48298f410f6608d48bb93b1049e) (ReplayFast.packedGroup 6 0x3362034c0e30b7e001c0348343015101a607184712b5a001c9e78037002a01ec2ba80ef053601a409791f7217603c41f480ea80d30aec3db8f3d0f7e3d5c034801480f7001c07184712b5a0c4405493cf01f10056071801508aa229c04640158282001c046801508e2042405485c101ee05b406e8235012a01ec82e8afa80f702340038737002a11c40a0808700f6170421d843d16ae1cec82881f903660bfca0f40f7800e023400a8471021202a410f80f708a602520a0c007011a19f400a4109802a19f486540f78d062c9a06ec007002a02349f6810108a60374599408d800e023402e40dd802a10641398108811b001c29785b501ba0234054923708ba06342b7912f01c64d9c15a8355096d037607180dd08aa3cfa06ec22f01ba024c11f88c281bb038c22a91f10282038c23884550a5e4e042da800701ee0ad40aa92330cd213cc0d285690e0a03720a0c0e308e2115429785b50b260cc459340f788aa13cc0b540e7807e00dc66c40e3800e006206ec03f24ed01e638491b6803b480482b4007803a05cc00e850f000d00c60188e91006e19ac9484007800e478c8c4806d047e1a14158820f03622adc3378e90800f00748f991e3036e15d445085c1000e037202cc2f7074a2b8a00ec0e300b214ec21d801d23e6005c01191e3036e16fc9f992752842536c09c83a709fe13ccae081dd01ee0ec484d4059803a47cc00b8023036e517c03c80e30b7e311402c80e70056570409980f783ae0774a4883b11de501d601b8f930f7e1eec82987b304ee406403a40e3a3c6050203cc5bb036e11fc2ca84f509e6517c8f980650aa6018c03c91e3016a2dc416e8067036e085462280e280f306dc62294ec803b47cc03391e3231206dc23f801d213a02d403c8cd900aa097c139820c80170aa40ab800b03c101b6117806c81bb08fc7d880f680f301e40db85bb29b60b64047852f1f2211640a4834101b905ce8f18438829311fc047852f09922c1426286c325d901e69e39189005622bc14f828502e60a141e2936f029222bc9b1961d2ae201e2003c063002e008c9e381b70b76536c23f8129026606e400388af050a4dbc0a48175078a4d8cb0e807984920a641538079296506e62dd873f0c7a2d5c27f8a1282eb014c457829f050a05ce139829681ef014c158820f154e2acc53c80f70362098c43b90250fd21ccc0b9817515720ddc09a8ab106da3f620d8c7430cd61a1455b41af888a0b1c91f868104b218dc31a87410c06197a0d6c425285d006e00d8cb5191506a623a8012834f11d49d0414787625482048c475011e11541ac85b10a5e29746b886350c92164c3258f7309e6008c8cc402b8272051c23885b7093a22bc22b8b470272051c01581a7012202a20d3c2cf05862d1c13082130d261a8c09c8147005617b421d93090c0604e4790862909fa1c7a0a3c4730272174478981eb0352069c0d6809181224f4c0a341ad859e0b0c0d3826103d6084c2e881a908e604e4351869f0d260b349f9843d093e4df42f686032bca19843a08247080204e479085150efa077c0aa866f046a3dbc1768b748353069c2398139035217440f593f300262d8422992c9174106a62398139002602a20d3c6a3059e126c60785f3028e09649178603181e126c2f9814704b204e434f82cd1ae6197c21e88a70e81068620f8425034106960f595ad264a0686072818501d105de0f580e902a2565c11a814fa18202aa086c1eb0219050605a80bc81ab08bc05440cb8d020a52028c3070301007623a8ef0800701442e5845524ea50d4aff8475011e22bc18d80b9247e000c0a79079213a005c00e83dd03623ccc327864b0bc20cbc2988c11031e172c1d587170282077a001d435115e44bc0014051844644bc7d8400380a211cc9198669143e172c22a818f015208bc0bb80b30196035429783330572039400187051f2e00dc7c68157026d05dea0195ab02a2410407240cb824214a41178669078a11a48db87050195053e457814f02ee4e04742822300a3068c0c785cb08aa49d4200847500a2032405c923f1db62e7461581a117b9068e2e584aa8283063c2e594fb02823b620bbc0a902ee090c10f80f9031e2c4a0bbc0a9029e3a140c7822308e648cc50f866901961c141aa81771f5d032e20085cb1db2032c264813701ca06860ab82ec82ef223443380d929fa04da0a7c5cb08aa505490586c502ee50d4239938106563a140a78e7306920ea2001d38102a2000c072408d811a023c05441038622040a0cec18b2c3a05ec10785f1150906663828988832f08a45f941938d424c5a0c8c1552c05061611a9163015d03b6a2b80ec8303217c29395ec8003000427d417f800211020bdc00115cd05d600081a282e700040d3416d8002372a0a8c001193d053e0008bbc828f00045e1413d8002368a09dc0011b4104de0008d94825f00046d541218002369a08bc001193504460008d9a821b000465241098002379a081c0011b6d04060008ca881f700045b340f9800236ea079c001193903c60008d9881df00046e740eb8002378a074c001194503960008dc481b700046f440d580023732068c001195503360008de0817f00046fb40b38002371a057c0011bb502b60008dea8157000464c40a98002346a04bc001195902560008dde802b000400a409180022d92043c00117a5)))) (q (q (ReplayFast.packedGroup 6 0x56b402240a183560e0a043c00100d2320c0068c890452001c64a8089010e324c384911b110622249e18f59191e433c033815b03fa3212043c08927e2100422a800100d2320c0068c89045206b4a4c8cd8803700040348c83001a02241208087192e0284a1a80011916320c0068c89000e3254642801b0a520304183814515f20e2a050c0011916325c385800d191219cc1148007192a324c393852502ce168c4b18c7f236d021e000800d048232241148007192a2d845b1808908ea021c64280a1071a06ac2ea81fd01764dac98e8aa900c64594280812c814300040438c85011206ac0fe802302a610ec45340878002322c006824100d2320c6448229011211d409a830702b219f43668a3480d300040068c890452001c64a80892b2e33640438c9300d2019c64793c321f5021e000808902fa321422a959719b200346448007192a3d9c44195df010d01a600080892b2e33640068c89000e32547b388832786323c14180a100d200040068c890452325c384866f0a822d845b180890a26411a050c089012f107c0a64095ab2e0222046c1a30111021e9ef8c8e8097143c66c402189660084044804b01a6336433e807b267a4c62025c02109660034239802b009603ec0a88097046a021c08084550992133426584bf19b202ac73985eb0656055ca874087801a054411a800701a23afc436886725c205da03dc00d0a11012e0158473004212cc006923f2b5a174405c8cd901ce021cae09201009606ac0ee81d707620554957855a809711ccad68cd90042039c04384b3001a012c22a807b255e0cb42ad4087a8ae018203dc02108e656b466c80b90ba248fc01584b3001a000476d81551f62156a034c64f245d012e01084732b5a336407380b90ba248fc01584b3001a00049ef943107aa20cc43380612b8201a403d81471f62012a03dc00d255e0cb435e4069896600342668179255e012a030c00d16f23dc45b9404b8d7a03640aa8cb516d23b6a010c4b3000e0034000826f192a32240108cd90096324c0698c97008f3afc3398046809700842648cd8804300040068c890cde0082023c709071100860008021192612cc2f5804b008e325c0308c8b000209bc33e8c9316c22d8c05495c1092a127c0a3819b03561004a998c8280c300040238c97001a322413794dd110e3dfc1e984010299012e000826f0b9e325c023c001001a3224003819719290086000800d191212cc26686f50f350036006935d004202240008047192601a468240478096011c006808908ea0b1c34082590522088c03d8060808f011c0068089210a005c011847504b202ec1638681052200045b08b63035641241218c850772056c0658c8324de0d5a023c00d008e022203dc07b01123464a9a85eb08020df4a628d0880f702240038001192a341c034d53500c333642298b52809700046434021801a09640068c1f245e0084340804a804300340258669000e0004137821b058204c408f8529078a11a411790730336008445b830880970034000804b077a096422483cc8097012c000826f05821164006808f000e12049ae907304b202e41c985dc809757fc006c0610032012c00080a900f6025c0068101000202a400c959707d202aa006c061001a0062030c00100f602a202fc0610631011e23a825901764d74340808f000e087c66c8453114e0e4c0d78662802b001c670400181e600049898088800302240798481002a011c00090851ee602dc123805f028632ca02fc01501e601a4116819b019e2f3432982e5096a3312000c01501e63364023806908ae120400b8067014602841118155000233a42f5840500be32cc020887d110a1c3c334923319d9017e00a8f891ef6017a000c45701e6028c1118015008e01a424081430d023d14200817f008217ac43e81c90e1e338c3f5800080d30b5c742404781e6005466a908504724d2a022cf6719b100560798089079e115c7c581ad19b232c40588cda800f01140038069010e039407181eb02a2005405983cf0152104c0464015808a01a400380e303d605440238121010e039400a8407012a02a40a181030b1a04da04ac04500d2001c07181eb02a2021c0728407011b01140348007002a021c0728047024208bc0af82ec808f00540348007008a021c07280e323ee011c09b80a90972010404690c10f763dfc0f58dd302a24444059408d800e011c06a4045800e011402380a923ee021c071801503d6374c11a8095011a20cc433907b029d02560c28094811b17ac7b090b70155011e0718457008d01160718007008a02340f58116811b001c04392c9025d011606e800701c602340a180a920f61efc3d1806f010e01a42df80e902520684337820504e602bc27380450a3e17dc36f817b0c5d03a600380e3011a050c9e980a881bb001c071808d028602a411a801502be021c04a803f01361eec7bf81290bd60bb4a0e950f080203f4086409583d603a2046c08d012a00540ad806f010e01a4003820501ba02a40ce92c90cde056c077823300a1037600a806f0a4e021c03480e30b7e001c139907b046a22dc3dd819b1efe3d8405781a109ce01147f988910876193457d4095811a021c00392c901e102360718007011a07ac055408d802a021c07181eb07963362043d02101c501a60718f3f00d2038c003845308ae02a40f5807b843e) (ReplayFast.packedGroup 6 0x3c013413584ba0052098c495002904be0078fb0825b3b6c00a41279e3e0052090c00f16b1047e0fe8014823750bc00a4117abfe0052088c00f1d0904360078e90821350d400a4103ab820052080d575002903f68b4801481f7560400a40b5802a003c05a40f9a8ae005207bd14b002903ce885801481e348bc00a40efa47e0052075cf85002902e605c801481d33dcc00a40e79e4e0052072c00f1cb90196032801481c7120400a40e1801e395a06fc00f1dad0376007868481b7003c12f40d5801e0952069c00f1abd03460078bf6819f003c5ce40cd801e30ea065c00f186d031e0078c2a8187003c6b240c1801e387a05fc00f1d8d02ee0078ec4816f003c70c40b3801e3882058c00f1ca902be0078e5a815b003c6a040ab801e049a054c00f0481029e007823c813b003c7664095801e3b3a047c00f1c3502360078ec08113003c617405b80b60052043c00f041d020e0078e8e8103003c04e407f801e382a03dc0bb002901d605b801480d306ac00a4067836a0052031c00f1acd01860078d6080bb11ec00a405988ea0052023c067002900fe00784388047005403281ed1e65000e00780028043003c11f401b802a08d483f819b210e02dc05d8001009e091c03a400f80360054839819b210a008c003800f004200fc14e82670a52087c117804b116e080414c842f039900fe00a90730336421400b8023247e098445780b90902001c9d38001001e00dc04980212b82480402c822300ba05e41ab80470016026c3db8f3d007e413c03f405d80b2003c049824280b3003c117801504c222bcae0825907720a3405c93a7052219a491f9201210a018c8398481000e000400780370042017402385c702f2077c14c902f02aa43e402c405d802a02e49d38259052200840b180150cfe19a491f80b904c222bc90095c120e6066c8428017004612049d38001001e00dc0498021116e012c14c817906ae002c0f0929103a1012e0ae9076808f0aac1188529027d01161158562801f006c007401f8352005200dc01504c222bc340825905be4214ae08023002e0ee400f82fd29ee114c22b801b06ae0f3200dc015210a018c13088af04b21a0416f95c1247e4d749c0800708ea0b1c0d3843d0036011430186a10d36064c27787410baa0072022c01504b2198a020c161045a0142007c02102c60054038804120f24d1414c80070042003c8768f7502aa088c04182ab0e1e0c1c3fb888d10da19145b68558801f0054038804120f24d1402280bd0106005414c8007014e067c240800f10ca51ec03f404580e20054020907901064fdc1118041268a0a6400a870f02c23e2c21b8307001e205c432833d01020e5c2cf83788083557400a403f8042058a016c4b50029008651e8014803f005412c80ca8037005412c86810cc1000e00180148033023c00ac01b002a0064acb80f88037005400c814301524f3c0008f8300350056003802101f2006400f8015279e02a200ac03f002a00b409d80db080a454c41890430bd6006422b88a7069602fa016c525005a0444234801908ae229c09e870907860f6a016c01908ae12e401680410802454c4178f59114e3afc05640418972006422b908f251e02cc02380ac805b00640f5846909720104000911110521494016403f807e00641e785d103d602a40008045003219f400a80210096059492887bb0f7a3dfc7ac8677019a580c075404b81e24f4c09b4045a6fa006201fd5230031005600a805c806b024c03780e08043461400c4015802a006423990b880370064a9a93cf0219005607c801b002a00642f586d3003f07ac000401b8152005400c84550b96303401a8473246612640bd86690802221200ac223225e0352002c41b0c021b8490083e2800303cc044801b00020014006c475029606ac0b880c32b8100160008005002a006c03d8089000e003436e86950db2515c5c18b7316f24f0c441911b170e17540d5856102e2076c1908aa88003006c04495970002001400a822100f63364073809b0f7e410c00f870f0bd6191200fc00d1ece3a12000c015000a088400d8187000a01ec000800d047e282200ac015001a33b400f8cd920ca001400f8cd900f64b8200fc09500370224025801b000a00fc00a807b001a007c04d87bf208617ac7b3900f19d9007e00d8005007e005403d800d000205940ab9613035652647b88f85018d006e002803f002a01ec044800d197a32cc00d8f711ebe32e4446806710ce2ec40fe8220803700343378cb2802b003400a801f196619bc0468cd90bd6006a00fc0890b9657fc22a801f032a023c23a923f286a017c09c800d000208fc0e28b6f2b81007e0448021017211d46118455011e172caff923f03124f7409c801f0e461a2c363862a8037001403d9506802b022400a85c30056001401e845500f611d40478007001a0004aff88a7035a48fc9ef80b919b2046c00d806120fe57040bc819b0592090443f93d71551006e04495ff0cd2172ca1a8455000a01ec0108ccb19a60f14234816f241e063c66340058002021c64b80210036001496e8c92800b001c0008c950a4a021c64b801b00d2320c0068c8904522d845b1808908ea17541db80a1190a03040ad8045020e066c05d8f85263a091c647810f078a11a49e191090f96001406f84b92b5a3362022c001001a322404487e32086)) (q (ReplayFast.packedGroup 6 0x6c01492510f761ecc01b85d31dc61e5c01086d90e72005c012804f00ca48040858401007a01da014c08124a21efc821800702a61c1482c4021a4a21edc79e80e301ce03f40cd810700e204aa00dc5d3008e03e420d8101000a12cc02e8011005100660218019003e008200cc013003600ac8c28743000e0104006801914661b647de80ef02064864518861b07620d8c51282f105ea1d7403540198e5a00642e8801b80021d0c33580dd012900665148a330e9e1d5c3a48a2f144a07a4518401381c60004020800f003e006c8c28455021203bc02180130032008404d820500de021c558401b81422064000800f0086006c000820500de00840a0401b8036461404c801b230a001c01381390b8e132401980f908360404002c00500ce04d2019c01b230a132496e8299277a001c00f8001008a01c4029822504d200e40194045822a014409280450255006e02080a10212006c02480a08037000400782072b26171c02c8117176e19a4200801f000e3aec7378d7d003638ca011c023007a281a03cc1ed2745008e01182fd1dd9010602180408097049c1dd80f68047008c9d14041810a0002009c117027200040528ba500e2004a01fce6700963b7200fc01f016a00fc05e4033810614a418387b100fa227a016c3070e1e027412d8032803f115c8c28059008600b47c5802b00020f3c00f85d1023619a420080a3011631a400b80fb183201e47518041031602e40964079a30a115c7c5800102361004021808b003e19a46348c19005602940a24041800e46140208e9b0a4a01b476e83c508d201e479b404190be0104441806d0209028e22b80a3162a029a021c04304520202021c12f04463cd40218229001d029602c80ef017204ea043cd6b060e3512037c06f010d000607a80008087010c000405b80b60002002c0e300090076165801c813b05840c0409b806a003a025c22f0095025606b800e81233c1c007408f9ede003a046d163001d0056a7e80148113290c0074085a3a6003a041c03d1ea101fe113808080170054005405d80ba49ea038c273001d01b6964800e80c700540fb4061802a0782029c01503a9014600a8122809b00540e6403d840a003a009c0ed230a0134625400f80060204078814b083e193c9d540038102003c0a18002801f003c00980c3001a018400380630a4a11a41ba4013801e000c0408f7b019e018402c800d078648cc3348f61105205f4056801322de018a009c081001a22bc04881372081000e001807e801f000c00683c3001e023c00380b308d2004c0608525066d004e04084550006003c047800d080e00ec02c85c3093a19a4a6f400f801a001c0078013012a101c00380cd01be020400688af028e17ac09e4013801e003401d80810ba204a401e801301c23f7c04e401381021744094803d001a00ec45784690026032c057852900a205740a3811080a300341e18112807b01a48e240138102024c45780130242057c06881468027003401d882d2839003e04081170192079441340038006001c04140038006004c04e80810b86004c001809d001e00f4030400f801a02040098003013a115402c8089115e3d844198867023204440c1800e8093016461140038092004c040800d115e174405c80030186032c081941d059220cc433811902220eac02f800f845e0362001c0490102003402c92330cd2000c00790408007000c040404988d2004c016800d078600f405785431ec100f604080030289004e00684b9007601bc0038013012a101c02b911110661ed404280768027020401e8457005a004c070814902b6003417c85550b6604441db810c802700f4016808108ae001c00684b90076101c8888829002616cc453810c807b149400684b900760f0c01e84690c46444201ec00d2bb20182009c00d0786056c07093c101c9003600691850101003606d800d017611544538007017e036c00680bb021202c42948013011a11a41e28059018e22bc05c80ef1622032409d8001016e044401c8159028a044c069401381b6003499380ba801b001c06d85d1001a011c07882830c9e4df2006c04901a6036c0f58001006e031c009800d0162057c05f852500a1004e02480d3017e14940098f3d016e00f4058904f033603acaef808c807b0124069803d02ca02fc29280db023e011c028c08d078a11a4089404980263cf406d8143005a02dc05890a5020e066c079818b060e0442009c865018e036c45780070ba202fc0098103026204cc086819103ad004e3db80db0092034c22b88a7021a036c22b886511060164b01870902aa029411186430cd2004a024c0490002024c01b80690162057ca95809a809307ac06d40318836040200ac015000e054c08e814f00e2011c02e806d00a60004074814f02a201c405090bd00da014c00080d50156057c0288049006103a67b7824701d1054e334866b004d01c60a7807082a3054400a811c82a339fc050414f8142116c00a91b30239005600a80a1816a02f200ad57100e20204029852a801f003c574400d801a005202fc0a10029006600c805e810b003c042409181220052076c0ed0029052e50e8014829350c400a41478a2600520a2c00f179900c600780308283003c0d8406d801e01b207ac00f01e9032600780c8827b003c1a7413b82f2005209bc00f088d042e00c810a804f) (q (ReplayFast.packedGroup 5 0x6c3828006800b0034005809b00da00f400780030cde004c0048005002e0ecc9d1807903e2008432f87f90e6e4f0c00d4005959a2adc002835506a62b742a78a86802701b4012809b002a003c001801d001e000c337800d04fe1fea007c00f004e17dc00f8029006a004a00ec03d0cde0082009c8a9002100360078035001e007c006803b0056007401e866f0bd6104c1fd85f7004d003600f800d006a004a015c3eb000600d4044801f0025001e18a80068053025c00340278296001a004c0092a5500960048b38804719f40034005800a2aea009c013001235e2010c00504f1006600c8d84803b004c6c0401b801235ea00bc0091ae900560048d6a8023002400c8d7c8017173c0034009a30a001e0038019000a02e4013800101c6037409c8669003e002403f8090801300bc025800a800b0064002918500823a9c0008397002e00540098007000a461402083970baa005c06280110036066c0aa8187001a089c84587b71e7a00740108e6b0012216a010c007000a461402083970baa005c06280110036066c0aa8187001a089c00e85250042025c02b803e80130024010c005008200440aa908b0f761ecc0068017030e089c049867d263202a42008a2d04e23e5200ec013001a3c0c736802d1d35006e09481dc802f004c00285d5002201048c28397003601a402f81dd02d2005a00dc013000a01040068011046a461404983970baa27dc00b81dd0336422c3df9053000e00f4337808d04ea091c078860c802f0014008908b0f761ecc01b8059021e005c0e08075009e00f40394017800a17540114011803e00640028041230a35f404b8005230a01046ba83970022000400c80130082001c8c28d7b08d20f146bc8d7d0baa14945d2800d005619bc3d684db0cfa053405c80ef020600740cc82d08023004c0028041000e46146bd8d7508d20f146bc852529c10016002839700170064003802702a6037400f8019016a01540178007004e04e4081800b0c9e00c40098007044a092c2928081022a0f1423489890ba61b9404f400b8026001c112805301c603c403d8115033601a41e2846900163bac13440058026038c03f8005002203ac07f807100b601d2008c01300c2001c118819b00d241fc09f40058032004c1cb8007004e0374050813902a6038c04980810002174c00b8063009a08d483d8071011e1ef402882471eb2011c20d80fd0202002c00284b300ba00449dd4017803202040008397000e009c06e80a10272054c0718017046a01c40478125048e011c00d80fd0555005e00c8007004e037409c80170dae1b94081401780320e5c003802701ba028409c80010a4a) (ReplayFast.packedGroup 1 0x1000a003c0018035003e00440448018800b007c011800f000601b40048005003a003c001809b00da19bc00b800d0ff61fe481593c30c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34851 : (runProg 6 (evenMask 217) (s34851,get4 s34851 0) p34851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h52 h54 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z4728,Z995,Z995⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u119 Z2639 119),Z7179,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1234,Z5079,Z1234,Z1234⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6713,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u119 Z2895 119),Z7387,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R u91 Z548 91),Z4108,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z5490,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2259 108),Z6847,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),Z7747,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨(R u91 Z1580 91),Z6010,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2395,Z7003,Z2395,Z2395⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R Z4800 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1851,(R (R Z6378 u18 18) u82 82),Z1851,Z1851⟩,⟨(R u52 Z2662 52),Z7233,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z295 u72 72),Z3861,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5179,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2063 u72 72),Z6737,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2942 121),(R (R Z7523 u18 18) u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4184,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,Z5711,Z1503,Z1503⟩,⟨(R u108 Z2275 108),Z6891,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3205 u118 118)⟩,⟨⟨Z744,Z4552,Z744,Z744⟩,⟨Z1628,Z6062,Z1628,Z1628⟩,⟨Z2437,Z7048,Z2437,Z2437⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z4846 u8 8) u72 72),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1894 101),Z6498,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7271,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3988 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z5377,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6763,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),Z7643,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4284,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1527,Z5779,Z1527,Z1527⟩,⟨Z2329,Z6920,Z2329,Z2329⟩,Z3260⟩,⟨⟨(R u80 Z804 80),Z4600,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1659,Z6129,Z1659,Z1659⟩,⟨(R u80 Z2471 80),(R (R Z7089 u18 18) u82 82),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R (R Z4888 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1958,Z6572,Z1958,Z1958⟩,⟨(R u119 Z2855 119),Z7344,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z484,(R (R Z4028 u8 8) u72 72),Z484,Z484⟩,⟨(R u27 Z1397 27),Z5431,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2195 u44 44),(R (R Z6801 u18 18) u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3075 u44 44),Z7691,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z681,Z4360,Z681,Z681⟩,⟨Z1547,Z5954,Z1547,Z1547⟩,⟨Z2368,Z6973,Z2368,Z2368⟩,Z3279⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4664,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1759,Z6194,Z1759,Z1759⟩,⟨Z2537,Z7132,Z2537,Z2537⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,(R (R Z4753 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u52 Z1824 52),Z6264,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2650 52),Z7187,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3814,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1242,Z5086,Z1242,Z1242⟩,⟨Z2028,Z6719,Z2028,Z2028⟩,⟨(R u57 Z2929 57),(R (R Z7503 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4127,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,Z5499,Z1470,Z1470⟩,⟨(R u108 Z2263 108),Z6855,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u54 Z3172 54),Z7770,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨(R u80 Z710 80),Z4488,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1590 91),Z6030,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,Z7011,Z2406,Z2406⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),(R (R Z4806 u8 8) u72 72),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u108 Z1859 108),Z6454,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2666 52),Z7242,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R Z1329 u18 18),Z5214,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u121 Z2096 121),Z6742,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),(R (R Z7531 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4212,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1507,Z5739,Z1507,Z1507⟩,⟨(R u37 Z2291 37),Z6896,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u80 Z751 80),Z4564,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1632 u16 16),Z6070,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7057,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1149 21),(R (R Z4855 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1898 101),Z6534,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u119 Z2834 119),(R (R Z7309 u18 18) u82 82),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4000 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),Z6769,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2980 121),Z7651,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4304,Z647,Z647⟩,⟨Z1535,Z5841,Z1535,Z1535⟩,⟨Z2339,Z6924,Z2339,Z2339⟩,Z3267⟩,⟨⟨(R u80 Z810 80),Z4616,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6134,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2475,Z7110,Z2475,Z2475⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,(R (R Z4898 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1969 37),Z6598,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2859,Z7354,Z2859,Z2859⟩⟩,⟨⟨Z504,(R (R Z4036 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1401 27),Z5443,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2203 108),Z6820,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3105,Z7699,Z3105,Z3105⟩⟩,⟨⟨Z691,Z4380,Z691,Z691⟩,⟨Z1551,Z5964,Z1551,Z1551⟩,⟨Z2376,Z6981,Z2376,Z2376⟩,Z3283⟩,⟨⟨(R u27 Z954 27),Z4680,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,Z6204,Z1763,Z1763⟩,⟨(R u54 (R u52 Z2552 52) 54),Z7140,(R u54 (R u52 Z2552 52) 54),(R u54 (R u52 Z2552 52) 54)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4764 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1831,(R (R Z6356 u18 18) u82 82),Z1831,Z1831⟩,⟨(R u52 Z2654 52),(R (R Z7206 u18 18) u82 82),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3830,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1250 u72 72),Z5098,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6723,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7511 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z567,Z4148,Z567,Z567⟩,⟨(R Z1494 u85 85),Z5506,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2267 108),Z6869,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3181,Z7786,Z3181,Z3181⟩⟩,⟨⟨Z714,Z4516,Z714,Z714⟩,⟨(R u91 Z1597 91),(R (R Z6046 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2427,Z7030,Z2427,Z2427⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R (R Z4811 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1879 37),Z6462,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2670 52),Z7252,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3881,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1352,Z5315,Z1352,Z1352⟩,⟨Z2112,(R (R Z6750 u18 18) u82 82),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R (R Z7540 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4244,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1512,Z5749,Z1512,Z1512⟩,⟨(R u101 Z2307 101),Z6905,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3234⟩,⟨⟨(R u80 Z755 80),Z4575,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1644 80),Z6084,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2463,Z7062,Z2463,Z2463⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z4859 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1904 101),Z6546,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u119 Z2840 119),(R (R Z7314 u18 18) u82 82),(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z471,(R (R Z4011 u8 8) u72 72),Z471,Z471⟩,⟨(R u91 Z1385 91),Z5403,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z6774,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7659,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z669,Z4328,Z669,Z669⟩,⟨Z1539,Z5849,Z1539,Z1539⟩,⟨Z2348,(R (R Z6948 u18 18) u82 82),Z2348,Z2348⟩,Z3271⟩,⟨⟨(R u80 Z819 80),Z4636,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1726,Z6146,Z1726,Z1726⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7119,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3432⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,⟨Z1219,(R (R Z4902 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 Z1986 101),Z6607,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u54 Z2873 54),Z7362,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨Z509,Z4052,Z509,Z509⟩,⟨(R u91 Z1422 91),Z5461,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2250 108),Z6829,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),Z7707,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4424,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1558 27),Z5982,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2380,Z6986,Z2380,Z2380⟩,Z3288⟩,⟨⟨(R u91 Z971 91),Z4696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z6232,Z1788,Z1788⟩,⟨(R (R (R Z2590 u82 82) u116 116) u118 118),Z7151,(R (R (R Z2590 u82 82) u116 116) u118 118),(R (R (R Z2590 u82 82) u116 116) u118 118)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1053 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1845,(R (R Z6364 u18 18) u82 82),Z1845,Z1845⟩,⟨(R u52 Z2658 52),Z7228,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3854,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5161,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2059 u72 72),Z6731,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2937 121),(R (R Z7516 u18 18) u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4164,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),Z5641,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2271 108),Z6885,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3196,Z7811,Z3196,Z3196⟩⟩,⟨⟨Z722,Z4536,Z722,Z722⟩,⟨Z1608,Z6054,Z1608,Z1608⟩,⟨Z2432,Z7043,Z2432,Z2432⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1135,(R (R Z4835 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z6474,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u54 Z2764 54),Z7260,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3976 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1357 u82 82),Z5326,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2135,Z6755,Z2135,Z2135⟩,⟨(R u57 Z2956 57),(R (R Z7556 u18 18) u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z622,Z4272,Z622,Z622⟩,⟨Z1519,Z5774,Z1519,Z1519⟩,⟨(R u101 Z2316 101),Z6909,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u80 Z760 80),Z4584,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1649 80),(R (R Z6114 u18 18) u82 82),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2467 108),(R (R Z7084 u18 18) u82 82),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u119 Z1184 119),(R (R Z4883 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1936 101),Z6552,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u119 Z2850 119),Z7335,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z478,(R (R Z4022 u8 8) u72 72),Z478,Z478⟩,⟨(R u91 Z1390 91),Z5409,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2168,(R (R Z6796 u18 18) u82 82),Z2168,Z2168⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7677,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z677,Z4348,Z677,Z677⟩,⟨Z1543,Z5857,Z1543,Z1543⟩,⟨(R Z2354 u38 38),(R (R Z6953 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3275⟩,⟨⟨(R u80 Z826 80),Z4652,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1737 u38 38),(R (R Z6178 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2519 121),Z7127,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩⟩,⟨⟨⟨Z165,Z3760,Z165,Z165⟩,⟨(R Z1227 u8 8),Z4937,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6612,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u52 Z2878 52),Z7371,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4084,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z5471,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2255 108),Z6839,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),Z7736,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z702,Z4444,Z702,Z702⟩,⟨(R u27 Z1566 27),Z5996,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2388,Z6995,Z2388,Z2388⟩,Z3294⟩,⟨⟨(R u91 Z980 91),Z4712,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z6253,Z1813,Z1813⟩,⟨(R u52 Z2597 52),(R (R Z7174 u18 18) u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z4732,Z1006,Z1006⟩,⟨Z1819,Z6261,Z1819,Z1819⟩,⟨(R Z2644 u116 116),Z7180,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3810,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1236,Z5081,Z1236,Z1236⟩,⟨Z2011,Z6714,Z2011,Z2011⟩,⟨Z2905,Z7391,Z2905,Z2905⟩⟩,⟨⟨(R u91 Z550 91),Z4112,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z5492,Z1446,Z1446⟩,⟨(R u108 Z2260 108),Z6848,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3155,Z7754,Z3155,Z3155⟩⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨(R u91 Z1584 91),Z6012,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z4801 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R (R Z6398 u18 18) u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2663 52),Z7238,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z296 u72 72),Z3863,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5188,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),Z6738,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R (R Z7525 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4188,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1504,Z5734,Z1504,Z1504⟩,⟨Z2276,Z6892,Z2276,Z2276⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z746 u16 16),Z4556,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1629 u16 16),Z6063,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2438,Z7052,Z2438,Z2438⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z4847 u8 8) u72 72),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1895 101),Z6500,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7282,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3990 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1378 91),Z5378,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2147 108),(R (R Z6765 u18 18) u82 82),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2977 121),Z7644,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4288,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1528,Z5780,Z1528,Z1528⟩,⟨Z2332,Z6921,Z2332,Z2332⟩,Z3264⟩,⟨⟨(R u80 Z806 80),Z4604,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6130,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2472 108),(R (R Z7090 u18 18) u82 82),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R (R Z4890 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1959 37),Z6578,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2856 119),Z7345,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z497,(R (R Z4032 u8 8) u72 72),Z497,Z497⟩,⟨(R u27 Z1398 27),Z5432,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2197 108),(R (R Z6805 u18 18) u82 82),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3090 108),Z7692,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z688,Z4363,Z688,Z688⟩,⟨Z1548,Z5956,Z1548,Z1548⟩,⟨Z2371,Z6974,Z2371,Z2371⟩,Z3280⟩,⟨⟨Z936,Z4668,Z936,Z936⟩,⟨Z1760,Z6195,Z1760,Z1760⟩,⟨Z2541,Z7136,Z2541,Z2541⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R (R Z4755 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1825,Z6274,Z1825,Z1825⟩,⟨(R u52 Z2651 52),(R (R Z7203 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1245,Z5089,Z1245,Z1245⟩,⟨(R Z2032 u38 38),Z6720,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z7504 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4132,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1476,Z5503,Z1476,Z1476⟩,⟨(R u108 Z2264 108),Z6857,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u54 Z3173 54),Z7771,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨(R u80 Z711 80),Z4500,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1591 91),Z6032,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2414,Z7015,Z2414,Z2414⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1103 21),(R (R Z4807 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1862 108),Z6456,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2667 52),Z7248,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3875,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1330,Z5215,Z1330,Z1330⟩,⟨(R u121 Z2100 121),Z6743,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R (R Z7533 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨Z1509,Z5741,Z1509,Z1509⟩,⟨(R u37 Z2294 37),Z6900,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u80 Z752 80),Z4568,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1635 80),Z6072,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7058,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1150 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1899 101),Z6536,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u119 Z2836 119),(R (R Z7310 u18 18) u82 82),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4004 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z5397,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2155 108),Z6770,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2981 121),Z7652,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,Z4308,Z665,Z665⟩,⟨Z1536,Z5843,Z1536,Z1536⟩,⟨Z2341,Z6926,Z2341,Z2341⟩,Z3268⟩,⟨⟨(R u80 Z813 80),Z4620,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6135,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u80 Z2476 80),Z7112,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,(R (R Z4899 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1971 37),Z6600,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u54 (R u52 Z2870 52) 54),Z7356,(R u54 (R u52 Z2870 52) 54),(R u54 (R u52 Z2870 52) 54)⟩⟩,⟨⟨Z506,(R (R Z4040 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1402 27),Z5450,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2205 108),Z6821,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3106 57),Z7700,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z692 u16 16),Z4396,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1552,Z5966,Z1552,Z1552⟩,⟨Z2377,Z6982,Z2377,Z2377⟩,Z3284⟩,⟨⟨(R u91 Z964 91),Z4684,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z6209,Z1765,Z1765⟩,⟨(R u54 (R u52 Z2553 52) 54),Z7144,(R u54 (R u52 Z2553 52) 54),(R u54 (R u52 Z2553 52) 54)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1040 u116 116),(R (R Z4784 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1834 52),(R (R Z6358 u18 18) u82 82),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2655 52),(R (R Z7207 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R Z1251 u72 72),Z5100,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6725,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7512 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4152,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z5507,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2268 108),Z6873,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3187,Z7790,Z3187,Z3187⟩⟩,⟨⟨Z715,Z4520,Z715,Z715⟩,⟨(R u91 Z1598 91),(R (R Z6047 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2429,(R (R Z7039 u18 18) u82 82),Z2429,Z2429⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1110 54),(R (R Z4812 u8 8) u72 72),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u37 Z1882 37),Z6464,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2673 52),Z7256,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3882,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1354 u82 82),Z5320,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2117,Z6752,Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R (R Z7541 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4252,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1513,Z5751,Z1513,Z1513⟩,⟨(R u101 Z2310 101),Z6906,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u80 Z757 80),Z4576,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1645,Z6102,Z1645,Z1645⟩,⟨Z2464,Z7063,Z2464,Z2464⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u119 Z1181 119),(R (R Z4862 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1932 101),Z6549,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u119 Z2841 119),(R (R Z7319 u18 18) u82 82),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z472,(R (R Z4012 u8 8) u72 72),Z472,Z472⟩,⟨(R u91 Z1387 91),Z5404,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z6778,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7661,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4332,Z670,Z670⟩,⟨Z1540,Z5851,Z1540,Z1540⟩,⟨(R Z2350 u38 38),(R (R Z6949 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3272⟩,⟨⟨(R u80 Z822 80),Z4640,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1733 u38 38),Z6148,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7120,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3433⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1223,(R (R Z4903 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6608,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u54 Z2874 54),Z7364,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z510,Z4064,Z510,Z510⟩,⟨(R u91 Z1423 91),Z5462,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2251 108),Z6830,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),Z7711,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4428,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u27 Z1559 27),Z5984,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2381,Z6991,Z2381,Z2381⟩,Z3291⟩,⟨⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1791,(R (R Z6238 u18 18) u82 82),Z1791,Z1791⟩,⟨(R (R Z2592 u82 82) u118 118),Z7158,(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4796 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1846 108),(R (R Z6366 u18 18) u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2659 52),Z7229,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3858,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5163,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2060 u72 72),Z6732,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2939 121),(R (R Z7517 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4168,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1500,Z5648,Z1500,Z1500⟩,⟨(R u108 Z2272 108),(R (R Z6887 u18 18) u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3197,Z7836,Z3197,Z3197⟩⟩,⟨⟨Z724,Z4540,Z724,Z724⟩,⟨Z1617,Z6055,Z1617,Z1617⟩,⟨Z2433,Z7044,Z2433,Z2433⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4839 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1891 101),Z6476,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u54 Z2766 54),Z7264,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3979 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1363 27),Z5369,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),Z6756,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7560 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z628,Z4275,Z628,Z628⟩,⟨Z1520,Z5775,Z1520,Z1520⟩,⟨(R u101 Z2317 101),Z6911,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3247⟩,⟨⟨Z765,Z4588,Z765,Z765⟩,⟨(R u80 Z1651 80),Z6122,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7085 u18 18) u82 82),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1193 119),(R (R Z4885 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1938 101),Z6566,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u119 Z2852 119),Z7337,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z479,(R (R Z4023 u8 8) u72 72),Z479,Z479⟩,⟨(R u91 Z1391 91),Z5412,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2170,(R (R Z6797 u18 18) u82 82),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7681,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z678,Z4352,Z678,Z678⟩,⟨Z1544,Z5858,Z1544,Z1544⟩,⟨Z2362,(R (R Z6954 u18 18) u82 82),Z2362,Z2362⟩,Z3276⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4656,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1752,Z6186,Z1752,Z1752⟩,⟨(R u121 Z2523 121),Z7128,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3439⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1228,Z4962,Z1228,Z1228⟩,⟨(R u101 Z1997 101),Z6625,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2879,Z7372,Z2879,Z2879⟩⟩,⟨⟨(R u27 Z524 27),Z4088,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1427 91),Z5481,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2256 108),Z6840,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),Z7740,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z703,Z4448,Z703,Z703⟩,⟨(R u27 Z1570 27),Z5998,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2389,Z6996,Z2389,Z2389⟩,Z3295⟩,⟨⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z6254,Z1814,Z1814⟩,⟨(R u52 Z2604 52),Z7176,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1008 52),(R (R Z4747 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1821 52),Z6262,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2648 52),Z7182,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3811,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,Z5082,Z1238,Z1238⟩,⟨Z2016,Z6715,Z2016,Z2016⟩,⟨(R (R Z2911 u116 116) u118 118),(R (R Z7501 u18 18) u82 82),(R (R Z2911 u116 116) u118 118),(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨(R u91 Z554 91),Z4116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R u108 Z2261 108),Z6850,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,Z7758,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z708 80),Z4472,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1585 91),Z6026,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2403,Z7008,Z2403,Z2403⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1097 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1855 108),(R (R Z6400 u18 18) u82 82),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2664 52),Z7239,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R Z297 u72 72),Z3864,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5189,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2076 57),Z6739,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2944 121),(R (R Z7526 u18 18) u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4196,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1505,Z5735,Z1505,Z1505⟩,⟨(R u37 Z2278 37),Z6893,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3207⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1630 u16 16),Z6064,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2443,(R (R Z7054 u18 18) u82 82),Z2443,Z2443⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z4852 u8 8) u72 72),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z1896 101),Z6502,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7286,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3992 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),Z5379,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2148,Z6767,Z2148,Z2148⟩,⟨(R u121 Z2978 121),Z7646,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4292,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1530,Z5783,Z1530,Z1530⟩,⟨Z2333,Z6922,Z2333,Z2333⟩,Z3265⟩,⟨⟨(R u80 Z807 80),Z4608,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6131,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2473 108),Z7108,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z4891 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1960 37),Z6580,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2857 119),Z7347,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z498,(R (R Z4034 u8 8) u72 72),Z498,Z498⟩,⟨(R u27 Z1399 27),Z5439,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2198 108),Z6818,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3097 108),Z7696,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨Z1549,Z5958,Z1549,Z1549⟩,⟨Z2374,Z6976,Z2374,Z2374⟩,Z3281⟩,⟨⟨(R u27 Z941 27),Z4672,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1761,Z6196,Z1761,Z1761⟩,⟨(R u52 Z2544 52),Z7137,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4756 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u52 Z1828 52),Z6276,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2652 52),(R (R Z7204 u18 18) u82 82),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3817,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1248 u72 72),Z5090,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6721,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7506 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨Z1477,Z5504,Z1477,Z1477⟩,⟨(R u108 Z2265 108),Z6858,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3174,Z7775,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z712 80),Z4504,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1592 91),Z6038,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z7022,Z2418,Z2418⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),(R (R Z4809 u8 8) u72 72),(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1867 u116 116),Z6458,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2668 52),Z7249,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3879,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1331 u18 18),Z5218,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2102 121),Z6747,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),(R (R Z7534 u18 18) u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4228,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1510,Z5747,Z1510,Z1510⟩,⟨(R u37 Z2296 37),Z6901,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3211⟩,⟨⟨(R u80 Z753 80),Z4572,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1640 80),Z6078,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7059,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1151 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1901 101),Z6538,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u119 Z2837 119),(R (R Z7311 u18 18) u82 82),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z455,(R (R Z4007 u8 8) u72 72),Z455,Z455⟩,⟨(R u91 Z1383 91),Z5399,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2156 108),Z6771,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2982 121),Z7654,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z666,Z4320,Z666,Z666⟩,⟨Z1537,Z5847,Z1537,Z1537⟩,⟨Z2342,Z6927,Z2342,Z2342⟩,Z3269⟩,⟨⟨(R u80 Z815 80),Z4624,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6136,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u80 Z2477 80),Z7113,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3415⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,⟨Z1214,(R (R Z4900 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u37 Z1973 37),Z6605,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u54 (R u52 Z2871 52) 54),Z7357,(R u54 (R u52 Z2871 52) 54),(R u54 (R u52 Z2871 52) 54)⟩⟩,⟨⟨Z507,(R (R Z4044 u8 8) u72 72),Z507,Z507⟩,⟨(R u27 Z1404 27),Z5452,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,⟨(R u57 Z3112 57),Z7704,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4412,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5974 u18 18) u82 82),Z1553,Z1553⟩,⟨Z2378,Z6983,Z2378,Z2378⟩,Z3285⟩,⟨⟨(R u91 Z967 91),Z4688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z6211,Z1773,Z1773⟩,⟨(R (R Z2588 u116 116) u118 118),Z7146,(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3595,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4789 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u52 Z1837 52),(R (R Z6360 u18 18) u82 82),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2656 52),(R (R Z7209 u18 18) u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3840,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1252 u72 72),Z5144,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,Z6726,Z2054,Z2054⟩,⟨(R u121 Z2935 121),(R (R Z7513 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4156,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨(R u108 Z2269 108),Z6877,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3188,Z7803,Z3188,Z3188⟩⟩,⟨⟨Z716,Z4528,Z716,Z716⟩,⟨Z1603,(R (R Z6048 u18 18) u82 82),Z1603,Z1603⟩,⟨Z2430,Z7041,Z2430,Z2430⟩,Z3311⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u54 Z1111 54),(R (R Z4832 u8 8) u72 72),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6470,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7257,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z343,Z3888,Z343,Z343⟩,⟨(R Z1355 u82 82),Z5321,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2122,Z6753,Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R (R Z7545 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4256,Z618,Z618⟩,⟨Z1516,Z5770,Z1516,Z1516⟩,⟨(R u101 Z2311 101),Z6907,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u119 Z3239 119)⟩,⟨⟨(R u80 Z758 80),Z4578,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1646 80),Z6106,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2465 80),Z7067,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,(R (R Z4864 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1933 101),Z6550,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u119 Z2843 119),Z7333,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z474,(R (R Z4016 u8 8) u72 72),Z474,Z474⟩,⟨(R u91 Z1388 91),Z5405,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2160,(R (R Z6794 u18 18) u82 82),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7662,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨Z1541,Z5853,Z1541,Z1541⟩,⟨(R Z2351 u38 38),(R (R Z6950 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3273⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4644,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1734 u38 38),Z6150,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u80 Z2481 80),Z7122,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3434⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3757,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1224 u8 8),Z4906,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1988 101),Z6609,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u54 Z2875 54),Z7365,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z511,Z4072,Z511,Z511⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2252 108),Z6831,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),Z7733,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4432,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1560 27),Z5990,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2382,Z6992,Z2382,Z2382⟩,Z3292⟩,⟨⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z6246,Z1799,Z1799⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z7162,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R Z4797 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1848,(R (R Z6370 u18 18) u82 82),Z1848,Z1848⟩,⟨(R u52 Z2660 52),Z7230,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5168,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2061 u72 72),(R (R Z6734 u18 18) u82 82),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2940 121),(R (R Z7521 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4174,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1501,Z5694,Z1501,Z1501⟩,⟨(R u108 Z2273 108),Z6889,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3200⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨Z1621,Z6056,Z1621,Z1621⟩,⟨Z2434,Z7045,Z2434,Z2434⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z4843 u8 8) u72 72),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1892 101),Z6490,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u54 Z2771 54),Z7266,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z352,(R (R Z3980 u8 8) u72 72),Z352,Z352⟩,⟨(R u27 Z1365 27),Z5375,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),Z6758,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),Z7634,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z634,Z4276,Z634,Z634⟩,⟨Z1524,Z5776,Z1524,Z1524⟩,⟨(R u101 Z2322 101),Z6912,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u119 Z3251 119)⟩,⟨⟨Z766,Z4592,Z766,Z766⟩,⟨(R u80 Z1652 80),Z6124,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2469,(R (R Z7086 u18 18) u82 82),Z2469,Z2469⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u119 Z1194 119),(R (R Z4886 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1940 101),Z6568,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u119 Z2853 119),Z7338,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z480,(R (R Z4024 u8 8) u72 72),Z480,Z480⟩,⟨(R u91 Z1393 91),Z5413,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2193 u44 44),(R (R Z6798 u18 18) u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7688,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z679,Z4354,Z679,Z679⟩,⟨Z1545,Z5863,Z1545,Z1545⟩,⟨Z2365,(R (R Z6958 u18 18) u82 82),Z2365,Z2365⟩,Z3277⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4659,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1754,Z6188,Z1754,Z1754⟩,⟨(R u121 Z2525 121),Z7129,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3441⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3764,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1229,Z5038,Z1229,Z1229⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6626,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u119 Z2893 119),Z7376,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨(R u27 Z531 27),Z4096,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z5484,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2257 108),Z6842,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),Z7742,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z704,Z4456,Z704,Z704⟩,⟨(R u27 Z1571 27),Z6000,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2391,Z7000,Z2391,Z2391⟩,Z3297⟩,⟨⟨Z985,Z4720,Z985,Z985⟩,⟨Z1815,Z6255,Z1815,Z1815⟩,⟨(R u119 Z2632 119),Z7177,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z1009 52),(R (R Z4752 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1822,Z6263,Z1822,Z1822⟩,⟨(R u52 Z2649 52),Z7183,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨Z1240,Z5084,Z1240,Z1240⟩,⟨Z2019,(R (R Z6717 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u57 Z2917 57),(R (R Z7502 u18 18) u82 82),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4124,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z5495,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2262 108),Z6851,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u54 Z3160 54),Z7762,(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩,⟨⟨(R u80 Z709 80),Z4480,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1586 91),Z6028,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2404,Z7010,Z2404,Z2404⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1098 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1857,Z6450,Z1857,Z1857⟩,⟨(R u52 Z2665 52),Z7240,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5193,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),Z6740,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R (R Z7530 u18 18) u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4204,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1506,Z5737,Z1506,Z1506⟩,⟨(R u37 Z2285 37),Z6895,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z749 u16 16),Z4563,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1631 u16 16),Z6066,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2449,Z7056,Z2449,Z2449⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z4853 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z6504,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u54 (R Z2779 u38 38) 54),(R (R Z7308 u18 18) u82 82),(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3996 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z5383,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2150,Z6768,Z2150,Z2150⟩,⟨(R u121 Z2979 121),Z7647,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4300,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1533,Z5805,Z1533,Z1533⟩,⟨Z2335,Z6923,Z2335,Z2335⟩,Z3266⟩,⟨⟨(R u80 Z809 80),Z4612,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6133,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7109,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3743,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,(R (R Z4892 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z1962 37),Z6582,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2858 119),Z7353,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z501,(R (R Z4035 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1400 27),Z5441,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2201 108),Z6819,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3100 u116 116),Z7697,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z690,Z4368,Z690,Z690⟩,⟨Z1550,Z5960,Z1550,Z1550⟩,⟨Z2375,Z6977,Z2375,Z2375⟩,Z3282⟩,⟨⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1762,Z6202,Z1762,Z1762⟩,⟨(R u54 Z2547 54),Z7139,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4762 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u52 Z1830 52),(R (R Z6354 u18 18) u82 82),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2653 52),(R (R Z7205 u18 18) u82 82),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3823,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1249,Z5095,Z1249,Z1249⟩,⟨(R (R Z2034 u8 8) u38 38),Z6722,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7507 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨Z1483,Z5505,Z1483,Z1483⟩,⟨(R u108 Z2266 108),Z6862,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u54 Z3178 54),Z7782,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨(R u80 Z713 80),Z4512,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1596 91),(R (R Z6045 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2424,Z7026,Z2424,Z2424⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),(R (R Z4810 u8 8) u72 72),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u37 Z1878 37),Z6460,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 Z2669 52),Z7251,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3880,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1345,Z5221,Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z6748,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R (R Z7538 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4240,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1511,Z5748,Z1511,Z1511⟩,⟨(R u101 Z2304 101),(R (R Z6903 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u80 Z754 80),Z4574,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1642 80),Z6082,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 Z2462 108),Z7060,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z1154,(R (R Z4858 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1903 101),Z6540,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u119 Z2839 119),(R (R Z7312 u18 18) u82 82),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z459,(R (R Z4008 u8 8) u72 72),Z459,Z459⟩,⟨(R u91 Z1384 91),Z5401,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z6773,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7655,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z668,Z4324,Z668,Z668⟩,⟨Z1538,Z5848,Z1538,Z1538⟩,⟨Z2345,(R (R Z6947 u18 18) u82 82),Z2345,Z2345⟩,Z3270⟩,⟨⟨(R u80 Z816 80),Z4628,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u108 Z2478 108),Z7118,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨Z1216,(R (R Z4901 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u101 Z1985 101),Z6606,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u54 (R u52 Z2872 52) 54),Z7361,(R u54 (R u52 Z2872 52) 54),(R u54 (R u52 Z2872 52) 54)⟩⟩,⟨⟨Z508,(R (R Z4048 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1421 91),Z5460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2222,Z6824,Z2222,Z2222⟩,⟨(R u57 Z3118 57),Z7706,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4416,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1554 27),(R (R Z5976 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2379,Z6984,Z2379,Z2379⟩,Z3286⟩,⟨⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z6230,Z1787,Z1787⟩,⟨(R (R (R Z2589 u82 82) u116 116) u118 118),Z7147,(R (R (R Z2589 u82 82) u116 116) u118 118),(R (R (R Z2589 u82 82) u116 116) u118 118)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1043 21),(R (R Z4793 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1840 u44 44),(R (R Z6362 u18 18) u82 82),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u52 Z2657 52),(R (R Z7210 u18 18) u82 82),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3841,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u72 72),Z5151,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2058,Z6730,Z2058,Z2058⟩,⟨(R u121 Z2936 121),(R (R Z7514 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4160,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1498 u85 85),Z5625,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2270 108),Z6884,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3194,Z7807,Z3194,Z3194⟩⟩,⟨⟨Z717,Z4532,Z717,Z717⟩,⟨Z1606,Z6053,Z1606,Z1606⟩,⟨Z2431,Z7042,Z2431,Z2431⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1115 54),(R (R Z4834 u8 8) u72 72),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1889 101),Z6472,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7259,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R Z348 u72 72),Z3891,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1356,Z5323,Z1356,Z1356⟩,⟨Z2134,Z6754,Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R (R Z7552 u18 18) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4264,Z621,Z621⟩,⟨Z1518,Z5773,Z1518,Z1518⟩,⟨(R u101 Z2313 101),Z6908,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u119 Z3245 119)⟩,⟨⟨(R u80 Z759 80),Z4580,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1648 80),Z6108,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2466 108),(R (R Z7083 u18 18) u82 82),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u119 Z1183 119),(R (R Z4872 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1935 101),Z6551,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u119 Z2847 119),Z7334,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨Z475,(R (R Z4020 u8 8) u72 72),Z475,Z475⟩,⟨(R u91 Z1389 91),Z5408,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2161,(R (R Z6795 u18 18) u82 82),Z2161,Z2161⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7673,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z676,Z4344,Z676,Z676⟩,⟨Z1542,Z5854,Z1542,Z1542⟩,⟨(R Z2353 u38 38),(R (R Z6951 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3274⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4648,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R Z1735 u38 38),Z6166,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2516 121),Z7123,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3436⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3758,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1225 u8 8),Z4917,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1995 101),Z6611,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2876 52),Z7369,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5469,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2253 108),Z6833,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),Z7735,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4436,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1565 27),Z5994,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2386,Z6993,Z2386,Z2386⟩,Z3293⟩,⟨⟨(R u91 Z979 91),Z4710,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,Z6248,Z1812,Z1812⟩,⟨Z2594,Z7166,Z2594,Z2594⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R Z4799 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u108 Z1849 108),(R (R Z6372 u18 18) u82 82),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2661 52),Z7232,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3860,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5174,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2062 u72 72),Z6736,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2941 121),(R (R Z7522 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z593,Z4180,Z593,Z593⟩,⟨Z1502,Z5696,Z1502,Z1502⟩,⟨(R u108 Z2274 108),Z6890,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3203⟩,⟨⟨Z742,Z4548,Z742,Z742⟩,⟨(R Z1627 u16 16),Z6061,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z7047,Z2435,Z2435⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z4845 u8 8) u72 72),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z1893 101),Z6494,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7267,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z406,(R (R Z3984 u8 8) u72 72),Z406,Z406⟩,⟨(R u27 Z1372 27),Z5376,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2144 108),Z6759,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),Z7637,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4280,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1526,Z5777,Z1526,Z1526⟩,⟨Z2325,(R (R Z6918 u18 18) u82 82),Z2325,Z2325⟩,(R u119 Z3257 119)⟩,⟨⟨Z776,Z4596,Z776,Z776⟩,⟨Z1654,Z6126,Z1654,Z1654⟩,⟨(R u80 Z2470 80),(R (R Z7087 u18 18) u82 82),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1957 u118 118),Z6570,(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u119 Z2854 119),Z7343,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z481,(R (R Z4026 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1395 27),Z5427,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),(R (R Z6800 u18 18) u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,Z7689,Z3052,Z3052⟩⟩,⟨⟨Z680,Z4356,Z680,Z680⟩,⟨Z1546,Z5870,Z1546,Z1546⟩,⟨Z2367,Z6972,Z2367,Z2367⟩,Z3278⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4660,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1756,Z6193,Z1756,Z1756⟩,⟨(R u121 Z2529 121),Z7131,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩⟩,⟨⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1232,Z5052,Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z6627,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u119 Z2894 119),Z7383,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨(R u91 Z544 91),Z4100,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z5487,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2258 108),Z6843,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),Z7743,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z705,Z4460,Z705,Z705⟩,⟨(R u27 Z1572 27),Z6006,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2392,Z7001,Z2392,Z2392⟩,Z3298⟩,⟨⟨Z989,Z4724,Z989,Z989⟩,⟨Z1817,Z6258,Z1817,Z1817⟩,⟨(R u119 Z2633 119),Z7178,(R u119 Z2633 119),(R u119 Z2633 119)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34851 ok34851)
