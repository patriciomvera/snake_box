import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s37144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 1135032463510175844) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 999897532962947084) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 103364428267546) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350181) (lf 131951059992688) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 1112496872717058108) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723467824) (lf 122058407919676) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1269907) (lf 1008913529116033048) (lf 1269907) (lf 1269907)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 8707556831907562078216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523849851)) (node (node (lf 4093878299) (lf 878307492130979886) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 1008911876090232876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402653) (lf 8191246158425383026700) (lf 8389402653) (lf 8389402653)) (lf 3424519))) (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1134990678645768216) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 891811142040076302) (lf 811075) (lf 811075)) (node (lf 16175128777) (lf 7231916400593078714404) (lf 16175128777) (lf 16175128777))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702695) (lf 6641611576436974796824) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 936857586157355078) (lf 1794253) (lf 1794253)) (node (lf 1007699) (lf 129755660517446) (lf 1007699) (lf 1007699))) (node (node (lf 954848893111255172) (lf 1008913529384468508) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 516135) (lf 8265105201110486532124) (lf 516135) (lf 516135)) (node (lf 14295916741) (lf 7305793433487435923464) (lf 14295916741) (lf 14295916741)) (lf 8389615725)) (node (node (lf 6375596055) (lf 107214464286772) (lf 6375596055) (lf 6375596055)) (node (lf 33538661785629) (lf 8855446057362144362542) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 6493992582353198022670) (lf 123710025195735) (lf 123710025195735)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1134993977180651550) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 999897533902471194) (lf 1630279) (lf 1630279)) (node (lf 1630370142566047842) (lf 8707755005684329529380) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 96216999387271) (lf 3506559) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672361) (lf 8264852999531353325596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 13959618640) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 14429642887) (lf 1080971123556745246) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 1134992876326813724) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976533143) (lf 7305550241306580729868) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884832141374)) (node (node (lf 122608365592719) (lf 1026927930309902400) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 1112466082901360648) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 8707709957593427836942) (lf 794719) (lf 794719)) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3277151) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 1008911879311720512) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 11006271524) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 7674737344151785357360) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114910844559503) (lf 125357412974692) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 954848888547016732) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192783) (lf 7305541231908302716936) (lf 62128917192783) (lf 62128917192783)) (lf 16980549813)) (node (node (lf 85232590957989897477251082) (lf 107214061027372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 864783491727196200) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 7674584201973245181964) (lf 1794139) (lf 1794139)) (lf 16175079617)) (node (node (lf 1297071879068287000) (lf 1080980471888609364) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341871) (lf 9127223304) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 6493992588950267789338) (lf 64328745918533) (lf 64328745918533)) (lf 3211569)))) (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 1135033563021803622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 9395658764) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497435301) (lf 8707745992987516633114) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477755949) (lf 8264843990133075312664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712329) (lf 16577429564) (lf 1712329) (lf 1712329)) (node (lf 16175177905) (lf 108864805060676) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537345171) (lf 107212585238552) (lf 10537345171) (lf 10537345171)) (node (lf 103916265447589) (lf 9371783744745506291740) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 7674584199774221926408) (lf 5839167571) (lf 5839167571)) (lf 8523833403)) (node (node (lf 4093878285) (lf 1026927929101942830) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 109959216431148) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846489042972) (lf 8707800028486463782924) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 810733704497758236) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 12013649934) (lf 1859779) (lf 1859779)) (node (lf 16175112361) (lf 8707655926492527198244) (lf 16175112361) (lf 16175112361))) (node (node (lf 85771571798148) (lf 3539321) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015240155279) (lf 8855247886883911794712) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 1112518863621029958) (lf 1925327) (lf 1925327)) (node (lf 679987) (lf 129757271130206) (lf 679987) (lf 679987))) (node (node (lf 954862087519273092) (lf 1135014318951071772) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515687) (lf 8412724189696705167388) (lf 1515687) (lf 1515687)) (node (lf 2007253) (lf 107761266884616) (lf 2007253) (lf 2007253)) (lf 8389500989)) (node (node (lf 17044242358287) (lf 900827140340645946) (lf 17044242358287) (lf 17044242358287)) (node (lf 95507501207548606221221916) (lf 8855337980866691924032) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862815) (lf 7674584203072756809742) (lf 140202833862815) (lf 140202833862815)) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 1080956279210246184) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 16577151002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925347) (lf 114360215797796) (lf 1925347) (lf 1925347))) (node (node (lf 96217938911367) (lf 107212853870620) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126824) (lf 9371657643955939688476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6375989319) (lf 14898937907) (lf 6375989319) (lf 6375989319)) (lf 8389599349)) (node (node (lf 3825410057) (lf 878297596123529256) (lf 3825410057) (lf 3825410057)) (node (lf 3825639449) (lf 864777994169057310) (lf 3825639449) (lf 3825639449)) (node (lf 14430150809) (lf 78074720927756) (lf 14430150809) (lf 14430150809)) (lf 17114816703)) (node (node (lf 999903581552459918) (lf 1135014321366990912) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401697948) (lf 806234502379896840) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843423) (lf 8191237152325639897102) (lf 1843423) (lf 1843423)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 1080973871396290632) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142137864) (lf 846773490995847216) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429788193594314358828) (lf 8191291214212866113584) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114910844559497) (lf 131954482741360) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564880016) (lf 85769960390684) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1513271052884099144) (lf 6051171642093026263048) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1135041811574325428)) (node (node (lf 102815008776339) (lf 107215269134380) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 8265096200508301541416) (lf 34638710399003) (lf 34638710399003)) (node (lf 745499) (lf 7231916387398939181068) (lf 745499) (lf 745499)) (lf 1144052859925168320)) (node (node (lf 1297089473536032792) (lf 1026938375871692886) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575583) (lf 1112467182681440268) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426148) (lf 7674584209669826576410) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1144046259834699888) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559225) (lf 693632411363393550) (lf 12953559225) (lf 12953559225)) (node (lf 1612353544697692198) (lf 8707755000186771390490) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 647235) (lf 1112503470323793988) (lf 647235) (lf 647235)) (node (lf 1974481) (lf 8707863109667572662340) (lf 1974481) (lf 1974481))) (node (node (lf 14295670931) (lf 107212853051420) (lf 14295670931) (lf 14295670931)) (node (lf 16443220149) (lf 8855337961075482624028) (lf 16443220149) (lf 16443220149)) (node (lf 14698602707) (lf 7231916385199915925512) (lf 14698602707) (lf 14698602707)) (lf 16980599003)) (node (node (lf 12684861581) (lf 878304193998700596) (lf 12684861581) (lf 12684861581)) (node (lf 33539064438813) (lf 1135023662652096556) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 129751768203276) (lf 69825498701911) (lf 69825498701911)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1008892088102420508) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 1112479278249050138) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131956832239784) (lf 8707709969688055742500) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 112160656171140) (lf 3391869) (lf 112160656171140) (lf 112160656171140)) (node (lf 1450033) (lf 1008889887468552216) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 16577511494) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2007267)) (node (node (lf 5838659603) (lf 878300893987373086) (lf 5838659603) (lf 5838659603)) (node (lf 1466535) (lf 9371954881531346681884) (lf 1466535) (lf 1466535)) (node (lf 12618104419007622332438) (lf 8707800026287440527368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067180221)) (node (node (lf 52231030431759) (lf 1035935129162006586) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714830349899516968988) (lf 9298167929425630068808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 7231916388498450808846) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 109960827043884) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023044231) (lf 1112496871106445348) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722712109) (lf 7231970450385677025328) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 927837190414786694) (lf 107214061830190) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783081) (lf 7822176177757792567324) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966989007) (lf 15838576691) (lf 14966989007) (lf 14966989007)) (lf 8389566565)) (node (node (lf 10268893321) (lf 900827139132686376) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 1080950779504066590) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 7305604284502109274124) (lf 15101239449) (lf 15101239449)) (lf 17114833121)) (node (node (lf 6509813789) (lf 1008916280780783688) (lf 6509813789) (lf 6509813789)) (node (lf 4362592315) (lf 882803942382665736) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8191246159524894654478) (lf 6913040483) (lf 6913040483)) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3408231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 1135023663994601556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1112503468981616688) (lf 14027399367) (lf 14027399367)) (node (lf 1135039063399416036) (lf 122057602613296) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936845489248256140) (lf 878287699444989976) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 434227) (lf 7822203199355556839452) (lf 434227) (lf 434227)) (node (lf 114912724066449) (lf 8190993954647226564616) (lf 114912724066449) (lf 114912724066449)) (lf 974935)) (node (node (lf 981886983818403986) (lf 125357412614188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819341499) (lf 9298167911833444024360) (lf 12819341499) (lf 12819341499)) (node (lf 14967070875) (lf 7231970430594467725324) (lf 14967070875) (lf 14967070875)) (lf 3195139)) (node (node (lf 15235063971) (lf 1144031966183538774) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 846775145632071692) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 7231916395095520575514) (lf 15369789605) (lf 15369789605)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 810731505474502680) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1597507) (lf 846754799298174990) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 114359544709146) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 3539315) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 8264898033328603856920) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 13153894451) (lf 876635) (lf 876635)) (node (lf 958563) (lf 8707800060372300988486) (lf 958563) (lf 958563))) (node (node (lf 12147957893) (lf 878307490923020316) (lf 12147957893) (lf 12147957893)) (node (lf 466983) (lf 8855392004271011168284) (lf 466983) (lf 466983)) (node (lf 1744981) (lf 7231970428395444469768) (lf 1744981) (lf 1744981)) (lf 17114816699)) (node (node (lf 2080595983) (lf 1008913530995081268) (lf 2080595983) (lf 2080595983)) (node (lf 35738221977629) (lf 1135032458745249836) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 7231817309306648477710) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 756691608480841758) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 1112496870435356698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131956697792680) (lf 8707745998485074772004) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 9961593097067773902854) (lf 3383707) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622121) (lf 6862900449926877265948) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 1062963869255565392) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 1035913684256079900) (lf 2023615) (lf 2023615)) (node (lf 14967038151) (lf 129751499767816) (lf 14967038151) (lf 14967038151)) (lf 139104664527037)) (node (node (lf 105014032031887) (lf 1144021520219095098) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665309) (lf 9298185957018279116896) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918370892693662) (lf 8707655914397899292686) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293467))) (node (node (node (lf 2617368583) (lf 3293533) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 131951059927084) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1112503468176310308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 7674728336952530599984) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 97316511015053) (lf 109964250185800) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607919) (lf 9371702679952213475356) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972559) (lf 5239505895649074839560) (lf 14966972559) (lf 14966972559)) (lf 7852564533)) (node (node (lf 12416393353) (lf 1080971124227833896) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 123159665344664) (lf 6493992581253686394892) (lf 123159665344664) (lf 123159665344664)) (lf 17114603713)) (node (node (lf 4362313753) (lf 1135017070347386952) (lf 4362313753) (lf 4362313753)) (node (lf 4228341807) (lf 936847137911209992) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 114358739402766) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359023))) (node (node (node (lf 9740205143286557491204) (lf 3359083) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15704899746) (lf 1135030261064368224) (lf 15704899746) (lf 15704899746)) (node (lf 13490512009) (lf 11811577904) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399366860) (lf 7674737350748855124028) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1812127763) (lf 878307490654584856) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 9297942725255005323292) (lf 1482931) (lf 1482931)) (node (lf 132506252353681) (lf 6493947543058389352456) (lf 132506252353681) (lf 132506252353681)) (lf 206716307161204)) (node (node (lf 4093878299) (lf 138551552344108) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 1080959575597105196) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107602973) (lf 8191237151226128269324) (lf 6107602973) (lf 6107602973)) (lf 3514795)) (node (node (lf 55528088969251) (lf 1135030264486920288) (lf 55528088969251) (lf 55528088969251)) (node (lf 1581121) (lf 891811141905858572) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 8707655920994969059354) (lf 16443613413) (lf 16443613413)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3195197) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1144039662764933220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575921) (lf 1112511163147206668) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 7305793443383040573466) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 3260781) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055082509) (lf 1144046256412147824) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 891816092325429308) (lf 1646789) (lf 1646789)) (node (lf 1657386792527724592) (lf 129754989428796) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1728659) (lf 1026927927625547800) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337380) (lf 8855274910680699322396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906933904) (lf 84671522357256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8389615723)) (node (node (lf 4093878285) (lf 900827139535339566) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1080969471201902636) (lf 1548349) (lf 1548349)) (node (lf 8389304349) (lf 8707754992490189996044) (lf 8389304349) (lf 8389304349)) (lf 3490055))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 711654512695427100) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 999897533097164814) (lf 1614019) (lf 1614019)) (node (lf 16175128745) (lf 7305703376888051138596) (lf 16175128745) (lf 16175128745))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 8855220865286147522584) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 1112503470458011718) (lf 1925325) (lf 1925325)) (node (lf 1007667) (lf 8707863116264642429008) (lf 1007667) (lf 1007667))) (node (node (lf 954862087519273106) (lf 1026927927893983260) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 93696104730989123072213014) (lf 963856090218020892) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1745107) (lf 7674728314962298044424) (lf 1745107) (lf 1745107)) (lf 68727732019261)) (node (node (lf 4228112399) (lf 1135014320561684532) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810925) (lf 1008901982096457774) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 6936714440123032567822) (lf 123710025195679) (lf 123710025195679)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 92368640770088) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687899719) (lf 1062947928685772826) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 108862657576996) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446957) (lf 8855148809891132719132) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 16577593424) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 107212987891742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1144000075715772444) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7674485122781442850828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563509310)) (node (node (lf 855771350710796430) (lf 1035935129564659776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472861) (lf 806222407751811080) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338129) (lf 103363622961166) (lf 6510338129) (lf 6510338129)) (lf 3244321))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 11879653541) (lf 1135012668878323776) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453641) (lf 12013830180) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429734148749317144620) (lf 8191246178216592326704) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 97316510998665) (lf 126456924602470) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912512144) (lf 1008892084880769052) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 62128917192777) (lf 8190984947447971807240) (lf 62128917192777) (lf 62128917192777)) (lf 16443547861)) (node (node (lf 85232590957988797898440714) (lf 107214463729708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 1080956277062205480) (lf 12416524441) (lf 12416524441)) (node (lf 778331) (lf 8707601870102859120652) (lf 778331) (lf 778331)) (lf 139654890127584)) (node (node (lf 1297089471254331416) (lf 116561319755860) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341855) (lf 12013600776) (lf 8523341855) (lf 8523341855)) (node (lf 59930162274341) (lf 6936714446720102334490) (lf 59930162274341) (lf 59930162274341)) (lf 3244337)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 1144040762276560998) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575613) (lf 12013633548) (lf 12953575613) (lf 12953575613)) (node (lf 134705543946405) (lf 107762474844186) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 6198817661073102192664) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 891820490371940420) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 8191291225207982391364) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147957907) (lf 1135014318682636312) (lf 12147957907) (lf 12147957907)) (node (lf 12685090997) (lf 8265006121918684200988) (lf 12685090997) (lf 12685090997)) (node (lf 14430150867) (lf 8191093033839028895752) (lf 14430150867) (lf 14430150867)) (lf 8255266875)) (node (node (lf 10537361549) (lf 1080971124630487086) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 1144024264971190316) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846086340636) (lf 114358605185036) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 864776900026302492) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9530433550) (lf 1613893) (lf 1613893)) (node (lf 15369576617) (lf 96768029491236) (lf 15369576617) (lf 15369576617))) (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745419407) (lf 837753101628162072) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 13288128563) (lf 1794243) (lf 1794243)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 1144021518205829148) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 8855446047466539712540) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 7674737322161552801800) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 34636696870927) (lf 954870335869190202) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714830349899919687708) (lf 8265096218100487585864) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202699612375) (lf 8191093037137563779086) (lf 140202699612375) (lf 140202699612375)) (lf 3408153))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (node (lf 31339370061833) (lf 92368641392680) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 792723697793630244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056427) (lf 8707863092075386617892) (lf 2056427) (lf 2056427))) (node (node (lf 113811198828687) (lf 107212988088350) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124835161333678124) (lf 756690502258327580) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5302181903) (lf 14899634270) (lf 5302181903) (lf 5302181903)) (lf 8121131109)) (node (node (lf 1261038683667218440) (lf 878300894658461736) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639541) (lf 963857187447603230) (lf 8120639541) (lf 8120639541)) (node (lf 15101255833) (lf 6493947545257412608012) (lf 15101255833) (lf 15101255833)) (lf 17114587327)) (node (node (lf 999903581552427150) (lf 1144021520621748288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135011022429913244) (lf 1112479277041090568) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15101321425) (lf 8707745986390446866446) (lf 15101321425) (lf 15101321425)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 1135017066924834888) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1112496871911751728) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639781) (lf 8707800048277673082928) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 792713258540826760) (lf 13087408248) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8855301943827497287824) (lf 1134992876326191132) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1513271053890756686) (lf 7231763262812585050120) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 991351)) (node (node (lf 120409073901723) (lf 109964249595948) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 9298113868637915480104) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087579) (lf 7674638245168773726220) (lf 6376087579) (lf 6376087579)) (lf 139654084690112)) (node (node (lf 1335331) (lf 1080981571400237142) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 806229005090111500) (lf 17114341567) (lf 17114341567)) (node (lf 13134604253569890156580) (lf 8191093043734633545754) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 138551552344184) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559217) (lf 738668407637180430) (lf 12953559217) (lf 12953559217)) (node (lf 13208400238163494748198) (lf 108861986488346) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7379454317793297612932) (lf 3391859) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 8855148807692109463576) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 999906881429028932) (lf 745551) (lf 745551)) (node (lf 1974449) (lf 122058944790596) (lf 1974449) (lf 1974449))) (node (node (lf 10537345157) (lf 878297595318222876) (lf 10537345157) (lf 10537345157)) (node (lf 16443154597) (lf 9298059818845317169180) (lf 16443154597) (lf 16443154597)) (node (lf 14430134419) (lf 7674638242969750470664) (lf 14430134419) (lf 14430134419)) (lf 16980598971)) (node (node (lf 103364630364300) (lf 878307492533633076) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570860077) (lf 1026943867054456876) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 6051225688587089690638) (lf 53332690001951) (lf 53332690001951)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1026906486611935260) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 792718200235491354) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080990369708572840) (lf 103365099356196) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1080947481506611224) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432133) (lf 1112511167710609488) (lf 14027432133) (lf 14027432133)) (lf 2007251)) (node (node (lf 5838725143) (lf 878304192522305566) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 1026906485001322524) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248573974) (lf 114358336749576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549869)) (node (node (lf 86441664369572064459407374) (lf 1080971125435793466) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187765) (lf 9298239987019668127816) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 7305703364793423233038) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3195229) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 116557896908844) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 891811143516471332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478821) (lf 8707709976285125509168) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837191354318991) (lf 107214464483380) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524493969) (lf 8264898035527627112476) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027448463) (lf 15839158380) (lf 14027448463) (lf 14027448463)) (lf 8389566549)) (node (node (lf 12416393353) (lf 1008913530189774888) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 86869472018462) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 7674539165976971395084) (lf 14295834777) (lf 14295834777)) (lf 17114833089)) (node (node (lf 4362330137) (lf 1026930679290298440) (lf 4362330137) (lf 4362330137)) (node (lf 4362592303) (lf 1112496869227397128) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 8707754993589701623822) (lf 7181475939) (lf 7181475939)) (lf 3424553))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 12550791331) (lf 1008923973939626070) (lf 12550791331) (lf 12550791331)) (node (lf 14027399367) (lf 999895880608145456) (lf 14027399367) (lf 14027399367)) (node (lf 1080994218402152652) (lf 129754184122416) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 936845489248256136) (lf 878288798956634136) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 483379) (lf 8264925057125391384604) (lf 483379) (lf 483379)) (node (lf 132505178579089) (lf 8707502788712033533960) (lf 132505178579089) (lf 132505178579089)) (lf 2089207)) (node (node (lf 981886983952621714) (lf 126456924258348) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559963) (lf 810743593928343596) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 7305757406889440149516) (lf 14698569883) (lf 14698569883)) (lf 3227907)) (node (node (lf 1368227) (lf 1026943873429831776) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 1112492471449255948) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 7305703371390492999706) (lf 130307497681093) (lf 130307497681093)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1026913085091496068) (lf 864774701003046936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 846775145766289422) (lf 565315) (lf 565315)) (node (lf 16175128805) (lf 122056126218266) (lf 16175128805) (lf 16175128805))) (node (node (lf 122891) (lf 3252619) (lf 122891) (lf 122891)) (node (lf 1360121175547961382) (lf 783709901133545496) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12175328519692063621130) (lf 13154803780) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 958547) (lf 114362497499206) (lf 958547) (lf 958547))) (node (node (lf 14295670937) (lf 900827138327379996) (lf 14295670937) (lf 14295670937)) (node (lf 516147) (lf 954848890963263516) (lf 516147) (lf 516147)) (node (lf 5704933445) (lf 7305757404690416893960) (lf 5704933445) (lf 5704933445)) (lf 16846119099)) (node (node (lf 4228112411) (lf 1026927929504596020) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311925) (lf 131949449314348) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 7305604285601620901902) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 86871082631198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 891811142845382682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 107763145932836) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688745) (lf 7084261378811794538524) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758931085) (lf 1112518864292118608) (lf 13758931085) (lf 13758931085)) (lf 2023603)) (node (node (lf 14429642899) (lf 963877533244899358) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 1080949680529866780) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 6051171644292049518604) (lf 14967038103) (lf 14967038103)) (lf 1139548161054703804)) (node (node (lf 122606218076303) (lf 900827140743299136) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 135800692301860) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 96766553096206) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326235))) (node (node (node (lf 4764852231) (lf 3342685) (lf 4764852231) (lf 4764852231)) (node (lf 11879653543) (lf 9664659500) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 999897534573559844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662957) (lf 8191237171017337569328) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 114908697059469) (lf 116561319952468) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030849681) (lf 783712100156801052) (lf 132503030849681) (lf 132503030849681)) (node (lf 999913480378695822) (lf 5682227753418909384712) (lf 999913480378695822) (lf 999913480378695822)) (lf 7852433461)) (node (node (lf 1269787) (lf 107213658980392) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8855446048566051340318) (lf 12416622761) (lf 12416622761)) (node (lf 117661972889752) (lf 6936714439023520940044) (lf 117661972889752) (lf 117661972889752)) (lf 16980517089)) (node (node (lf 6509797401) (lf 1144024269602144328) (lf 6509797401) (lf 6509797401)) (node (lf 4228341791) (lf 1112503466297262088) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8707863079980758712334) (lf 1876069) (lf 1876069)) (lf 3440943))) (node (node (node (lf 9740205152082650513412) (lf 3441003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15704998062) (lf 1144037460319125600) (lf 15704998062) (lf 15704998062)) (node (lf 13490512009) (lf 12013928496) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 8707755018878469062716) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 900827138058944536) (lf 5570256915) (lf 5570256915)) (node (lf 1532083) (lf 9371729701549977747484) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966728) (lf 6936669400828223897608) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1693419988264583224)) (node (node (lf 237595) (lf 139651063988268) (lf 237595) (lf 237595)) (node (lf 12819325083) (lf 95665565057068) (lf 12819325083) (lf 12819325083)) (node (lf 8389353501) (lf 8707745985290935238668) (lf 8389353501) (lf 8389353501)) (lf 3547567)) (node (node (lf 29140078370853) (lf 1035953271707844708) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356260913) (lf 1112497969007476748) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676933) (lf 96767358402586) (lf 15906676933) (lf 15906676933)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 88255274414894044227608610) (lf 1080990367493259366) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362543153) (lf 1062947927746248716) (lf 4362543153) (lf 4362543153)) (node (lf 134706081079493) (lf 7674728324857902694426) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 92919001391241) (lf 3309933) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416805) (lf 5829873772398985314328) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 1112497972228702268) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 8191246189211708604484) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 1035935126880305176) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 837755300651417628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8855446076609772716176) (lf 6936714436824497684488) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389615675)) (node (node (lf 237581) (lf 954870335063883822) (lf 237581) (lf 237581)) (node (lf 35738222026805) (lf 963880277192015916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1567320846489043028) (lf 108861046964236) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 756690508969213980) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 1112518859862933518) (lf 1630403) (lf 1630403)) (node (lf 15503794345) (lf 7674638258362913259556) (lf 15503794345) (lf 15503794345))) (node (node (lf 1206988891270258698) (lf 3473785) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702671) (lf 783709906099617816) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 999907980940656710) (lf 1695939) (lf 1695939)) (node (lf 811091) (lf 122059750096976) (lf 811091) (lf 811091))) (node (node (lf 954862087250788484) (lf 1035935127148740636) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515699) (lf 9298122869240100470812) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 8191237149027105013768) (lf 16443416773) (lf 16443416773)) (lf 8389566573)) (node (node (lf 6375596047) (lf 1144021519816441908) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810909) (lf 1080959576134516782) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 7231862345302922264590) (lf 140202833862871) (lf 140202833862871)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 31339370061861) (lf 900812294115098664) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768226848834) (lf 10335182874) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 8191291207615796346916) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 109964249595915) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446953) (lf 711654511084814364) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376005711) (lf 1062971569863491678) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 9372080982320913285148) (lf 4362543157) (lf 4362543157)) (node (lf 15101255893) (lf 8190993956846249820172) (lf 15101255893) (lf 15101255893)) (lf 14093884496544902398014)) (node (node (lf 999886538786652302) (lf 1080971125838446656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971869) (lf 806229004821676040) (lf 139100905971869) (lf 139100905971869)) (node (lf 794705) (lf 7305793436785970806798) (lf 794705) (lf 794705)) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3342687) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 963880281084444744) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 11006828580) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314407980) (lf 8707755012281399296048) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697043081) (lf 131951059927051) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564880040) (lf 1026906483658686492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12396716473473078771784) (lf 76974940848136) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443547829)) (node (node (lf 85232590957989897410068490) (lf 107214866432044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864792845361676440) (lf 8855220874082240544808) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 745555) (lf 90169349013516) (lf 745555) (lf 745555)) (lf 139654890127552)) (node (node (lf 1297089473536049180) (lf 1135023667417153620) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575611) (lf 9127780360) (lf 12953575611) (lf 12953575611)) (node (lf 64328208785445) (lf 7231862351899992031258) (lf 64328208785445) (lf 64328208785445)) (lf 3260721)))) (node (node (node (node (lf 286727) (lf 3375425) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 131954482544752) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575601) (lf 9396215820) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 7674737332057157451802) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 6641539518842936737816) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 1112497972765573188) (lf 14027399305) (lf 14027399305)) (node (lf 16175177905) (lf 8707800059272789360708) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147990675) (lf 1144021517937393688) (lf 12147990675) (lf 12147990675)) (node (lf 12416622757) (lf 7822320292945868685340) (lf 12416622757) (lf 12416622757)) (node (lf 14698586323) (lf 8707601867903835865096) (lf 14698586323) (lf 14698586323)) (lf 17114833147)) (node (node (lf 12684861595) (lf 107214061633582) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504365) (lf 1008922871206674476) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846488993820) (lf 8707863078881247084556) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3293449))) (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766215) (lf 900805697045331996) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 16577052686) (lf 55531042054213) (lf 55531042054213)) (node (lf 16174882985) (lf 7231970443788607258660) (lf 16174882985) (lf 16174882985))) (node (node (lf 112159850864772) (lf 3219847) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819226767) (lf 8265006119719660945432) (lf 12819226767) (lf 12819226767)) (node (lf 1925315) (lf 13289021510) (lf 1925315) (lf 1925315)) (lf 2023669)) (node (node (lf 2080579607) (lf 878294296917508126) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1008892086491807772) (lf 2023609) (lf 2023609)) (node (lf 52232641470535) (lf 8707754990291166740488) (lf 52232641470535) (lf 52232641470535)) (lf 16980599021)) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 9298113886230101524552) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 8707601871202370748430) (lf 140202699612319) (lf 140202699612319)) (lf 3424537))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 98965710602284) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768159698950) (lf 846775147242684452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 122056797306916) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 107213659177000) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11216124835161333678120) (lf 6862945485923151052828) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6375989263) (lf 14899142750) (lf 6375989263) (lf 6375989263)) (lf 8121131093)) (node (node (lf 10268893321) (lf 878304193193394216) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 1008893184392396830) (lf 4362543145) (lf 4362543145)) (node (lf 14430052505) (lf 6936669403027247153164) (lf 14430052505) (lf 14430052505)) (lf 1148555360443547838)) (node (node (lf 2080612377) (lf 954873085252239432) (lf 2080612377) (lf 2080612377)) (node (lf 1135012671898681500) (lf 792708304630841352) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1843409) (lf 107761669537806) (lf 1843409) (lf 1843409)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (node (lf 11879653513) (lf 1008922874427998292) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 1112497971423395888) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590605) (lf 114361021104176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 138551552508028) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080969475564830864) (lf 1144000075715149852) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1513271053890756680) (lf 7305550239107557474312) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1040503)) (node (node (lf 837756402579759250) (lf 116561319460908) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 8412724196293774934056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 8707655913298387664908) (lf 14967070931) (lf 14967070931)) (lf 138554573062336)) (node (node (lf 11208532131) (lf 117660831383638) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 806234502648332300) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 8707601877799440515098) (lf 15906676963) (lf 15906676963)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 125905424130181) (lf 139651063988344) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953526449) (lf 738668412200583182) (lf 12953526449) (lf 12953526449)) (node (lf 15504007367) (lf 8191291202118238208026) (lf 15504007367) (lf 15504007367))) (node (node (lf 7379454317793767399558) (lf 3424627) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 711652312061558808) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 1062957276212330564) (lf 876623) (lf 876623)) (node (lf 16174948529) (lf 129755526299716) (lf 16174948529) (lf 16174948529))) (node (node (lf 12147990681) (lf 878300893853155356) (lf 12147990681) (lf 12147990681)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 8707655911099364409352) (lf 14698569875) (lf 14698569875)) (lf 17114816747)) (node (node (lf 1302559) (lf 900827139937992756) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 1080987063388209196) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 6493947546356924235790) (lf 69825498701855) (lf 69825498701855)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 1080949682140479516) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 792718204798894106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 126459139653800) (lf 7305793448880598712356) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 6198817663272125448220) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 1062963868517138483) (lf 15906513101) (lf 15906513101)) (lf 2007219)) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 14967038163) (lf 8707863076682223829000) (lf 14967038163) (lf 14967038163)) (lf 16980549821)) (node (node (lf 87421577519247) (lf 107214866939962) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187741) (lf 8412724220483030745172) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 7674638246268285353998) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3244381) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218129416) (lf 123154966773804) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7896134315035445444742) (lf 936838887815667748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930565189677) (lf 103365904662576) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 927837191354310790) (lf 107214867136570) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849705) (lf 756690507358601244) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972615) (lf 15838666860) (lf 14966972615) (lf 14966972615)) (lf 8389566517)) (node (node (lf 1253513) (lf 1026927928699289640) (lf 1253513) (lf 1253513)) (node (lf 8120639529) (lf 1134993975837818910) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 8707556834106585333772) (lf 15101141145) (lf 15101141145)) (lf 17114734817)) (node (node (lf 6509813785) (lf 1080973874818842696) (lf 6509813785) (lf 6509813785)) (node (lf 4362592287) (lf 891811141637423112) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 108861181181966) (lf 15504023779) (lf 15504023779)) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115107) (lf 1080987065535823968) (lf 15772115107) (lf 15772115107)) (node (lf 114912455614601) (lf 999895882286219312) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399416012) (lf 7305793462074738245692) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 936845489248239752) (lf 107212584615960) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 417827) (lf 8855220867485170778140) (lf 417827) (lf 417827)) (node (lf 123709085524113) (lf 78074452492296) (lf 123709085524113) (lf 123709085524113)) (lf 2023655)) (node (node (lf 1286173) (lf 131954482479148) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 864786790262095916) (lf 12685107355) (lf 12685107355)) (node (lf 16846119067) (lf 103363488743436) (lf 16846119067) (lf 16846119067)) (lf 3252619)) (node (node (lf 1859747) (lf 1080987068958376032) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 882803942651101196) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 7674638252865355120666) (lf 130307497681061) (lf 130307497681061)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1080947483117223960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1112492471583473678) (lf 581699) (lf 581699)) (node (lf 15504023753) (lf 129752707727386) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 11142112670088899641358) (lf 864774695634173976) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695949) (lf 13154312260) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 8707863110767084290118) (lf 958515) (lf 958515))) (node (node (lf 14295670941) (lf 954870333855924252) (lf 14295670941) (lf 14295670941)) (node (lf 417831) (lf 9298113862040845713436) (lf 417831) (lf 417831)) (node (lf 7852433477) (lf 8191201120230085984264) (lf 7852433477) (lf 7852433477)) (lf 9372081034554964132026)) (node (node (lf 6375596059) (lf 1035935128759353396) (lf 6375596059) (lf 6375596059)) (node (lf 35738221912093) (lf 8264952088618760306734) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186910) (lf 7674539167076483022862) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 864777999537930270) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 936833390257528858) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 7674737337554715590692) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446959) (lf 7822131141761518780444) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 13959299123) (lf 15906480269) (lf 15906480269)) (lf 2056419)) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 9298239962830412316700) (lf 2023591) (lf 2023591)) (node (lf 14430036119) (lf 6493893502061884063756) (lf 14430036119) (lf 14430036119)) (lf 2089087)) (node (node (lf 122608365592731) (lf 954870336271843392) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 2023475) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 7231970431693979353102) (lf 1843297) (lf 1843297)) (lf 3440927))) (node (node (node (lf 79187223900077411688054791) (lf 3162463) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11342766217) (lf 138548129792044) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 1062947929356861476) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 8707746005082144538672) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015049) (lf 117660831580246) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 810733698323677212) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 6493884492663606050824) (lf 1712209) (lf 1712209)) (lf 16980549861)) (node (node (lf 85231410240267290920763402) (lf 1135014319756378152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 1008893186003435550) (lf 12416622745) (lf 12416622745)) (node (lf 123159665246360) (lf 7231862344203410636812) (lf 123159665246360) (lf 123159665246360)) (lf 16980517057)) (node (node (lf 6510092317) (lf 1008922877850550356) (lf 6510092317) (lf 6510092317)) (node (lf 8523341883) (lf 999897532694511624) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 122055320911886) (lf 59930162520133) (lf 59930162520133)) (lf 3457327))) (node (node (node (lf 9740205152083657170950) (lf 3178861) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15704998050) (lf 1080989264559079524) (lf 15704998050) (lf 15704998050)) (node (lf 14027399365) (lf 16577331248) (lf 14027399365) (lf 14027399365)) (node (lf 62129722499121) (lf 108864268189756) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10109185075051814371347) (lf 954870333587488792) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 7231817306008113594376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 206716307161144)) (node (node (lf 33537051025421) (lf 878300895061114926) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 1080962874132037676) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389402709) (lf 107761535320076) (lf 8389402709) (lf 8389402709)) (lf 3358983)) (node (node (lf 55528357437477) (lf 1080989267981631588) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592305) (lf 936847138179645452) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 7231970438291049119770) (lf 15906676901) (lf 15906676901)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 126456924405862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 1112518859728715788) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 134706081079461) (lf 8191237158922709663770) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110511187435657) (lf 3342701) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350157) (lf 7084252369413516525592) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 12616958003) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 8707755023276515573828) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 9297996768450533867548) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (lf 8523833451)) (node (node (lf 499741) (lf 963877534318641198) (lf 499741) (lf 499741)) (node (lf 35738222026797) (lf 1080973869248479276) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567305452923551772) (lf 8191291194421656813580) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 85771571003420) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 9529876494) (lf 1728707) (lf 1728707)) (node (lf 16175112393) (lf 8191147092427720228900) (lf 16175112393) (lf 16175112393))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 1062958375723958342) (lf 1794255) (lf 1794255)) (node (lf 811059) (lf 129756331606096) (lf 811059) (lf 811059))) (node (node (lf 954862087519223940) (lf 107212853674012) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564857) (lf 9371909845535072895004) (lf 1564857) (lf 1564857)) (node (lf 1745093) (lf 8707745983091911983112) (lf 1745093) (lf 1745093)) (lf 8389566525)) (node (node (lf 6375858207) (lf 878307492936286266) (lf 6375858207) (lf 6375858207)) (node (lf 68723570745373) (lf 8412580087702768582708) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 7305649321597894688782) (lf 123710025162911) (lf 123710025162911)) (lf 3391763))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1008898685172187176) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 12013748250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941739) (lf 8707800041680603316260) (lf 1941739) (lf 1941739))) (node (node (lf 113811198713999) (lf 107212585435160) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215908654132681343016) (lf 9297870667660967264284) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465167) (lf 1112518865231642718) (lf 5436465167) (lf 5436465167)) (lf 2007157)) (node (node (lf 1677910025) (lf 107213658357800) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 8264898036627138740254) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 8707502790911056789516) (lf 14430150857) (lf 14430150857)) (lf 17114816735)) (node (node (lf 999903581552459926) (lf 107215269593152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1135012671898730676) (lf 738665109102297096) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321425) (lf 7674728318260832927758) (lf 15101321425) (lf 15101321425)) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 12416524453) (lf 1008916277358231624) (lf 12416524453) (lf 12416524453)) (node (lf 1477220814650114056) (lf 16577232932) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13429788191944845590572) (lf 108863462883376) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114910844559501) (lf 131951059927107) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080961229026295952) (lf 1080949679992438812) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1513262256791076936) (lf 5682236760618164142088) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443416757)) (node (node (lf 102815008792731) (lf 105557613084716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 8264952085320225423400) (lf 1531963) (lf 1531963)) (node (lf 1007707) (lf 6936768482219049484300) (lf 1007707) (lf 1007707)) (lf 139654889996480)) (node (node (lf 1297089473536049176) (lf 1144030866671910996) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575599) (lf 16577003528) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426180) (lf 7305649328194964455450) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309873)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 1135039060579942512) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 16577036300) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 8191246166121964421146) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 7084261376612771282968) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646729) (lf 936856486645727300) (lf 1646729) (lf 1646729)) (node (lf 132507057660081) (lf 114362363281476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295474323) (lf 878294296783290396) (lf 14295474323) (lf 14295474323)) (node (lf 12685058213) (lf 8265042150715703230492) (lf 12685058213) (lf 12685058213)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (lf 16980599019)) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1080980466318344236) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 122055186694156) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 954848892573876252) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910847266882) (lf 806234503587856410) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131956832239816) (lf 7305757420083579682852) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 112160656195725) (lf 3375485) (lf 112160656195725) (lf 112160656195725)) (node (lf 855780697969049742) (lf 8855446045267516456984) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 13288529990) (lf 1925339) (lf 1925339)) (lf 2056437)) (node (node (lf 5838675991) (lf 107212987269150) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 108860778528776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598973)) (node (node (lf 52228882882575) (lf 1026927929907249210) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714816837451367415836) (lf 8855446071655795523656) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699579551) (lf 90169483231246) (lf 140202699579551) (lf 140202699579551)) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 105562780467244) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 127008023060679) (lf 882803944261713956) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930667) (lf 129753378816036) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764486) (lf 13087408172) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11216124835161333661736) (lf 7379454319987958022172) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448519) (lf 16577708126) (lf 14027448519) (lf 14027448519)) (lf 8121131061)) (node (node (lf 1253527) (lf 878307491728326696) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 1026907583170314270) (lf 4362543129) (lf 4362543129)) (node (lf 15101239497) (lf 7231817308207136849932) (lf 15101239497) (lf 15101239497)) (lf 17114833137)) (node (node (lf 4362330141) (lf 963880284506996808) (lf 4362330141) (lf 4362330141)) (node (lf 1564735) (lf 846775145363636232) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7674737325460087685134) (lf 1859683) (lf 1859683)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 1026937272937513044) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 936845484885434416) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167116) (lf 8707863098672456384560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638247921714299016) (lf 139651064135806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 6862972507520915324956) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 7674485120582419595272) (lf 132505178595473) (lf 132505178595473)) (lf 974951)) (node (node (lf 981871590655615122) (lf 123158389325868) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751532957909018) (lf 1008898683561574440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 96766418878476) (lf 16846151899) (lf 16846151899)) (lf 3162371)) (node (node (lf 1351843) (lf 1135024766928781398) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 1112479277309526028) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 90170288537626) (lf 15369789637) (lf 15369789637)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 756688309945958424) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 792711603165724686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 8707800036183045177370) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399556) (lf 3473779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 756688303235072024) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 1112518863486812228) (lf 647179) (lf 647179)) (node (lf 1007733) (lf 8191291226307494019142) (lf 1007733) (lf 1007733))) (node (node (lf 14295474329) (lf 878304192388087836) (lf 14295474329) (lf 14295474329)) (node (lf 466995) (lf 8412670146501176623132) (lf 466995) (lf 466995)) (node (lf 8043744303020015894674) (lf 96766150443016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816731)) (node (node (lf 2080595991) (lf 954870335466537012) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977645) (lf 1135030259721961516) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 6936669404126758780942) (lf 69825364418591) (lf 69825364418591)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1134992877669023772) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 882803943590625306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131956832010408) (lf 8191237164420267802660) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688749) (lf 711654505984540700) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432077) (lf 1062963873282097232) (lf 14027432077) (lf 14027432077)) (lf 2056439)) (node (node (lf 14429659287) (lf 900827138461597726) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 9371972895929856196636) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 122054918258696) (lf 14430134471) (lf 14430134471)) (lf 16980484285)) (node (node (lf 122606218076311) (lf 1135014320964337722) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472891) (lf 9298185950421209350228) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 8191147080333092323342) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277083))) (node (node (node (lf 1543626759) (lf 3277149) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824421) (lf 125353990062124) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 936847139790258212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478765) (lf 7305793455477668479024) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 107215269789760) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 9297915703657241051164) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893165199) (lf 16577822828) (lf 13893165199) (lf 13893165199)) (lf 7852564565)) (node (node (lf 1515673) (lf 1035935127954047016) (lf 1515673) (lf 1515673)) (node (lf 8120639513) (lf 8264952079822667284510) (lf 8120639513) (lf 8120639513)) (node (lf 123159665344712) (lf 84671790792716) (lf 123159665344712) (lf 123159665344712)) (lf 17114734785)) (node (node (lf 6510092319) (lf 109964249989192) (lf 6510092319) (lf 6510092319)) (node (lf 8523358271) (lf 1112497968739041288) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 8707800029585975410702) (lf 15504007331) (lf 15504007331)) (lf 3522857))) (node (node (node (lf 9740061028098481635332) (lf 3506535) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12483674274) (lf 123154966970464) (lf 12483674274) (lf 12483674274)) (node (lf 1646791) (lf 1062947930162167856) (lf 1646791) (lf 1646791)) (node (lf 1135037413930598604) (lf 107764756545596) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 878300893584719896) (lf 1204243) (lf 1204243)) (node (lf 417811) (lf 783712105122873372) (lf 417811) (lf 417811)) (node (lf 132505178546321) (lf 6051225685288554807304) (lf 132505178546321) (lf 132505178546321)) (lf 2023639)) (node (node (lf 1946378253) (lf 13087211564) (lf 1946378253) (lf 1946378253)) (node (lf 16845873339) (lf 1008901980485435436) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967331868826) (lf 7305793435686459179020) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326211)) (node (node (lf 1351717) (lf 123158389522528) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1112496869495832588) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 8191147086930162090010) (lf 125909316706469) (lf 125909316706469)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 83572548370456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 882803942785318926) (lf 680003) (lf 680003)) (node (lf 15504023721) (lf 6936768495413189017636) (lf 15504023721) (lf 15504023721))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1360121175480778766) (lf 1080947480969183256) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1679555) (lf 16577495108) (lf 1679555) (lf 1679555)) (node (lf 1007715) (lf 122059079008326) (lf 1007715) (lf 1007715))) (node (node (lf 810733705035399300) (lf 963877533110681628) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 417815) (lf 9371900838335818137628) (lf 417815) (lf 417815)) (node (lf 1531287650685304900) (lf 103363220307976) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2072701)) (node (node (lf 2080563215) (lf 1080971125033140276) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311917) (lf 8855247898978539700270) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664121374) (lf 84671925010446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211535))) (node (node (node (lf 1122437) (lf 3342673) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 1080950781652107294) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 1112503467505221658) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 8191246171619522560036) (lf 8255283307) (lf 8255283307))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 7895918118056491204636) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062963875027648652) (lf 13960110160) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056403)) (node (node (lf 14429708439) (lf 1026927928028200990) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 9372026939125384740892) (lf 2023575) (lf 2023575)) (node (lf 122609976631495) (lf 7231763265011608305676) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884832141406)) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138589) (lf 806221308240166920) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338129) (lf 7305757407988951777294) (lf 6510338129) (lf 6510338129)) (lf 3178785))) (node (node (node (lf 9597689991) (lf 3211615) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222821) (lf 1008905282241953844) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453701) (lf 1112518861339328548) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429613) (lf 107763951239216) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114908697059465) (lf 123158389719136) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030800529) (lf 837755296490553372) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434569) (lf 7231754255613330292744) (lf 62127843434569) (lf 62127843434569)) (lf 16980549845)) (node (node (lf 85232590831888008332066826) (lf 1144021519011135528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 783718697226567720) (lf 12953526441) (lf 12953526441)) (node (lf 123159531028632) (lf 7305649320498383061004) (lf 123159531028632) (lf 123159531028632)) (lf 16980385985)) (node (node (lf 6510092313) (lf 1035944475614822484) (lf 6510092313) (lf 6510092313)) (node (lf 4228243487) (lf 1062947927477813256) (lf 4228243487) (lf 4228243487)) (node (lf 55531981545509) (lf 129751902421006) (lf 55531981545509) (lf 55531981545509)) (lf 3178801))) (node (node (node (lf 9740205152083657170948) (lf 3195245) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128655344124066) (lf 1135032460087623780) (lf 128655344124066) (lf 128655344124066)) (node (lf 14027399365) (lf 882808893070671932) (lf 14027399365) (lf 14027399365)) (node (lf 202317723697200) (lf 114361826410556) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 1237139) (lf 963877532842246168) (lf 1237139) (lf 1237139)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 8855378520966094717072) (lf 8191047997842755108872) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056315)) (node (node (lf 1946378253) (lf 878304193596047406) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 900822184887795756) (lf 16845856923) (lf 16845856923)) (node (lf 6510256157) (lf 7674737324360576057356) (lf 6510256157) (lf 6510256157)) (lf 3383707)) (node (node (lf 55528894308389) (lf 125357412778084) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 1112503466565697548) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 7305757414586021543962) (lf 16443547845) (lf 16443547845)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p37144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa247208e9901b63c227efcfc31fa53f762b881729fa7130424a8d730cca3a6406d80cf1f0700647624d7390fe220c45688890fc2201416583ad052a0d9c06a802304ed354634885cb0a01206e40d8d51030a35ca6a8cd5103763f4a6a8c1751f663f4a40dc497092a206c73d8d7305163e0a40dcfc3092e12542498fb90806206c0ca81bb1fbe35fc6a88d830cca21f443f8883115622b444487b10f821f84402815f03c20b2c16783b101ee0a541808fdd1fc233827eec145048e3f746af4fdf9f72100c7e18497092a124c05287990f221e4c43188ab115a22143f388070f621f0433282cb059e0ec40f08e991c220a54180815f01ee3f7c6968fe180be037c2824fdf828a091c7208fdd8096064c08f481b9f72206a7edc88910093ee614482871b05206e2608497092a3edc45687e108060b2c14a80d500be206c6708f831a59206e2608fb7115a1f84165829501aa0094011801900420b3c11e84950922091c7dc8bf917f6360c6af86651102220c44d8889103620141d883ad06020d9c10e85db0be21804301827f1aee12bc3258035086a3f6c3624fb99f6e22b43f082cf048e1304165829501aa00940118019004208f424b84911f7200c40528ca9194e39043cc879b10c6202c403882107620eb41808367043a09fc2ed85f10c02180c257864b0d8a3a1c21a8fdb8a3214d428b4fd990161e6a7dac4971f693f5e0f28fd591121f127e9c18302f235427e8c8ad10a53f0e7e18e7c9f9f21cc45188bc9f9b3a847dc8d849f97131474f4fc39f8612542498ea10cca17140c38fc991063bbc2c44fc7861a08627e2c0d301aa017c07a4fb7892a21fc3328fb69f8739f47e0c2891d413efe02f80d7019d3ef60c385889f77108c25d80490c0610ea7dcc0311ef53ede6c184970f263ed60c180a49f6704047d8c57102dd3ebe01880a29f5b119412384ed059e3eae7bb883c9ef712547bd4fa98dee1bcc2dd4fa7894212747d2c6f70de616c27d1c4a3055607cc13c4fa19f3a3e841438e729f433e747414f9f893e127423c8f029f3b0a2c1498e549f3707bc0164f9981421e443c988ab115a1ec43c3815f1f2f002c03d4f95806201ea7c9c121077e04927c8c4c31d111ede44487b69f1f010c04947358e5e1cd43624f8d80ca11bc22b4f8b83de086a7bdcf7b01453e2629381209f0f162c2ed851908793e16394829303123e0e3328ec701493e067b588589eff127c7bec2ff05fa00b27bdcec70cc93de612382029eef218c3f34f75898a3a4a7b9c22b01a93d1e01c8f469ee312f40584f6f84de054c0494eab844a3aaa7b6c5c509d93dae43188849ed312ec05845b9809e10f22dac5b9094e16d27b3c043090a10f27b2c7010e831bb43a0479d8f3a22ac3c24f638d221402419c83309353d8640c88369ebf00e405184e71ebb1e6c405883e9e6f226c3c448b79e6e22da7adc8ad10fd1fbe3f783049eb305ec1b6c2f306d93d5e195832703853d5604280ea9ea720347a8c8b9116d3d3e2b581ad02bd3d367a280a29e971e7c40cc8ad10313d2676487909e8f02842188f458f36202c4104f43904e226c3d04f418dde3aaa79fc155011d1fe645c87f89e7b17b436241c983920c1279dc48909f53ce629c85b29e5b1bac1a58f2c908b1bac36681130df63cdc4224ed386463b4c3e8430585e20c12421c8b310853cce799814a9e6f22e444e42539e62094a3eac8910fa93cd640888a191462282799c779114d3cc63ea889111493cbe1aa86eb05e21b3c0fd8f2d8df60c0c0e4c7eb113d07160e2833703913cae0f18793102722b43e0477b8ef6204a3d6c8a30f593ca64258875912221d2793cf170f511eae3f587aa8fdf203c3f5c8b30fd51dfe3bf87ef06451f4e45187d290df22e4437488f9122223a792c6c106811ebe22f8bd48ef31de43d74f2385f61bcc38c86c4862b0be418a4f2182aa024a78fc3d91e3b1c141b5c2f306d53c6e24780929e3321bc45c87d09e2f22e44224f158c8e3c4e0f782789e2307b411d4f0f8dbe1cea786c10102dd3c2e02480aa9e13011c7624f07808a02aa782c415081a0d02781c53908a93c0625e8eff808e02b277ec8811df7226c40d45338de214ca75dc0491d751f6e3ed88a30fe5115e21284568fbb012425d80ac853b1bb41f08743053a22fc44887dc9df300dc14180a305923bde3c988ad0fc13bd606780d10122023c09f83f31de70d8c75f477581461e543ba881b08653bc63cb8eef9112215a776c41b0bc610ca775c41b0bc600ec2194ee98c8e12c2773c1f50d893b9640f87cf90c61f3a771c56d0d893b8626984fe9d8700dc76180a38132028a76fc6870ce53b7601d824708c23b6e02a807a8177026c05d4ed9854a034276bc023003a09b404848478a5e1aac4238ed59166224a411c8ab10453b4e45c87ee9da3016c05d4ecf84d20242766c7911d9722ac3ce4ec991561ec2763c88510c61e62762c4b701593b0e10387950f9b226c3e6450589a60342281c503093a1412760c3d105e60e1c1b541138a1214ba084c109022600b275fc6f5045e0d0275ec3f10e320e0210ac20f042a00b275dc4bb08753ae63798eb7846e18625d3c34b06a22e9a75ac543026e157a759c5d10bd13ac61a282f104020e5c1814eaf84d6096c1a04ead868a0e142034eab8ba218425d2c2c3056a2e9237cc6eb0df1) (ReplayFast.packedGroup 6 0x35d2278c07f016a13242788e809f0b1e1c6a8c8ad0f2513c665a8d5100fe32d427880b49e77171c27d47db8846013c21d44f1898212547418d7505161f6c3cc879b10c6202c44288210cca172c7fe84b31cee00e434884f108ba118428180df1a3d3af617d8ebc9a8b215c444881c99ab008406748838e5219923d8c0311f310a7e156834080ff32d405a84cb0992130424a829f00fe376c3948289030e199440288850b7a218c3cc87db0f62351203fccb500fe02d4264829f11052ebe02f803f0119220e24b84951d523e146c7487f85f60fbc1c0429f830e0a7a43ec60f0895201624a84930e523f223f0c2fb07010a7e65a80b50fc2132c14f84b70982172c7fe47b1896e3ff214fc1950f6233446ef8d9119aa06ec14f47b1832a125c24a87b103763e146a447b188060a2424b84950926064c394866510fa21fc4418885115622b444488630f621f0440288570f320ec42c587db060214646ab815f01ee3ed4091429f853e38723f0ccb5016a132c260849509261f8425b8d511bbe0a2439486651106222442b85890b7a3ff23f3c40305951f8605a84cb092e12543f08d491f0a377a3f0ccb5016a130424b8ff70fc2364469c8403050e02943cc88630fce201c16582cf052a08f412380d51c9e006401180691e76172c5d74f3b99ae0ec41809010975f13043488fff1d2a11845d78f3a8fc332d4394828909823fdc24a8665201e21fc4418c0f19ca22b444484030fc2201416582cf07620a5411e8247060203546b28019004601a4808c6910912087431b85f10c31403e24a8665110a218c3cc87daa01b192c3624d7383de09f2439c8a310e5142e28586c4996b02d465a8d729f933f243324d73898639fa449c8930d5532d605a84c9098632d47524cb9892e124c65c4cb5816a32d42618ea6996b32d405a84cb098635cc6ec500b808a062c08081269ae7061c6b981bb032a100c14484c3092e12542498e190e52199443e887f110622ac45688890f621f04402885702be0ec42c5804501ee0c0428c81251f6b05140f04d738996130c0c38dd90982100c14484950e5235ca6a1c023043532d605a84c90986125c24a8cb51b0e3e147514cb5816a132c2618497092a32d46a18f851bad32d605a84c30996100c15884c1196a02d42618fb4a0131d845734fb5892e12547c28d8a99730eb40b088019d92200265accb5197236241438fb50f32218c3f382cb052a3f140ca81bb053e385a3edc49701490a7e0bc8403092e124c1438fb50f321e443c98863115622b43f387b10f820b2c167815f02c2078411183d901f20d4c19187db053d401e2618fb51b154016444878a975f00e40518f4509e101fe2e6807e89e31244218857d14ea13c45d750038b0e3ece7e888369ec706ec7d940b5816a39f203fc4b709823d8a03ec07f000201f205acea10e5202d2800c4890a053ffe34884b308fa13ea7fec6911e753fee3cb8fd503d12e0654e8b8103aa2d227b1c0db1ec5212645188489ff307bc10e4ff58c963fd27fbc05f01be033a7fac6490d893fce02f80d701a13fc602f803d01ae02427f7c83f0f8f202c3e34fed880607927f5c359082d3f862118043090a10ea7efcfcb1d3502d605a8e7c9f9b05140904fc383ea09fa7e0c36704f53ede35886bd0e7502d60c380b49f07011c058478988521b1205acfc1092a3edc7c18fe11f861e247e6829508063f7c05a8e9b096e13043e081e50b7a13f42468fc31f063f842018e9b0fc20b3c7848d2f048e390a7efc4c1092a124c6e78dd31fbe12dc33288831112215c24684fd0b7a16227f0cf831f86125474d80e51f9a0a547db8403092a1f841678ea10cca220c4448805075a0d9c69782471fa6390a7efc4951ba633b4332887f110622b444487e1100a0b3c1d6824706ce369c7e9c1ef04ed3f3620184951f993ee60c58101023d3e0e7c181831b093e0e7dc8497092a3a84332888510c61e640528d84900722b44014e7986c2105a40dc30d02491e2673e81871f86206c7f08789092a100c7e981951fbe39e47db8f829fd3006c0b84f83896e036c3e087e103ca0b2c14a8505003202ac2e0818b1c1d39e640d8fc31fa606547f084951f0639e27efc4031fc2125474b8e990cca21fc45687c10b8207927e9c4031f86206c7f08fd29f9b0b2c3f08fb7915a21fc73c4d739ae6199240dce7d030e3ee43c484950806206c0ca8e79080621fc45687c103ca125c44288630f3202942e08d8090373ee426084951f6e22b43f082cb052a035402f881b1cf31994750481b892e22144318799014a3f3467047899f86206c3c481751fbe39e406d8fe3896e3c1a7efc1870f131e2440d8fc31cf2354625b80db098235423c4c81b1f86130424a8fe11fbe06540dd84030f123844706866501b612dc43f88ad0f823f8c0f2478988063f0c7f084951f06199474c80db096e3c2472087891a5a1f8e01e8ec48f13130424b84930066091c16787e10fc61f94456889b11121ecc3c487c502be079400585bd00f6117427e4f838806130424b849310fa21fc44188ab115a22243d887c10fc2201442b815f03c20b2c16783b101ee051414a823d06023e0c1238fe901a2006409285190b153fa606b80db1a553e0e2608fe901b63e0c0684fe99c7a3f9e0238fe583de08627f1c5bd1ec53f7e7e1881b1fc2100c7ef4fe18502)) (q (ReplayFast.packedGroup 6 0x184637786108863106c2184435883610d2217c41b085d10ce20d843286df0bcc1b7452f8de214ba089c6f102251bae37586fc8df71bac37d45318de214c23a1c6ed0e851cfe376873e8e8b1bb43a2444d883a11320b2c09d02c9057604e815c82c702740b14161813a0582222c41d0889112e20e844a88931074224415f813a057a05ec09b01790c0e1788302860f0bc418340b7813602da05cc09b0171111e20e844690cf0f4475640a181320282052c0990149029e04c80a68f37202c3cd481580ca3e7a405c4c31f951ffe40a87fe8faf20543eb47f591461fd23c1c8a30f051e0645187808eef202c3bb4809901620223ddc80b0f751e9640587a4893722b424d4017915a005a3e5c8ad0f951dc64338770909b219c426482d90ce20b2435c89110d920ae448882a90c722cc44940fd916603f242ec8b3116120c6459886a8ff722cc3fd46419172190202ec8b900b91f6645c87d8900f218c403477391361dca413c89b104d1e9e45587a68edf22ac3b7482f91562172355c8990d551fd644a86aa8fe7225c355464190f219023f8c87b0c81126e418849a8f4f20bc24d43238fea0c8a3c1c7f306451df63f8832281fb1e9c07e405d8efa01723c0c78100b91dc63c1805c802f1dc400b47778eee005a3b9c773002d1dbe3b780169da3132c04d8ed0a00f010c21d4f6788463d9a802c3e11ec916e621185b888b7109422d4453884a114a3a6c6f30e99145e21385168873108c21c4eb78dea3ada30cc6f50c313ac636c8eb088b3109422c4455884a11522ecc4290bb110de2118436887f108c21f443d884610f221dc4230875150e37b85429d77108c75d4ff989523c4a444c06b09ae3b62430c88910c13fde40c87869fc718543624fdf84c6086a7cdc0411f353f2626a8f389f870a9c1a04fb58bde17fc3624f998bb63c660f78efd8096086a76ac0390522178c3ba4e7b8e2609f25c0c061170132e630786329703018c1a04a639e320932520cefd0cc5288622f8039144213a23c7c80b0f1d288641b8d510141025e23184e8812b025400c8096910b1ca42c4485780aa3e52040c4890ab901fe040807f1cfd156619186ab1daa1fc203fc07f098619f473d408180fe02042ac879a8fef099c1a047c5836a0d023cdcfdf09923a922acc4c3098a19f474e44f1891e023a24bcf810ccd12464318367100e0eb2040cb81010201fc33d849309e23a9c0c3840305121ca424b879b032a12442de87c4898309bc1a0449180fe13c40dd8e19037e07040ca8ea7197e330c33d82b10982215c69980550fee01143b1876b082e0d841ac832906be221c24885b10ab215bc787485780be00f47f982ab068209bc0a9808c8fef015442b8a5c8f373a9c14484031d4e1ca426085c9019e019c03480190042034c65f8cc3055a0d043cd87f70ed616dc1b083590ade3c3c09247f78ea6293a3cdca7914c629041b081d51441125e75387290512061c65f867b0982125424990070f321e6c431880b110a216c33385890b16176c2de8519092e017c24780cf0abe18e431781c1037e056475f4793864620543fb4497892e12542498ea71b1634cc1448729014a00c43cc879b0f26218c40588ad110a201c42d87870cce162c2ed8519197208f41628247076239241808f8780963fe265cc05500f601dc22e81450abd2e0603f84c309e11f160f288130b111ece45687b28d6307a403e90050f89151e013812487030d7c20b40818b923e64261807f1d4e0a240c384030e5232fc661867b0562020406b8d3300aa0e040ca81c10376030c70c8cb906ce01142d586b110ae1dac20b832906b20d7c4438619090618c436e8fe50c19124624b84930a56124440585470f76049407b815e90af06542d787471e1e155c2ac845d0906051474781e1006a1f1480280788d631db43b184170b5e1d1c1b085590a4614a436245ab8c923f0a1c0cf9909863a9c394840300fe020406b8d330512330c33d8b81095e15c42b788570e763c3c35886e10dba16ac2da876b070218e4317822f0c310e062618cbf0982153402281250042009c06a83e7070209f22d5ccbf198613042d5874b0ab2055c0a7887d868201a415580d490a707a4409c81310a5215e2618187198619ec1588493172e1db43b183eb0b56105c194836106be221c2ac85190b1621f480288569703130c03f8ea7197e19ec26085b70b661d2c3a3852b1f0e1d4c39d8f0f0dba14ec779854d17013bce2af86391de618ba7c3c0550986330c33d82b10eda105c1af83290922202c3c7888710fa2e5a443c6390c6e175430c487d80aa11742418e8f006a01e40ea8b54892312542488887105221f2040c4c31d4e0a240c384030e520ac424a849301ea401c04087990f363a3c431880b0846121c021888510b63e1c3334f9989e201fa43ec6670bb618e4318845d10f902062618ea71b1603d424b8495014a1e643cd886310162214403882101023e641d886670602176c2f18e49008209a47fc4f99807219ec248871f0cb210d428c876d0ec6157c3a58159082d020624b8d8b014a1e6c40588210f32218c40380391d4e124422e8089010210cc2ed86590bc60ec472483011ff113c6750867d1d3502d621184b3087101fe03f80b50996370c278817500fe32d47da8fe31f313ed665a84f100fe036c7cc4d4d830a05ec6a64f99830a) (q (ReplayFast.packedGroup 6 0xd4c87b51c99e6e456a3f6c7d50fd944f689e8f0ca38f12bc33951c58df63cd420351c38ae247060c58f0ca37f46f47ae91aaa37b00c48ddc185014146e607e84e6a36f41043c247738ee61e528dad041106946ce2e28199098e46bc27351b18f4a20fa8d7c8351d963d1a8d6c199017146ae2e284e681fb1e3c41f4017802e03f43be51a9904e20e28d3cf5d0141469626c85b2a34720f42744ec79d8e028a8d0cf5d0145467e2b4849aa33b42a436247df9d961f7a8cdcf77059d466630b8340a32f3b2c8b051958042024a8c9c5710395464625d9030a31f038c813518d903210c28c5c035099611847a38f4b9e9610ca062c4a7018a3c328c4c0491ed1461e28c918582ae04828c1c433103e20843e7878f040e4606006807aa2ff186c33a44f182aa13c28bec71f0ced45ee38987e0a2f3051409251778bf6120c75d5175897a02b2772cee5040d45ce016810d043d45ae06c916aa2e308f4173516f8f1e01ea8b6c1bf019d45ae15280ad01a2128c0118278a25f15bc89751698ade15b42f95167808a12ec8ac51658076178c21a516383de427a8b0c05b099602e28afc53d08a9456e01a843122b601e28aec5c90ab9456e28c8fcca2b3120c819512b8a4e44aa8abcfbf07e63fca8aac4d903823efa8a9c59b22a314ac22a514f8c8e41928a6c479229945268a48430a29b135c0328457113611528a5c065084a11e437e51499a8a415a8a3c34b0df545160ac829ea287035c02f803d09e14506035913f884a11dc37e513d87de05c289dc5390aad44e642e872aa26f06942e090d8a26b176c10445f38be618143625133a0ae432c898c7a510b544be32584b0a25b06647a3512b88d610e2894c0490976449e07180aca24b06547865123847a44861808202a23f0d040a98bae8983097426050cf82b2433a812c569220a17047649024a23b07bc1bd827e9f87033c7e180d0a23710b44e04f2184d23c8214fc2ab053d44660df81c10681445e29584449f870fcc7e150578b82415a88ac10102e1444e3c38d511e9d14fe081853f0a2d444607b8011024e443e1808208a21b0844016510b8a4e442630185b8a20f078c07b8fcca20b0674881c56b02bd44062de855e9037055c40d50ff8c3218c287ec06700d20d0287dc37b02e51f160dc87c4a1f3428425850f7844a298c43650f5897240c2879c08f21ce024a875c53909aa15c487550f1897240ca877c793109e14bc08985650b0d43b61bd8340a1d717242d950e98ad2066481f815ea1cf09b407850e582a62e02871c023043943860ab814f0681437e0a490dd8f26213a86dc1950171436686581e321af3f543d150d58bf610da75ac1551d69434e13690d1807e3c82867c14d068143360378340a19713340d280b8a19300fc0aa8120a18f191c3448672a18b14d428b50c380b6132c0cc90c182ee42fe05c8ecd014142f63078634a177014c03c50b9a14a02827a1c4491e8602e285bc27904fa08ac85ac3ed055d42ce25e8f82a163185c22c50af8506028a2ecc1f50bb142b61508278a15713340d680bca153047c3738120a14f028c852cf450865428e3cf8d510145428632286430d89427e08f81210dce0c5284ec71f0b09426e322864320b542662ed8432a12f108c25c84b0a12b15d41bf8170a1273abc31b4f89809a3e22848c4b90bf6013421d5079899a41e2847c1030a2d41f6141824720fa215a846c689025317f41318638824704a400d8122a1170a0c12390899f5e3e147ca50878c8e09e2842c00d1d85420e2b986c4a10321c441885e8a0f741ec050507f85063b7483ecf851f5d41ee3ca8f3700f141e60d680b8a0a307bc1349050a0ef1c0c3fa87f0a08f191c82350458086411283ac7330d8941ce3cf8d51014941c638f866e8c13013c304843ea0df1db43b5906d8e1a1d32835c3f120d31c643a64f3d8bf23cf23f9c5e910d61fca833c49d095219ca832c6850ce5418e3448674a0c307d413e505f81ee058a82ec2a51e29416e29085250d8941662b48162a0af158c2c350559042414e7ec80a0a0a301042fe821aa09f1a24826c5fd0ce5412e1f687e0a063010c2939030a0933544050504789721a242fd8672a08b11bc032808ea0871c6c43f413d827204f401650419d9602e281fc7b70f4602e281ec23d059140ee371860ca0730c048055037887610e481ac5210dc617bc36250338a4e10e2818c485087140be032802ca05b152422a502b8a72114a814cff70865409e02380a8a04b21442c350238d26098c1764f0b89763c2a810c52b0aad407e43188708ff71fec407501d8c1e14ac226501b8ac620ca80cc4d700d6405e14a80d4a02b07b40165013852a3c4a808c56902c11ffe3ff88c2a01f19947fec4990b113f2e00e82788c1717dc30586c49f373b242b48f9b02bd1e0e3c188bc9f3f14642c34f9b80261e9a7b7c04104c202327a7c03101413d1e02980b89e5b0a2c7d74f0380a602ea77ac4a904f13b5626b806b01a93ad608081209d5b028c00080ba9d5709a40494879835a21e445cc00b017122ce23b84569163135c03580ce915b014c455c7911d9602ea451c065084a3e6a44dc05f1de9226604c8f468eeb00e43ba48978dee3ad204bc4c3012d22563678f2c9127106c76a48918b9a3ff243dc03f1edd21e604e8f4e90db1bbc75546fd89aa3c0a309c6ef0c25) (ReplayFast.packedGroup 6 0x4cee1ee933a9e3b1fe478e5355911e19fa9a9c6cf23894d4636486faa69f088c126534d8daa0c129a5c6cf06054d261ac93478dc20c529a2c7010e894d0e2639041a0823d3a406c80d1ea21d02855d1b12155475601c91d51e8a45929a0c77301454b562b492d51e92029299fc7090e89444e0188053222601ea99ec5db1ca54cee38485950e894cd699a815ea67309a40755337814e0ebc7edcfdb0f2d4cd624980b8a6671f4c126533191be00b290ec3f324391f8e07287e2a65f00140af532d807e3cfa995c2cf1dee0292994c237055d4b96972859aa64f1e944325325830a0292991c19102414c860cc8177017a1e7c6a887b3014200140ae531f85021f9a98ec2870312029298dc03d00be035c2785319811e18b40464f2180823c8298bc037215d4c56983931386820a7c1b88276a623091c14182cea61f091c1645205831a4812986c30f00963f92985c06b00594c2610f862904314c1e184826704314b1e14092c68fbf1f7c16453058b8a13aa82fc36720bd4c0e38f83f907994b7e02a846325bd4c0626b806b116211540ca852b0b354bfe25b9274a5bf4b7c04b502b89aa40aa97ec06501214bee1bd8276a5f305140f452f7894609f297ac3671ae53ece7d98588a5e712b4016522f884a48ba978c057033e02e2977c155012946de8db8078a5db0fe40f24d438032350a975c0411f154ba6267847525cf019422b52e590ca1e9405c44fd899e13f2971c02702e14b86263805309d24b7e07e807aa5bb15a40cc8160a5b705cc0138276a5b3061c7f652d7861e086296ac17f02bd4b4e77880a48c0f191c95d45f58c0e17d436252d189b2033a967c5bf098a13aa8e3c4a1238d4b36021843c87b70bcc1ed8792a597069493052c983463d1a918c37504f545ae26592309f971a1c25a84fe9deb03641528fcb015a006400e8ef501a13f2e152849d09463f2c8b552c788060b3a962c4b701ce3bfa93ac5c724e94b0e2b4817b02bd4b060c385c10ac6221295fc03508ca10c28abcff322ae487295ec0390861407e2e8863f203e3d028a9c563105e3b2c2e090cb034a01448a9523190463b2c02d8447017214ac91852bb83de0dd413e44fd88e213f295cc05508914ade14580a2a56b125414886629ef70a2c7bd52b3886235142c252b18b9a140a957c5cd0abd4ab60c290538b12414c42d513b8b8e44ea083c1070a2d4aae25a85cb0d1613ea954c42508d61bf2953cf4901414a9639b8670a54748a405247db88da1f6a950c2bd03c94a7e09981128e7f1c0439f50b180de42c2866c06d21994a7625d8438a53706ec0b95299809210fa8dcd1b900f14a5e245929582aa157a89dc47122754a4e02a846100f14a461318f86a51f009c00e8124a51b012c2a3c547043d4a2e12692899e621bea943c1ef043d47ce18387eb113e47ca942c1fb1c714a0e16b8278a503014c2638f470f3a496a93fc06b09ae115293ec4f90c7149ee418889ea4f307f40ff83b0a4ef1194273527589a213f2939c4770c713c6e09280211e3549c60258125004e0872937c4cb088d49b626384e6a4d70a340535269945a28bc2168a32a4cf1b3437d526594aa138c52852638c16013c21f526180a646dc03d525f9c6235b292ec0352052496e232803500f1496601c80a2a173131c05d48799d923b2c26688789ca700e485c413b827600b270fc2930522387a718ce311ca60a347144e31850e0a0c71852578502358a92ac053016d494e26380bca4a3131c274524f85160a141448d5aa28f1b3c8a3524d91422232925c48f0ab9492601c8f4d0861491e26184e8a48b014c03d5243895e12840589241803a09f291fc06d08ad48f6025811e8eeb106c3ba51a3859632d47bb91a2a4772e04049444f8a86113c2af52398a3248ca91bc67d09d548d632787a6a083014c8208790a46713b4331845d0bb610f2918c1950b6548be03586fca45b22e40af522b82fe15a40af52299de2161a3ecc5690b111f462b184c509350a6e126829b0fb21f42913c05b089148960c281e30f821efc911cd511d9648340505221896e13fa90fc0392375487604780910456433a893c03d224d111e02d8446a437191c13e52199a8a162a404c80910b51eee2c487bb10b5485e2188d450b0d485625e8f06a4273d74275521188be46aa0a9c153241f0c2c08f520d800202e2905c4a309420dd40b8802704f91df632985888357015422341a9806a106c2b4809d106e20d441c881909363b2c79b84310c7a18fc05c807900f6147428d8863035206ac1a982230ef948260bf920780720282902c10106ea05c2901c02304f9449e25e91268f570c1c3d5814a8cf31b2c37c46718ce2128c33c5201805a3df411883408e1f1c3c38884b0a3ff0134878c46b21e147f606181caa3f70f843a051f98032008c10f51f788be139a8fac41b08ca1dd28f9c6cf0df547c61f287e0a3df01ac26b80d0a3db1b4c1a7839b060947ae03284550a96023a8f4c6e10e261f8419383ed1e2a0c528f3c4b3200d479636691c4a3c7059c43f51e1892a20e427451df8cfa025a8eec4c709d246c405d51db8d0e43de25a84fa9ddb1e546a88efb1dda43dc21951d9809e07bc3018fdea3af00dc8eac2910145474e00080a0a3a306148d391aaa39f0fdc3a651cda03e18428e5c63b0e3e19d287bc0550f0e209403c807b0892)))) (q (q (ReplayFast.packedGroup 6 0xbcc3548c991712481c3c88ec90406057462242038d52326420d83ab181200e404d82f705ea2e2490387910ede014402d8cab040632f40298be108ea133c22a92e7084a2ef4177803f020200b4119887b0d4e06540d28cc90ae2150487681728d4f080c65e86a91932106c1d58c090072026c17b82f51712481c3c8876f00b632ac267805317c211d4028803f020211543cb8fd50f32201c40a86a719a2476c2de81e3028a151409046a785e61a9c56f93a5206520562678475007e063464390690b7a17047d08815199141a60f192d9028a31e4074808e9f43321c27d91db0d2a33447d093a4a0670dd46434b898756061460446a98d522f84101939b19791aa61d58c090062014c1018cbd0966026c17b82f5009a46f43c8876f083a44ac65546a78522228c630415d83320572101c6a7040631e41d58c0901360bdc17982f50d52326420d803917123184148828d19a2321c32390331d921dbc028805b00a632ac5f0815508f200fc868808f05a648c4622818525b940ce35383ab18122e24630829119a2191c1468c870d5232645de82ef0f22481c90493ad02ea31149058101171748141ba86750ce642542b9827d0dba3b9a5c4c3ab18121aa464c80390836080c63c809b05ee0bd45c4876f0f22487a5c4c05100b6014c6558be104c22e1623c90d096ff012c96b46a9840631e435491d918c11aa6353820318f20eac6048291208e3342353c3ab18121a9c6a893248d4f080c63c86a708ba1aa464c846508be2f84655806521a51aa6353845d075630243548cab268200dc8858c608d531a9c22e8837098e2dfc27586a920652dfe353845d10be131c27186a919922dfc2958563034a166a5bfc3ab1812131c293855b028a069491246a98b9214e429385568d4f209426386a9063e0c5c351831d06361a9c17991351932120c5bf8b890dd622744378f511e2e18443a09227171632ac29883f120d214e45c25135906e44d466884c707563024274867b040631e401c88930eea4d0463085db1956098c93951358c8e4eb41018c79075630249d38791265244d29d6c2030d1231e2994c3ab1812131c04d82f705ea127425c8c99083600e49a0876f1956014c5f0881508f2454c66451358f321f3c33985db0f76413c63047bb85ea0bc401b820884071eec66882b10756302426385c5275a1e643c88d510f9e3b2c41b84eb09ce19ec22e820305064ca4630420385620eac60482f505e24ca46308203047a18e401b9134a653191c2fe9329093a19ca9d6c7bb19a20eac60493a7262e31841438c870c0e31149048c992757149c30453a7875630240518faf00722f8487a8c98a3cf106c44c4f798d0a19d23ddc4c70cfa3de46a8883724a213ac3dd8c990eee117c5f08cab229640ce2e18cc88f7719f47bc8d51106e494422e87bb009a40ca7bcc3ab18121eec1458faf256e2f8401c903119311eee1d58c090cfa128c8f3925108ba131c250849d05160ac417a82f1274e1e7c3dd87990f9e4ca4630803704123de410193410bb6178c5f0823d1956326403284552753010c966854901254ca60598f1303de0a5413e80bb1da20fb40288cab2652115a3ddc4c707561eec60453a78516354440180a5274a05fc64392051889479e1d58c090516131c41b88351aa23b2c3ddd3171d5a404c63043ab808a0eac05887bb02f6061c622920b190d1dde263841b01360bdc17a805308ca00d42748777107d1eee02283ab016212dc65e84c70f7631e47b88cd10cfa128417985c5260a20dc41f87b30f8e4b746228f0d2416065496c8c8687571eec63c82f305e205d40c8818b190e311420192dd03321ee476488070f7e0eac0f2871f0e5217146688cbd097a191c7b4c68b0ce91eee3dd8cbd1d8b039c0228ec48f771eec000802f1ed246240548c9901c600d45f04f69898e479a3ddcf6900a62f8489380e3007a3344054817505e606440c58c87188a171439485690f764b727b4c4c71ed22f84071803d23ce02a27b4c4c701360bdc17a804523ce3da464c841b08ca1dbc41a91aaa3cf0bdc0ba818b21d23112803c46f200d120624091e69ef30bd41788f78a74b0bcc17881890e520eba9a0c05b083a026c17b82f52681080e17a82f1006e080a9d1c2f305e2060c20183a8a4b7015492d53a18986118c95c52e7899e4b9a9cfc371054609da9cec64706e209ea9cdc4b3206143ee2b890faa733433c049539785164e569828f5d26494e4e2678454a72300ac13c538f89aa12c29c6c45f1dd54e2e3ff859ea713042c0165373898a4dca9c3c05321953f7e0258fdea70b176c77e53838ac616229c0c4b50c8e413a3c4c4270f1145f62c4863b22f94dfe2418fba9ec7062c7b1537d8c9621fa9bdc06b255145c614a9170a6f310742b184c90f4d4dde25c846b21a94dd626691528c1312e430451af808611bc21c5043898e46bc8d5416b82d6410a772cee508654dce2e184e6888f118422352e5834a13342e0856325c94dc60808172a6df1a54075536d898e46aa8b7d16f104143660d290d8a5ff039424692fe8fff0f74384836b0ffe1d029b5c10102d94056212806f20294da629d85b2a6cf1b4438286590e554d6e368935a9a9b061c6a653658b264a7a9b1c2271e814d86365935f86aa1bea9aec3a304020c0a9adc65f0e0a0e4c395535986ae499a9abc3550dd5) (ReplayFast.packedGroup 6 0x4eec6c553c98202063409047f784b21fda082c10502e54f1e2de9294a78b12b413f53bb88be119456593bb1a5d4f0e28c81450ab54eee98d93baa783017c27853bb88be2b2c6c253b986ea09da9dbc4c121a12b2e03593b92776362c89f8acaa76b011c0f793b727692b2e7538acb1cd9490e7b5866695972b2c7524fe9833a15ac2cd4acb89ae117403584570c2e185422a853d0a6e455c5654b6d86ea063c90592431fd202c2565cd331c92091c8b285e3050a2db470c819d0b8205ec5658e7f2582204c96c4acb83222b2c30f8ae496db14642e080450202062c805909502421b142a5835d0dca09c45b653bf8202062c09053bd8202063491e53bba772117426b910d1b1522d604e88b4a6e315c49b853b988ca46849d9cce52766345a8abc04703de455c9dbc29f04ce3f1a9d9c46508ba34e4035913f27654ed60f78ed51e2609dc0dd81c10946192c7c181910fc14ece03584d708aa115c30a93b2a2af01ac212804703de455c01653b38cfa14ac26b806b1a6e14f429b84c50b864b3c41b883d106a3d6c7bb882f2766126431d859b0b3206540ce80d51a060a5414f93b51a1e0a1498f82cb1a3e073c0c783750ffe2b7a9dac04703de35cc133837f0436180436253b380d610949d68d0f008e07bc0169157053e099c10d82190bb60c2433182891a3d4ec61f781c6a75b178c1428662a343135c22e910d1ade3f1626b910d1b2201ac89f867d09ae443403584550a56363c26285c30a7a4b3c41b88351eb620bc7908d650bc60a1433184990b3606547e2887b053d3c860358f20a2db0fa420b51579daa09dc892c3ef02d2071a886c05f01ae00f48ab5069830e170496088131fd93f6e0c181e49f87017c0208f7c9e8b085c8864edfa6e2064a668c06722d931be2b4817f0b1131a625084af0ce931560348fc298971bd437b806b08b530f60538f45086130662b4856319fd305e2618d2e982300e45e6d1a109d12f1e32386729777019c0df853b01fe053c0a14add8dea116a555c18520ad28a624e9068916b15ac3d347bd861e4a347c387bb828a08f403e47818ad606740b046fd8c8e0a9413d46078b121634249842d09cd0ebe152923087570bfc17d817085e3117c27442ef8c7641c2101c519254501760ae805d075e305c9d68c1905e2027c1d581850dfa3044078818d0c0e0bbc56e830f182633442ed82028c0f0a0c3038c128dfb0bc41d58185243e30443cc88070dfa30640c68a2714520a0c1878c128d47029c7ed83a880bb017425a84d3030a1a8c2ed8e5308ba1a2c3b8c5cd09f51a8e25a86471dbd1a762e385b6863f12d476f431d831a449218bc101031a012c187812685df0bcc1788add07762b7a101c4b5274d06ce2ba908280bb1ef41d7805d2762176c0ae80390366487c3cc8795100e3bec21a858305de1bf410142ef8bb631a43dd85fd189501763de838300ba061410183ab1879080e2ed8e530132106c101815d063e0c74326846508be1e0445a86a30d3a1cac0d9405d8f7a176c1d7805d18de33443038c5480bb176c1d7815d063e0c5c17b831d0d3a0bd401c841b01322f34668921f0f221e543b78efb0866119422f877100ba229c3d486fb063e0c5c17782f30c8e181c1ba923117762f1c15582ad219e052c5554bcd8072487c0c28101031a1e547298efb08ca10d45e685192191412e13e904b04f14ec663793af9cfe4eb690f8fdb0df94e9e32386768f7b1a143de53a5906e4b3a99bc4a1095e1cdc33b47bd875e0574338871f254a06cc6378e7f05e60bc401c828703124cda18dc04b061e4a1a0d9d21f030a17140d9879708ca46fc77784930b1106ce1d5831f062e0c7418d841b0132487c0c285c50f2e35441018fd51dde20dc2c492110ac61e0402e87bd0f5206cc0a581e2875f0ebc6134b8b831a482c5c553a3a42602829cdc5370d894d7600f802b04314d2e26c80d4a6931b9418a5341a0ce035299fc6f7027e0d02643c6f50c61311623291be875f1a2482e8c4518c20ebc6434c45854a191c91883ab18892ebe0a68baea653060c72943af83060eba973c03908be3f2c9234f6188663d849b94b8b820206343238b8a875f00e40508799100e0bcc178828d0f760ebc2ed871f0ce14b761878f869dcb00ec77247ab86921eaa8f2c35123c940de2419036a1d305ec8744f9b813a3e6a756c4c71d594b560bf92d4a597133496552118986484292ec46524b947ae23c91eaa04b05ec81244478996111a96bc6d126b94aae0bd92dca53b1b2c37d4e1f8516387a0a9c03f02a547f61f991fc912b0bc444a529986964d2a913c4cb244d48961ee933ea41f13449555159809a45628f4c3bb23d143162b690c4a25701348954a41948210ca8edc3c1269144d63238d72a217012494e50af89764a622ecc6490bb1309e0ae8c26a0d312a433a4cd180723342819c4e91f973d842194fa1891e18e23ddc039051a1eec0514f49896a1a2413680e9091a3f2c176850309521d7c33a4ee9826a072a5c2c06517093ad61f382ae99a342bc14187bb8f321f3c3dd4cc98c8e19d265ec26901292ef62b1859a9713109426784b51dd1205640a920489e300fc2784815894222423b9c157241d1bf614393a28d53109437e43ab82fe48247a483aa8d4f00fc75a43ab85ee0bcc82c420385ee0bd401c8773240d05761d58c0905ee)) (q (ReplayFast.packedGroup 6 0x38caa03ce2f16da379a81ec035106e206421992bf10723cdc41a882309864b7c92d81ab2572051c80cc1131e5221b23d5c7ab26e63aa480c87ab906e20e441f88191e6e1f1c95f903d280e091c03e8145228201ac2128519008a3df43d59313808a0644058812302423e8c185802701fe4c4aa03d1411c96158c26280450b8a135c0358425106a20bc23b84550a563fa42cd8ded032a062c080936b1daa09cc016503d90723cdc81e8edd1d41501614f8278a7f3450472653b59fd237ba981c06b227e3aa281ec035106e206421992bf0dae20e479b88351046198c72047bd89ca1ef433e903d1ed945ce2518f12a07b00d441b88190866176c023903d084a01ac7be81ef27fa087c016917306b603fc058829f094609e281ec035106e206421985db257e146433e91e123be3d6c7e8867d207a39f28efd3ff25bd40f62e292ba8f7b13943de93731d52406690890188f7b011c0fb8035106e20d441c883f1032208c79b87c7257e10cc28c86d70f7a1eac33190188f573a0c75484030b863f140c387ab1c391ef601a8837103210cc2ed92bf0a3220e479b87bca03345047504fcda0324b623d5c18b02023f340f446638986015495c807b04864202272cbe709c9198602393ee89cb139469c8efd1a1d139669c867d09ca4dcc2748d372282305a272c04709ca131460b8be31a6e109403581ef005a03fc9da44e5907a3ddc41b867d0f56000c2728661260e4fe468f46618cfa3d6c20d849b0ac21f442b48661051234748ef8cfa8cc319943948d1e89cb20dc41e8f771fa2139433084990cae17145b6858902f6340a330cf5b0cfa06447c184a3061e0c6c9868f130bb608f414a866126060b32272c67d09ca4c1c14a903d261913967ad84e50cc51eae0fb8837107e1f1c40c8803086210cc36b94030b8a347c14484030f55500e21985db086214648f054018bb64ff29ffc23d27fb011c7c553078c763c4a95dc2890e52403e0c3900e8f571ca496c818703d20ec409687aaa3c3011c0c8830f024e009c10f51df8376470288ac18b222942062e890810c210c266b783091b222b2c77e8d64a2f34d848a1c87511493bf633e91e0861336440ac80f51596450c8bc8295055a0aac18444e58bb60c6a184c67d1dfa01ac26b88b10612139489f8d8e86133bf460581ef0cfa20dc41e88191eee1f9c6ba830908ee4cfc22a5179a28636440ac80f5159647bc77ec1ef006a45e441b88190866176c33e8d8525be08f477e5179a3be36128a1c15919c90c261338309260e3e1c0179098a21b012c0164a4183c603dc8bc415982b2330c0ac8acb221a31f466b867d0d6e450c95d84951482319a95dc67d09d220dc40c8eeb18cd450e01e80d7204e02b424e84a31f7e35cc0c891e2a21b303c0ac4d89a5760bc6257920482b30bc45658d89228605649fe848f22194ff601e80d7093a02b2886c03d00be10ac88686b50d863df49fe8c56a7f30a543f3514385e2362a7fccec925853aae020848f1d553626178931b1b1105668a18ff900be035c01e815902a20ab49fc4ff99ff23fca9fcc2ab27f20d02520c03b0bc60a1452053fd8c1a178c4e953fb85fe0be409253f99efe02b29fbc4d927e90bc698d82f0a7eb123c88653f382f6078a9f8c4c31d413eae2748fab05914fbe0c880a8a7db3cc437553eb8f664b0a9f4c53b0ab5053601f814d01fe0482178c2f11b214f9e0aa855aa22f14ac2ad4d598ab6183c88b42f19ade2b2c6ac84c30cfa0bc441b88191dd64f746b253e5831a05c29f1c84d02254f8639e8764a7bf04d41a04d598cfa356456593dd23c2357a3f3c2890fcd4e662479398a7bb017c9e5c2692777123c8685125805a03fc14f4143829a03fc0a140cd81a2129425484d9005a09fc0668139827244927e2c19d279d356602f84251ab2035c01e8f7d229935666c891a115963f146ac8eeb22964f2a8f0ceeb0076178c1428efb23c229027e2c47b27763f12217c519085d466623d887b2332115a272c4c50b8613927e3c5af0ecd099602082651f8d4066165819520314f6e0138218a79f05e47f651a188f23c827f8cbfb1daa0fa41fb876697f70fd41f3876695972b2c5fd8c4b1e7f3cfc5ed846119453cfe232845f17ad312e26b8c4a97f72b2c22e805f17f63cfc5ff4bfb8dee1bd422e805f08b2117c5fd80d709e12b2e7f88cbf279e3fc456593d2a2af19ec16748838512220a66ac4d9037633540b94acba3424f3c7f88acb102e207c3e791571d4e39b403584251d9244fc6998ea51c9200d412385e3050a081c00881eb008a00b40808e1927b30674961515789ae11740358455227e14f48ab53d78ac617042c253cfa63646866c58ff188ca117c8d08ff11a5d4ece2b493ce9fe346847f884652765468698d91a108be36128d0cff123414f2e6b78efb107219f49678d8e97b311747904acb95963fc45fe93cb17b21184650842500d601147be53cb88ba017c79fc0d7007a3cfa7f8c45d08ca117c5f186c30d6a10ac02f93bb17f2329c06b803d1fe23df41348c530c1a178c47053bb80be10947be803d18152b2e56593bb27964f4a2ddc5bb0a9616da9eac0ff0206150a1e5c30f03220f2a9e9ce9b08c234ca9e8c18b0202011c1878f830152047c2508157238202fc9e653cf82f6161a9e6c101008e127c250802d238207b43e253cba636) (q (ReplayFast.packedGroup 6 0x4b3c981465582b200e40518d51106e4fc498245798abe1eec31c40978132130c02a92e7248e025c32a93791069020e65d808302b200e473985791a2e20848a08e71098a170c7b0865b1ebd208641091be8af3056465d8e73182247840ac8cbb1ce600e404c841b0af1304601c8099083620842bcc4e9182220dc6a8881901424af421986550af2126a767c4c31dd938569fc8e429977056465d867d00723b3a276cd51106e13b414592491c2a13a27cbc47714a13e068a08d369eff192c13c4cbb8106056465d8d391ef7450475484c5237d3dce1ac8340997705649f891bf1a7131de2ed8638810705640418c770072452c7b98893197638aa7b9ce6f030a469c9b94c778106017c8a58159007231dc33e8893256e354441b84e9098a4f2c7264c7782b2020c8a58479007231dc33d8ea9098a170c7b08f5f0bb60a0c31c82691c9d31de0ac8083229631dc772c8371aa2487a65dd1a1010531de2748a21898a3aa2041c05f02b232ec0418893279638aa44dc2690c71020e01c80990836399463b84c3030a028444c8e531442354428c85db0cf620dc27393730b7a39bc24784d90c7218bc2af85570106021444d4cbb82b200e465d867d1d9f0a2c95b92491aa220dc27484ed1c2b15f47bd4cbba7e2056402f848f2796393c14192491ebe14649e34cb780823b3a565c5a70ab522ce29483130249214e7c086689043130c73341638a5606545de4097806a025c41b8835107220644118f37257e058c21947c38dee1bcc2da47ab85121ca4334478b906e4dca1b2c30b06c91ac626184c51b0a151e8a08d8e82c700d40b1807a8613135c45941638356112492d812f20310566565815906124ed47368d33230200d43588ee502c639142a38e7f0512100c96081870e5241a442c9149033a201c28c8de920720ec22a3cee51c8a316462b80350b82151c3c3878b10323f54218851916da4c4c6f48145033a4fca2a3c5c11dca316462b803516da37a40ce817b0f5645240a285192625058e69991810d62058c73f84030512011401a8ea50f86051496081870e52452442c88550a32201c77d83b108660c042ed85468f87100c1e6c5c12582061c42943cb9cfe06748344163808a00d40c894031fee3e0c40b881d10420144005805509463b24777878f1efe058c3e183cb27a2312c65143cba81614640c88f83008a3dfc24e830f187e4f5c38f83cb079a0f942088cb7028a48f49ff80ff02723dcc1a04cb7a3be01f23e1c19d0ad64bd40b2416383223e0c0228f7f19664f4470a817b02c51eae0bd807903c6002c9f587c08d6300d475187ab1c8e091c02285c1196e39fc2018187229214643e18e170202062c09081450d611f0e2e0819d1f8a1f043e187b31e6e3e5c9614cb7996e2db470b4cb7832217040228035033a05ec8a48519196e1e1c3c587b31faa441c9614cb7848e32ec65b807d028a4c4a3d5ccbb196e00d402385c11ff239fc2018187229214643d58e170202062c8058121061a05140f487c10f86206479b915b00a24f3405847ab806a3f143e087c30f66206479b91050866002c3d54ff9997632dc01a93d128063fdc70b8817001606747fc4ff7806a500c7fb807b00f208f40a293fe82c715a40b15401a80210ca8c0cd331d4e3b94a0791811ec637a28c0d40f1d4e34cc7b19141008e00d470680552302207c41088070f1e01e403d8145047a4ffc73f828908061ca40c383b106023f928c0ce0d008e00d4a0184331cfe176c14484030e52061c8c0878710060ec41809286a303015401a9180a81f34cc753940f1dca3922a07cd331d4e503c40f88171042201c3c791411d9215a40bd809d006a106c0b18e7f00fe0a2420187290f4e0eb4a08c63b25e9058e0c8930d1f0608f4251807b1ae6002c1b38162a81f450401a94031cfe1ca420182890866176c0bd804703de4ff474d821f047a0154180807b0762200c3c353ff83220c3c5bf8027247946069ff807a9dcb00d477585e3050a091c4108ee50f1e4602423c51d0a36211aa06c84d0a5d502e1878191008e048c0938145004e01f411e8b7ea76b0c246c551df847a4c323f2cfd50fc932a603c807b028a08f493847bd8a461ef2404d30d1cfd139640483b086130564565830909ca477c65452df96da37ea8f0c06b098a44fc73851df898a39c426191de9953139465491e1235620dc40c8eeb1c5547862728ca925be345c01a93b5106e3f4440c92bf086614642ed8e712582478472a53b5a6e639c296fcd17235607dc81e91dfa282399a862c8371ed940f601a8837103210cc41c8f37106a208c02a92b924b601ec531c86d044a05245314ca989ca39ca642c19d0ad6167a633c101038d1ef608190c48f5701ec331c5db27fd139627287ab1896198c77e8c6709ca1eac62586630cfa3db433e8c4b006a20dc7e88f5b10324afc21985190bb6171495d91e123be3212331c6b90d5a0cf419686f5006a10ac654866304e2183462f824725be19ec3184663806a07dc9088837106a20e440c88231e6e4afc21986d70cc51eae27287bd0f5619f481e8f6d1dfa20dc41a882f0b8a3f447ad867d2576135c035914108ee39347198455098a2db429593b4a8130644058503d89ca1ef43d5867d1eda13943de87ab1dfa390c41b8819257e146441c8f371fa23bf433e925b207a05149608c632626) (ReplayFast.packedGroup 6 0x4dcc7c042eb9126343c131829300723c642ed8e531ec205dc152930d1daa34740dd8cfa812f025c17591f50bb605a270ac6930c710bae01c80970146354441b937300fe0ac476788931c2905a61318f18812f0ac414982eb04c605a404b930d1cf905a6175807f054a3b540358425278e3c4c0f7864b04ee21fc0b4910c85d701fc152889305620bac72180979126130c02a903d1d9e025c93b8f4f0cb6076c92e42eb8526224c1758e328e47104c17242eb80fe3b54625889327e646f46a8883726e639343498413037e070475782e480ff0bac03f809f01da1c8c44992731a1101fe175809f01da1c8c8ef807f0072014c7d787951e6e01ec11e8f4aa3bf49cc97a42eb8e46027c07682eb23be224c01c8d0f04c60b9c33d9251106e20647cc8432a3bf33d4175c2eb0e46027c07684c700721a4c173823d2226498420a81d124d910562638837106a20e46a88ecb1e6e3d3c7a381cd21750bae391809f01da0ac401c940301463b3c6ea80392806028c6a8883723ea176c8ef82630d26321c1758415081a30a49b990cd227e3772a01d273277a1a4c9fcc41305d149ce1318f4b8d260b9a391c09f01da00e414a92731e964fe46778d2b0996016c05d88930f3e34246a882630e46028a9fcc2951bb201fc7d787911d963b4474d4f4ba4e60a5404f80ed00723d2c67a940301461e447658ed11a5d3d2e9398295013e03b415880391e964fe40518ecf1ba94fe644982951e960a4c6d790230826370a939d3f924e634caa07c5c91f9149ce9fc8693013e03b401c940f00a6504c7d787750f2a176c79b807b047a49caa09c09f01da4fe403fd41300fd503e34992f504c6503ca09c2932046104c73f53f98d26027c07693f91126343c1319403281f1dd42ed9272a807224c68782932046104c68f53f98d260a547a593f904c611dc31c85db0eea0a4c97353f991260a546d78f4b8072131c7a588ad01454fce4498c62a5170d5494553f1854a0b9a9f5c3350c313b1e7638668a7c7311c6248340a7af183431a53d38046007404753d180ca11629e6c3bb04f9176630a85d8a78f098c98652eb84c24baa8dbc053236d4ef614882931b454ed6013801d024d4ebe9f188768b0b12642c25383861a43327c2cfaf1f0a42ea853c5db214d4c4e379876aa607131c5e64ec780723b1a97ed0cd0d514bd64498da8a5cf4c346e152b587ee1daa953c8931a1d496e0d98172a47b098c7cc8774a46b11ec97e51e1a3421b7431c51df912636ba7a5c0530072131c8ee8f030cb63d2a8d3c5192319468631c86370baa1832767c0391d9d46062f18666a2b7129424f8500a29318042f886c4a20f055c520c5290abd137e26f819d1481441634892b0a01b1a4431c4f5f8e3e15f43b683f903d13c8618793bc9c7f102c633c74b0ed529ee34885cd0af1202602f80df196d1ba618985290dd11f9e13f85ab20191c8e14988088bbb09a4020847b1146042c04943c98b824e0a0acc7ff14f5020e2478cb680f3020c73681590072020c7908079013e03d475392b70f2e3f548f788b107e6065462584d700d632fc184914108ee185c30a8ea508aa14f429b933f038e061483485c103ca39fc1fc830b0e6a0dd40c683c88ab303fc633407982b238fc790808300f24f4c03fc8931c9101e679081591c7e020c6998e9b00724adc3ca8f370f22208c3cc88071eee0a2c230805520721dd492480790496090c2ed85e10bba146418d8ca91cfe01fc9d78301257206ac3778509025e060c20187e707620ea439183d90ab11f9e145818308063d7c3f3503988c2215a40dc04b103540663e28ed49fef05dc95384de9e4338fc79081551fed07c621481f100593fde0ac8039256e1e5477d87911d921e643e7828b00be020c7558ff7086a1464724803f277608f41058ec30602004409284df020238627fcc5430ab53fde2f18e489ebf19641d84f2182b2020c71f8155091e00e495b87951df6017c7558ea51c92459428c85c90abd3bb62e4853b249538fe0418ea6997716f42ab44df82ee4412041c08308ca137c68b815909be106c71f8e731dda487c6a888370f2e3bbc3c884c50b8632ec9674eeda29639c271fc4df0106117c7334cbb813206142b18655a46a162226fc08308ca195433e8d391976135c041845d00be115429e852b0caa19f48a58ea91896137c271867b02b2334c71f87910f2e20bc77781850ac62ef42c48599032a1c7c8cc873d1daa0f9c3b24e418dba183271fd3171e42393a65dc6550cfa020c608c45f1d412f6637587bb916e1d0232ac1590106119401c8655256e354441b87bb17b24b3c7c04bd98f76020c232882188be34ba3ddc1590caa020c3dd8821229600e495b8d51106e1e647b592cf17b212549d68e4c97b300e495b8d51106e4b3c22e87951df61e647b5828b09d616f426b805f08ae185c8a58c4b1c9a332c2f191650cd214642af871f1fe2433a410c7bb17b2020a3ddd3dd0f76056401c8655256e354441b87951df61e647b5808308be11749678e3f0bc6459495a8519278e13aa3ddc1590072195495b8d51106e1e5477d87991ed61eec2f19165256a146427585bd0106117494a47bb8b1e020c22f93dd1c29195604184651a720564041845f08ba195414187bb22963c847258ee5259d1eee141805f2796390232ac1590072028c6a888370caa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c23b83c91a56489c93791611da24d8c794929e9b3b00e47d787951df610cc2ed8f37248a08f43cb8eef0f223b2c7c2868922e219c417384930e3e0a5492a818528751dd60b4807d14f61dd265cd27300c6221a53dc03901461e5477d84330bb609b43448fa08eeb05a403e877514f532a6244920e8eeb1a2425a877494f701f40b486890072027c05192490f321e5428c88071e6e3bec21980ed14f632e46778dcf00aa215c0c285db047a367473f867105da1c7c1fc83b124f20c046548da89b3b19c451383c305d932e601c80a31aa220dc9088dd494f7027c0768f968eeb00e43ba4a65833a3672516c689096a2f1a3bac0a30f2a3bec70b416980fa05a43ba942685ab0b5413c477584da1dd4136807f0072028c92487910f2a354428c88231df620dc21985db24da123c9dd80651d3242f4913477581d24a9a0b4c07d284e05a43ba869500fe00e405192490f2214647658489145a34d426690cb00b634b42679152945b122426885c709f612848b5913b1a5922662e384cf1e7105a6a13807d00fe05a48828d30877711dc29c8a6482d301fc01c80971d4d01f60b4807d07763d24828826d0d120a3401c88990306394c05085db0f221e5c6a8867110463bbc41b871f26da0f24722914b091e32e4a094899807236a40c19436877705a4516807d02d21a241dd84b511310eee03e828d02d20eec0c180390142354441b936d1c910eee1dd84b50d1222665e385db26510eee3448183145a36a46748f4f284a394a0b4c07d051a01fc0c18e530bb605a4727407d91320eec03e4a2d8096098ca194899913201fc7414899913247d403e489980fa0eec8ce807d0d2a01fc01c889914f606142449113240634040c68f4b05a628b2901c0a10f22430c43c8d2d1a6a133c79d5113830a02843c88ec90942128c9028d01218621e49558d2d1a6a0d9c901913e94f701f48ce823d11320614889489980fe00e420d8cf3030a226472980a10a32176c3ca8f3714f50eee0c283baa33b01f40c28e531e37176c6f44e178866176c5e34dc183ea04d48ce43bb896a1a5499e8bc680fb01f41dd8dc0959f066496143bb8776441473f43bb84da00fc20d8acf0d120eec0ba88991ca614642ed8671078a3c6a1ddc689007e00e420d81851132394c05085190bb61e543388efb1c2e040421984310bb614648e3867102e20eec0934e1782aa5072567c07f0072106c5678175031a226405085190f22354441b926d1c2e430c43c8e9922963a8a567c26d00fe441498681851c8e2b3c729542b88f61152a0fc2a3273950562b89204a4db50549364acf83fa123c5674dc1a83e370473f541fa85a509a03ec07d1cfe00e4a0f8dc180fe00e4a1c8dc080fb027c07692e300fe01f4882942d030a50ac729541f830a02846a8883726d91ec60e881db236d01f604f80ed00fe00e404c941f19de375c6d494350d1205d40c68e53014236742ed81fd0f2a1e5c2b486711e6e3bbc3d8871f00fa50ee0ea8588a83f027c076807f0072507ca1a8cf328731a240c294379ca60284a12c5c50bb61e5c6a886711dde20dc38f8606a83f01fc01c81751ca602842ed87951aa23cdc41b941f1b5a07f4a12543580fe50d4a16c689030a50b47295435807236b40c28e53014228b40fe87951e6e215c23b8dd2a86717f47c554318e5a1b128efcecb23bd50be928867b22e349148b88f02a85b176c952542b9c8e34c40fe9112a8531a24833542780fe377aa12c03919e6375c42b807b26e6374c028913f1bb5508e7658f02a8431ef4362541f8d124a92a0ec647024647a413e8027003a0482a0dc1a522c1439604890e50129506678282eca5df123c977541780a24f2a03fc07f030a394aa09cda9244e38f203fc5db282601fa78dc1551e3550562de848f2529037606e93c0a82709b43498fa0a807063478653f384da2e129dec41305d94e1617c82fd04314bd626c81bb019d4b8e2099022a54f122c97752738dea18da91ec48b24e947d6074848d04da4bba8efc29501794416772936c9f330fdc2d8407f830a01fc1318f991ca501fe03f92a6a07b0dd49188277095e4b8a806ceaf0c713dce244910498df12245d9c5c70a050a6e17c8f7280ff01fc14d87758072028c3ca8f37249214643ba85db14f7122453d429b8536098c0f78185270a394a14dc07f05362ea626980e1054a14140118279094613fe34a848909fd2c4623984fa85371a541498893162238cc1588053112600e40c2911301421e443ca8ecb1d923cdc86590bb02920a6c6f792050ae2393214dd12d0332124c0b0925504460f6414d4b11912600e49de81850142394c3c887970bb6196c32f8ec91dde403400580551b4e11cc5d98b11031a0f0c6c98ba918de075c961500d830a02843ca8f371f2b3e5411e8de98912403204bc0a31aa220dc3c88ecb098e3e147a381d524d901fe03f80971a6501fe03f923d1126025c724407f9126025c03f8039052639fc81e823d04c6096c13582a523be3b5471e90390f0e35447a580a102ee37a28efcc5918ae02640ca87c5223237a472281770ad61ec281ec07f012e0a4c73f82a51f031a4c3914f4ba40a12bc9184d1d8d2618c2175c2a51da9025e04b82eb1a3a00e40518d51106e305c8d54ecf9ea21d1268ec2911a1e098c149930d1a3d0bae04b807f00720bac0518d51106e) (ReplayFast.packedGroup 6 0x2f3c02d9193098e22ac3c88ecb0f6202e2455d0d3014a05d41d547b1a3262f3c35d805b083a06540d28cc5188e1956263809b05f60bfc1d58175014a1e443cb8d511d963bbc41b80b9032a195235dcbcf00b611048c984c705fa0bec20a86bb18862f7c1d58c3702ea317413b8037052a22ac05046bb85260a4435d8c37185e31340c683aa8d770cc4197832505fa1aec19982fb05fe01c46008bc917a209dc02784232401105604f84c709ba01cc018846301da105462284e70f623d3a5e7c331065e0c9419993e31fba464c263809b065e0ccc1d58175179e1e443cb8d511d963bbc41b921b27722f548248051001e4fbc89f81caa7df0bec17f865582e615842e286552609412617d82ff20914ee617d82ff00a64d0c865819502e615c4665521b97be014c9a190cb032a33125e7c1751e9e02945ef818d05262f3a7eed1931fba1e4486983ab02ea02840178037205e30dc62950d39886475c61b8c2e9fbb3b2c26382fb05fe434c05c90cb032a519c90d4cc585f60bfc6218fdd1989434e8c9946700a2329c9948c8b00fe1174869521b98763f7465252158a4e442a901c4bb2255464e605919324060eac62352038316311a8c9d193181547a63cf8ecb106a3f44263809b0b8a05ec2b493050936193c2c451938332131c02285c502f615a48c987bf10a2078c2c381450a324fea8cbc4c703323d1c76588350f3e3f44029809b0b8a05ec2b490e9260a1624009864f0935464e7658ec911710eae197833305f60bfc0b69193075541ee8cb8790a093432c05c8f0ba8c62f72649c413078d320e17e82fb243531fe301944a988b00c426387910f2a35447658f37106e50ba61bc26123d11c2e17e82ff1889137e63d870b09be108c17e82ff186e01ac622c04d005930de61b946908c632b261bd469084601347be80511816301602682f905fe00c42938125024e05140ba907a8f5f1ebc5e8846319151ebe23287ae916b1c7c2c444df8e16137c45a8c7a980351643d7807e916b302c06e88b517a2324c2e291bd1aa220dc8a08c8b0986118c27348b59dca32b4035913f19951c2e77a8c7a89bf31ec60084de81f715ac0ce85c3098a00c47fb8177002603ec07c8f4f0f221e5c6a88ec9105e22d47ea88370f023fa42cf870b03ca4dcc1e8874108c62fae45e88490a61137e26280dd05fa0bfc77a8c7f09be1094035802d009a30145f58bc5188a30da602c42505fa0bfc035802d009a03740bd819d17c6320c5fa84651809320e21285c3098a46fc22e904898ff3bd406e8be3098a118c8df8c0a89bf170c26282f917aa2fe461d91bf030a3d3c23287910f2e322c7648fd5009a149c26f4c0198f6320c9b9883701ba0bf46008c7f23ee2f7a63fcfd101ba0bf496093b9179d300663d8c8326e620dc7e884c50b1e0bf48df9203242a4b0463f93b9180131fe06c80451e164fbc63f5215981603640c58f0b242a3252901cc7b190613148df9373106e206417c92bf0a32402c6054c05a6e620dc40c82fd05fe1094035802d009a012c0228bed17ea3bac8fb8c0499070bf417f845d28d2118c2328c83084a01ac016804d1935320e17c82ff1916013429390912016049c6538bf902ea06347a78c8324061e5aa34c0dd17c5412617e82ff24fe01ac295802d177a00bc824885ea05f0bf417f8425205d519e21282fd05fe00fc8174cd58ae23352a32c05f2651219e1a283850fde219aa31c1951fb9518601f815527f5517e36a87eea8bb17f431c4ef38e963bcaa2dd15909424812600cc0125822fc2a2cc46500fd515e3df81e2a7cb176c28c843c86f304041bc93e48f07061c3c154559d5e4782a29c6e50d8951460f18bbd105e1efaa27ceaf110d513625c91588f17126c3c5442f8bb610ba87fc5fd0c86086c0f690fea897013429384830879511e0258263061e511aa24c1df00ed511e093802716fd5116131860325b9510e307823d1a39510602293eea8333abca0c543f8e3e1d8aa1ec1bb01a946768ce8794a877120c70a51a58ae206ec8d254398c06120c31c543780aa117c41b8835107220644118f3708664e8403d85db0c1e08f43185435890618ca952c6930bf64a929dcc2a5277150ce06a82d3019d50b64508678a84f191c84b50718b1a426c83854258e6a1db2a0ec51921ab12e424190d4a82706ec9b853f982024f9263bc69318ed4f5e1aa824c8f071ca42c6440188021e0a9decef51b094e4e22e93009e17062c78548659fb2219299ecef51b1d4ca621180431ef94bee1528f4aa54f1214996526b806e49aa867d0cf011d49b64b181ff12e1483e0ff8894a4073bbc9604cd189b233428fbc2a5210d47a60209384a33b3bec21a4d5f9ac2117c6af5171898a363a88fccd319ae0d025d7cbaf223d45469a493470ce1032e25380cb02e53b967729210a2271a349fc50bd826a071a853c71323d21f841de811e9f2f1a349de4f858dea1ab435c93d69e4b1adc7924f49a426028a12fd19302e1095e12f825706813ce615192fa9173066445c92c29c2f008c9cf4d9d80ca11d49c94d2b83fe2932588c4c323ed29ee0fa861894a3480411a8340945b133c8a847759cf6412a0b4c4cf162101f63ba816900fa29ea3bac07d0072429c0b48a2d02d21a243ba807d0072027c07691051b3a061405192491ca61e443cb8ecb10463bbc2ed867114a2)) (q (ReplayFast.packedGroup 6 0x8127b4c4b51ed1498e11582ae8c17013c0f78f131efe128c324860b24c61b14373821ea97f1b3c8a39139a272227a105c64704f5081610290a10e6617e433842058ce619d42fc85ed2861001e1058007040952f638d904a9ffb3f447ad8ffca9771abc35e860ca49b493437d54b98e821a04a5bc88f117d52d60c891dea2d30cd41938270a1f3108c8b490f8a967062c7c154b1898e464c9b654af832246228eec045015906a627481a923b952b68b091b11621472640c91c8a29b035c8a65153899a06148a954aba6ea1e448de54a982ee21e43c89208a94f06740bb8f2b241120263fc8808a94b176482d54a3896611f493a51b980aa46e2a50c4d109f5527e148919ca93b09fca4dc02702e549369268680a9331af435f854306761862985c22b261541b61fa906ca92f134c27d549586fe1f9a59fcafb05762cfaa49c6cf249f07248a34d679d06493c70f8d66a9234dcc8d890ca9e1301e489e8f08a91f432c8d892ce9db700cc1238edaa8e7010c237806501254536385914ca55f122495746e98c021ba2459c04b11654d460c59188a27b036ca394ecd820244f2404c3dd1d9914fe2b6853e82871234404406180c2050a184c06b061147f61aa9350a34704d48fe501f8c9a468a2f0c5e1203d4446002911081d303a463744fd8b9a13f2a46c51d2101522e2688890a3a705142ae5153a2a64b943c891d2a9133ed4a1d537d9e264df413b5487833246d20b7c101031615c40ca816ea90b11e499651b5898e014c8da9276801f133404d8ecb0f4e003c865519980ca4662a41c82f26015206238922ea8ff06f41bd9370a8fb4a8c3cc8d510a323dac41b9232a8f709845c2502d88de019413486031f1e401c966849d205932de0328cb6997b123c65e547989be035c7805193906e464c41a5477891e18da6a2c4331a8a1622a3ac04921e151ce06c8078a8e313a407e90baa8df040c305546d890618da8dcc4c308c646e2a35c54524fd51a62ed9048a8c7133c448544988fe4ac205ac04d016950de0f787748a0b038428254358a861572935c18924d550be8b58790a7f71cf42cc53ef876a09f29f1cdf11cb606b46d84e31803600840484e1f9c3e38c29dcc023003a02429c7d2bb1d294d2e1f6827ca6530fcc157530b87e64cfa8f2c3d723c9467601c919d014d4aee148828b1c41415601c90550869491e74a8d69050a35723efc7df017502d623e85270169488e55581852266216c00085759fb246ea1bcc57506f1161e0d285bf0ac6161c428885b1dde3b2c3e3883b017a079415e92cea15f176c857509d8a324272077c07901dd486e2b88425271d477e0228f70a3271ecc76588b89e0f06447835125837616da3f9c5c50cfa4c1441b8fd11eb64aea329c5d30ca61c0c3f9511f82fe3d3a871c031014d434e02f934aa12706648b05049814a1e643cb8f6b1dde3ff67fe86668fdb07bc892425186061fb41284e519ca20a1c1418e2c9ca339441468e209fbb03441f980ce9df3010487180929d9b1c241b54d2b857e101a66ac17f01410fc61f89092998b118c26191be994f025c6474c8b85fa0bec13b4c538906157a61dc06b09ae115a61bc7b302bd301614a8bdf898e3c0a5eecd2b14ad2f461238ef88e170bf417f842526151aee64186ba8cab176c0bf8e5289bf037403c42038bf650d204bc4dd012e0ac46418cc500f2080c64a84230e16320c1018cc5012e0ac426e8079192a51945ef8c3700a201ac65384631809080e04b82b11906137466280791fba025c61b828b0562320c26e8cc500f20be417f8203106e35440528faf014605d45e8802f0a4e049a101c0970cfa3db45ee80970562137407a8c37051619f46418cc500f2080c212806b23de3df414a802f01461e647bb82c90caa013c64d420388ba2f7404b82b109ba03d426f8c37051619f466282fb19163b3462992cf194a33543018c3b0b7205dc2e2856904053b3604b867d1d99137e04b867d186e4c5c6a8883709be3b36261930489bf3b346628bdd012e0ac426e904901ea47bc19281f7066209c461b93171aa220dc3ca8f370f323ddc01b828b0cfa137c5ea92cf059e329426c85c901a2291c02894489917025c1588c8309ba331403c87af248e322a824c0970562320c26e8cc500f23f72766c0970562320c26e8cc500f23b347eed46519353b3604b8c370cfa0a5477c81f70ca93ab641b88351aa23b2c7564cc5812e318e15888aa98bb3ae431b4c45806a50da621c4b90bf619ba61bcc0b17bb320c8b38bdd193530be22f8efc9803119477e4bdd812e0ac426e807911552c2e0568a87894635ca455c331065e0bf417d82af04ed07460e881d5039a2c2a0e8caad03a22a1a35dc331065e0c94199911e8cab2f8c1238c6289bf2f541238c52812f31ec26f8c831852131c8c98097033205dc35d8bdd1802195405080011155300617e82fb186e30040328c2f04ee4ca414a8c4f017a3b349034c2f85fa0bec01b80a10f22477c13b4c01994e0a446294bdd898e464c04b805b179f430c455c00521d11ec641b922310691aee8c9809702ee029432a84c703321e4476580b900a20cbc199815b038600fc4978f7c8cab025c0cc919302ee1e442638ecb017201448b0887926862f5489f8bdc812f464c5e7841d00b61aec3d886550062118c04b4655978a19545ef47b18d76) (q (ReplayFast.packedGroup 6 0x2492228cab916122c142ca8745117a228433c93571602084c56642f386ba4d1c08a9026841b05541ae869903da19241798271041a09da179c7090672046408a810b16d20fa41e78699198e07b4324845116720bcc2da854d0a7216ac9f846ed9cfe34642318e7485e7046c08a918914f237a43938ac705e62c7c2be8b3085e71bb458e8b2d15fe2b045948af315a619e41aa82f3044622740d0877e963b16542be8abc958f2cbc563859516891c9e7408727163a2d045838b45166a2edc33c4b1d961a1ca469a8e9508ca3a8a393c54d163a1ca43938ea30b8a347258ecb41158e2b5c59294df16392ce63b08b3888a30d7408d918907f205143729349216602c4054849f0942128c25b80f31e1237f43b0855508a137f676a84b7108a1e6c4928dfd1ced097e57f825f165d249674089251d153cc665a87f29bfb0f3474a4d1d965a2bfc5988bb98df22ede45b922496d31c241f4864902ea4dac0ba8d4d16d212b425180b1003200749c44bb5897a19ba5b4c6490d3209ea59cc5550c712cce0aa82709647061c7414b13962615fc2c08bb696272ed42c18bb89617021431a4a798d0a1d8a536c18702f637f2492ce5b0fe63a42489c0471615243e0ba8a6d14f122ee5b4858316e1211624e84a10b6d1c260f6835d082d1a660f6835d0baf0f9c20b45938bae11dc30c42d987d2071a12fc39315c507b60f6835d062a1ab417c8f05081a4d243248eaf1a3a309411993c5164d07b616c81ed03ee045412f82b10c92046c34c859303de4e2234cc2d11fa50b667988555062619241ae8b1307ce0b6411a8cc71e4a1d8c89a873a8b27243c48e85930d9a309494582251249164e489890f251224720f6c11504be3cc4324811b0aaa15345968b2316362c140f68cc7168616442c986990dae2ccc1098ad5108a0a6c37a9225167222f411288730c21164e324884504be192408a8f31160a07b46638b430e121554596854d16461644179811b16361424378892702160d7414d86f5244a2ce445d88bd10c621242e893650afa2ccc5628b4129b2084c60180c90eba02fc17341ed84be192408a8f31160a249c08d8b1b0a9a2c8c2aa8b2d021607b49c4806918062b149b28593109a23049128b430ea615f45a04f8b9fa64d2212fc69304be0d74a7486e5269217f47c586b70de6539c39d8762990306246404f8b84be0d74a7493491fbe19247c54d9782f6365a7efc10b02ea19241ae82f905ce0f9c7ef829a84bf05d4324835d05f20b74131831502321ab4054825f1d5d53a63188c8702ea3cc43248c2505ce021c2448477023253a405880d9093e2c9c0388a7b271153a6085817506ba0be46a680ed26d605c43e284ab164d539e2aa8f30a843088c945528984464f5c1aa86cd25114fc630c86349e631a4c798510d8cbe28da57ecae115fa0e4c58e50d98b2e4a7a798d0d90dca1ab417c8639081a3aba589c6491fa521161f38fd2826704cc2cb8844961b2c34589857d161d114618a82f90c7218dc44394d90be2114479850d986ba0c5413192730c920d740858115221a0c5408c82f91e0a43640f682e7043608d446494d8a21b0d7418a82f91e0a103408581150c923f7c32490d986ba3e2c18a4fdfa04e35340b8816d094e31527c5c2d71fa5300e1f48c029e63145c38e86c4998f1bcc1f5829a984b0f9c37a8237053530765068f44980705b40e1425f87d24dac6a6416d84be05b25f9cb3516020e4c5724b2784662c9a324c3e506ba192420b4be98b0616044ee4b2784724e22066c1f300d20332324c3e50c920d7418a86ad053607cc150934904b61a4c3188239271212b413c4a6d8b0616045364ac9a7ae1b2479886f88c930d741f2841703de192479282a11efd19261ae83e5082e07bc08a8ac9164e084c3248be90ec22fcc0e582a527e23c4c05f84ad27112fce32485c917d119261ae83e5082e0c4c08a8ac905f20a6c3c482a1221a3c4c324942097d30f941ae8417022a2b240b586f3067a07bc59391f117d21a348fb86470ec6072c3368fa5243612949c4815500e12fa61f2835d082e1bcc189873b0d261d8a593cfdf082d2b26593835d07ca105c0f782a11efe2b248f84b2786ba0f9420b81ef028a0a6c79291f1022a3c3408c84ab094212bc2b88f1327123e0c16c82a505a201447c585db16422c9c2de875f18d2300c60e8bf317d2301c0d28729158d307686c8c25183a0a4c3948aea98072c847408c03198e539614994e38e524122593c6f30d5a1d8c827873a964306140c38bf295933c3425584af271208d47894abf957e2b24590859716612b262ca8593164d2afe5608abf0b222b22517ca79146215f45174a79946e29c42bf8a78a9c3397c33e8e8ea9bf04cc1aa8844a9bb2b8c575857d15c1536e2a684570a8544361f281ef039604e4034910ca9b33d149a4538982324e22114c22d04514ca611580c326511fee1e987faa8af066443c9456a9af0d9c3f345758aea216aa6ac4bd23b9534e9bc94d18c9e0f227ffc5cb1ffd533e2698890a99b014c97254cb896e22423d2c7a5270d428e01c90a32195429601a90a51f5d53268de81851ff547a6263819921d202e400991e8a61f0a1498754c7807a035c0564ec187061caa114c22900591fee15a8ec10ff6101aa62c3e10df622dc3a152958a4e4a52a4fc5e3293d530e3de94c18d0a) (ReplayFast.packedGroup 6 0x14e457585c7094222640e1816d0102045c89d46c38c0a193463d86c10d6a0cbc19982f914fe0614361929118b6178c1488a5715ca03840e58c23169e0664620818d0e763a043948b988d872bbc63d86c30d6a0bf417c8af294ff19345778c7b0d861ad417e82f914fe2bce30682630096086253fc60501d231ec17c929114fe2f242e085e3052217345c94af19d964e1a53fc039099e11740c291bd0ac61704a55879720a63bbc38f872920ae10b45788a7f1836038452b4af185f60be46494ad180fe117456840e995e231ec3e980e90c092bc66658c7b012e2bc465f8ec518152bc663d80dd1852518428c922295df02d43024aed8a324aba575c4d11e752ba617d82ff0ae24a6a570c5630b7e414a56fc54f0ed92b560708ee095a31f4c95843c180a60f02563c09718ad29fe53f82910526313253fcbed051e2fc2538c61b0c4e30ea456c8ad1f5d22be2e08bbc8fa71a44302477f88ca4b82302c097197d114645086ea87bf0d2ca4943c19d9642e214dc3df025a1dfa0f6c60521f104662328ac68217014c92e408783da0f041df80870dca1f4c45781190236042c1878a7105361bdc35c86f30aae08a4228876294e3104c0f64a6f8d2a4002457c1ed077e046c3e988ae85371b941d982f915720a6c1f3939d0b5609ec3068a6b8946192c81b4a53884610a4256860d0d0a22ea10bc0391e9a10d2108c21704221b9417c8f4525e629c4519c71d0f1128be2b893f89177108c24f86750c19094e8fe835504a51f4e3b081ed0816104c1ae87d305360c3c599855524e51f4e0f683b315a11c9e36686f8845352d48c4860c841b03cc56680ea810f046c0f683bf07660d74043811902160c3c3e982290162128c393820d145d1c9e0f683bf023208a4058849f0fa6021c21e830f0e4e0b747c28ae0841b02141068270845b2b7c58642298fa6021c08c81ed061e042c1df83c106ba2b54116822924fa055431c82e101e908b6393822d03da0c3c0438119087a2ba408583b3081622ea3e9c087023210f40f6830f021608b439383bf07660f041ae82f9015228cc57487d314de294c53592690cbe05ec6aa4a6f9a9e35ec0bd910d14a528ce0f683bf078228cc537858314fd2ba66038bef0bc62fda3e9d36b27f2300c3e284a709561f4a571c0df09bd2b8604381ed08120b74170829b164e18ca56fcadf0b0615fc5d84adf975a16045d54ad9807a02a256ac08505ba3d5413880f509a608344484a3781ea137c078422d946e021c39381ed07660d7408c810b061e2b5404282dd04592b5621e83b315723e14205829a946f021c39381ed077e0f041fc814515aa16f45298119061e10f40c28a37146649a456c865f006e38e256ccffb0141294e52e8a270b06294a56bc46100fd2b560f683bf115f0f044574ad182322b52043c1ed077e0f042aa88af010e04640f6810b0766102416e82e1190e22ee55c829a810f155439381ed077e0ecc1e0835d15a2021c08c830f14f208a456a8271117607f466381ed010e0c3c1df83c108161d8c14d845109ee4624079913d18a12b560858ab895a307b41e083bf0aaa22ba566c4b701612b1e2639470957f01e472e4229962608a255ccab903e608d413b422d84e208b455c4a79a9ba2afc53c8b96957f160c2c08b8c91772afc45d85810afa2b4255fcb6b16e215fc56b4abda7f20de48414ab983e64bcc13e48bb91762b4a53cc57f172129c6255802c924b249431c4a6b94e229fc2168a6a945f18d4612827a924b3afc317490f807a3dc219ec33d18a91f4e03487d2915f243c51747d3866a0cf490080d08e4f07b41e087098d0a19c221fc4b9087d08a659a8b170afa2ca2106c49f045107b60f6835d041a1a6619a84168c9316541f193448a9b246c0164451810e13dc07a425f908a5282106c6490d3208341ae8fd3268d0836106811516d21c241f48699198e07b432487d30bb61534228872704be1d8433888af15d62cf432d8924915f22bc32f89259fa6497a457caed15ce401432c86d7a96e19fa12fc11b15fa1b5c12f857d160e2d145638bb916811c9e324869916d2083408a81ed198e1f4c2a6845102362bf439382b7056622bc3b0825f0afa2b5c51b80850d2203d2457cb3d07262c0a393c7d30c922da4106811503da331c34c854d08a22bac5768727200a50b445e454d823624945758ae115da2b7c40488af0afa4d9c2a6492584163f4c6b347d3822a2da434c8cc70c921f4c1ae8f8b16021ffc59b47d3822a2da434c864906ba3e2c5f94727960a2d041c98ae88a9b4024571445195de2be41c98ada85e722dc37c429d85665082106cb690e120fa41e78699198e07b4324811b06ba08343708115268e07dc859873b0ebe1d7437f82f30a9a114414e8abd15e22c7c58d8b1915a24cec111835505764ccc45e454d96622c545968ad30d9a1eec9af42f386ba4d1c02381150a9a02a214ec20d0dc204541ae934721661cec37f86bf0eba1d7c38481f716d20fa41e78699198e07b432482f308a215344928727158a2d0c57b8b3b15aa4cec11182bb117a52e414e87d309ba02cc127807301e51c9e3668726924b163c55f854302aa3b5407984b702d11c9e37c889d114a3d443ea922515f62b6459f822327ad1536370811506ba4d1c859873b0d7e011c8c48085016212dc42280f31daa3c242a1879b157e)))) (q (q (ReplayFast.packedGroup 6 0x48060fb920094670fac5194f5582ee3d52948c0352525321e3228c86a5171b6c1824b39884e2ce20a1c0dd02851a6e1a6869a819b0aac066527d890a4a527ffc4d11ffd49b601c84328fb7180c3ed4333899e0cca78fc3931e3d164e1198592a4d301149df525d85a64ca21f8c6f307e1407e26e901ea48f0e3ca2f521d8b82514220ac0b3082945e693988868bbb01942ee491780f203ca100d17912aa252c1008946874f48744ee4395874e24441ca8964874f0e9c1c9891684230ecc1084a33895a12ac19c83e51465279e4f2842d140126264ed8a03085a279a4c2c989085a261291ac93f085a24e290ec42d13e5484e1fa9262a41b110c50252018852108c0fd81fd134628048eec6e50c19435e015801f0dba435a8e5c48915d5472632c8970a363108c256802b003e45ec6b983b3261146262569390a307007c014811f0aa2049a8bdd38f248d27f64fe865f141d09561d9827c849f095418c824ea2f349b40fd81fd133544ee791827c876f0edc13e512587ca09fa88dc6f30e1a1e22181c3450605443e2be89209ae339446b88d6905023572886c1a5217d43f60c294d2a1e70a144b8504d8dc6236a49ec01f004a43ca2ddc4ab094a16ea49ad04d127a077c49a50f980b6428a87bc1871f0908be1178618a1af1b8410e50c585860afc4ea862b12b142be4c9838f134d42ae88d89bca107420c1c3838b12f1420e4b48393139141f683e8969071a264a83ec387070a258a826c1d503a626fa7c3c4ad1f0d40de814896313460e4c4c85029a05225941d189b6a0530e341c78978a013127c00f80aca00745e44364c938b8a324a800c49f003e02c27fdce7b0f113f7e256849f2099023611e814501193d56008800d1d923b2c7aa4f8b80ca50aa7c3c02b04f93e16264805b034a02e486b8fec9edf00d42328f609eab066499a4c4d86c631327a6c0c30cda163c39f4f499e6a38ba79dc3e705ae39e239dc7130e753c9e1ab8f3324cd3c762b884d922493c461a9929c96870b445a14f0b858a101a784c3510dd507261a881c89dc3059c1f78afe9c5f0f4c2034dfd85664d3a6f1c4851f1d1fa63f48d449b47433422d43238de20c8c42685329acf0d5c94e4d558982123c91d4d4fa1fa03526a2c3492699094636c81ff04a10f6e09683da8fd33c743f44d2b8dea08dc1a04d1d9eae45b268cc4b90871331e993859e994b0d0412b8f1104660862649c4c7232613aa16cc13505b11e763ce9244990f1a14396866e98b7100c0c1932a98af1bdc2ae4c55a1564b3a429c56903020a3c4298588989b08ac5844c4180724ada61bc6890ce1308e2638f489843484c98b4c1ba56e3d7491b4c078dee155a229c6f70dea114a239c687099e11cc87b4c038cfa1aea384c7370e1119b61958327039519ae335866d09611cc6256849f0e6219d25fcc3b904f92fce1ef89c697e3127c252889097df39ec36247398e5a1ccc3c447318e621ce43c44bed806a460a5f5c1f30556421a5ead16907012f2618a835b06b22d8233bc4bd0c8e19dc8598f15226a0ab40c58afe978b130c23191aa978719d4339871f0bb635125dfc13729b52ede1f481ca8d37088c15c824c8d2f1a8444e86fb0d2e1a6c5f587408d433d4478b87410d4214c2355c6d10e06174c3554bb1898e02e48d8936c975b3f4424d91cb0b112bee7628e7f15f603640718da31a0a2ec42e2805308ca521c8da949117592bee7628e7f23ba128425d8e2d176e341406e803d1b462efc22f8afb1c5d2efe263803d26da52c441b88351bc6055440c8ecb277e470428c8195241a10c25dbcec51cfe477425d8e2d08ca128477a8da3208646cc0ca91c11bc52ec68b38e2c975b378c0b78e80975709849dc8095022a08625cccd5121892e5e032847b01252e4e1428e549723118c83e4b8d906e20e4080818b008a47225b8c7750ce92dae0c591de96d3191c25e84b0968b0d346954b4386be08ac13844f389a213cc2584b41a00648da254c4a911212cfe61b879e967b09a45c24b3b8c960ddc6b94b3989a215b42584b3790f22142515c4b50d0e17e4515867496670dd413e81f51579194e3688652966306447c14b2f9fba071a596c035205249120a1c14300f12ca60758f72964f188c9fe4b25896a518a58fc4b511212c7625e94c6963712dca314b19a21e049258bcd431f0e04547b74505a3ee0a940118504962b09b407192ee887f487406741ed8972013421f853f03d92c4e394905294571cc43624a25944a28d41628a2a8fdb012c3f647079ea21c1c3a04b0d854a01e2584c3f327bd0c0e36a839b06052c1e2b785b09183165c1f190d9268a21344604b0582ce050606181c48277050409d4b03825e14242988b019e4e052a57fc3bd22f52bf606c8efe95f709b491a4af98a3242ba57bc121024a0c3c0c94af3898e352256acaef15a30bfc64d4a7f8e3e414a52bc46100f91b0e23092b885ff0bfc35d433388e2115a17fc60518f60bfc07387d309124ac217fcc7b05fe01fc60542ff8c0a03a463d87d305fa0bec22e86c314ae29fc5ea82ff25ee2b5217fc039065e0ccc17d82ff1786430c02d8bc502da05d490387911d96432c785916094ff11742308a7f01c22b4253fcc210fa60bf417d91bd0f223b2c9c38ca525ee2baa52bcbbf08c22fe2361cc0b0c0a11743e9832f06660bec17f86c32902) (q (ReplayFast.packedGroup 6 0x1d743a9875f11d223bc8ad933111d60d543668319298a2ee446888d505f61c4c05688cf119a0b0439c86c50dba1b8486b88e1215e196c71c8e291ac610b4586807c919b23bc0158029003e00949988319095612941d9cfa5199d0c6646e8ec085a314640fd802b003e009401488cd06be08bc18c88e90ebe456c99888eb0d9a1be444e88a510de3d4444782d111c218ac0fd802b0052007c012875f26621d4c2148427094a23642718cc3197e1a042ab855f0e6a0ac45df916d0b750b4611788e303f61d4c4778025094a4d8c7a088d106420b441f392630e86237406743198eba07ea16ac32f082d07ee18c88cd03f60b5446b82bf119d0b5647588ed0d920c6446683550df622747a883b305aa00ac00f802500521d5c3b088ef2662192446588cf189a0e0c1d1916d06b2234a626cf2f0afa160446988db023a23220fdc8ed063223341d9802b003e0094014868511d60d54375889d11523d443bd9333159237e499881fb0eae23bc32488cb189a235491288dd8b1e16449dc88dc989b23b416a8c4d1caa160499d4c4d83ee0c6416a84230706313485791c52976478a626c3e91fd507ee0158029003e00949988319119a23ac1aa88ed05aa235c94d88d5189a39540ee88c9077207ea6fcc8ed07661d843aa88d711de0f5c2038c4d873e233a1d9c3190852109c909925f0766233447688e911ae0d343b288eb0dd62294454888f0ef63c2c46a8f230dca413433f43b3893e12b490992b90cea0ecc01484ab077e05c4804925f05aa23b462688c91ada05dc6fc52b9a312484c1ac82d50bad4a5632694bea427484c92fc319119a23a416088cea4270c6490988cd03f7234c0fd88cea4af01e46dd52138632233447688eb11a6451c44e8f5126662b228f9c6cf23e5477641192b8a38b23b446983a51191433e500899b07362702857c8cd11a607fc470504da09a23b2760c5951195359e4ba83a3133d27be4b1889512ed0c664f788ed063231369b288e890e710a421191dc863327bc256849f0cea0c621a7c429084e0be4a294319863247144f7834f10e60a5416a84ad093e108c015801f084a02b447488d7119e0b0c13e83751cca39746b68e6b1bf20d9c03c84c3264236e218ccd671d060d3c18c88ed05aa127c00f835b015a3134759c9690736258a6b3c6bb1acd387e98490ae9acf0094439822b05aa0c6413889ef069e1b4400f876507ea123c867434f85aa0c6447689ef095a127c33a9009095a00ac467827d189a0ecc469834f11d531367418e1f24ae497a1a7c3a307bd0c6647681f70632084c47588cf11a60e8c44a431991da21cc4f78429084a313418c834f1d721d92368c6f30ec90d3e0fb88c711ae2384471834f0da23acc418889f253a23aa18cc87307ce0d7c62681f711da0b542148425118e238436883191d7223ac47787011ace227c20b885d1d81313625689ef093e19bc439822b05aa00942529213189a033c75a43198da2238c75988eb210220c418c889f0dd5313635d8cd71899484e4f786bb10e6009425287650de6313406789ef0eca0b549098872a38b27bc94a504d91c219644744f1f80f2538472e48739e3e08bc47688ef11a2238c80288bd10e622849b188e111d6451c4698a5384261b945294f1f93de23b48e287591e3d33be21184251b9e371c6eb84610bc633bc1348da89e3f456c37980250056007c01488d111d24cc447586c9045e3c7c47187470df22274437936311c24134271862b11b141362148427197e1b142be904c9e3f1b2483588d50df222743fc8f1f119d08be2148425045d471647689ef11ae4efc46888e9057a0f4c47583510d9241ac46a838b23894efe2e489ef0ed947ce1a591f2a773109c212813f0a854e761ab86faa7231b5436489a0887f10fc068534f87da44d299dc3b5119146c61158eb49f9f00ac00f802500523f3a38ec3ed0e393f3e46b933103be231a4f7d34f13de1d5c47749efa69e23b44f783e50c52188c16a87012362498c47188e111a24d8c7e791faa36323b4342934f13de0f941af869105aa127c00f8079015a105c3b0868523620ed44b78581122127be9a7835f0c52188c3e987610eae23bc9c88a09142628044db89f90cf222744378f5126c6489499d898f0b22251498589eea72318a49a7835f0ec21d5c47787010c461f4c015801f004a00a447188eb11c2235499883dd0cf222744378f5126c61d1432488d10b22232c98588dca69f0b5424f801f0d221a149a780ad119e12b4211802b22f601e485b436b8e0a0f441c5836aa71f284c94e8a00a71336c422f8db49f8f109c212813f0a8617247e35367884610947128e2308be38829a7c1f70c52188c47688e311d6238446b88cf0d920d4432f85d10df649ec2f453358ef6101a8e4c9fd12f247244ba49fd93fa197432d8a0085ab4cd447682d511d24d3c9b2c65d119d4d3e99a82b111da0b5447586c90df22294447867f11d10b56256802b05a94cce19093331eca23ba99ac8ed119a0ac434988e911d647f4452888f119e197433f533388521094111822511a23ae4471532b8852108c36386d10d9218344ff4bb7826a2eda767c6c926be1c041f185971d9e2272994c1f70c9a1832993c8a90ef63c2a984c39b0716264297bc9b510ce2682785c34d07a20e2c785529b87a20e2c20352958b9a456a949c3e12971) (ReplayFast.packedGroup 6 0x3f1c4a2857d12710ede106874f03ae0e76404923487331b7488d420d876e08342eb8399137627443a7839d111600ac00f802500521532445c9bb13a2075c49b88099f8e155a1cec9d1101226ea1ccc9bb13a2275c3b38399073a20260ef88fa873b27444ed802b003e0094014839d139a153608b81dd0a990e761a8802b003e0094014926703ba22742a681d7126e3b8440489a88733276c4eb83510fa612ac21384a5084a222c1cc89cd24ce227478b839d022a26541c289a91dc216dc49b889721b2273a1cec02b003e0094014854d073a25aa1ccc02b003e00940148117023615341cc8994911710a4015801f084e0094014855f0dbe315c362871313520e141c48995023a1532408c9372772273a2ebc20d076e1dac2eb820d076e1db234cc88b0cfd175e2eb820d1376275c88d86dd0dc2274c4ca9147113e1fac758896a8baf08344dd89d511920bfa106c20d0eba1cfc10683b7093e129427d88cf119a275434c85d713060adc4b545d7841a1cfc25283b7093e13ec467881106be175a467c0ad093e007c1e18737118f02c451b4811841a0edc252849f09f61cfc0568429003e109c01292730e721cd403c8f3b012603ca34cc20d076e129424f84fb0e7e10a4211842718fa1ce439a80791b761a6411e822f0c5e176c36e8b2d0c1a09a468b4699884a45e419486988e7f1cfc056420d815a083439fc2d7231108361db820d094a127c3ab84fb0e7e260c21284291d722044460c22b0c6d2046256849f10223ad239fc9d9041a1d5c4ea84a5076e127c27d89d1095a19d44b5865d056e1714735420d93b20edc4e880ad0956007c01284a513b61c0439f88c10b62273c2c889d70ec61b2417086f9113a3d448fd88d3244a260c49b89a923462c140618093041923064ec89db0e022744056802b003e009401489d70ec61b2417086f9113a3d448fd8649130624dc5fd93b91e9a105c2c792250b0226a41da854c8e7f27644ed8701076e27441af88c113aa1f4c4eb86c90e7e231c44e8f5123f619244c1930b126d231e8a3939d132a23ec09b80868e7f275c36489cf0b220bcc39f48c1876e19ec3b143b7871a0edc4eb88c713b61eec1a88357069626ec47d89950ebe154404389d9139a04dc09a89cf118224da3ddc9d713aa276c05687bb13760b743af835f13b21b2438086fb113a227c7a8885d200a260c1f384170706233a3ddc9d713aa276c1fc87650dd622a43bd88dd070623844d482fb0e261eec4ca8429084e1b841ad93470d8a084c19f8339124923861c3896a91bb0f5c20388c9858625aa463c3b713ae1d443ac89d913761b241a886fb113e22a43f5877b1192231c1ad8363132a23ec1cd8d44919302b415882d312d6260c1cf8e2e918f0edc05688dd010a275c1c689d50eb226ec1a8875113b21b2421484270df622a43bd88c7119217f42fc82711e4608ac4d48983057a4a6a464c38d13aa0edc4eb875113b21d644dd86c906a21bec46488a5111e02b4042842512d60b0c73286831a2a237e6229210918f275c36483510df6229444788c713a923764eb838d13aa0edc3ac89bb06a21d444ec86c911ba273437d88a5111e231c4eb838d0ea22764364875913760d4437d88a90ef610a421386e31e4626a494d90c512d5237647d89bb13b2275c4ea9359114a227c44787eb23da265452988c793a619644ea8429084a18bc75c8983057a19fa1dbc9d7071a18e44a883b713761d7c3ac89d913b61b248fe8701113a227c7a8885d200a260c2e688c691a70f8c2cb9344918f0f9c05682d713b20e344ea88c7119f1cac464c65d12d5231e056838d095a127c00f8025070639e404980f3102319d403c43b792a20d541c689d5058a0bfc1db89d90ea2276c1eb86eb11521dec20392730e720e0c36e873b12d60e1c4d447bb872e25aa1dbc3f906aa275421484270e3e47f43688765113e22a43f5877b1e1626a438c8f23069e1b8c4ca89cd07364a2a1c6c9d70ec21d6c3aa89bb13b2276c1a886c90e020f5c3dd86fa83f7278c4eb842d13fd02b61c680ad03f610a42138751076e23ac1a888cf05f21b8446488ef07ae2044203838311a61b1438988c691a70cb463e9023268d204640888a1076e3c2447548c9876e07ec1c6875b1191233e1c681fb0ea223bc1db838d03f61d6c46488d3076e0f5c4758351119e4d4a46dc2f90dc21b12467c397119d23661cb896491af1b8488d876a91ab1cec13e48d193720e1c4bd48cb87ae0f444dc438d871a23aa464c8cf058623a2463c8cf070e23521c6c38d015a3f3c08b811511be235c0fd835103ae236c469926711961b3444f8ee10fd623541c28304876f02b446b438d815a00ac00f80250052235c46481dd26610c6645486ea815b07ec05688db0dbe0e344648319093e007c05584ad00560edc2148427118e0ecc36288cd864a0b521d9c32d0672105a18cc49f003e0e3405580ad03f612ac214802b084e0094252802905621d4c3af841315aa236c99888ef11921b7c18c88c707661b12463c4ab00521c4c0b88d4c871b0e340fd875f11bd0e3646c88dd11a2047446688eb118e234c46a88cf06ae0e34a4948cd83f6234436f84270e7a16f421482fb0e26233436248dd815a045c46d48d983f61d4c47748d1815a236a168c6df223502b6168823d03f6127c21484230056007c21380250052))) (q (ReplayFast.packedGroup 6 0x94e0e486d502360c54506834b0dd6227c3f5830302360c54506820d03920c04256849f084a094c22f84650cea25d46b38e831e5e225468d8959050a09b472a43158236129424f84fb03920834271831506b239fc1d1897686b31db420980ad095a127c00f8675281228da18ac1c90daa08348a3889f0fd60d2c271825306070e0c182425382361db4252849f09f6072473f83a5074602b4256802b2052244438c91e304f224bc79d81d511e9072608d820d095a127c2148427094a0c0c129875909f607244cf93911332268427186f9114a227c447885d062a39fc33a89630cba0e4c341899105023c8c3008e46862b104c1c1899f015a12b424f801f0cea258c51b865d01621cac1da870513210726252811b093e094c3ac84fb0de602b4256801f069e1d1c0e483590dca109418a8213071245e4a4c833b010e1572129c30302361bcc106836d13260d3c38c89a70712420c129436d86060db4379834f0e32046c106838904a60e7c1c5896487230ca41ad917886db0c0c1b6811b133e12b424f867512c619741cf8e8286db0c0c1d389930236267c10689a127220d4437d88a90ef62294447889d10de0e0c1b6861f133a0e4434f872112c60b0c20386830642117c309439187060e4432e896286db26844cf8429084a252c31b82c51d720db44be43a78706046c106825307110e46364835122721bea129c429084a3ae41178253138a28344c5895905720db2129c6f3069e08bc21284291d721c641298981131a25fc4a4932723f9094e1178253057a0aec4a74253884a10a4379834f0c32088411787190dfe0e444e3894f0d920d54129846524990e461b689b512b60d343fd897686db1b241a88f490df50c0e08d8429084a283c50989a3060627241a8836d07060e2475c822f131e257415e8e2f1e6a4d5a1b6c36d07131b9425684291176084c31b436d8de60d3c4e48719136e283c21484251d7208bc4c782bd05ca420c72a43038de60d3c38c89b70dca046c5078a13085210941ac830307060c540fb821312f2257431b839105823ae4494898f023a4a244f243038236283c10680ad095a127c00f84a50eb227e427d84e31cfe072620983bf0cea231a08dc7570eaa153408d8403076d046e1b6854d02364e440e488c906a20c0c92789988607153408d81c90606077448a43038a9a0db408d81c911920d44375889f0fd64e4418241c98a9a0e9c0e489f703be045c48441c986da046c9c8854d06a21bec1d3836d02361f4c2a686f30852108c213889f0fd6072437186c5071207dc18188cf1331072644f885d114a21ac2a6836d02364e441db80ad119a07244cd85810e561a7c2f4820112c60ad44be925d03ae24c22c0c5e30b01233e0ef811711ed23363f589f313323ac44b745818cbe27ba1d3c36d023608342a68581119a15f41d348cd8a9a046c1db8629119a252c15f8962919b0f7c4ad82bf12ed16069c889e3132e0d4492743898d0a52ea08dc36d041a15341c4811b023a0e9c2be89e306a21b2437d889d0ff20dac1ce87190772478c0eb9234873b26ac21689ae823715343a7838906da2334106811b0b02073c1ce4581923a10b4491438986da1534379834f0e320e2446488cd119e15f42c0811b1239233e36483510dfe26b449083d10df622743fc8f58919b233448081d9124123362c081df11e123264fb81dd124d0e262a6836d076e0ac41c4811513ee077c48443898de60d3c37f86e5015a10a4211801f004a0d4436481150df6227c42e872b0c9a183410986910126245a1b6c54d0e9e1bcc50989f906a21bac44e87f90712232446689b703ae25141fb83df13460d3c37f874706d923363a786f30e320d3c1ef89a291931d3c3799083136e1c641a7880993460e5c4bc4389841a1f4c3a78a1313f20d44375889f0fd622743fc86f30852109c500842d13ca20244d186e71e461b144db86ff0e8e1d241b68389023a24a21b6c3d106da056c0eb81df128a42f448548098e9e3ac44bc454d8fa608342a689c905a20e64855454d937e08344e388c9138219e444f87eb1012233c2a64809938210b44de8429084e3c8c3738808919326fc364871f0852109c46643b78fa610a421383b7137e271c464839913921b24466c6f9113e1fac4668f230dc615f44de48cd93922334467c57d137a160408e8918919b269c38289931c3e4a544c984290846387c2be9299137a07dc81d48c9876e08344e389c1085a26f433c889f10ba23343e9842d137a0b4433c889f0fd62322466c7d305a2272421484270dce3c8c4d3935b12d123264e4880993260d2c96b89688a9b264c4d38e1f0e0a4a642f194be876f083421484270e9e0edc4fb89f906a21b242a689f30df610b444f88a913ba1fac3bd929b135a3c8c373899925ae25ba2a6c9f70e9e27e436483510de61bec44f88a90fd61dec94d89ad0e320d3c4cc839b26990ede106874f084a075c2a689431f8e27b41db861b140e110c34986910b8a39821dbc54d03be24240ee8927022e0eda2a6c1df03ae08343e9874f0de602b4214842706a21bac454877b0a9a175c40488c90e8e1b1437386e30d261a14348807901e602b4015801f0aba021410e820126cd23261fb86930d0a1a4403c81cb111704d42ae480986a21d3c25584a5128a16cc94d906b1265175e7e3854911e515360eb874f0aae) (q (ReplayFast.packedGroup 6 0x46c214842707260bcc1a386e510e649cc0fb86c50dfe0dac3b28713072e0d5418c877b0fae4f5c1ce8321139625ec4688b44873b0d549eb832117b10e5e50a89c712ee26d446583870e823d4c5a2436b83aa0bcc1a386e505620bfc214842702360e4c93986c50dfe21cc0fb8637041a02b400f80250052109416b861906760884043809306d6307450a898d12124a4c03a882086d70d549f693d685e7046c0ea839305620bfc1068429084e0bcc4a3895b12be256437292730d8a0e5c4ae865d06d50e5e37f8959056202b4389894d072e1d7c16b89531292138c949439787ba251c158894f06a20e1c4068406872702b4214842305ba1d9436e838584c61832179c4230056007c4a3821912b6252c8f0895d07460bca1a3c11b015a12b4211802b003e08f410c91e125061d92108c429084a4fac73c41fb83aa046c10681fb04221d942098383015a12b424f8675068e18048c491b115c62d0a1b5c49f094a109444883a086970e4c5094347893e12b433a8429084a22ec0fb821304d227bc1a5889514260e4c1a3434b884a268c4cf865d068f3a842308d38842307ec0ea84ad0852007c93982110d6a4e1445d4211823607ec3b281d5095a127c214801f084e00a4102821110e622ec3718f87076a049a179c95d12be251c4a589590e021974a5f4251815a173448b4211804a00a4108935c83f707542148423084a1b7439b860d03f6098c7c08eb70c6d07ee0ea86dd0852108c39b860d093e1294448873700f202b424f8a3701e63e0c13483c526b907560ea8691094a075424f877083ab046c0fd825103aa0bcc3b541d583aa1d6c0a041fb83aa07ec37a862f0eb60d1c05641fb869607ec0ea86df095a10a4015842717dd0d2e3e98140868f1bd45858c5685e71a4c1a542df914e04bc3bc814a84a307543ae814083ab075408d81fb015a12ac214802b003e129421282df0ec61d9c170868500f20d2c039836b0a9202142d88635176e186419d8221010e08741c282f304a227fc4f48a0112aa3b3c49f42f3934626844cc894b12624cac32488b726bd094636c825112ba256c4a9892d05e61922128c34704a10e1650a8a03134a483c4af436b82360b7c3b1839d02360b7c3b380ad0ec60b843428079095a00ac8d8912502360b7c3b380ad0ec60b84342835f093e007c51b9409082d0b7e1b582de86b30ed405842df83f61544106811b03f61d94349834b015a1a1451b807903aa0e7412e82df1d06400408e9189216a0f1a16fc7650d0a1a4c0568a37093e007c05887650d0a1a4c1a582690b9202b451b80790b7a047416f93670bc6280c4ff89c113362e9c1eb935285bf05d4212879b04d2146416f835908be37442b18b4086b333bc8798da885bf05d4212879b0a32064474085871cfd075608d81fb041a02b41ac83850eca0e5c1ce82df06961a1413485bd0a3210942e4879b03aa0efc2f183a6877f01e421283bf1bae39ac74c90f71d450efe212845f1cca3a746e983b7830e161a0ead0cf023a07521d3ce4908be390a1d0cc111d4d0e7600f8025012638541a5439786b215440fd438586b20dae3b0814086b3046c3b180ad0ece0b841a58383095a00ac1ac8f3b224a39e21acc4ab0ec602b43b382e1003e109c01284a5084a024c1af8417066e0fa42db9434869702b41a2c0f501e61a1489e41fb82821a440a0868502360d140fd820d13ce1b240a089890d261be403c80ad01e622743fc8f51069600949dd434b8e0209748fd8985055e3ad41f690ab06d60e721a2c1fb041a05043ae90ab0eb6046c4c48427084a155c44b858f07ae0d443a18451117905061a586388237050408d8345069708bc31743458282046c31c4305860a118422f8d30860b34b42328e9884a7130431c41d59382240c0ec8922839310a421388da8283046c0a081d503921d4c4e241c982820e6417d811b03aa26cc379870d069e267c0e486dd070a10a421186bb265222520eac11b039205041cc82ff0de61c341a7849f094a0754161875109f6300c4b182fb04a60e144b242538dba10a421188951cfe07dc39b860c83ab07540e4814107320bec379870d069e264c4d386cf0696451c44f87eb20fa0c120eac753028107260a0839905fe046c5068753138e0b0c4bb4141823602b42558429084e07240ea875904a60e0c1d08359141a271c50989e3068a1b8c79189b50aa224242e4924703a60e5c9fc8943028226321acc25307060d621d0c253070607240ea875917e6046c0e482530db60e0c1a283a1249e28321d0c1c903aa094c1d08383074e0f7c1a286db07060edc48487ef015a0e5c203898d07aa250c2d491a2876f0d1436d8301015a47b43f592f7101e160c0e98397124e250c4c685a916090e9e0e48253058625dc1c183de87430e0c1ef8a12872f0af47174253823607240ea8759095a127c33a825306da3a0c1ac8393941a19744bb436d86020e8c759435987be072218aceb904f10c0e169827884a702b45078a13139225e41a882c3072e3cbc9a98e5512ba0f4c169898e83ab072408d820d093e129427d876d04a6283c50989f909c61b3c1a59147113e1fac18189f9015a12b40158e7f12f240a41d0871923e224a40b38279128a3cec0ea890a84a7046c0e4825313ee0c544fa84ad093e19d44b7865d07463a0a18ad147113e1fac1a586d50605) (ReplayFast.packedGroup 6 0x1baa1a2c11713a217140ff811713aa08bc0448789068a108c4e880050b823a2a1a2c7470ec508be24f84a50ee1084600284230421045e2118117000a08462128e88822f127c25282110aa213ec0028423045e329c31c86e30c6e127c252855109f610942a481ff08521e2412891791d6e0cd483781550a921e24128802b084e00942528117068a0354a4a82d8868b02b480080ec845f127c25282110aa213ec0ff80ad084e02141ca8205093e1294108855109f602b4042822f0a92001421484230a520504306861f04c653841a2422f800a108c117421184221b8c0a0422f9a4e118c7464211893e129411784fb04220db600284231d1d084624f84a5045e13ec1b6800503fe0e543c4842508460844168876b084e10a439a86ed0e261ce405684631a4e0e8416e8d110cfa0a244ba43a18c6e12b4214802b084a3adc13f42118852109c1088762872b001421184250f5e323a1b6c4290846009475585290282183432686bb03fe14a4012849f0852108c21393cb040a1832117c0050b9a108c74780050846118c1178d2885bf0d5c79986ea845f001421185cd194e07fc29487890a8a0094868822f08c60b7c4f688ff06ae1bac44e88a71ea21de40a5812b025a24ec37f80ad24ba261c8fd89f10e92130216fc4630886281c482835705be1baa1a2d20d13d50b565e98463192107fe0028423193d02260028423191e300c56a4005800a0b5404481ff0eda127c256839501120b5433780ad09ea0db48e48344873b130c58891a908910e5e2618c4509cd046601a811885ab1a4c16a4395872a189c0024395872a02240ff8adf00090e56214808903fe1d9421383950dca08421cac089000a07fc3b68555003e00a4092430780b64b920ffc0ad03fe0b8416ac0050d0a0db20ffc089015a12b424f802b000a07fc337928306d907fe16a800503fe047404486e3095a10a4015801f117618ac10c41ff85aa0e740448763095a10a4015842703fe1b8c89d41ff873a022424f82d5000a07fc3b184ad0cde0c1c1ca841306d90e567418b23072e3af41ca4397895610a4213802902e23c8c373891507462442183c089239107fe0448a1301120e744fc82d5000a0e5c316855312ba242c3138a011e22227c3f583a10112257450086cb06aa268c0ff8306872f001416a80890aa6242c1ab86eb072e22921d0c11d03b624a21cbc7d50112001416a855312160d5c1cb808912ba02b4256849f0cea25e49008dfd06da0b5c4c74397815a022400284ad093e0b741cb439d85aa153c00242d58e7e0b541f5820d0e7e0b541f584ad0056007c0148e79073a0954093439d8e7e12b416a83eb1cf200ac9f743978cea0db6056849f094a22441cb435983ee47ca192c32513ca24a42bf89f8864b2fa4887891c85ab0b54056800509ea0c9439f8396841b007c0148125041a3faa14ec34b053a0d644c5865d12c10d661b6865d12f625b41ac88f486db28444f0890706b31c048fd88b726b10a764ae89e5131e25e490086cd05390d1605684251d4e3a849088ee5188a36440718d38864b0b5404484ad093e1d8433a42d5800a02b404482d50ec60b84247834485e7127c00f835885ab022405684f70ec5083600f80291f2502260448489000902261798089041a1dac34282d4841b0db41e1839d05620ecc1d0820d064a1ce21d0c0ad073a0ac41cb8004873b0db41e180ad000a0bfc39f83b30e720e5a1c9cd01296233ca1b6c2f3011202b4256802b07261dac941836d000a02b41cbc48f122d0e4e1b682d585aa02b4349891686db1a141798089095612943b58737041a0c9439c86f71f4a4004590892b1242247c2c88cce864b0c9417f82b1082d0bce17980050052155400f854f02410bce3ad82f30dc20f14256802b11aa0be4256849f0e7219cc19685fd26910c564e382bf12b50bce0028555003e00a42a781248113001418a80ad01120bcc48b80ad095a00ac1814347a0fa269c46c8990862b1bcc38681c905e64d74190874f095a10a40158425062a18c2190c4290846390218cc553023d0bce379831885ab123c0024251895612943a385b0842312b4015913a83f717f4643411b823627241b68992823720241cf8eb2800b0014349849f094a22440028685023507560c78f70823702b448b811b004a434208dc0050c520752002c11b095a127c00f802503f60bcc002863705aa1d943b186750422024c12842d5805612b4002927303aa1b742148427003e0b549c28bee85ab0014939842306324782106c339065e1ce2002c39304de02b404282f303f6075408d8427084a00143b1832106d6172437183371ff100161a381fb03aa0e4c13780ad010a0bcc21484230dba1834002875f18ae0b5439c400583aa10a41a384230dba183438f849f094a22440fd839304de4d2405680850236176c106876b0b7a320c39c86f70ab614648c1800520fa3222002c175084a1634428885510b63b2477d8fd9086a481c002803b1abe41640c58c3087270d1c0ea82f303f6046c1068429084610948b4836b0dba18345ea876b0b9a3cfc39c8325066209c21b5c3810ec90d1e17981fb03aa046c30085fd04d2099c190834704a21daa1a3c0ad093e12943af84fb122d0c863b28417065e28ca18ccc830e710bce15882ff093e12b417986750e7200ac056830324e50bce15882ff03aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2682166c2c11e5e4d7c4d188a50cba4d52128ca0d1e5e267a117c4290846007c35a93850c19083601480250c5604ac002842312b205c44ae865d1d2905c60128005095a108c015801f06421b743159385193e3fea095c029095a127c33a811d990600142118117993e1ce2014c627004b045c0128171000a108c212811d1d110096002842302563a4c212800508463a240148691000a108c74780290cf64b3c41a8ecb283600920fdc18305260292012c67b000a108c3428e95259e20dc6a88693000a108c012822f041a475c0fd93cb1c4108be00280ad0846035c6e6420d800a108c6be41fb85164c920b8c0290b8a0e344e8412b804a04ac86841418572271a095c4ab094a17247d280290fa602b4256802b003e0214137924b0a7604ac6aa85b707de0fcc13f413396760d3a095c5c900521d5c3a785af0abe24d42eb890103ae23e208ec4631a51045e014800508461a447474087800a108c72f4029800a04cc2e484231d260474117800502661724043852b022e152c0b8820d114a20ac25293b9004a00a406a812b0282119c26186f703f616f4056849f0846007c213830719d63aac49e80931b4a038c11e938904a208146e542518cfa48dc1428907128220f40e9919a82830014211842508c63a14a668dc4825700142118e8b08d253346e34029822e047409980870a96109c21280050b92150c19d832b277208bc2de80ad08460a54192823d05a604ac03980f5028209c47ef82511d163a34002849f0846007c014812103162cc41e58e0484a30014211842508c63a1474384c50cfa48dc4838941107a074c7bb82cc841b1c9c375835711f904ae08b811d045e001409980870a9617240b88325015a0b4c9dc84230256241c47e88f30e4e22747a8820d11f2073c478825105a2062c47a82c30282035c9f142d1815a0b4c07a88f5000a108c0128eab1ae10946014801f024a12b40158bf8841b1d7c3ac890b121a1c041f18740825704cc0438427084a17242a1812b05be05c6213842502661724043854306764ee42a58117128605c48bc8909066e02b416981d3041a271a0b8c133010e152c48480050b924ee44a18a0d084e10942a183370dee08bc0fd80ad0846009425280d502e2074c4e3875f0eb20b741b5873129c23a520b8c133023a021c2a58909000a17249dc89430846007c012809312b601d469281a519d5021e08e822f0266001412880870eb21d4408b855b015a10a42118427084a462475c82d10c6e18bc1c4836305a6046c13886ed0c023c8c1e34141800a108c2128d111cb2118c72b4087822e156c0aa8087022e156c11781fb02660474214842702820b5439a86dd05aa001439c842508461d7c25684ab005600a4376873b05b205c43ba42d9822a0d1a16ac0050846109416a8c8c810f045c2ad822f02661724056876504a20c9416e80f501e602b400f8025094a00a40a78087024e402c17982d91e760352192c425095a10a401586371d6e09e2179c0ad0826064407a4251822e4f9a09bc185221904ce0028117093e301c25284fb03f604cc08e80ad0846109c01284250aae157c3b68763112e04dc1b080870e9616bc3a3834104a20c9416880d501da062c0c891f1206e1bb2168c429084a3ae44604251822e127c25284fb180e07ec0998763084a157c0568429010a31748c4421185e609fa0fdc0050846329a099c117084e109409987890dba155c2af8897026e3bcc25584a50ed616dc1b083e9124904ce21384290e6a1ce4357870d022e02b4211801f084e009421285570abe1dac44b81370b760d840438f3b07d2105c16e8ca52341047608b849f084e129421289cd13aa07fc08e89d70d9a04cc27d80890f12155c108889722361c4c2c789db177226a2099c117139a275c36689d5023a07fc11786f9011222743c48f510dfe04cc88d871313b626a41ee87408267045c4e689d70d9a275400286f9114a21ac2e4822f118a12b424f8423083210944ec81330cde274c32c85e71d0e3a3474885d30986158c3c5413393b204740ff89d5045e02243c486ff022e27344eb86cd000a1be444f885d0b9216f4211842503f625ac32e8e871d1a3a4439584c326e6160c1d1839f106a20fc4ca89bb10461f1c1c4875903d2079430789db06ae04cc22241fb823a07fc4ea822f01121e2437f8117139a275c36680050df2227c42e88430b92127c00f84270052109432681fb0e560e0c28f8509139e152c2a1812506564d22108c9d1022e27342be89d8823b275c36386f9113e210c452886b13aa1b1c08b89cd000a007c014851f0d4a14244e7811d13b215f44e8854b024a1b944e986590bcd047636380050dba274c2f3865b12d5045e294811713aa08bc04481ff000a108c00f802504221e2412885bd0b9215444eb88fb06ae04743dd82d101263a2c69284c309ce18dc41a860f23b904761ab8429084e1c343ac8f2313b226ec4d486c907161bec0ec889f12361fac08e934d13290b4608b82510aa223ec4eb83570a8a273c0ff89d5045e02243c486ff015a007c01289db0f76165c0498951126e4d5c44e8f5123f6260c061874101e60f5c16b89ba84a307fc08b89d5045e02243c48005084627441a282d10e26276c4d483a104a23a2c2c88595102109462c78251244a152445e89d711f622841ca43a1822e17144e8439586ae) (ReplayFast.packedGroup 6 0xed600284f2827b001409e43b3800a294209dc00502750e9e0028b68874700143f643a1800a3d121cfc0051f850e660028f7c872b0014387438d800a44ba10ac00504290e2e00284b082130014084402d800a00b21c4c037183616f493e4387847a097413782c90f8a405a1b6c371055a09ea1b5c29521a50d8e13493dd01e24bba1b0c67d17990c762b8831c86af176c384435584d23e821a8c00500be07bc78a82650fd90d3e344834b84da123c1a3ccb921a10d161308b16864b4b74217944686434a7c14b8f291e810c6601e818b0202055443d909e862b055493443038ada3cf217cc569013a16fc83c82f7975a1e7a17ad30709350bcea5e827c85c340fc80842df800a011c78a913503de19dc06380c116d200b438d85150be90b763238b7085b31c7c5da42d5a232353a166c04b04c6086c31885931c290956023908d04c617f412a821a853b011c25e8689209e098c87f42558b2618c2128c225210108ee2fe8676845f0624442421d8e5a41d2109c55f03921572108c59323ed08360768a268403191c13f41ff85ea0bdc3b741fd835a133486041d183a2075c0e981cf15110726371850a82e31ca44294141806a10d2099c5192599047672d80791b6d046e02d84cb179d045e1ad8213269102b60028233047200b2043c4631db500ae0bb9073212500a6031823a804b0dd413f401f88de49fa002c01f023a001200fc11b000b009408b8621022e021c4b980250c5a255c00284231d2a1f4c05684ad085200ac00f84270052086c4fd81fd0cbe09e46288a0905b61cd412a4117810e009408b862b0c4a28144b989fb0cb6072208bc087004a0014056849f08461294099861d140a07248c4811705ae07fa08bc133045e021c012861d12e628144ab81c90cba2824015801f06420864128839914161b741608a071386045c2a789df23ca0e1c39d89b0826710a421286311d6e4622095c0dd1cad045e17c88d70ed9021e099812b010e001421186bb022d04ce04381c88257021c00284231d2a046e01284ad093e04cc09540898632049a043c025010e189c08d8975010e00943158005093e108c25281ff010e1934044832103ee046c01280ad0562050416b8977128e08bc112839927ae1dac3eb854f0aaa22a44b6935911e90506043864d01120c842568f128113022405684ad00560504941876c8283022415880870c9a046c01280ad0aaa153c0a082d712d225dc4bc894711ea25b48fe8225113e2b243f581f723da21cc4b14141804a153c2aa864d053a1d641724089800a108c5f894e0810f0504043867b2391021e04381412391021e0a08089004a18b41008171041a08440438005084625741238d28841b00940a0862d041a0224108c729000a108c73b420d800a284c500895d0d9608320b8c48f004905060b881410403046c34989748283022400284231cee2fc40b8871f0112193408d802508ba10941b682110c5a1d3c3ae8087028232d480f84e907fe0fec41b883d1eb63ddc3328669059218fc436886f10ea227445f929d0e8228520ffc89129c105c6307867b0236001405684230c622fc4a7082d312ee25c44b0867922864d8a044c49f0852109c2528171040208440ff873511220222108c11b12e9080600284290846109c3e98c9f0e6905c60128171239218b4100821d059a009431681f70c9a046c1a88211113a21bc4a3886d12e1087608d8976828308740a0895a843b0874166c9c12006253a10ec22705720d444aa929d22863d02108d38f26561bea100c02502e2472405684f70cf6046c170808707f200142118e8f040220dc41e8d511eee475c1658295000a12b4211802b042235f2100c02508ba001421184251f2213a20b8d1c9004a18b4015801f02e20c3c10e4171800a108c71d411b804a001405684ad093e108c015801f023604ac0b881c913fa18b410d827904fa0b6c8bd80b104aa0ee41008e3a84ab0014211824d1c420a24716424d851e2e4a0e4c423000a3a520b8c11b0256183c00284ad0852108c015801f084e05c4318824d192a325c39a8e8304aa38e40e4821e84ab001405684ad084600ac14083031cb90936256802b049a0b3412a82d185f609f212ac0ad095a00ac1818254859b093400284ad084600ac00f821f04c631ac0e4ce7b03910936256802b003e0a24142824d043e1b8412888d4849b00142148423084e313c7168c510e6905c608d812b004a0014211802b003e1f4c3168e950e9e1d74349821b02e2095418a82bf049a270212ac0050852108c2138c6b1c421cd41478e54849b001436581fd041b4d842e8927b0bd505c608d800512aa256c4af894f0d9617441a883d70df62294454886b0ef617ac1478285080d04ae256849f20c9046e095811a8267189c33a411b841a08f4014811b26ba05c41268251026612b401582550da10946256802b279905c60b8820d047a046c1178029000a10a4211842704a2327c39a8e7684a308f4015834b16fe3a0a0b8c029000a108c1c1824d02e20d2c74a424d841a08f408d935d03ee08941aa93ed0052009422e824d1bfa0ac486282c1131627141f38fea823700a41068225000a02b42568429084600ac190860d10e61b1c168935f114a1f54128811b04f20b5c1668281051238e2166c00508464f5c1478e5c84a30b44166825085a30014211834b250a)) (q (ReplayFast.packedGroup 6 0x654222916089cf016c2e2803d0986424c0cc90e90f3e1e8c07b8fd11faa05549d992d90a324c8c741419b88be081401d9211106e066c8c644e580b6171474a845f295a5244a5881951d52470c70e44a580b6171471c845f295a5244a588195094911468b3845089632db474144ad86f23ed2228c08709ba103221fc05f087d10366ef84df1d2907fe5b68e80832f1034633408b80be035c01e94c714b2127498c8fbf1fe610fc0458b090c4e290c1ae8bdc810f065c04381ff08a1125e39480490976442c21d85190bb6125c3c144aba83644c496041ff80b6118c82191b3292206540e6916703fd0d361a68ed30d3507fe6f291c31c6d07365e288351d963b4441193a1044e1bbc23184c3035620e479b88371fa2410c0cf81a300b6524404d85c5083a00cc92290bb03fe09240e690ee894b37b48e18e4a893f38248e18e90810f065c0438451a2ce34a2214c7291f790e4e77a8cf4810f0e4c04391671cbe3bd46e644258a321e0a1c9d1671c75065e261845f0b8a484441b883510323b2c41181970166026c02d949129622ec476892f1244e49bc0ca81a3044e1bbc1cb8425271a0e4c8e18d34832f065c2149211106e20649c68d392422117c01d82050bb620e479b8835104601549d0944300f510a690888391e6e20d4411883710321714158834f1dea33a21a7c45f00aa00d48dc93a100f6298c219419788be130c2e29211106e20d441c88191d96208c79b8197069e026c02d949129622ec476892f1244e49bc0ca81a3044e1bbc1cb84259a16470c67b4397883a00d48dc92bf03fe437c94f434f9032137403c845f098610746d08ce91b5a30546098055006a46e495f93a100f610cc0a285190a36090c2f0926907c6364a0cbd211106a208c76588371032137403c845f0986081401d938d0bbe10c40cb805b29223b44978922724de044c113884b10ea18420cbccf3010e36e204ec197069e027217cc01b2329080ea3b9179046608dc843409d832e027417c84290d12118c02a8bc5106a20e44118f3727421094307803300f608f41018d7c85f3065c04e8ce508be1a242e28396840b117c908803b1f95027625e80970d1245dc77a8451013a2f4c1028ceb00b612f4261841d296a2dac3de8cfd14da0be4692409d897a1714261841d08c601545e28837106a20e476588231e6e4e840d586ef093e00cc8dc807b0292051c120809d01362ec4a4892c903fe07343c98bad109e1594297409da96a2dac536809c893f3694a588b6b1bc9114625e84c3083a117c9088837106a206476588230846114401d84330862176c2ef86730c760f8c24f809b00b65244978922724de07fc24d86ef0ace211a24fcb6b19cd114667494b116d633da224c5db07a511163d18fd525b1110e15d8b74885f172451840fda26e03f489944279dc60e2a1eec18709ca0f2207ec52b2785021e5e280fd010d065e0cb83dd084e43d46be4427a1ea130c04b8427260a19ec2178b1d1b62016c63584bd09861074a5a8e55030e2daca608df10f7a0be472d442f8b8a43d498d8dcd193e12f4a5a8e77030e3e14a618e92884f20dc41a8ecb0f6643d42618b1d084d027625e84c3083a2dac04e8d98884f373445c8b6b1c150f760cb83dd084e2f146724427884e51346b44429a89a337a213c8391e6e10940438ce4884b51346ae43dda2ee0f745e28d2887bb45dc72f88391e6e1a141ee80871a5110660ba91de87bb20dc7e885c5097a52d471681870c8e2dac33a8de50e3e1f62190c7371ef10bbe0c38d968537061c0bd8cfa847f03cc8ba4197847e065c01d8d652636117c6d794b116d637ba0cbc23f0536117c9088837103210cc0cb843085b320dc40c84190865065e28d85190bbe17942ed9211106a208c41e8f77106e117c32684c3032e35bc01f81550336123c6a4805f277608f416c867b1ab218ba16ccc0d18121714261841d258e35d416c93c91aad0b667e8817b0ad20f8c83b8588832f146490884c302aa49a40cb8dfb2636464c6dd41978a32055493494b5097a146c908883f0f8e20f47bb883703362c742ed8fd10b8a130c20e8dc31b3e065c0c3856907c619ec17785888337484441a88231d96117c02d949117623b44913832124dd065e61388030b8a130c20e8dc31856367c0c3840325b24b1c98f83e30336065c122822324f21e4c355429b88be130c20e85c5242220dc40c84330862146428d8fd11aca31846328155296a49a47198def030e15a41f186530b1108fe11f80350076343a11fc45f0b8a484441b8819086610c42ed823f07ba0b6466e94b505350b6633d8519242220fc3e388371fa21714261841d19ca52d468f8187080607a40a292691a0615a41f185890c760b621eec67b11bd094622f80552742094403d423f87ba108c6729211107e1f1c41e8f77106e1714a5a823f053739540c38045097a130c20e8f71031633e404ec09d0ad21a145d6423fa96a17145f28be11a3e061c20192c7263e4b640f48245047e0a6c09687a90295108e9088685188910662ed83fb897a453a1eec5c507ba343a1f1c09d233d0f7622f8685072d0f562ed867b07a7471c83383a68797026457093790c9e4b3a1e3c0432896149c0aa85db16310dde1bb827c868f1a4c1a343c5a92a3ed21e1c26d05b60a8444343bf8b4616b43b5438989860e22002c0050cd5) (q (ReplayFast.packedGroup 6 0x26c6048c0f181a35f46ab845f242252b41ce9491106e20d40ca819f0346363c02581011fa22064765882326e215c4768926f2806089c29583971aea33943c1842904d214642b38517108e123c0aa881b0b9e22cc91d837d0d8900a69bf823b00b647a426183070052382c0558b151cbd00a690888351d963b4414a85c5295a065402d845f292247a41838269008e025c014832501c6463c1738bab0c4e0d12192cdfb238639c2014c05b23d20c1c22f9211106a208c937852b0b8a52b40ca80611d963b4414a839d0c1e130c3f981ef261a3f4c1328029191243b4700430780b60c1c6948e0b08c6410ca48819523863a4a183c5c500b6026c22f9211073a52b4a488837106a1bbc0ca819f0346206476588231da249bc11383971a06470c69b425184c60c9211dc5c50986373490888371fa208ec67a826904a236ec071918f0cc2066c6e1829d8ad210a2128c7f325cd08ee90888391e6e20d441188371032117c2e281f709864afc1a785190fe6502c6e14143817e021c0a1823b2756364211dc087017e050c6c88087017e050c82885c503ee35f41288ce482874dfc0a184e51bbd066e0c58d9e828713748288f01053a03ca05fc087033602fc0a18445010e066c05f80971b2217f411d90511782087a11dc087033602fc6c88087033602fc04b85fd08462fdc10fc04b03de44d478a821f07da086c1ad87f701b3019c1d140bf84764dfc05f84dd01b23bd432684c309ba01e472f8d290786139c06b8e0b031e409a06cce9328f234da05fcbc510723cdc41a8823106e20647e8864d0b8a07dc1838e932582036472f80bf09ce382a183c4dd060e01e205fc047031604040f790271f0600b425080bf1e19066e0cd80870766050e63f864d0b8a07dc26e8d7d242201e40a18837106a20e41588ce51032208c79b834e8337066c222cc7f010d066e04383b3088a066c6bd905119bd066e04383b309ba066c8288ce4888b17140fb82511af90ece11d83b30976111477a864d09ba01e426c80971a52327c9fa4445876612ec11d81f7098617145e28837106a20e47e8881910463cdc22287f3085215a41a78f631c15111625d81f7012e111406ccbc510723cdc41a8823106e20642e282b101b20d3ca208e76888b193426e8079178a20e479b88371fa2171423184bb008e3d8c73b940b0a324ecc61c8bbb03de3e8c98a43b384764dfc57e864d0766130c59883c39cbe1fcc73b43b3a27a3bfa11dc3b326fe08ec74a43b38b8a13740fb82510476066a128cb1110723cdc41a8823106e206422f8035257e10cc28e8250860f0ac41a741cd9c7643d4687419b89be34e2062c3290765027634483d2811b0a3c39481871ff9021e062808d013a021c04b83c3033611140e68097060e120c02d91e919ca303c6ab8d8f008629ac25581591ae90c1e0e6805b23d2025c6728c0f060e355a222c1cd0986111498288351d9645847688195052a016c222948f23d2130c6c78ce5181e355c6b780430ae21fcc5358d7506ea5272222c67d1add0f161ba92da878702740438d64860f09b424192ef289643443de83c30bfe008c1e240fd81fa0c1a1c3c155020206347c4424f832a06aea2587bd26e20dfc7da40c5813a021c0628d4882b30dd4918827d07863b5a062c1ab013a021c06280dd1add03160d58159011a0274043824f0b8a130c91b883d1eee1fcc33e8097070e0a1460780c51ae90e1ea2d8d5a849f02340d58159013a021c6ab84e71b1e08162e4927c82b3023404e808702b234ec1028d3e82b3137404e80870356137c6be40c580be4f049dd818d018a05620d5c08d013a021c2e284c3049e33940d58d6485db149c2ad41ab88c62f1401988352372208c0a284830356149c88b424f9aca066e1028d7c82b3017c1c3408d813a021c6c8408b86ea48c413e80c32935021e228819b010e022c0468159088a0bb45b68e7709860a3c20e87290b8a127c136824e893f1374a70441d8e52171498288371fa23d6c80742ed883a022a127c0e305d9056671d805b23d21714039845f242252b4a488837106a06547e8882324de056425280e304da127c57d8783253e212c24787d5049e2912252d1c31c4d056658a8de0811b130c3f98159088a023420ec05b23d2382a0acc5c5098648dc41a8ecb22c2065402d867d291e1fcc8f48def16da470c740408b811610740ac449f81c6127a176ca5d14aa1d7c3ad82ec883b081420e82051b99107606e8e5e840b178c102415989ba033426f8b151b4103366d280dd1c41022e2528c2f0116130c055c7f3011b2db473b408b812e129461782850cfa00f404684e71b3230e406b80cd0115023661782850b8a130c91b883f0f8e20f47bb88370f661fcc33e841d012e13cc0bd83e30c7602ac24e8dcd007a035c02f8ff31f7e0a540ca82c9011a078a055c03d09ea035c0ac80ab03223a0227ad4091b79056606b805f09b24b441c581950b4616b40ac901089e700f47038d991872035c8aa8cd1019a13045d744e78986171491b88370ac620d441787b30fe605ec0ce938b0f01129626e8e3b09be36ba0cdc19b08a34644043419b88a21294043819b088a2c5472e449f831e2b62222c05b0b8a117c102803b242252b41ce9491106e20d40cf88191d96208c2188ed124de4ebc9b1419b894a066c2e284e71c1212c40c38f85093e) (ReplayFast.packedGroup 6 0x16520fcc4e710bd06c684b856108a106be0298136806706b42df91b4802f119420d803300a6026c2df9373236a20dc41c81af0362206479b92bf0866491428d8249048207e400b45d79732487a2e9cb2f019d173e22e93728b774e4c9b945b58f8e3f122d8c17b033213342e08fc50b5b1f043df87b31d9648b22cdc4c7034a170c2cd45a98506308a2d1c0652909165e01f84088b2b46ec8e8879108ba4dd22c8d2a124a51616028932c8b03100c7ed457f851a0a0c72a4567898a131c6e8452d8996016c296456584d251722aac05f27762eec260455389824e622a6c1ad05c114b60cc82e08a2f069496c44f7a40a2ccc1bc85710a5213da28ac30f2519142e2e08f8489ef1acc1888577020206340934409820200b2183c193024d094601a916f086500a6183802883f74dcc69a41f182022bbc027830f081207c42fb91f8810f01fc69c4029805233140fd80871a5107ee7728028810f094404392eb010e09449e58063088217c413086930c3251da099c1fb1aa220dc3cb8eef052617148d5845d02650946043825109ba0d8a231c0ad0c3110de65c93ca882b4ed45bf440f8a4e0554091440986f2416c18b43cb83de00b21e2c1ef16760c6ca37802c8713176c3d5430798fe021a166c5fd0599073632283068357191c91841598be610da07ed41304e6434a05dcb3f22c1021e2318ee5198a021c05d8e3b078a07340ac8483012e43d462f811b01fa37b41c4852702aa49f42ad85a70355073605d80871c760f141e581cd1a190f2e06e90f51b590f161e583c5012e06142e2811b08122f2c67b944b0f7a176c2ff85ef0d8a0de4a728d04881311041a5c69306950f2e1e283cb1a1606142e2811b1bd6512c1c385db29ca3a021e5c05b2922117407ec18501f90f1668780dd1b5d03f602d80fc8713342c87a8e4a82b3411c6864133830a1ca43c18133209102ee04380bb082a0e2424180870176016c01b84c302b20a4414690c3030a17148dd90bf27461e443cb8195034a19ec7658fd51da20a541e590471d06340469a857107890f2e57790f504da010c741927305ca0fe4204840f03d2051491d41598712021c05d9047010e056401b80a30f223b2ca0d90c322c2065469b8aef17ce06ac681415989864e5433d826d006e028c3c88ecb2836430c8b0819510462bbc02d815928da407424192731f4217242f785b50aae1d1c82d415995de130c9ca867b090609b4939804314d617140c284411d52386c0ac8e811f421ca4a3443898176021c20a8087017600dc1e5838887cb15c4a0143cb85622b54694868904da123c93991bb0f223b2c7688295210e082c1728023003a07cc1f2939887130f2c02d80370986349c0c291bb217e1e440d288231d22123c1c443cb80b6130c32691d70f2235447658823106e46aca0d845d098634a474983898b920e2205dccc5017613dca268087006e06142e291bb1aa220dc3c8803709864e8c33d80dd09062bbc2208be71a720a9414883cb1a6e13642e4819705aa50ec8bc85db06760ca4824887d0c9e06540dd8f9b1a050b5626c825b04d60b52284c10322b2128428b44f7810e02ec67a8037098606142e293a30cf6120c136927300862bbc2208a6b28ee45e411b823304f102ee05d808689e70c2c09240bb998a02ea1e3c5bf1d250e2613686931f4251dc8d0860f0dc6408422640bb9a5203746e640878882021c77284410176021a102c7d1274902ee1c480bb040a331468b42059c5643d473991d71aa220dc3c88037030a0f2c1028e708713397c05dc38908c613cc98b82830f322e4469483c71d2a1a1464f8c9b1eee13dc05d8dcd00be142474993bb0b92017c11e826f04ba446486992d1052a02141638eed07f2319c26045098712118c2798b911a52130c98b82830f221e641e38e9509ee02ec6e685c5030a017c3cb8eef1faa20bc3e78aab0a3214242ed848f02aa00fc2ad849f0a56001c7f483011c160404092450988c613cc01b838908822e4469484c3262e0a0c3c883c71d2a208c0c28ae101324de438187971dde2aac369848f0d0a326464e86390c5e08f412e860f0c32173c32087f110d21fd42f3852d1d86003422640bb972234a424784c3262e327c64d87971faa1e44765825109ba02cc02d80bb052a0af407881850b8a506c0f48e93028a172477693d3012a298426083e5040113de261939489cb1cb43b243c7898613921c4c46309e64c5c3c8882f1d961e643e78283006e130c27b804321ea121c1c485c50a4e055493e855b0b9214ac7548fe9283638746ef810100be02fc1e344f7a62e1e5c77782831722130c5f18be7272a06142e2867b0cfa34e486a84b90bf6146483844f39c7613cc23144f58b8a06149d144f389e6513472744f3898612ae14584aa89cf35448dd44e5a57612ae33e9394894b14ac9fd449f847a0b1497c809288c7110404341338bb604ca228c4b90bf6310c84e8436888b416c86a4423a81a21da1b0c28b06c10fb60718efe8787158c2df8fb3259d0ece55f8db8873b0d9c105439785764912063c1ef1e260bcc063838a86fb13741a7c045047d0d160c88661061e021409143258e52161444143078ade0e2a128c09f00531104014423ba2e63e0a113c4d92879068e24790e48287064412840bf83d600b2014c087017e050c014809718fe352402d91e90b8a)))) (q (q (ReplayFast.packedGroup 6 0x14b45b68e1887d705ec0c88ab687b71db41f5876281df0f6c077809303fe11a436a80291aed11a61ed81ff01de1b9c2a243db9b160a2c2f292591fb21e4404c8079083611a407781ff07b612541b18a37007201e43728e3d1b9e224c09b845d0b091b96145807921f237621edc56326f20f6c41945e581263a3a077c5e501de1b660328a3709e117960498d7d0db21792077c5e50cfa07fc37280ef0dce11dc534846519c91b9e26280390b7e306a372c0931afa07fc2f28093098a16fc60d8631806234a22f2c46900ca024c747847b146e4cb2234c09303fe11a46c58631256e1e446998af11bb111a603c8e8e8127179423480930dc700a475045e5a4061794363d12b093a512c5c2861f1f1917962348d9101ea024c23486c703fe11b42f284c51bbe34e40d7c031035d17962b184c52602179469c46e1850e3eba36fc563237a46fc3c8845d29051b1e04985c303fd11a68b384688007000c00482048c931eac57c832488d3024c36f84690a8b00a46c244698a8a024c33e81ff0c9203c423490448c9307fc04985bf0d8e151423786df012e19f426292cf107a20d47bb882f02c619241428d648c93007c29e829518960b2411e914528e511a607880430b8611a432446d5851619f436a46df81261b66145867d03fe1b5626293948d9b040470946c7a05a151604981ff0a8a00a407a8d8519ca11ac26285c3246e20d4765882f270e35242b193008a8b024c07a867d051629620b1d27f02c63b52289c76d20da1daa049c0931d4d11a62a891eb093a46ba1e2c46f1876019486885270c3e3d9a027c04f078908be0c492d3045d0fc65bc82b917050e5626b927f187615142a485d5072a084a1aac1a520d108562b181850b824a8a107d0d102aa085410785130ab50bb60a283011f71024e8b38c7f05da024c0ff8d8b1a663cb43cb8eef0f223b2c3cc87cf0d8e03d4724944b048e4e1c96085db000e37641ef83090c3e292a176cc7f03fe024c36383f105da362a049d19106aa024a176c28b05da4c92049c46903fe1b1c0498e491b1600dc2b18cbf1986019402184870b8206148dd92a320a61e4428c864f0e5246bc0078e7f093a37647c586cd1f191b4e36486170aa5024e0498d8a8d9f0044761409382aa024a176c7971dde1e4404c90fd1d35024e04980f103fe149c1764603899a04da176c4870086023c028855b0a564b946ec4093890e010c02f80930d8e0bb412e805f0086121c9ea802d0c0629ec317460383d608f42ed8ec31c9111a624384690c06226a365c6cf061111a6363848700e610ac3658469170d1b3e00f86cd8c2e14f436485528d9720b445386c70a4e2e6c3938b8e8d8f0a141458d608cf306649e745b9868a2e12233c47b196d09160f7850f0a5204447fa90b71fcd07fe7388ea91d4a0914233867d1bba131c64987f303fe386a290ce8119262db4707446780f2119c749450d807a4532233cea5048a025c23384bb09ae11b48858ebb00d6115c30a927f039215242ff8395872a15143b187150a1a0e2a233c0291d3d091673882451d510fc607a8a58848b0914752867d08ce03c401483f108ee29a43638e4d196e14846bc846519c5148633e828b1bba131c9ca44678cfa01e46bc828b079f3dd49ca42459d4a19f404b824501ea00a4233848315020fc43638e4d0c061f6c2dc943914fa18bc24e85210a4a096413386790dea185436285f5113a1bfc3a483cf1ea21d1454146c78cfa37742e285a91b1d0fc633e8d8107e24e5a233cea5048a00a407a867d012e119c2368c4b09ae01ac93f88b11fba04fc35b8e4d0c061fdc31c46b7850a2962233c67d10164e5c6c042459d4a010c35b902d1c9a091407883ff82aa4112122cea500861adc2438c3b0c2e007c625902d00ca1104039842b0cfa025c142853d0aa61b247408b871736119c41688a70dd6451c37c83ff048a2df43638bc88d9314dc61d861518961cd47f8840b0a8a1d9421e87491f691ade33e80291b0217141458185264a4e543cc8d51092612547b5883724724a8a35acb6d06311aae01e818b0202427c854826f23411a9625d80f31e0d0d5630183548c8711ac93f44458c861914222469f9c8636146108e668d3706146b2468388a632c2339c03508ca40ca337c47724fd19ae01c92ac8cbf312c658465b9b864e1c68f4567a4b6009c2b3464981e229d2228c18515c2114438f8a288c8300a472b463590020ea22d4c0370b51179e23b85e70be918c601880391a4518b62f3939b08b5182e78a934f24c516c662590188a5b05ec296439f8ad216c21a8c39f06a10b7e64182de8acf1afc30545138036144a284c5270a110cf60a88eec83931bdc0e442f3895e0bca198c33106790fc6261856686ef192c1bb42fb85f60fc2315c5ed1455189e0258af68c4b0a1c62d4229832208a2305c6b729290e3e1c787e886930d24581433d86760cf22a1cc8b0c150f6e2b38e97099a373a089c11307b6213a286c6f30e2e1b14288850d0ab5144e289813b0a85188619c86b70fc244d230cc1a514c9184e3098dc90332381a309c1a5033a36622fbc4530beb43348af8340821b043400d93da8be700e461e45eb8a52048a2f3c6f715b9139627290750ec9179643291bc8bc32db470140178066005a2efc5c90ec50f067d79089179a1e4415d83c08b2b42148444451898e) (q (ReplayFast.packedGroup 6 0xa2c10b46ab885a1eaa34bc647216d195e0148db28bd700a48a58e66880309a477c4311862217aa1f0c4c71bb90f1677b82c6878741ec05240bd812602f473941ff812602f47358d6d005239940ff85c3098a158c1e18d1501ea46f48df81af0f221174a418db88787024c05e8e6b005239941e18e5d0b460f1407843c39cd600a4107c6d91cc902f61079167017908de9e58318817b024c05e80791cbd02f60ff8093041e39b42df80bd1caa0f0c11b9257034a46d468b43c39b6253841174237a4ae01cc2df81a516da071402b8dfa845f324c96f40bd817a495c6d840bd8ac64b04428882f0b361bc463c8059899a170402c405782f647a4a2b800b00ae40940c88f27158901660d285632582061c428885b1d9620bc00787c721964bc405e859f0c7e079402c91fb07c21002107c0931ade07fc11b822f0126083c07a86630b8a195c23583c300d6135c93f853d28b6174a32bc4c5078601e436f8d108787131468b81af1b75083e11b81ff045e024c56a869700f2017c10783c3008611e493f853d1876312c02f86d287873c7c001c1850b8613149ca93a30786195c001420f8052395c2428527070e43447b38df3047a176c0ce865b041e388a34bc0f10b46198e0148e668ab33d748eb44f38a4e157a11bc1ff012608bc33180f51ad61aac72c8d6b1a2646f43cb8eef155614643c88ecb270e36d407a8c7115aa013434b8e6108d622c48f7927f18760fcc11b853d1a56156487084f28d2f344c6b591bd0f22158c01885c1030a414c07a809926f2193c32b8a588cc71a5c6b586ab1cb2168c6b58e610cc636d408d83871be91aae2e081850ac601e401c921f1b6a414c3c894a9001e37d4327818d14691a5e51b8e59008603c402f8c7115aa1214365866380be12146b58527070e43447b38df5047a176c0ce865b041e389232dc2910d9e4b5230cc6f508b108be04981ff045e35bc30c8e54845f39546b585631f3a170411746199f3a184e2b185bf045d17c603c8dde8bc300d43bf4587833a339a258cced1802369a23dc33918ae39e498943fd808203ba1eececd1dd23c821dbc0510105091624782690be218e2077c269172d024e04980ef1d2a01e407781ff048a0edc6ef85bf034a46d469c43b7848a03bc1ee83b7005201e459e8dd2876f0f740ff824501de2cf401484c504d2123c1b183fd0f6605549ff847b1d0614641db43dd81de024c20681ff048a03bc1ee84b108f201945c2823d0b0e3f443d987cb0d6a13142f091931c3917860d285bf098a158c96793731c9e00ec70e817b27664b0c2d681e5085a004416182068b0f06942df84c50f3e1f0441b80bd25b24b3c15e8e8303ca2db40bd8e1c896300a425883fd834a00a42df84c5106e0ff496744b182aa123c2df84c51fa21ecc23d85190b0e4ecc0c384b11c2111ee0d2855b24d214ac70892e500164b0a1fec79f0f8202f496c82bd1d0607945b6817b1c210f7651b85a3005213146c18039026e0bb602884f0848b3a9c077c2ed048a024c07781ff07ba11ec33e92cf106e1ecc02384c503de0ff407985b900d600b407b87f31cee2db4286d3d91c1511ee33e847b01ae0ff223dc0290cfa131423d8dc5093f1fcc64985e11ce911ee33e92cf106e1ecc26288a301ee11ec3f98dbd16da184c9618d9888f7131430c43fd91ce11ea1eec1ff048a0bb404980ef07ba127c1fe867d259e20d4417883d1eee16fc2628d291c760a1412382c9052a11dc0b143fd8cfa4b3c41e8f77005213146908e350fe60a141238e75059e10141fe92cf107e1f1c41a882f005216fc2628b6d1c062e6c0ce817b1fd2321434b812f03c5127e26286191b990f7601483dd0a1a3a221eec029098a0f7424f86198cfa1fcc6498e7716da382a1eec4c507ba1fcc73a45e59c160a7473b45dda61e38ea2dcc0291d111616744849f8a1a37321f5c0350ce6119433192e085db0fac12281ff0cfa0bb420d80ef122e11ee4728205204e29640ba8657078511a65b68d0287d709140ff80ef05da01e41f5841d84d217747f343eb898a19f43f9826900524c346df9417291d0bb603c824503fe03bc176891707d6127c33e86b687d719f49678835098a0fac765865a85db09140ff8079012603bc176847b00ca19f496788371eb6206420e8469093f2db46d7867d0937324c6f74469850a178c8b286690b060644573441d898a1fcc33e8dc319260c6470043eb85121072176c67d098a1fcc01482ed07bb00a433e8b6d038a0f746d38d9b050a06745a843dd805219f464981a51bce0a145a842ed9b7e123c64981550d5637fa122c0931d1e0bb4122891703fe03bc1ee83550cc239fa1eec91700f2106c1ee84cd0136158c9c38355034a1e7c73f849b16da071451f865114750f76684828506aa069473f8b6d038a28ea176c0791bb109160498e8f07d601e407781ff05da0f7473f803d205e228c66182450b710f761aa8dd885db3764176806508f6392426683830ac600f414285e30b8206945b681c51c322d445a9817b0b5a0f7c43c849f0f92001a176c03d1cfe0a24394840320d20f341ee82ed0c310fae03c80ef03fe11a46e781a506aa39fc1f58e3d03de2cc498684a3216d0fae1428b6d1c1a07141f5446983fe01e407784691bb114b60aa93fe88d313242b1805b06aa39fc2e081a521961e8c430859f0ffe) (ReplayFast.packedGroup 6 0x2b5467284dd01da0a9c8ff8be719ea34e40c281f10cf611b49718d0f23ae1e443cb8ecb1dde0b8c69b84d5082607b4151847a85c7534400741f1898e2f9c27a8c93006e340c0f88d0e854f47fc68f8ce51a72062414980a50f2e3bbc39485c508da41243c185db0a32013421e4275a3fe093e6728d391a6e0a4c309420d834a161a0f6c2e305d2188c91f84571c2e3aba0d7c101009a425482d918481f707d413c408d89aa07b200ac13115aa03ec00a81af054e3bd410683d708d63bd49bd91710b8a512c2ed824f1aea023442f8274849f11ac93f85371896512c7da8c3b0c36187c02686170a7a14ac77a937b22e20f5c26b83791aae05ec0ce921d028a3c14364824e854f06bc8de8031030a171426b8c4b15aa11ac9bd8c3b24fe14f40d8869323b2185c7268f050522185c29b846b2896176c30f8fb520921c7c394876d0eca3a042a58749049f0d942fa41b1a4fe14ac6a888370f2e3bbc3c8882f030a171404c84d718962b54262856300060d74570824f258209ac2cc865d054e0aa416b864f034e3d942fa87a711860d0c99a8966835f06c40d743d7a6f64cf20d7cef5035d06c68de87971dde171426b8c4b15aa11ac9bd927f0a560f5c0d88ea887af46f46a888370f2220bc0c285c5006213142b18ae1115e4b3c2cc81a70dae3d9200ac0fb00524ef409880fb0052171456a83e51d4200a40c291bd0d261e5c7ea8cab195e197c56a91d90906390c14882a5002a3a7c26c85c9032e0b54a1d91790bb60ca48248d4f0e3e0654976876c802b0a440188185237a354441b87971dde3f543c8882f0f321f3c7ec8099098a158c0018ae120ae4b049b987250e42193c32c8833002a108420f820710c60f5c03a8249101e069c20394c887cb00a432f83e51d3e13648de87971dde06c63448483088a06c21f2d1bd0f2e3bbc0c2941d20ad0f5e2b184c50052078c0f2824f0b3e147c0a383d70d4221021aec5bf098a1e446a8882f106e173c0b142e59f6a512a135c4c50b7e158c2dd424f898a16fc5de40fb81f604c2106d1d91ac906be8238d9081f7459c07d820d00a6131c014824f006206bc0c291bf217e11740ca819904d64244750426b85ca4aa4875801904d50b968ff8ea8849f00a46c291ff1b21083601482e51ba903ee8b38ad501f6309c02984c70052465c1068d851c2632c401881af030a3a7c12790be841b465c2e28053098e083401881af237e061422e90bf032a0d748958e1b0942503a1aed0eb2256149ca2584a12212176ca018e4d1d020a44a71420d88da465c6ab8c0f181a149ca2582f71b1e533402c852b041a35d217bc5390b92155a106c509095903ee8b3802915aa08342b48d49185a3754018817f223e171407d804d0f2e414c6ee8eef0e3e1ca49d98dc30a321a4c209853f08da10f47da87470ec908360148d491b3e37542e291bd030a01343cb8eef08da0bdc6d78291041a370c394878327ca4122106cd49052213740c6820c85ef30b40f89109084a370a172d1ff1bbd09ae8788e1c84ab1a245d6421989ae01ac29e85390ba506f634482e4831f14e48ae4131826234a2007c563001d04c656a826b1dea00a40c78c9f1b9a3a5474485c5098e014c25e81bd1d264e1ca66948f29821e7c33f85070f662234424853116d604c428641bd8d1212f46e68053013644fc00c8f7102ea06f47058569225a0bdc87441bd897a191c90d418f95aa09ac77a8029043207dc64e8c99193e37342878e8908ee06f474994cd0a5642c402c8e77031e011408080b10ee612742508ecd0be906f60148e89193e193489f806d00de11dc34983e50b923c140de94550ed9086613582191c76095474a42f780260bda12ac68904a9086656a826b1dea15040148c9f1c76143c744804704c644fc29c84770046086479c90cd06ba45722a0cef50a8238ec7498dcd1d2a42cca6681a500a605d42959043226644dc22e93c28a833bd42878e3b1d263dd46e685bf0ac606949c380530f3e1e8ca478fd110c219ec960859f04c639dc39e93ff08260c5c2a8876a8a1f37348cb8e0a897f1a4c1f244a588ee1d94252927e84d735f41358d2888f7135414a82a12172014422a854128310f962e487c3032e11dc173d13f0a7201bc870855c84eb0a940b1426b805209ac13a82e71c7611ec6e68e891cee131c93587911d962f7c14a81af097e3a4a135c3e51a51096e514876507ea096c13585f487cb0b9c1f244bfa10e008c89f42e7a37a1e4441780291d120bac0ca914108ee3a4c7ba927f0a5622ba13ad3c71afa34a426e827501da098c8de87911d9611ec3448dcd180a0b9a23dd1bd0f2e3bbc0c285c5005237347448e95098e06bc9a185e51d2610560ca90ea84eb012c82e91bd0f2e3bbc01484dd097e3a242e2806b1cee3a5496085e51d261024a098275243504a6344847702510f968de87911d9606146e684c7035e4d0c8968e93032a0f9470543218c8e0c821a2c30f03220d1420a43dd87ba500a042c5c9091e452c34284bd007a320c8ba83d308f653042f686bf0a6a084c2ab80850a1e51dc05691788db31ca42f191650db2207c24c92428db348648b240fd80be06ec07e859686d7017c9dd8555047a07041b582c68dab13541c646d38c4618a47c6849d200d1b3e2b4817f24524822365d14b1cb50f8626283e08d6f0a1c1458e828d6b))) (q (ReplayFast.packedGroup 6 0x35448248eef106e181a0bec17d031e07b41f08ce519ea34dc01c84510cf613d20c7c17d0b8a13740768029031e338434485c914aa0a341668d0682fb0a94672921f03da0bac1ae81bb1a6d047600b8033002a05f408e81a91dea33d469b8d391a3e2f945f08058823b06a477a829b0c8e340c60c85c5097a0474344867510a222d20d4c29b09ba064c0d480ed038a288c1068cff033233c20d4c29b0352093c68f41a98dfa0d9c153845d06ce06a442f82a50b8a34dc0f684c502c50a9e0d48837039b4dcc69b41a99aa21ecc9038cdb0f02338a0bec0170066005456a817d0352073477a84dd054e117c22e8d031a5e33d4354805123d10a9e2e4845d060a1aa43498365097d073677a81cc835300cc0be801715aa06a211fd08705b60b720e6ccf52962340a0d4c029097a1a3416e8023227e1ef45eb94c082fb00cc00b801509ba064c6a6817d039a03b40d486931469073600a845f002e11749178d2e8353138c217417d82fa021e0438ce482fb35340c9817d0217042c03e94b119b105f626c82a50dfa47dc5f580270046007406a81c1037e21fc0148f2502fa44fc670417da30e479a0acc17d1a05047667a88791a6d042e03e8cda8067345c00bc3a30216005426e8033122e10ac0ac85c5023a49dc41b81a908ca00d440c84330856047426e80790836005c0e68d94835301140c580a882b3137403c81a902b236ea0e6cfd10b8a13742b494b102f60f8c3be83b28353137492b82a71ce500ce00a810b074600cc2e28465006a0f5c16c9276806713741d1810b008a08fca5a8f63097a13640e68647074e412c2b6802300522b5489f8c6d2981005e019842b023a37dc6198c3504ea005c1f58de08067014c215811d08ca00cc6398c751cde09d40d443a3821635bc08583a3002a11941eb91be87cb13dc1ba92408747137408580f5002a172423285c514ce00a423b8e66823b137426384c502390c360258f15250e0c341d143d7898a39c2094c2a5261a07bc9be82ea8217042c77a812885df01ac45882190ba6115422d8593027908b68a08e7c82b3131c01a8465238606549408f47028a1e7c8d392688253042c00a803508ca2b540ac812907c237742df85631ec24dcc2ed8837045a377c25e94b516d6367c17783d6845b119440c8eeb083e36ba094c0291baa08b40948dde87af106c93b83d7106d04a626a8c2d0d1204a2116c5c5045a36bc13183e5092610840c393c71b8510860148dd5006a119490b85190605107e7e888190852050c6e143e58052375401a846524ee20dc89f88192132350a116c465008a17140148dd51dd6207477d8eef107246ac24984291b860644058920b1b3e05ec9d985890a321c7c23b85c904590f5e7e8856922fa0f8a0acc10b002a05641cac05308ca52c49b69491171a386a0acc01502162b540ac816f0d1200a42328b6b2962384c62484d5025105be23294b1208605bc70e430388ee0bda0acc159060611941ca8263006a1194a00430388ca465c821816f1bdd056623283d6825312f40e683d306060e9a085c1290216005456a841f0842119401484dd0d12197c0ac8185237e479c729879b0a32176c1f24159a43e135c03580290cbe00d423287951df610cc2ed830908ee185c30a927f0a7a14dc0ac4421805211947bd8ea0883f04a408580151b2211942e280291b0a00d4344841522e2363c8d585631ec220d42ed8477105e18e40b182d32601105601491411b090f9626c82a50dfa47dc5f580270046007433880d51dc2461488c41598d123854782900d28660fdc0ac4129802a119403e8c270216005456a8d491b220f946b2802902523612203d3731b1d0f960148d85181a005c0c78d8e877f1724533418fa27e01b429c84772162135422986890b9212fc782876d032e40341df80048217005408594590a89042e1f2801502165164035803508ca098c89f84771b1e31dc7b0410b802a51641f2803508ca352413184771c2a176c0858f61028a063c6c743e5802a51642a2801507ca516401a84651aca178c7b0854687cb0054a2c84651a9235941ebceeb072b3bec41c936c85bf0b7c780438da2ce16e21b2c06d032e070a1a1c0291b0507c60148dd4835f06bc7d741b38dee18620d7caf10f2104c62fd937708d612e4643862f0dea185482d4015802a345c00a81310cc5056634284e4826304c400a8e5e826300540988c4b15aa11b461d815909763aec88585ff0c360e520acc4dd15aa05649bd846d24fe30ec30b861509ae01ac62580f511623f7410c933f03e205d40d7415988da49fc29b8c3b0c2a135c625947526ee056407a8525212e06cc10c41f183e20d0c9678e70868720dc6a88f4f1add0ba63a3884482b312e4322909b02b109d626e8274854f465c6fd4131802a459c09842758cf602f20ffc58f03e2523a098c13103fe09d46dd803123761e44765912d1bf509d669e8d4b232e47fc6b641ff9ade47fc6dd8031026207fc0c28415268507fe27a81f189ba19ec0ff4131898e36ea00ac015026207b60148d2e8263005409881ed1dea04c400a81ed03e233949bd81ed254a34dc69c846d288a343c01b81b123ad07c69bd82751a3d07b656a81ed19ea07c42368fbb1d76343c2ff85ef0b8a0a9ca578d1e854f2f845f38be5097601641478d37092e13541c6863b084d07c6a3a8d3883db) (q (ReplayFast.packedGroup 6 0x47601886b71799021e02b86bb010e03b63428130810f005c6be8017002a0ac401880ed1f5e02847288287190217f40438dbc81db005c26e801505621e446a8882f106e373474980f504d5021e035830c80af1aec02b91411bbd015e26a8057284e11b42fd93770ade114ca524057802e00ce8a08dcc802f00cc0b2811d010e2db40968017006634dc0d280b30b8a05bc0438d03038a015a019c03302de19f4043812d098e005c3f98c9308d2347a019c11d010e00cc22f845d02de04b400b8d2f0d5201448f48468806704b401984c702de3bf426e80ed0562245c04380171a1e1fcc3308d1e80670474043803302de04b400b936d106e206477581431a1d05960b7867d025a021c04d8017083634dc2df8205259e18ec41b8fd11eb6072c0b28d0316da347c355832482cb4b3c41a8ecb106e1ecc096809b0836081431d8563035a315483c829500163f040b241cb82de19f409682b1010e02cc00b8efd1a1e011c0f790b7261a086c1c48d1e82df005c0768d38810f04b4263801701da07b469c8ce50956021a096c0ed002e137409682b100f233d2096c12d0066005c1c9412d802e021c0f64119a91e363a00bc4dd002e0ac40768917049e072c1ca846500a6131c014858f03f61ddc2f0811909d2090c12588351d9642e47a38299025a0c8c0b783bb04b507ee33e816e8397137400b82b101da093c0e58079005207ec6c241cb80a6131c01a846503960f0212dc4650cfa131c01a8361180200a472183eb0a89093e00b824f09ba0ac4076891700f20a9c14d8c011b5e0f8412d87f31a9219846e1429b88ca0a6a153c017049e19f426e82b101da245c03c80290962096c6a086611e6236fa14dc4770b8a0efa12dc67d006a11942768f2c849f03b426e8017056217c2116c2b109ba19ec04942118042014486d8fb0825f01441e540ed81da07b409794b509ba04741588211069e04ba108c12f296a04bc5b5812f01da347c681811d0b8a45041088d370b6a216a108c4d7097a191c1d391df07f615840ba858906121c7c8bf412f89ba03b46728087056203d490f81850b8a1e443cb8d511d9620bc7ea8837042207940f18405025e34dc967826b057a494c67a412f8882163c29c85c914e604bc58085328423021c15884dd01da339490f87911d923b2c07a8195116233d426388b9034a340c8758d36841b191c1f241b18c8e008c037827d216a421a076c1b1002e03b410694b5005232c42e2821105be390a108c0291cfa100c232824705022fb41ea8fac841b03b400b81cd85620df2076c1b101da15120d8c20d039a312c0d8801704220b7c25e803508ca01145b58f7102ea08b470085690b8a191c1fd8a71178508b614083fb2282176c7b78e4c842301ac62580ed002e193435d8d75050235942fe830c836306c4106c4dd002e0ac407980ed29aa07ee2328d49208652c40ca81a51aae43ac6c741b18362073607681cd296a1ac20e6c35703f506c600b820d005211940d884c51eda171441e883f1eee1f1c108822d1d0106c6076820d039a119433985db036108462018fcc8363005c274883d1eee0ac426e81b10cee0a547d582cb048e100c71941cd802e11940e6420d81da005c232867b039a08342708493097a00d4232864708322f0a106c44903f700d423284331df620e48d541cd8562137407a8d75116217140c381951fda3f5420a883b080d06c626b91ef1daa03d41d3816b041505f60f78697261903b60768017005211940be8287050639f47218d8906361954709417d81da00a42328faf1aa220dc9b98e9f013e172400b82b109ba03d42e28a5481db005c15880ed02fa0a1c14181b1039700d423284c7039649442f088350566508a0e5c2b705821e7478141b19b5e182c973417d88ca3ebc6a8883726e600d43c88ecb0f2a3cdc0d48ddd2492146485285db0b9205f20d4d303072e2f7a076c09f002e0ac426e80ed01ea22c40ca81a908ca46f42e285d7030a1e5c1618fd6835311941ab90a481db027c00b82b108ca137407a88b1032a45040c28f4f1ca6479c3ca87971aa2176c28c8f371faa20dc07685bd02fb11dc342857881db49dc26292d91d01021e00b8ce515aa005400b8033023a021c076817d031e00e40c2921f09ea1e443cb8eef1a7234dc1718cf482fb2b5400a80170066047404380ed010e005400b80330072487c6a8883702fa117469c81b11a6d03b667284dd035211740e580ed0d12104c39b8f9722261b4412d41cb8352117493f852b007217140c2921f0f2220bc69b84c50ac62b841ae93011fd21a2438f80c31a0631a4a0141a9a43e3d740e64087823a00cc00b801515aa021c22e922f0d5201440858ce5007246ec3c88ecb19ea131c8d68d0282171aa40378019004213542298a2f031a0dcc3b985f4810f021ca0a810b0a721354035922f0422116a0c7c4c7098a33c20bec07f03f504760be811d00663bd40c7813d808a04040c580b109424704766866d039604d48b1813c831f063c56a8015002e00cc08e817d1dea347c67a84c7030e2f9c0148d2f008a04048e1818b28fe065484a81a908ba083481587bd0a523f8a106d18525f906a62e291ab106e20fc7e888190f8e078c0a292690a321e0c2188cf300022ec20c7c11d16d605f608e8033002e005456a8d1f02fa061c2e28ce51a72487c14987290f2e) (ReplayFast.packedGroup 6 0x43d401480170012003c06e85c51cce3a8433e80150032361200ac67d0516005200cc0d70976017c02184871fc20244047910b0aa218a453a400f801243d400780170052399c6ea8ea10cfa131c64987f31c2639f45b693971b09003e00b800900523754750800f22523612007c0290b8a005c004818500323a7c00192230a32121c88492cd1c86176c14891d720921e44327800e8033005c0148009098e04cc73e801f0cf6121c00c401f830a131c01485c509d6324c3d8831d1c2500661368723054245e200bc00921ea005c01284dd0032005c26e8025009e007c078404f87fe0022012c00900ca09b49dd8008802b4c946a888370b8a13ac24984950029007e05e800908de442c75d80650da6186c7c7854927a1006605e800908de30ec00f80650c46186c9d44017a296002200ac00900864c940c2947c8013005c00480191a51002600c800902c6005c00a805709560092004c019005234bc004937b0b7e34da004c0190012013c2628c1726f634da027c04f0013005c00a802500ae0a2c00c867d02de20dc6a88f5b014a021c67a84c70032015c00b80150cfa05bc1458099106e3544051800919ea3ab414a809f05ea04c2043c4990af61992027c017002a015c012828b246e20dc6a880a5183600bc33e8c21005200645f38d2f17c6343c03581ef009e10240ac8d1e804b009400c81ec804b009404380ab0b8a00640c78017002a0ac426e86a5003206bc68f4087810e02ae00c8ce4810f12ec26a86d5012e11b475d910b08a640d2012c01926f6009467240498512073200cc057002e005433e812d003201240438d4900a60462043c12d009200a46c28049035231fc2e28049035211b4096801922e2005c00a80570cfa48dc41e88351eee20bc0438d65050a091c08e4087809204b400c8d8e8093459c00c8017002a015c33e8049010e014ca474087810e459c00b8dcc810f459c04380170b71021e04383090032015c00b80150562193426e80bd0c362c9a043c47722ce006400b8f750092005c00a80570cfa170c967883d106a20bc0438f77002e005402b867d0bb9012600b8e92804b120c75d8057002e0054158864d09ba0c2430d80bc803304b40d884d5009206a423684532056450457986150032442400b801500ae302c82d8b3b0fe635d200cc057002e005433e812d009206c48a08af3035211b435480510046006426a84531a92302c6b28a6b050a091c3ef91970fe60a546ab80251ae9012602481cb002e005402b8dcd098e02ac2874049809206c423684bb087617bc26a84530872025c36a905a839b1fcc0c38804839745040d8c12d0052361400b838c835f015c00b80150cfa48dc41b8fd11eb61922096c09f002e00540d78057051600c4096867d03e2171461141af80ae005c00a828b0062028c6a88837035e027c096880b0b8a48da0d7c09f035231fc04f81a90906136400b801500ae0a2c01880a30f2a3cdc09680290cfa0ac426e80f51c862f44123829501a217240288077028a13ca096c057002e00540d4812d035e06c43ed84a31e5a354441b87911d9619f40e5901317bd06c67968d51106e1e4476587991eee00c433e83e10362306c98883e10396075c7a341cba59e37720d7c017002a015c0d48f2d1aa220dc3cb8eef0f323dac14580310cfa4aa400c818509ea171424984951f3e48ca096c1a918fe06bc02b8017002a3cb46a888370cfa0ac426e812d036319f49678e4c835f4dec0d4c01700523a2400b8d7d035e005c00a80570cfa00c40d441af802e35f400b801500ae00c40d78f75078e306a0d7c0b3006506a66e681431af9015e0d4802900ae3a820d4d44d002e00a402b8e8881db15c41c5405781da015c69c4131802e005467a8ce50b52343a076c6bb00ae03b4098416f89d6058e2638cf48263005c694411d8592021e14a816280af015c8b380171d2a015c0438017039a0052043c0570d76135c1d38c4b097a11dc93f85112981015e00b801500ae047474a8d910262021c1168031098e059427593a3106a05d40bf8ecb17be0a5481e8e1c82cb16fc754408782ca021c0188053056e42e4273879e8263364435b8faf1aa220dc043822d259e3aa2043c0311f5e1e4476587951e6e2f7c02984c709ea11b415d8086823b1aec0768131023a35f401882b1016606c402984770366083474981fd1c15047615880b3023904c60988d7d1cee3a4c14381ae826335f409881658062050e26384f4826300c40298e77263a0a1c3c887951d963cdc5ef81a905761174043c0770a7217248e9405780ae1aec0438ddf0d76015c0438d912282005c00a822d144200c427a412d97a20a5407a91ee810f021c23690f10bf64ddc00c801d0bb206cc1bb905a810f005c6e680171afa2fac323836d025a005c00a8031010e04c40a188371aa246f20a1c0171eea0f1c275413188ba135c6258f750cf6138c74985f50e6e158c20881f9094904b600b80150562450408ec1b1227d021e38485db0bfa38ec12382830b29015e00b801500ae021c7418a21045a047422e812d1a8e376c01881890b7e4e8a096c017002a08b451082b109ba04c46c68563259e16fc41a882f025904c61168a210d6e3ebc6a888372609047600b8015045a288474a811d1a8e005c00a822d023a36342b185bf09d220d4417846d05621374096c0f52601))))) (q (q (q (ReplayFast.packedGroup 6 0x193435d83d3298214dc0018458807b000425e800906420212012c53b036e018200bc029098e02cc26e8009002a171400b809f01e2168c34f4017802e171401484c70002010400c84eb107e1f1c6498025034a523c96c8051296a002473e8e0108f208da012cc93001200f400080291d3e386c03284790049010600a8029000200247338d6f00ca11e4649803d1bf600960ea8236802f005401484c70012005c04f914b0b8a1a7a00bc01500520004004914b1b0a00f464980171c25007e00485a31ccd006600a80b309ba002407885a30a89005e0ea8084802b0094004848f04da00043448202801b000400484bd00ca11e40d9864d0d761a14a6083d30a6e4f44001c61f1709000600484dd0002000c007840c8007003400180170459000e26e8009001a0ac40018015013e28dc0008029002e00642338e9d076e523a00cc017002a0004006801902ca16a200bc0092296007a00ac0010012137400184df0052005400b8d47083a374a00bc009002a09a400b852d001200040068029008208b48a58ea08083000474180490b8a003420184c700120104275883f0f8e013c0778145030e07a2027c001001a00a428b8e9c8093131c00080090052452c9e58c93260a38440518834802b000400484dd001e10340008009001a007c00a914b045a005c6498b6d1c390056004801f00ca000474184792296005c00a83191c390056006822d000205e400a8ea8803f000437140198002393a00bc0011b21005600685c3259e06947f78fec801b002426e80030002003404f8029041e0034001800909ba137c0148001002a4fcc6e9401580124fcc26380030012137426f807d08ba00e413690d100c613d433d9178801b00047398009162a000400493f30685000e0078e950003002426e8001002a000c26f80170cfa31046a88837259e00348a58ddc802f002426e800309be005400680251b75003601480030012137426f80151ba9000e004800100060a2c33e800f001a452c1e74003802a0004007800909ba006400b914b003e037478f80031cb5007e004800f28f636c200cc0150002003c00484dd019a005c8a5801f01ba3c7c00c8e5a803f003c00a8dcc802f0054014800f001204ac6e240158002005400f8c410f223b2c3cc8f77098e00e460d80b3013e0ac426e800901e20a2c33e84f125de014411e8016803f02cc000809f002a0ac426e800901e2168c0064015800202cc04f800909ba012400a804f01e2119a00ac001009e015c01c80830522007c13a80151ce1020e0278e2a80af1374004804f009200040078e2123ae354441b94e1259e1b2a027c00927e6012600080290166027c00484dd0092013c07880571cc60edc0ff4057801209a4059809f09ba03c400780291cae31b402080e9098e015c92c87911d96123c04181a31c6201448d680b91be6065487d4057801209a49868f9c809f0124000800d00fe11740048261068d01260148e67000200241368029001a01fc024867b1c86475c3c88ecb1d92117401484c7001222e4a3b86cd22f200fc0564049801a00e40a1400d8052003c744400180120244000841d009e0034004800104d21374048808709be00a4024930d1b7d013e000800901221074006809700020244027800901ae195a027c00904d23f9c813811519790036004800104d2025c02b827501220034027841d034a4b3c41a8ecb24a60a540148fe71fa608ec1dc811c809f002420e802900921482006c0570122025c000800d04ea523c02893cb001100360148009083a398a000c057012e09d426e800901220004006804f09be02ac96788371eb620646d782850bc64594334812d0092160c6e180bd170a06443148ae4825b0244000804f0012137401484df1ba902ae02b809109ba0024000804f09be3772027c0090052003c2c2400d8002025c26e80090122003426f8dba801b003c6d8931b0011000602b809704ea024400480730156013c2e181a5291e4b3c014800d000220dc41a883f1eb61f2c40c8ecb105e1f1c929822f025a04c4142813282632db424d412d8122025c02b8275009e003c5b68c931c1504660078e3a809f02ac2638057012e09d40048073023204b422085c3034a523c275800d000220dc41a883f1eb61f2c40c8ecb105e1f1c9298131009e04cc0248e328267178c9d68209040e459424c82b90b360d240f341319c5639542f1824d041219a41d2839b03c904b604b8029023b39f40248e668233003c72f83551ced02ae02b809704ea02440558c9316da386a055c057012e3a040248e70812f024458a80088123002426e809109be352402b8091012e13740048a371b1e09d4176948e812f00241368b850a8902460078d7c810f002433e800f0052021c02480d70cc239d202bc00909ba024404b80792296015c00f8029015604646ea40498b8a19f40244119801200a426387f304d24c348a58e7c8157137403c80ab0012452c0f840ab8012452c014867d098e324c3f99305106e2064a0391650a3202ac5b68e1281570c546ff40a383163b2c10840978012025c007914b014619f40148d77191a4fdc043c029001e3714043849e814700248a5800f0c8102460048b1500ad021e00784c3098e371202bc00922961512027c285051238ca00fc5eb001100662ac92ce802f0b3c0eb80b8802b170c611400f8012) (ReplayFast.packedGroup 6 0x33542b48ccb1d261e543cb8efb1dde122408d8e9f099e078c28c86cf0282162c2de85db0e3e11cc75485e31c9a1a446f483db04ce09642fb41e3864a00c402981fd06763a4c0bf8cd50f2e3f543c88ec91d961e647b5815b044639341308f4725563d5405b849506ce0a540f1820b1d51078e14885e3293e224c761866700ea15f40f142238062014c0fe8ccd19aa1e5c7ea87911d923b2c0bf809f068607dc0ad815d00a6098456792ab016e03dc07c83d90446189c0a2834d03c10d0e018805319aa1e5479b830500ed0cee19d8324867f02d4027433b8062014c05a83318c0601f2192cd3700c202d46948039099a46ec09b879100b634bc267847126e90a6625a927505322baa0fcc4b503f10c7634a91ca863312cc23e8aea862b027c153430f861e3dca188c63d0c7e4732187d3391bd10c3635786bd06fe159a182c145255d0be629d855c85eb062458941c782020a9437e91f705d62fac2d88167003a461209fd2fb026104d662584d70dfa47dc1758139003a0fbc0e3832b026a04fc853927f1b46187461b42ef88060f7a15dc4cd034a0aec9c341078a6e041a176c19905d90b6604d84cd0f4a0b62176d1610f3e1ecc8618177265d0b8e265805b1e8505e62e68f7301d60554040411f807e027c187826908020be42ed811f02f2189a05fcec70cce147428d80be82f305d428c9054817f18fc31e87f5111a02fa044c101009606341878f21062e07b4044855102f10b7e17081fba82207ea14dc155007e130491d9107234108de9e58063004609a401f88ab04ca0a6a093c127230a08dc9a48b34856f118426580351e8e462c93087a10bb608f441382b70c650b6620d901a859b2d3c5aa86dd1f6e18320a9c155031a0c440a942c18b9a1db209ec20502790aee2e08cc6857306dc9b442b78c1e1b0a159c23d1e350a9e0598b288547100c39483ac85372e049cc426b83a22a141358aba85331a3c07542758d0e2e2a136cd911aea0d546c7421382f606146ab416d899e4dd20a9c101031a054c1d5837502da4dac35c81f50b560fcc109426b828a077c0ec42618332069470d425b834a4dd43df92d884a706440228acc849f0a744098678849b28fc51c82c5147908de0939185268d07665488b5903b22b02117c5af0ec508b679580a48367013ca3f807c835f062c062823a80cb320c323847500ca36740d98b890a2206ba062c10128fe0abc19d80c484272e042cb416d820206341ba83ab157a0cfc19c816c842305ec0c2811881db1344076420f8d222eca102c375240a063425783ab04fa007408092051e960de40c68375095e15cc151816d26d609f419f8dc08407012c0f78fe508123ce49c141ff96da04c20fdc3e30f3e46b2049c67b012507e634385fd178d07c626b82ee83db06341ee41e7851e1b62049c2b1012507560f990ac839b12f49d341cb86520cc2083c573020d06c662b8212835f18ac18f41a9899a15320d1c295052622b20c7c5cb0d22097c3a5825282f3128427d416f88060a04163416585fe2fd20b1c5971e722e02000c001198105660008ea6828700045ed4133800230fa098c0011cfd04b60008bfc825700046c5411d8002328208cc0011aa503be0008cc2819b000465940bf80021a0205cc0011d3102ae0008e58814700047364097800231c2048c0011b0d021e0008e8a81070004747407d80023a92030c0011a65015e0008e68809f000470c404980023a6a020c0011c7900f60008d7e806f0004651403380023912014c0011c4900660008d60802f0004724400f80023162006c0011ad500260008bfe80073764000c00300320024247927f0a6e017c9dd8c3b0c46185400080290cbe193435d825d10f6135c00b85f48007002400c805f277608f49ee8155007e0034001921f1aa220dc3cb8eef0f321f3c00780390052123c721828300663a7c55593730a3210b42ad820727aa02fa019c00d001e000400c800927ba00a472182830006487c3cc8f770cbe193435d855506d6100c73e86850b9238fa007c00d000600e4000841b00520024247801901ba02643268e67243e171493f914b0f223f6429583d71ce220bc27a8563115e166441981a70e0e1a62001c00100320034014865f0012123c06e80030c9a1aec0078e5f1d1200cc26b8c3b24fe17140c28f751d2614f42b18b8527ba46643118119006e4c5c570879106ba1c7c41783e709490066006809f0006137400780091b9a3b946ea8b8521ce168a006c0010c9a1aec004848f001a00a432f803d09ae30ec93f86150a6e14f400c8b84807b00a4004800d26363612006c0031a9200a40068dd4803f446414f90d2803346643118017802e3b541fa83e709c9005e000864d0d760fdc1f484e4802b09f482f802c800700040049051016613740048029002e0054001809f01e20064882845d003e01040d285a30052390c74f8283007901060598029002a000c26e809f01e2006400f921f0f2e3f543c88ecb030a17142c88016807b17249324019800606142e28015002e00a400780091cbe3a2471d914b262e3a4c3c88797034a3b2c7ea85908007005c33d8019007a002403284790366000a01ec4dd000200a401e80151d3e399c05984db1962006425e864d0d760c841d394c11cfa15cc1cf8e12807b00540148009229600f46c24003800212f4004847900ca)) (q (ReplayFast.packedGroup 6 0x1a54012c0e90942472a000c0b70166027c01280890002023406282b115a2171c04a84d1091232a434a8683239612840748ea11d12487c3ca8efb01e2042c08b814f05f1045e757900d038645e431b85db0202050405685190096155c8f0822e82171a0c3de93690b6e16cc757900d0e8e45e431b85d5039206c436282390466042430086dd1c860a4453c40f18002009404486950b8e065a074c4890b8e134429c88991f320b9a046c0250112000404f80b3011a031618c936f2945023600080250112171c04a80312186132c02984d1016602dc52b8e0b020215c415c91bd030a1e4485f882322d6065422e81730b6e16cc2958695011a113205bc001004a0c5204ac02501120004268809f016602d42e38d290072025469c829908ba11c469790c31a0615c4a17921e812b009405b8d2f030a025205bc001004a122404485c717ce2f8c04f80b30a720b9c0bc8691032d02560128001016a34a4903879110463b2c3cc8807091200e404485c709a2132c02d90c322c2340c0ca857105724dc4a0185b30b6e0d9c68f852b05260a8c22686911a2e023630782fa80030234041802500c2057400080890b1e487c0c287910f2a3b2c4118f37012a0124265846122c2111c948903925924bc436191e7253e052411290dc812b009404487bd01de181429c84d508ee42c481586150b92155c2ae852921c21b143a58b06811b023419f8527004a022408d804908d60bda046c527009a009407786050112061404a8049011a14e4235810b02b210f409887290526176c65d9048812b132c293802501121ef40778061282a04c404a80170c12150c0d18158812b009404494150262060c26587bd00c203bc302828d21c61e447658f031e8e0a540ca830d05c9009601293f306960092015c2b101d207bc1328162804b027c059802501e2168c024809f01660094078802b09e24bbc13784cb00a200e430280ef1702430c09b81b2804b00ac0128647007202dc28c921f0f2a3bec04a8434816f055495740958bb60c7a031c1a51ce100960aa802b004a018c0518e7309160a447ce8e2b1b12047a031c03905060a2c35b81591c9e362418d8e1d03da430c7504025804a055401f802b0072027c92c87990f22201c7658063012a029405b8ccf1d3e3aa47388ccb1c9a430c8b093cb1c3606540108f211166061474082a306ce1a44122925a816f027c0158025014a123c03192590f223b2476581550f7a171c62b8117195a390c9e580210046014445980c51c2605dc0cc91ad016e124c14a94d702c1031603180250056045c72181552796008445980231d4232b4733848f013e02942e38c570f7a49643cc8807007e02cc79080c5030a39f4a6b82a2822f027c0158025014a49643c88ecb0072430c8b08195025e393c08b8e1c825f00ac92c87911d9645840ca80392186027c01280a50f32201c0978e2b1bde15c49b8869b240a0d9c1518e32825f00ac92c87911d9645840ca8ed1052a00e4861848f02aa171c62b87bd0f32201c9e582690042008c4598117188e37ec98687e71c020d9c0c182a2822f05549e580211166171c26887bd0ae24dc42db8f230d220912052c363002d0256a5490f921461b340978e4280c700ac0128155013e168c51b8d9d0a56133c8a5847907fa454c72640258056018c2ed85e302b2122c0128ea12296133c6ce81fd1d51009666b8cd302b200e486190f91c3a3aa4012947f098237a2031c155007e00ac0319259042e3b0c3cc87910a323d543e780070602049408092af009d018e11e81550056027c92c82170f2a146477d926d08ba025451b90d100c6055404a8b85252e13e48bc402b814a027c059802b00fa03c4041914b254e00fc0aa84850a4e012401080951ece049408d8117070e0cfa015c0b5005612d424580a51d26452c91e8aeb1d12046c70586470ae20ed2015c0a5016602d47498e5f1d2a452c1458e890056382c2b8810102a607e473b8185032a4c94201872902e612443cc40a58166029404f80f10106055401f858f20621214293843d097202540b6c629017902960f1858f0416122c05a8e9502da39dc14380a482db02d424580a5050605f2052c185034a02941e1879102da3a220bec0b5016601940be81531c6a37942b582ec841702240f1828b016a069424581f91d12133c6ce81fd8a56454a0fcc0b300560f0c705818302a639da0f6cb850c3e4ba20f1c0b51cbd041e291810682ff0bc41f240bf896a0c82044c3250062014c19883250062014c301817f06760c940598e1b1d26022472680bf1d522c9474f907f14ae39c205fc1e303da3a041468185240e1e5479b87991ed6014c666815d0062051494880771d3e091c5928ea90bc6527c39480be83db061490387951e6e014c01880b303da051403b8247040a39c20f6cccb199e078c13a8ea883c70614576949e8113061404481f91d510226192833b1d26481c3ca8efb0f223b2c3cc8f6b0912012c0bf8e1b0202332c01880b303c6394c21a84610a323a7c18b881b099e405474085f701120a4c33384950c763c0c14a911c83c70c9419d8e93240e1e5479b817f1c36014c2ed8f95240e1e5c7778799100e04040598461085a3a7c26780890b16124c2b09041032a07b40b98e8106ce0a4c1d681d70b1902263948e810d2202220bfc33b064a00c402981fd02fe) (q (ReplayFast.packedGroup 6 0x4c00084b700e2518c02d800100263a7c1aa82531cf901c602d8025000201c474f8ea10b8206949c387a3296a3f5496c8e7c80e3004c58d800080b7004c26894cb0001009601280010026016c3f18d39017e347a02dc00100261f8c0c38383004a004c00084b71a722f9c5f186470d162c947b48d2f0e661cb402d850b1a6d016e32380ed16723b9c16e4025804a000402d8b6d002612dc68f8355291634da02dc0010026094c02d8d031c024bfc1aa8e1a80b70004009825300b61f8c68f405b802600041cf805b0fc634da02dc4b729150166123816e80a3004c7628000808f07bc25b8f83258a22ac0238b3100a21ba402c8f13216e4d2c7f3821b021a0abc11a83a080b33fd432582f30a46040c84792f3027614dc03883350fc22ae2028c4a9286d009600087e30025000600980b5004a00046be402580a210ac00080591b1e00948a580130b8e016c0008c0f1816122c0598691067a019414d874b1c7e51fc12f8d1d0ed502161b88ff504f90196134843680b302340124051804a004c8fa858f0026009402d8001016635bc136805110a205540a9821315da415a028c1a5099a004c012848b00023b2c41790cb22c222bc0288a2d1b09009602c8025012a026c0298065000202cc6c790cb0f3e3f4410292c11ae9016601280950026026c02982b100ca000405981c50b9a05746068d8f0426355c13084cd0ac6170415d8059226616b40f291e516b900960008085012a0ac40b28013004a025400986950912171c5758fa70002021415881650056134425080a91d5e128c05981c311320272054c53b11164da2012c6950912171c5758fa70056134425082b91d5e128c012809d83aa45e204dc00119c901b6195833700da179a037c06f0c2e0cca04ac2a70025019602d80011b21016e04e8001012a35bc009805b1b1e17040d280a919ca122c2408d7d0836026c8b08d85099e096c0328d74815300040099387016a35f420d809a813b000400980851afa02746548d8e813b106c0008013034a026c9c3916119ca07b46c2409b800206942e08563099a02546078c0b1ade004c25a809b0f3e1e8c7ea92d91aea0834109868b17590256000808d19ca02146be80130d1e32a42448d8f034a0adc5928d84811b47d40094085816a004a02dcca9002500ae2e480ae802700ac0ac801301e2013a015c02b00fa004c0278001025602cc02d813d014500ae009802b009d016e009804f000204ac1aa81fe8027004c266807d099601248a580610f7a066404280ef0c0a000409580b303de016c1b392ab0f6e1e8c92a82951e2608ec7bf85c9095e06448f18fc880b735cc4898fd31fea03cc18980c4802706640bd808500b6018402990e905c2004c0fd405b800204ac8c88083011a01f48a5804900b60274042408d82f60214000812b011a018404a84bd02b22cdc82b851925820d140984095810a00040958b3107da04c41cf80a2811b05ec04280010256014c89681a90f3e0d9c7e88a87166204c4960913502b10216000812b0152005c04681590bc610ac042807d035a056c000812b016607140bd80950262064405880a3050a2ada058c0010256064458a8693156e0184561865105b1025605981c502b2005c1c18729051e0b32046c41b010a01f42668569000204ac04d84bd296a04c40c085c1073e028c8938061225a09543cf4085802e18140428095008a00ac0278199011a0a1414780a30262510407194af0322018404180b10bc6128c8c58049227e11dc010802300da40ac3b98279273e34aa046c095011a02a68b38082811b05ec3de801701de181404280950bc6023428c852922ca079c7fa881702623b240c892ab15ca0d9c8308228811b021400b85e3033215a40bd815b012a01140778605016602340c880a9156e3d5c07c87cd1df6444477580bb08ba0124354914b25fa008c9cf80f281f31e84849830300910236015804f010a04c439480f911021e843da808d092a22e207cc1310056013c04280951df63bac22e80f900c2055458a80a32202093a07cc0851df63bac22e87cd0e5200ac02781990076178c04a858f2316012429c86a92162008401180f90f721edc7b587a3011a125489640f983320114077860502ba4b0c955801101f20d9c1b48207041209041248301064604945a58157161209da015c085012a2db40988729030e00ac00b810b01f614640f38483010503ee00b80450202062c9a881270bc6020a015c09501de1814059811703de3ce402391c30056102407d81b70542095c1018070822f025402380ef0c0a02cc0d7410b812a2db40988187010a005c0988729008a4854080818b0106079c2f18519024d03ee2b887bd008a4454080818b1d9a0dfc05880e9094642a40ea90e081d33fd407d86c4815f1a4c0cb4085810a056204ec41b02f6066416f4085812a02145b58073012a03a432384bd016602bc3de8045069e45d411f81f5021609ec83180b300e60d3c6418aff0e260ce436286dd0139042e04a80b300e60d3c02291750f7a0b5c16d8095190612f42e49313298102de2308432810b03c404a80e90f7a0214059804522ea320c25e8143069e08fc0fa868d218e332436e9430815f12f47b8890f015e007405b40f196d60252074d4b5012903161698fe6816f08fc0794085a24e021204ac0010255023614791808113) (ReplayFast.packedGroup 6 0x19ec338871f073a0eb207ec3830afe0a0400640018002066a07dc00119e903e60008dca81e700046dc40f18002307a076c0011ba903960008dc281c700046d040d9800233a2068c0011a91031e0008cd8818b00046ee40bf800236ea05cc0011b9902de0008db08167000467840a58002372204ec0011bb5026e0008dde810f00046d7405b800236b202cc0011b55010e0008c2c802b000461440058006017c02c8015000a064c2cb81ef01fa04c404e805b050e040401f8155024a0c040f58073008605d420193250f321e5c7bb87cf100e3f541d483b10e0a029404380330072026a052c36708060a1c0c9815b02ea17042c081e9032a069c0d08edf06de129c3fe80d50f5a0a540a58353058d001602180050105022e00184df0c8e4cdc04540058006137c00281550a2a005402d803902ea027402f92070f323ddc3e7848f21a208f400b864705060294843827d052a0ef4164867b0ce102960f59121251d001600a817500b602742ed8e53000a0a0c0c68155002e117408f4005802a05d402d85db1ca6117400292070f321f3c001805f21a2187c61d823d02aa00fc2ed805901ba156c9ea81250602001c05240058006136426f815528c21ef42fc855b0abe1bdc2d385a50b42155479e90a121a6001438e405b80b204aa00ac0430106432407b80270d4e000c02f803f0732053404e805909be05540918301002a002408c821106a2191c00c805b02620a0420180b30c6a416202dc30b2809005600181550246137c86480270d4e017c01f8399029a061402d830b016e15a401c800309be017c01f8015237502de09986472809016e001818500720554091830109be432401386a700be00fc1cc814d013a04c414384030d460d9c05b813300b502de098809d00060614864802709be00fc02f8569050e00e405380158f223b24323801481670d9c02dc05b040102be02d90d28137165c0aa93bb22464a3a02cd31b0005010e02c8043090e10e421e849d090e43d400194650086026a04ec00301ba028a04dc00300be03bc02d80d5276e000c02f80dd038202f431490d080b7017c15682ab0aa50166021800301ba017c7b3848502a2378c68c816d090a05449f440038002000a022c0dd008300f4a268082807b00f402c805b00f2018402084bd0c8e52d45b5804522ea031c00b40418136047401b809d0081026e04d8019025a002404e409b88c206148de8e530f2a176c79b9039047a3c6400b403d80b2016c030809b014601e401e80f5015e52d409882810092091c2308edd17da1e342ed8f7722ae0f4a057c4bd08060c84098403d80f2091c0fb80af050204c4a5a803d08c201541ab825081370164030809b20fe0122057cbeb148609c41ad835f149a293c1778a5a8137016c051405980b6018404d80a300f2027c07a806b09ae034414a8c4b243e1e643cb8f771faa02bc02c8131190605fc05940af815e2b1c03584d7019e065462580b302fe4bd409880330b821602059c2190cdd02be6258c830139026e02d80790136135c0578273016652d45b582f3074d02ce03c809b04e6320c155800d01ea450403584d7019e312c09c802d00960064059806d0ba502ce0bf81670262061c1408a26815f320c04d829509ae01ac625864700c244d413e801d227e02bc00680f5003202440f880cf0b8205fc0ca813125b21f9402c40af80d6191c13e81f5227e320c26b8b6b074e02bc38881cd14e231a2057c4d700d615dc35985110c5a164c93f409b89ae191c8f78ed501ea52d41d3816b04f5016e77a812b015e016c0358c4b05622b5415281590dfa44fc04d813480b702bc03080b305622b541528ef5237a1e5479b8efb016e02e401b905d23ee1bf40138023003a07cc344805b08ba02fc28c85290a46415407485db0e2619c205fc68903e6007401380bf02ae4384a0f837b22a20c1a05fc01d004e4a3c09083910772454202dc6891ca64af42ed8519285219c406a83ef1dc2016a05bc2a5006a11849489039016e4af40ac8145047a176c28c905d23ee4a3c34481bd23b619c2057c0b3015e1e5c90380bb9dea04aa059cef50422061c09f40af9dde018405980af25f604c4960807c81673bd4030812b00fe117423080b1a45e0122057ceef1dea04ac03e807f0b824b0482b804f294e04c4216819d278e01d432d8016813b17f410f409b820e071c1bf852901d102560708a6e803f09bc12e833d003d023626980db096e1402038c4b7299d018e1a080d91a9d004e244801280b743840904053825602d46be40518d221daa012c0e509164ac2009c6910c6d00060098001004a014c02887e31a2d014e029805b00a2009400080131ce2158c2e082bb270e1cf43cf87a31fa23f541298e55030e4b041e481e51ce61c7c1fc85cd0d161da2029c199032a0094009800100a63b148e18dfa80a7009400080131d8a018a012c013000212dc012805b011a014c1238071034a0984a598e4c80e3009404680530486091c0388461006a132c0ae916105c6462c8db879f0f421bbc43685d1028e2064413887110ee10c42238831109a146c28e85e90a5e0c4416c408d80b6004c05a802500023a4c2e081a5270e1e8c7ea92d904a639da029c07109960094029803508c20944930807b2596067c3c3878510323b2c41184311da21b0c223851b052e1744211861080e3)))) (q (q (ReplayFast.packedGroup 6 0x1e443cb830908ee185c4178eef24fe3c14295801c805f003400c812b02b20004006807d05d60096000800d030a037400580310ac617045898131237a1e4404c804926f218ec1d7401d8ac606142e083c90b3a1c7c9f040199dea0002006c69500020384444800101c2134c00e800d003200040709449006e134c0e58489289e0cb435686b924e60e14492401d8002019c0da80ce8033000407084d3055206e4069400d8a0a0002001ca1d14360b1450b40018002003401280d10006173494b85190032007465482150189007600e80190006173494b85290a3205542448c570d22009406880b5006e03e48d08039042e00a413785db013a18bc19e8ebf031e1d2c1f48050803b00640018691091202d40fb8565005e03e200cc0030b9a4a5c29181550912315c8fa802501a200dc019801d07fa0062019c4b529810076079828300b500360008155000647d4326802501a2122401b85cd252e315c28c85230a5200348ea802f1f3a007411b81ef010900be00185cd252e14640aa848918ae1a448fa802501a202d401b82170bb60c3c10a8059067a063c14d83e925690036001800123ea00940688489016a003405b80fd014900960018691004a000200ec28b0522038a00ac26b03a207640ed81dd151d003600184d10d22172c00684fa80030054068801d0136000c25b8043005e12248b380b900023b140c58191017e0394019829d10b61f1c0238fc5010e03142f181710cf62baa019c00300662242017c01501a2002c0018489005e12dc05a86911122173405c8169006603b42308b0e805f00bc0c380e4805f094c0014015805e002c01d80c5017e00c40018043002a015c05c8a5701da1a54267806f00da158c2e0818520a61c7c78282c080af02d4001403b805e02fc00580030086005405a80b914ae0224076402f8562027c0758f730005002e07d807119ca06140058d37011a345c048803b012e0a2c05387971a523f543c88ec90f321f3c057802f00c2134c68785e300c2025c69485c100ae03c440a8d0281e306748818781294e079400883d1071e0822057c091005e0184078800b011a061418b8d031a6e345c2e0819d05160c14116403b80c212cc269889100c100be01d8d3900c203c40058071020634a42598d371a3e33942b180af087200bc2e082f4820710ac00580711a6e347c67285630312025c2e08b1281e303c428c800b007601c469c8d3719ca03f6145821481e3023468b40e79e1e0e043b640d98c1e112a005c00b00e2339206bc1bf26d1002e046809100160a2c68b400b801212240468d170012083c7ff8d2924b21e5c7ea879110463b243cc8f6b09a201c404680eb0b961a4427d81851f4e128404880372282032c05480d70d6a2f945f08d2f0a32147428d92af0aae051487081570a5608847af8667092a0c44226800b10fa06540dd922b1a05035e00485cb09a21a4427d84a1015201c4046820f01d6032c01b8fa71ffe34a404885db0bc637a43fb8d0e819b1cd41de9060819713440e0874b0d39031e194835f22f102ce20584111f460d02048c03b1a71023607d8ba900c1022e0708c6e807700240468009270200ec00480cb01b100ee03080cb018e34a406680b300761a1c25a85c10116061404840cd811a12d418e40cb8a0a0232063d047011b1a1c24485cd011902be23f806080e3018403880fa812f00e43184095806a11842258857086210cc112948c8123158c53f8cc8811b12d4a4b8503003a03aa045c01d018d019626980db2441015e9928ef1079100de3e980372396128c17e82d0806f173401b8aef18f60bfc04a80f0806f17343e98c6309a6023424484fb09660cbc360874d0fa6332c6058c9b0ac61704a1f866a806700cc26980270b820312019c027005b170403e402789b21344001401d803a000c65480c4803b000ca5a85c10b1e5354073864723be2dac00e81c5017e03940008087080606741408b49169a1d7c7b4401b88c2006a00ecf0103de007200fc5cd00a1007625b82f305ba13bc1d3401b80aa094200cc48b0d220192006c4b30171002603080030012035c58e84df0fba020a004c061001204c400f800d000613642b881bb1f52017c1138ae906ea0ab4155810502e6006c2a9400d803e0184002851900060024098812b06ea06140068647190606ac13e8027003a032c87a8083240e479c82a879708ba176c777808b003210fa006c061000a0034001401f8256084400f808300c2001428c90550bb6000c26f80090e1204c2014c5751555007e03085270009006655580cc80130024030400f989600da004c00500060024016800f00322c74006400f80060374014800f00be00fc1cc80050a320a1c99282150f2a00cc77d852701064af422e801f21a100b61c1800300be07bc2cb802d0106137c3108350805b00fc001805f03de00b4002810f0222103a006c4df0a4e020a004c06100060014293808309be00ec0c3851900be037458e80fd00ae0034201848f21a208f400480910b82415c42c885510b63ddc77d87c702de0b3c21a92d9052a19ec2ed819526810026001805f091e4344004803f07322eec43d825d223202ba02bc00301ba0014293808309be2c7407e805f007e0e640c38519233a17cc2ed845d042a434411e8103012e007c02b4103a4d61e644038f77030e100c0b78625052a) (q (ReplayFast.packedGroup 6 0x3094008835f16de46841ac8b66803b00dc000400b803a0002001c0010d2217340058051002e100c001815700720af4017803f06b6010c0ef8ba307be2e72021caa507be2a82017c00b00a2005c01c82c30b9a0fe4001815708064c4c025804d03ae00bc021835b07be013a017ca95005e287a027ca8d005e2862026c04b02ae0c9c201804d15620d6c1ef8aa680970c9c20181df03a601341ad804b005e2d741ef8b56809729dc1ef8a5e8073000c0ab85cd0072012c0ef81d300b9012e5578a1d03ae00bc54940398b9a000c0ab800b00a2005c201803f00ae0d6c0ef8aa907be2aca001c3f9000600e40058051002e100c2e6804b009e0b0c15e8b7703be2dec54d83df022a2dca027c04b0806015c0ef804f056a2e9455183df022a2e7a027cb9b153e0f7c08a8b7c8097012c02781dd00af2e8415a8b94809f2bd415a8ae680970b0c15e8adb03ba2dda01cc5cd2626002c00e822b1ee6007c01c8067005e012a001c00b00a2005c1fc85cd262600dc3b5803f07ea01340ee81d703be015c02d802f009e017c001405b83ba075c02b803707f2093402d806700bf042411890e080af0fe4512802f15860b1455a403f8016014400b83f9007e0afc02b405b83be075c54982c515150136026805b058a017653a802f16b5016e5a3802f148d013601b83f903a6073c02690e100c208c40848ad3058a2caa02bc2b505862d92028c5cd07f2024401dc76b0eda144c386803a8093021c29b85cd006e1a4402894248077473c038400b8076002a023c03b000100fe01f83f1058a110a01fcb6316be0af45b0400b808e012401f800a800b001400040518c2a0232026caad155e0b1454c404b80960e641fa822b00c5010e54f8a9d058a2a5a01cc0730085002e01c800a809305540054047891a002a01fc03f001500ee01d800a80430e0c0104027804e02a2011c0230bed011601380a6807300e40474041804e224425080a309121a4404887470bbe014439780c7008d005e014802d008a005c01ed1bd0f2a3cdc81c823d08c2061472985db006737a4000402d800200ac01640299ee6000200bc057001f02d40004009896e0012003c001003a2c7a002c01d112100060008007009100060078477010e14f429b807f0c2a002404180790032008c003800100160014a3393bb233200a4311821d07b5003e004800f0105002600480190046001c000846d009a023404586170d8e459ca25800b00d6187c30d8089149229a48708075143900260048033002e017a019c67b08da47fc043853901410026019800900e60102019c079010611b404385390125008620186b7078a1b82003c02122ce001c09540218106005e004800f80e600f2003c00900e6001c01e8082800f003c00b800900aa00c402d8247262e1e5479b8077028a1e643e7908b08ba0a0c0268073013e01ac8ac8527289612742ed80070602049401080ff020200cc04d8acb18a5003e63f808300b601e42fe864d00ba002423081f70062026402a81852376394c8f387990f221e543cb85190a36201c4118f371df63f5481c9291012a08f41258243028a051c37892dd24e204c41808403050e0ec435186530afa4de40898fec8003003c00040a781ae0002006c00d01cd01960328000814b02cc00040a381960002020c041000100f601e800080c7018c00040a1801a02f204ec5b10001026e2e98000812f21f40004091a9020002046cc3b0001022e385800081133f740004087a4fe000203cc001001a01e2042cc4b000101fe184800080fb450400040719daa0002036cfa3000101ae00680f480d30354000406781820002030c0690001017e00680aa80b700340514059801a39c202bc00d1cbd013e0648000808f003420b4045801a399a021c00d04e100ee06f80008073017c0004033819e0002017c0c3000100b60068d6e8057036c000402389ae000200ec4d300010066035800080230a7c000400d80460034027800100460114000802b02ee03740058023006200340ac80a10f223b2400e802f010601f400c819d1fee1e04008802d002e098c094402d800200ac03f80dd001600c405087971faa1e643e782b10522178ca4f82091d861b6c03a886703c10076011801d02b203bc1588ad5005a00cc0ca85c90f7a456417482e4806700040118159003a00ac01680dd001605dc01880a10ad21e44764816102be0d9c07b804d0002172401180ef05622b5415285ab08c61a4c0cb82d528d900b600080dd001600ac0bb803101421e5c77785690f2220bc764807d0f3600b40ce878125824e2a00ec00101ba002c01581770062008c05087971dde1e4441780ef05622b549bd864308d601f4295853d187606747fb80f70a4e013421e80ad14e23c1400e40238d2a008a017c00122820004015802f0106011400c402f8002022c34a80010056020c3448159005e01fc22e80b0805700ac0198023800203842698c6f09fe128c00080e109a600341528ed901a6008c03393b104fd00ce34a802b81760002014c0010a9e51aa012c031005100660ac802f00910036000800d008a000400680ef00320ac456a802509b206ec2b885c9234a3c743a3802b22824da429a812b1d5e0564024802f2912020a017c00101ba2b5c0054025800200bc0da8195001a0064095869301de0ac456a80dd0016056403e91bd004a) (ReplayFast.packedGroup 4 0xe0018187030a004633d8085006e01940118d748007001c33d80850032193401b8065011a021c0108053004a00a4011807d0a7a14dc01a803f1aea363c227800320d21ca42b185c10a320654959807100ea14a4008803a8043001c79687971dde00dc04686170cf6021400c864d00fa00e402880250052008c01f8e8100ce1ca428c86b503ce162c2ed8e4d0ad200cc70d823d04ce008414a806e803700ac02e80688013118402a8043005e1b0c30780130c5e08f42ed801a800f001c00440018082000200ec01d22910196032800080ff0074052407b8146000203cc01d019901ce00e80e88027004c000401f803e0002037c01d013901ae00e90e08017002c00e809680d313f40004067a55e0002007c00f2341000e00183cc80c700743fb40618102000202fc00303c9017625b800080b7000c0f04057801e3a22028c00f1d25013e00182ca809b000c163404b80060b3a024c6910001010e2448000805700ac000403788e20002012c5cd000100260048025007a00da012cea1000600040048091004a3aa201fc003001605140f0819500d23cec28940398002000c012c0250b82146418294c88047000400e806f08e201242058411004500de0078e94801336440048000805f000401a8825105220643c78433056601ea008c01d001e))) (q (ReplayFast.packedGroup 3 0x124032800f1b0a003c021804900ca003400484c91b1d003e0068003007a00e474f400d804a010c00284a11f4e0004013807b001a018c01987bd003900363de8005094201ec0218025004e00047d384a30092001c326801100c2019c520800f001a01fc00f876d0b5e01e400a401180da01aa001c00300fa016401c8003005a00a2001c01b003201f400380030f8235447968fd1004200449608d8e8007000c00cc00705120a2c0428023003635d2001c0030032006c010c049004a00842e08b94804301f46c7401980fa000c04280071e5a06143cc8f6b1eee012c027823d052a01c40ca805f0b82008c01983891d01) (q (ReplayFast.packedGroup 2 0x1540c28005094201ec012804500023e9c02480071e5a1e5c7ea87951e6e1e647bb828b0062002c0a2806100ce14d4294800f009a0a54039400f804a0514030852b0012000c00b805700aa001c7968791104608f403a80d90025002e001807700b608f40ca91790652002a006c00900720142004c0030086) (ReplayFast.packedGroup 0 0x14804700020024024804300ca014a000c0090006005c006804300ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37144 : (runProg 6 (evenMask 217) (s37144,get4 s37144 0) p37144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h55 h74 h85 h86 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,Z4688,Z901,Z901⟩,⟨(R u16 Z1618 16),Z6082,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u116 Z2582 116),(R (R Z7351 u55 55) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z180,Z3813,Z180,Z180⟩,⟨Z1106,(R (R Z4898 u8 8) u124 124),Z1106,Z1106⟩,⟨Z1857,Z6496,Z1857,Z1857⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R Z7725 u55 55) u119 119),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4096,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2061,Z6776,Z2061,Z2061⟩,(R u57 Z3106 57)⟩,⟨⟨(R u46 Z681 46),Z4380,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1496,(R Z5457 u86 86),Z1496,Z1496⟩,⟨(R u46 Z2345 46),Z7004,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z4749 u8 8),Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6134,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2679 116),Z7502,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3860,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z4966,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z6570,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2924 57),(R (R Z7794 u55 55) u119 119),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4164,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1371 27),Z5165,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2145 108),Z6839,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u16 Z731 16),(R Z4460 u124 124),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1517,Z5568,Z1517,Z1517⟩,⟨Z2409,Z7083,Z2409,Z2409⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z4782 u8 8),Z992,Z992⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R (R Z2722 u21 21) u55 55),Z7536,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z332,Z3885,Z332,Z332⟩,⟨Z1214,Z5066,Z1214,Z1214⟩,⟨Z1958,(R (R Z6623 u55 55) u119 119),Z1958,Z1958⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z558 91),Z4240,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R Z5190 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨Z1539,Z5956,Z1539,Z1539⟩,⟨(R u46 (R u16 Z2439 16) 46),Z7125,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R Z4852 u8 8),Z1027,Z1027⟩,⟨Z1822,(R (R Z6393 u55 55) u119 119),Z1822,Z1822⟩,⟨(R Z2774 u38 38),Z7652,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z389,(R Z4028 u8 8),Z389,Z389⟩,⟨Z1247,(R Z5093 u86 86),Z1247,Z1247⟩,⟨Z2019,Z6722,Z2019,Z2019⟩,(R u121 Z2979 121)⟩,⟨⟨Z642,(R Z4316 u86 86),Z642,Z642⟩,⟨(R u91 Z1426 91),(R Z5316 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,Z6951,Z2276,Z2276⟩,(R u128 Z3310 128)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4608,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1571 27),(R (R Z6021 u55 55) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z7308,Z2558,Z2558⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z4704,Z908,Z908⟩,⟨Z1634,(R (R Z6093 u55 55) u119 119),Z1634,Z1634⟩,⟨Z2586,Z7359,Z2586,Z2586⟩⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1110,Z4914,Z1110,Z1110⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6528 u55 55) u119 119),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2898 116),(R (R Z7739 u55 55) u119 119),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4112 u124 124),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1344,Z5137,Z1344,Z1344⟩,⟨(R u57 Z2067 57),Z6798,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u46 Z691 46),Z4400,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1503,(R (R Z5470 u86 86) u124 124),Z1503,Z1503⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7013,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R Z4755 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6162 u55 55) u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2686 116),Z7509,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3864,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1182,Z4987,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z6592,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2928 57),(R (R Z7846 u55 55) u119 119),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4184,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1380 91),Z5172,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6846 u55 55) u119 119),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u46 Z3178 46)⟩,⟨⟨Z735,Z4476,Z735,Z735⟩,⟨Z1521,Z5713,Z1521,Z1521⟩,⟨Z2418,Z7087,Z2418,Z2418⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z4795 u8 8),Z1003,Z1003⟩,⟨Z1788,(R (R Z6288 u55 55) u119 119),Z1788,Z1788⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7544 u55 55) u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z343,(R Z3980 u8 8),Z343,Z343⟩,⟨(R Z1224 u8 8),Z5072,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1969 37),(R (R Z6681 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u16 Z582 16),Z4260,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1397 27),(R Z5211 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2253 108),(R (R Z6899 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z774 u80 80),Z4548,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1549,Z5974,Z1549,Z1549⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7132,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),(R Z4864 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6449,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2779 u38 38),Z7662,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z398,(R Z4036 u8 8),Z398,Z398⟩,⟨(R Z1251 u86 86),(R (R Z5099 u86 86) u124 124),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6734,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z2998 u124 124)⟩,⟨⟨Z656,(R Z4328 u86 86),Z656,Z656⟩,⟨Z1450,Z5383,Z1450,Z1450⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6972,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4628,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z6032,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2563 u52 52),Z7312,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,Z4720,Z918,Z918⟩,⟨(R u128 Z1645 128),Z6105,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7367,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u37 Z1878 37),Z6540,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7760,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4132 u86 86),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1352 74),Z5153,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u121 Z2102 121),Z6819,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z714 74),Z4424,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1508,(R Z5479 u86 86),Z1508,Z1508⟩,⟨Z2388,(R (R Z7034 u55 55) u119 119),Z2388,Z2388⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),(R Z4761 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z6240,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7519,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3874,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1201,(R Z5039 u124 124),Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6596 u55 55) u119 119),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z528 27),Z4204,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1384 91),Z5177,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2194 u44 44),Z6860,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3193⟩,⟨⟨Z744,Z4496,Z744,Z744⟩,⟨Z1526,Z5772,Z1526,Z1526⟩,⟨Z2429,Z7108,Z2429,Z2429⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨(R Z1013 u52 52),(R (R Z4803 u8 8) u86 86),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1811,Z6364,Z1811,Z1811⟩,⟨Z2757,Z7633,Z2757,Z2757⟩⟩,⟨⟨(R Z349 u69 69),(R Z3996 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1232,Z5079,Z1232,Z1232⟩,⟨(R u101 Z1986 101),(R (R Z6701 u55 55) u119 119),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z600 108),Z4276,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),(R Z5218 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),Z6923,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u16 Z781 16),Z4564,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1554 27),Z5990,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7140,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3508⟩⟩,⟨⟨⟨Z139,Z3786,Z139,Z139⟩,⟨Z1036,(R Z4874 u8 8),Z1036,Z1036⟩,⟨(R u108 Z1849 108),Z6464,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2801 u86 86),(R (R Z7680 u55 55) u119 119),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z403 u80 80),Z4052,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5106,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2050,Z6743,Z2050,Z2050⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),(R Z4348 u86 86),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1475 85),Z5401,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2317 101),Z6982,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3319⟩,⟨⟨(R u65 Z866 65),Z4648,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z6058,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2571 116),Z7333,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u86 86),(R Z4738 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1659,Z6125,Z1659,Z1659⟩,⟨(R Z2646 u119 119),(R (R Z7375 u55 55) u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3841,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,Z4945,Z1156,Z1156⟩,⟨(R u37 Z1885 37),(R (R Z6561 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2916 57),Z7773,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4148,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1364 27),Z5161,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2117,Z6829,Z2117,Z2117⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z726 16),Z4444,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1512,(R Z5497 u86 86),Z1512,Z1512⟩,⟨Z2403,Z7058,Z2403,Z2403⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z4768 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1760,Z6256,Z1760,Z1760⟩,⟨(R (R u116 Z2699 116) u124 124),Z7528,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R Z322 u8 8),Z3881,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1206,Z5061,Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z6619,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z550 91),Z4220,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z5184 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2201 108),(R (R Z6881 u55 55) u119 119),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3202⟩,⟨⟨Z764,Z4512,Z764,Z764⟩,⟨Z1532,Z5841,Z1532,Z1532⟩,⟨Z2433,Z7115,Z2433,Z2433⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3747,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1019 116),(R (R Z4809 u8 8) u86 86),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1815,Z6372,Z1815,Z1815⟩,⟨Z2764,Z7644,Z2764,Z2764⟩⟩,⟨⟨Z382,(R Z4012 u8 8),Z382,Z382⟩,⟨Z1236,Z5087,Z1236,Z1236⟩,⟨(R u101 Z1999 101),Z6713,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z611 108),Z4300,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),Z5261,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6947,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u16 Z789 16),Z4584,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1564 27),Z5998,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R (R Z7150 u55 55) u119 119),Z2537,Z2537⟩,Z3536⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3801,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4887 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u108 Z1853 108),(R (R Z6485 u55 55) u119 119),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2805 u86 86),Z7697,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5113,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2057,Z6767,Z2057,Z2057⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u16 Z674 16),(R Z4364 u86 86),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1483,(R Z5427 u86 86),Z1483,Z1483⟩,⟨(R u46 Z2336 46),Z6996,(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3337⟩,⟨⟨Z887,Z4668,Z887,Z887⟩,⟨Z1606,Z6066,Z1606,Z1606⟩,⟨(R u116 Z2578 116),Z7340,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3599,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z904,Z4692,Z904,Z904⟩,⟨(R u16 Z1620 16),Z6084,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u116 Z2583 116),Z7353,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z181,Z3814,Z181,Z181⟩,⟨Z1107,(R Z4900 u8 8),Z1107,Z1107⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6498,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7730 u55 55) u119 119),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4100,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1329,Z5134,Z1329,Z1329⟩,⟨Z2062,(R (R Z6777 u55 55) u119 119),Z2062,Z2062⟩,(R u57 Z3110 57)⟩,⟨⟨(R u16 Z685 16),Z4384,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1500,(R Z5460 u86 86),Z1500,Z1500⟩,⟨(R u46 Z2348 46),Z7006,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3347⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R Z4751 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6150,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2680 116),Z7503,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3861,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),Z4975,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),Z6572,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2925 57),Z7809,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4168,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1377 27),(R Z5169 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6840,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3167⟩,⟨⟨(R u16 Z732 16),Z4464,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1518,(R Z5569 u124 124),Z1518,Z1518⟩,⟨Z2412,Z7084,Z2412,Z2412⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R (R Z4784 u8 8) u86 86),Z995,Z995⟩,⟨Z1773,Z6282,Z1773,Z1773⟩,⟨(R u101 Z2732 101),(R (R Z7537 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1216,Z5069,Z1216,Z1216⟩,⟨(R u37 Z1959 37),(R (R Z6624 u55 55) u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z560,(R Z4244 u124 124),Z560,Z560⟩,⟨Z1394,(R Z5191 u124 124),Z1394,Z1394⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z771 u80 80),Z4536,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1542,Z5958,Z1542,Z1542⟩,⟨(R u16 Z2444 16),(R (R Z7126 u55 55) u119 119),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),(R Z4857 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1825,(R (R Z6394 u55 55) u119 119),Z1825,Z1825⟩,⟨(R Z2776 u38 38),Z7655,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z391,(R Z4032 u8 8),Z391,Z391⟩,⟨(R Z1248 u86 86),(R Z5095 u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2028,Z6726,Z2028,Z2028⟩,(R u121 Z2980 121)⟩,⟨⟨Z643,(R Z4320 u86 86),Z643,Z643⟩,⟨(R u91 Z1428 91),(R Z5323 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6956,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4612 u124 124),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1572 27),(R (R Z6022 u55 55) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2560,Z7309,Z2560,Z2560⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z4708,Z909,Z909⟩,⟨(R u128 Z1636 128),(R (R Z6094 u55 55) u119 119),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2587,(R (R Z7360 u55 55) u119 119),Z2587,Z2587⟩⟩,⟨⟨Z187,Z3826,Z187,Z187⟩,⟨Z1111,Z4921,Z1111,Z1111⟩,⟨(R u108 Z1862 108),Z6534,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 Z2899 128),Z7743,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u74 Z488 74),Z4116,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1345 74),Z5141,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u121 Z2093 121),Z6801,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z702 74),Z4408,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R Z5472 u86 86),Z1504,Z1504⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7014 u55 55) u119 119),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R Z4757 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,(R (R Z6163 u55 55) u119 119),Z1712,Z1712⟩,⟨(R u116 Z2689 116),(R (R Z7510 u55 55) u119 119),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4999 u124 124),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),(R (R Z6593 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨(R u91 Z1381 91),Z5174,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z6848,Z2170,Z2170⟩,(R Z3180 u64 64)⟩,⟨⟨Z738,Z4480,Z738,Z738⟩,⟨Z1523,Z5754,Z1523,Z1523⟩,⟨Z2420,Z7090,Z2420,Z2420⟩,Z3433⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3721,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1006,(R (R Z4796 u8 8) u124 124),Z1006,Z1006⟩,⟨Z1789,Z6353,Z1789,Z1789⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7558,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z346,(R Z3984 u8 8),Z346,Z346⟩,⟨(R Z1225 u8 8),(R Z5073 u86 86),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1971 37),(R (R Z6682 u55 55) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4264,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),(R Z5214 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2256 108),Z6920,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z775 u80 80),Z4552,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1551 u86 86),Z5976,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u128 Z2469 128),Z7134,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),(R Z4866 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1846 108),Z6456,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2784,Z7664,Z2784,Z2784⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4040 u8 8) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1252,(R Z5100 u86 86),Z1252,Z1252⟩,⟨(R (R Z2035 u8 8) u38 38),Z6738,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z660,(R Z4332 u86 86),Z660,Z660⟩,⟨(R Z1469 u21 21),Z5388,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2291 37),Z6974,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z830,Z4636,Z830,Z830⟩,⟨(R u91 Z1586 91),Z6038,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u52 52),Z7315,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z4724 u124 124),Z924,Z924⟩,⟨(R u128 Z1647 128),Z6113,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2618 u52 52),(R (R Z7368 u55 55) u119 119),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z191,Z3835,Z191,Z191⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z6550,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7761 u55 55) u119 119),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u74 Z496 74),Z4136,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1353 74),Z5155,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u121 Z2106 121),Z6821,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4428,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1509,(R Z5488 u86 86),Z1509,Z1509⟩,⟨Z2389,Z7054,Z2389,Z2389⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),(R Z4762 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z6245,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2696 116),(R (R Z7520 u55 55) u119 119),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1202,(R Z5051 u124 124),Z1202,Z1202⟩,⟨(R u101 Z1932 101),Z6612,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z531 27),Z4208,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R Z5180 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2195 u44 44),(R (R Z6861 u55 55) u119 119),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u128 Z3195 128)⟩,⟨⟨Z750,Z4500,Z750,Z750⟩,⟨Z1527,Z5784,Z1527,Z1527⟩,⟨Z2430,Z7109,Z2430,Z2430⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3743,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),(R (R Z4804 u8 8) u86 86),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,Z6366,Z1812,Z1812⟩,⟨Z2758,Z7640,Z2758,Z2758⟩⟩,⟨⟨(R Z350 u69 69),(R Z4000 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1233,Z5081,Z1233,Z1233⟩,⟨(R u101 Z1988 101),(R (R Z6702 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z605 74),Z4288,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1402 27),(R (R Z5219 u86 86) u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),Z6924,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u16 Z783 16),Z4568,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1558 27),Z5992,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),Z7142,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3510⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R u85 Z1079 85),(R Z4876 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u116 Z1850 116),Z6473,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2802 u86 86),(R (R Z7685 u55 55) u119 119),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z404 u80 80),Z4056,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5108,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2053,Z6745,Z2053,Z2053⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z670 u69 69),(R Z4352 u86 86),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1476,(R Z5418 u86 86),Z1476,Z1476⟩,⟨(R u101 Z2320 101),Z6983,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3321⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4652,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),Z6060,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z7334,Z2573,Z2573⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u86 86),(R Z4740 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6126,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2674 116),(R (R Z7390 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3854,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z4952 u86 86),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6562 u55 55) u119 119),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z7774 u55 55) u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4152,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1367 27),(R Z5162 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 Z2122 46),Z6830,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z727 16),Z4448,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1513,(R (R Z5503 u86 86) u124 124),Z1513,Z1513⟩,⟨Z2404,Z7059,Z2404,Z2404⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R (R Z4769 u8 8) u86 86),Z985,Z985⟩,⟨Z1761,Z6258,Z1761,Z1761⟩,⟨Z2700,(R (R Z7529 u55 55) u119 119),Z2700,Z2700⟩⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1208,Z5062,Z1208,Z1208⟩,⟨(R u101 Z1938 101),Z6620,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z554 91),Z4224,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5187 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),Z6887,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z765,Z4516,Z765,Z765⟩,⟨Z1533,Z5898,Z1533,Z1533⟩,⟨Z2434,(R (R Z7116 u55 55) u119 119),Z2434,Z2434⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1022 116),(R (R (R Z4810 u8 8) u86 86) u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,Z6382,Z1817,Z1817⟩,⟨Z2766,Z7647,Z2766,Z2766⟩⟩,⟨⟨Z383,(R Z4016 u8 8),Z383,Z383⟩,⟨Z1237,(R Z5088 u86 86),Z1237,Z1237⟩,⟨(R Z2009 u119 119),Z6715,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2956 57)⟩,⟨⟨Z618,(R Z4304 u124 124),Z618,Z618⟩,⟨(R u91 Z1422 91),Z5294,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6948,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u16 Z790 16),Z4588,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1565 27),Z6000,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z7164,Z2541,Z2541⟩,Z3539⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3805,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4888 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u116 Z1854 116),(R (R Z6486 u55 55) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2859,Z7702,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z424 1),Z4084,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5114,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2058,Z6768,Z2058,Z2058⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u46 (R u16 Z675 16) 46),(R Z4368 u86 86),(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u85 Z1487 85),(R (R Z5428 u86 86) u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u46 Z2339 46),Z6998,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3339⟩,⟨⟨Z894,Z4676,Z894,Z894⟩,⟨Z1608,Z6068,Z1608,Z1608⟩,⟨(R u116 Z2579 116),(R (R Z7341 u55 55) u119 119),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z4696,Z905,Z905⟩,⟨(R u16 Z1623 16),Z6090,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2584,Z7354,Z2584,Z2584⟩⟩,⟨⟨Z184,Z3816,Z184,Z184⟩,⟨Z1108,Z4904,Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z6500,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7736,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u10 10),(R Z5135 u124 124),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2063,Z6795,Z2063,Z2063⟩,(R u57 Z3112 57)⟩,⟨⟨(R u46 (R u16 Z686 16) 46),Z4388,(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨Z1501,(R Z5465 u86 86),Z1501,Z1501⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7007 u55 55) u119 119),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),(R Z4752 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6160,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2683 116),Z7504,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3862,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R Z4976 u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),Z6582,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2926 57),(R (R Z7810 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4172,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1378 91),Z5170,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z6843,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u16 Z733 16),Z4468,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1519,(R Z5581 u124 124),Z1519,Z1519⟩,⟨Z2414,Z7085,Z2414,Z2414⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3716,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1000,(R Z4789 u8 8),Z1000,Z1000⟩,⟨Z1786,(R (R Z6285 u55 55) u119 119),Z1786,Z1786⟩,⟨(R u101 Z2734 101),Z7541,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z335,Z3934,Z335,Z335⟩,⟨Z1219,(R Z5070 u124 124),Z1219,Z1219⟩,⟨(R u37 Z1960 37),Z6678,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z565,Z4248,Z565,Z565⟩,⟨(R u27 Z1395 27),Z5192,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2250 108),Z6896,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3237 u55 55)⟩,⟨⟨(R Z772 u80 80),Z4540,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1545,Z5966,Z1545,Z1545⟩,⟨(R u46 (R u16 Z2450 16) 46),Z7128,(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R Z4860 u8 8),Z1029,Z1029⟩,⟨Z1831,(R (R Z6395 u55 55) u119 119),Z1831,Z1831⟩,⟨(R Z2777 u38 38),Z7657,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z392,(R Z4033 u8 8),Z392,Z392⟩,⟨(R Z1249 u86 86),(R Z5096 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R Z2032 u38 38),(R (R Z6729 u55 55) u119 119),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z644,(R Z4324 u86 86),Z644,Z644⟩,⟨(R Z1446 u124 124),Z5336,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6957 u55 55) u119 119),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4616,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1580 91),(R (R Z6023 u55 55) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2561,Z7310,Z2561,Z2561⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z4712 u124 124),Z911,Z911⟩,⟨(R u128 Z1641 128),(R (R Z6095 u55 55) u119 119),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2592,Z7362,Z2592,Z2592⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨(R u116 Z1863 116),Z6536,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u128 Z2900 128),Z7745,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u74 Z491 74),Z4120,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1347 74),Z5148,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u121 Z2096 121),Z6803,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z703 74),(R Z4412 u124 124),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1505,(R Z5474 u86 86),Z1505,Z1505⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7028,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3357⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z970 91),(R Z4758 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1726,(R (R Z6164 u55 55) u119 119),Z1726,Z1726⟩,⟨(R u116 Z2692 116),Z7512,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3868,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u85 Z1188 85),Z5005,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1899 101),(R (R Z6594 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z518 27),Z4192,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R Z5175 u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2181,Z6853,Z2181,Z2181⟩,(R u128 Z3186 128)⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨Z1524,Z5759,Z1524,Z1524⟩,⟨Z2424,Z7092,Z2424,Z2424⟩,Z3434⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3722,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1011 u52 52),(R (R Z4800 u8 8) u86 86),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1791,Z6358,Z1791,Z1791⟩,⟨Z2753,(R (R Z7559 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),(R Z3988 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1226 u8 8),Z5076,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1973 37),(R (R Z6683 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z593 74),Z4268,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),(R Z5215 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2258 108),Z6921,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u16 Z778 16),Z4556,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1552 u86 86),Z5981,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7135 u55 55) u119 119),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1034 116),(R Z4869 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z6460,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2796,(R (R Z7665 u55 55) u119 119),Z2796,Z2796⟩⟩,⟨⟨(R Z401 u80 80),(R Z4044 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1253 u86 86),(R Z5101 u86 86),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6739,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z665 u69 69),(R Z4336 u86 86),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,Z5397,Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z6979,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u65 Z859 65),(R Z4640 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z6046,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2568 116),Z7317,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,(R Z4728 u124 124),Z925,Z925⟩,⟨(R u128 Z1650 128),Z6115,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2623 116),Z7372,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z192,Z3837,Z192,Z192⟩,⟨Z1148,(R Z4934 u124 124),Z1148,Z1148⟩,⟨(R u37 Z1880 37),Z6558,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2904 116),(R (R Z7766 u55 55) u119 119),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u74 Z497 74),Z4140,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨(R u121 Z2109 121),Z6826,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z724,Z4432,Z724,Z724⟩,⟨Z1510,(R Z5490 u86 86),Z1510,Z1510⟩,⟨Z2392,Z7056,Z2392,Z2392⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),(R Z4764 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z6247,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7522,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1203,Z5057,Z1203,Z1203⟩,⟨(R u101 Z1934 101),Z6617,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2197 108),Z6875,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z761,(R Z4504 u124 124),Z761,Z761⟩,⟨Z1529,Z5796,Z1529,Z1529⟩,⟨Z2431,Z7110,Z2431,Z2431⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u52 52),(R (R Z4806 u8 8) u86 86),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1813,Z6369,Z1813,Z1813⟩,⟨Z2760,(R (R Z7641 u55 55) u119 119),Z2760,Z2760⟩⟩,⟨⟨(R Z352 u69 69),(R Z4004 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1234,(R Z5085 u124 124),Z1234,Z1234⟩,⟨(R u101 Z1995 101),(R (R Z6703 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4292,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1403 27),(R Z5220 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),Z6929,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u16 Z784 16),Z4576,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1559 27),Z5994,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R Z7143 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3512⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨(R u85 Z1086 85),(R Z4885 u8 8),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1851,Z6475,Z1851,Z1851⟩,⟨(R Z2803 u86 86),Z7688,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4064 u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5111,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2055,(R (R Z6746 u55 55) u119 119),Z2055,Z2055⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z671,(R Z4356 u86 86),Z671,Z671⟩,⟨(R u85 Z1481 85),(R Z5420 u86 86),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2322 101),(R (R Z6990 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3322⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4660,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),Z6062,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z7335,Z2574,Z2574⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z4747 u8 8),Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6128,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2676 116),(R (R Z7395 u55 55) u119 119),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3858,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1173 u55 55),(R Z4955 u86 86),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1889 101),(R (R Z6563 u55 55) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2918 57),Z7788,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4156,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1368 27),Z5163,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 Z2134 46),Z6834,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3155⟩,⟨⟨(R u16 Z728 16),Z4452,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1514,Z5514,Z1514,Z1514⟩,⟨Z2405,Z7060,Z2405,Z2405⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z4773 u8 8),Z989,Z989⟩,⟨Z1762,Z6261,Z1762,Z1762⟩,⟨(R u37 Z2706 37),Z7531,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1210,Z5064,Z1210,Z1210⟩,⟨(R u101 Z1941 101),(R (R Z6621 u55 55) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z555 91),Z4228,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z5188,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2205 108),Z6889,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3211⟩,⟨⟨Z766,Z4520,Z766,Z766⟩,⟨Z1536,(R (R Z5946 u55 55) u119 119),Z1536,Z1536⟩,⟨Z2435,Z7118,Z2435,Z2435⟩,Z3463⟩⟩,⟨⟨⟨Z113,Z3750,Z113,Z113⟩,⟨(R u116 Z1025 116),(R (R Z4811 u8 8) u86 86),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨Z2768,Z7649,Z2768,Z2768⟩⟩,⟨⟨Z385,(R Z4020 u8 8),Z385,Z385⟩,⟨Z1244,(R Z5089 u86 86),Z1244,Z1244⟩,⟨Z2011,Z6719,Z2011,Z2011⟩,(R u121 Z2977 121)⟩,⟨⟨Z639,Z4308,Z639,Z639⟩,⟨(R u91 Z1423 91),(R Z5295 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6949,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u16 Z793 16),Z4596,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1566 27),Z6010,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,(R (R Z7165 u55 55) u119 119),Z2547,Z2547⟩,Z3540⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3810,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4890 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u108 Z1855 108),(R (R Z6488 u55 55) u119 119),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2875,(R (R Z7703 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨(R Z429 u10 10),Z4088,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5129,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2059,Z6769,Z2059,Z2059⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z679,Z4372,Z679,Z679⟩,⟨Z1489,(R Z5439 u86 86),Z1489,Z1489⟩,⟨(R u46 Z2341 46),(R (R Z6999 u55 55) u119 119),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3340⟩,⟨⟨Z896,Z4680,Z896,Z896⟩,⟨(R u16 Z1614 16),Z6070,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2580 116),Z7343,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z906,(R Z4700 u124 124),Z906,Z906⟩,⟨(R Z1628 u64 64),Z6092,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2585,Z7357,Z2585,Z2585⟩⟩,⟨⟨Z185,Z3817,Z185,Z185⟩,⟨Z1109,Z4910,Z1109,Z1109⟩,⟨(R u116 Z1860 116),(R (R Z6525 u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2897 116),Z7738,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1331 u10 10),Z5136,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2064,Z6797,Z2064,Z2064⟩,(R u57 Z3116 57)⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z4392,(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1502,(R Z5469 u86 86),Z1502,Z1502⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7011,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R (R Z4753 u8 8) u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6161 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2685 116),Z7507,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1180,Z4984,Z1180,Z1180⟩,⟨(R u101 Z1895 101),Z6590,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2927 57),(R (R Z7815 u55 55) u119 119),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4180 u124 124),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1379 91),Z5171,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6845,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u16 Z734 16),Z4472,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1520,Z5602,Z1520,Z1520⟩,⟨Z2415,Z7086,Z2415,Z2415⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,(R Z4792 u8 8),Z1001,Z1001⟩,⟨Z1787,(R (R Z6286 u55 55) u119 119),Z1787,Z1787⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7543,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z336,(R Z3976 u8 8),Z336,Z336⟩,⟨(R Z1222 u8 8),Z5071,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1962 37),Z6680,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2946⟩,⟨⟨(R u16 Z570 16),(R Z4256 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1396 27),Z5201,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),Z6898,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3240 128)⟩,⟨⟨(R Z773 u80 80),(R Z4544 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1548 u86 86),Z5973,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u108 Z2466 108),Z7129,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1030 116),(R Z4861 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6396 u55 55) u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2778 u38 38),(R (R Z7658 u55 55) u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z395,(R Z4035 u8 8),Z395,Z395⟩,⟨(R Z1250 u86 86),(R Z5098 u86 86),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6732,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z647,(R Z4327 u86 86),Z647,Z647⟩,⟨Z1447,Z5345,Z1447,Z1447⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6971,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4620,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1584 91),(R (R Z6024 u55 55) u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2562 u52 52),Z7311,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z4716,Z913,Z913⟩,⟨Z1643,(R (R Z6096 u55 55) u119 119),Z1643,Z1643⟩,⟨Z2594,Z7365,Z2594,Z2594⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨Z1113,Z4926,Z1113,Z1113⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6538,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2901,(R (R Z7746 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨(R u74 Z492 74),Z4128,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1350 74),Z5150,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u121 Z2100 121),(R (R Z6804 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨Z1507,(R Z5477 u86 86),Z1507,Z1507⟩,⟨Z2382,(R (R Z7029 u55 55) u119 119),Z2382,Z2382⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u91 Z971 91),(R Z4759 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u38 38),Z6238,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7513,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3873,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1199 u119 119),Z5038,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1901 101),(R (R Z6595 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z522 27),(R Z4196 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z5176,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),(R (R Z6854 u55 55) u119 119),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3188 128)⟩,⟨⟨Z742,Z4492,Z742,Z742⟩,⟨Z1525,Z5770,Z1525,Z1525⟩,⟨Z2427,(R (R Z7093 u55 55) u119 119),Z2427,Z2427⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1012 u52 52),(R (R Z4802 u8 8) u86 86),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1799,Z6362,Z1799,Z1799⟩,⟨Z2755,(R (R Z7564 u55 55) u119 119),Z2755,Z2755⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z3992 u8 8) u86 86),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1227 u8 8),Z5078,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1985 101),(R (R Z6684 u55 55) u119 119),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4272,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1400 27),(R Z5216 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2260 108),Z6922,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u16 Z780 16),Z4560,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨Z2488,Z7137,Z2488,Z2488⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),(R Z4870 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1848,Z6461,Z1848,Z1848⟩,⟨Z2800,Z7679,Z2800,Z2800⟩⟩,⟨⟨Z402,(R Z4048 u8 8),Z402,Z402⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨Z2047,Z6740,Z2047,Z2047⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4344 u86 86),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1473 u21 21),(R Z5400 u124 124),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),(R (R Z6980 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4644,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1591 91),Z6048,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2570 116),(R (R Z7318 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z929,(R Z4735 u8 8),Z929,Z929⟩,⟨(R Z1653 u80 80),Z6121,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2630 116),Z7374,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z193,Z3839,Z193,Z193⟩,⟨Z1154,(R Z4937 u86 86),Z1154,Z1154⟩,⟨(R u37 Z1881 37),Z6560,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2915 57),Z7771,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4144,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1362 27),Z5159,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2112,(R (R Z6827 u55 55) u119 119),Z2112,Z2112⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 Z725 16),Z4436,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1511,(R Z5492 u86 86),Z1511,Z1511⟩,⟨Z2401,Z7057,Z2401,Z2401⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),(R Z4766 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,Z6254,Z1759,Z1759⟩,⟨(R (R u116 Z2698 116) u124 124),Z7526,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1205,(R Z5058 u86 86),Z1205,Z1205⟩,⟨(R u101 Z1935 101),Z6618,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z548 91),Z4216,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z5182,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),(R (R Z6876 u55 55) u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z763,Z4508,Z763,Z763⟩,⟨Z1530,Z5805,Z1530,Z1530⟩,⟨Z2432,Z7113,Z2432,Z2432⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3746,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1016,(R (R Z4807 u8 8) u86 86),Z1016,Z1016⟩,⟨Z1814,Z6370,Z1814,Z1814⟩,⟨Z2762,Z7643,Z2762,Z2762⟩⟩,⟨⟨Z380,(R Z4008 u8 8),Z380,Z380⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨(R u101 Z1997 101),(R (R Z6704 u55 55) u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4296,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1404 27),Z5240,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6930 u55 55) u119 119),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u16 Z787 16),(R Z4580 u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1560 27),Z5996,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z7149,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3515⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3791,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z4886 u8 8) u124 124),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6482,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2804 u86 86),(R (R Z7695 u55 55) u119 119),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5112 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2056,Z6765,Z2056,Z2056⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u16 Z673 16),(R (R Z4360 u86 86) u124 124),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u85 Z1482 85),(R Z5424 u86 86),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2325 u110 110),Z6992,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3327⟩,⟨⟨Z883,(R Z4664 u124 124),Z883,Z883⟩,⟨(R u91 Z1598 91),Z6064,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,Z7338,Z2577,Z2577⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z934 u86 86),(R (R Z4748 u8 8) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6130,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2677 116),Z7501,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z4962 u86 86),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u101 Z1890 101),(R (R Z6564 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2923 57),(R (R Z7789 u55 55) u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4160,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1369 27),Z5164,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6837 u55 55) u119 119),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3158⟩,⟨⟨(R u16 Z729 16),Z4456,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1515,Z5517,Z1515,Z1515⟩,⟨Z2406,(R (R Z7066 u55 55) u119 119),Z2406,Z2406⟩,Z3384⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3696,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z990,(R Z4780 u8 8),Z990,Z990⟩,⟨Z1763,Z6264,Z1763,Z1763⟩,⟨(R u37 Z2708 37),Z7534,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨Z1212,Z5065,Z1212,Z1212⟩,⟨(R Z1957 u110 110),(R (R Z6622 u55 55) u119 119),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z557 91),Z4232,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z5189,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z6891,Z2207,Z2207⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨Z1538,Z5954,Z1538,Z1538⟩,⟨(R u46 Z2437 46),Z7119,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R Z4831 u8 8),Z1026,Z1026⟩,⟨Z1819,Z6392,Z1819,Z1819⟩,⟨Z2771,(R (R Z7650 u55 55) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z386,(R Z4024 u8 8),Z386,Z386⟩,⟨Z1246,(R Z5090 u86 86),Z1246,Z1246⟩,⟨Z2017,Z6721,Z2017,Z2017⟩,(R u121 Z2978 121)⟩,⟨⟨Z640,Z4312,Z640,Z640⟩,⟨(R u91 Z1425 91),(R Z5313 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6950,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u16 Z796 16),Z4604,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1570 27),Z6018,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2551,(R (R Z7170 u55 55) u119 119),Z2551,Z2551⟩,Z3545⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3811,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4892 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1856 116),Z6494,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R Z7710 u55 55) u119 119),(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4092,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2060,Z6774,Z2060,Z2060⟩,Z3105⟩,⟨⟨(R u46 Z680 46),Z4376,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u85 Z1493 85),(R Z5444 u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u46 Z2342 46),Z7001,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3341⟩,⟨⟨Z898,(R Z4684 u124 124),Z898,Z898⟩,⟨Z1617,Z6072,Z1617,Z1617⟩,⟨(R u116 Z2581 116),Z7344,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37144 ok37144)
