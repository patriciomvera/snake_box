import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s10383 : Store4 := (node (node (node (node (node (lf 286725) (lf 1941613) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 3211601) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 90169349013516) (lf 565315) (lf 565315)) (node (lf 15101239497) (lf 140750642741316) (lf 15101239497) (lf 15101239497))) (node (node (lf 13221798021) (lf 131407344681134) (lf 13221798021) (lf 13221798021)) (node (lf 122056529404058) (lf 3211631) (lf 122056529404058) (lf 122056529404058)) (node (lf 927851487757353094) (lf 120955809267726) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 12839366271999406669852) (lf 129757942218856) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 927837191354310794) (lf 70927023611969) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 15570641060) (lf 14227767340) (lf 15570641060) (lf 15570641060)) (node (lf 1794255) (lf 96767358402586) (lf 1794255) (lf 1794255)) (lf 53332690051105)) (node (node (lf 10805780629) (lf 3309867) (lf 10805780629) (lf 10805780629)) (node (lf 1450033) (lf 1310752) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 96768029491236) (lf 14966972615) (lf 14966972615)) (lf 59930162274341))) (node (node (node (lf 1335429) (lf 138554371817700) (lf 1335429) (lf 1335429)) (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 120955675049996) (lf 1613893) (lf 1613893)) (node (lf 15034122440) (lf 129755660517446) (lf 15034122440) (lf 15034122440))) (node (node (lf 1171595) (lf 1693419988130267192) (lf 1171595) (lf 1171595)) (node (lf 6509830169) (lf 3424627) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 130851414065166) (lf 4899528773) (lf 4899528773)) (node (lf 9298167940976811278492) (lf 8781650055176219508748) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 270349) (lf 141304157438144) (lf 270349) (lf 270349)) (node (lf 3288703013) (lf 12885884992) (lf 3288703013) (lf 3288703013)) (node (lf 15906480325) (lf 122056126218266) (lf 15906480325) (lf 15906480325)) (lf 6510321697)) (node (node (lf 8043618172539877081226) (lf 3195205) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12148056213) (lf 1622086) (lf 12148056213) (lf 12148056213)) (node (lf 14966972559) (lf 127554355527716) (lf 14966972559) (lf 14966972559)) (lf 130307497435301))) (node (node (node (lf 1409392645) (lf 1957999) (lf 1409392645) (lf 1409392645)) (node (lf 10537312397) (lf 3277149) (lf 10537312397) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 140746884644876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087579) (lf 127558113624156) (lf 6376087579) (lf 6376087579))) (node (node (lf 85771370446980) (lf 17249050861) (lf 85771370446980) (lf 85771370446980)) (node (lf 1008911880453062808) (lf 3187075) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490512069) (lf 107762072190996) (lf 13490512069) (lf 13490512069)) (lf 105785658228184424664186958)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 7315234829) (lf 15033368672) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 90170691190816) (lf 15906480269) (lf 15906480269)) (lf 123710025212065)) (node (node (lf 51129237069845) (lf 3162439) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341787) (lf 1933420) (lf 4228341787) (lf 4228341787)) (node (lf 5839167571) (lf 120958090969136) (lf 5839167571) (lf 5839167571)) (lf 1908841))) (node (node (node (lf 4630814725) (lf 16040935630) (lf 4630814725) (lf 4630814725)) (node (lf 88521357615247) (lf 3318163) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217821735768226848834) (lf 90169483231246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 14832853147) (lf 127558247841886) (lf 14832853147) (lf 14832853147))) (node (node (lf 1171471) (lf 14093889002893577273406) (lf 1171471) (lf 1171471)) (node (lf 1026919682362613922) (lf 1032259) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1486246157188972610) (lf 129752305074196) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 123160269275294)) (node (node (lf 7822230220957885309060) (lf 3277083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 1146892) (lf 7449485359) (lf 7449485359)) (node (lf 647183) (lf 122056528871456) (lf 647183) (lf 647183)) (lf 17248821409)) (node (node (lf 88521223397525) (lf 3260747) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953460897) (lf 78074720927756) (lf 12953460897) (lf 12953460897)) (node (lf 64327135043605) (lf 108864805060676) (lf 64327135043605) (lf 64327135043605)) (lf 7449976939)))) (node (node (node (node (lf 286727) (lf 1639370194860933164) (lf 286727) (lf 286727)) (node (lf 10537361549) (lf 3244369) (lf 10537361549) (lf 10537361549)) (node (lf 581699) (lf 96766418878476) (lf 581699) (lf 581699)) (node (lf 15101239449) (lf 120959567364166) (lf 15101239449) (lf 15101239449))) (node (node (lf 4764917767) (lf 1666398940121808978) (lf 4764917767) (lf 4764917767)) (node (lf 122056529404046) (lf 3285391) (lf 122056529404046) (lf 122056529404046)) (node (lf 927851487757353094) (lf 122055320911886) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 12839492374438441861148) (lf 130857722298476) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 122893) (lf 70926620958785) (lf 122893) (lf 122893)) (node (lf 3959808045) (lf 1032236) (lf 3959808045) (lf 3959808045)) (node (lf 1925327) (lf 107762474844186) (lf 1925327) (lf 1925327)) (lf 8657838175)) (node (node (lf 10404224882845128286226) (lf 3326251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12886352046) (lf 1343524) (lf 12886352046) (lf 12886352046)) (node (lf 16040714439) (lf 108862657576996) (lf 16040714439) (lf 16040714439)) (lf 130307766132933))) (node (node (node (lf 1204359) (lf 130307833233612) (lf 1204359) (lf 1204359)) (node (lf 10805813389) (lf 3178845) (lf 10805813389) (lf 10805813389)) (node (lf 11953868501719538221060) (lf 122055186694156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1794139) (lf 130855172161606) (lf 1794139) (lf 1794139))) (node (node (lf 1269899) (lf 8523833435) (lf 1269899) (lf 1269899)) (node (lf 864779649745649816) (lf 3252619) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729259987013) (lf 84672327663636) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298167940976408625308) (lf 8191246159524894654478) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 401421) (lf 3318163) (lf 401421) (lf 401421)) (node (lf 7315267629) (lf 12885934144) (lf 7315267629) (lf 7315267629)) (node (lf 13758931085) (lf 127553684439066) (lf 13758931085) (lf 13758931085)) (lf 70925010313249)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 12148048020) (lf 1802332) (lf 12148048020) (lf 12148048020)) (node (lf 16040714383) (lf 129753378816036) (lf 16040714383) (lf 16040714383)) (lf 129757741613220))) (node (node (node (lf 2483134469) (lf 13503584176538450182222) (lf 2483134469) (lf 2483134469)) (node (lf 14832345229) (lf 3342685) (lf 14832345229) (lf 14832345229)) (node (lf 8412670170696942895236) (lf 81373390077966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6107586587) (lf 129757136912476) (lf 6107586587) (lf 6107586587))) (node (node (lf 918820095354028164) (lf 17249050845) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 303139) (lf 3219847) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 108861583835156) (lf 15638012103) (lf 15638012103)) (lf 105785658228184424664121374)) (node (node (lf 83417800140907063963435012) (lf 3277077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59926672416805) (lf 15033417824) (lf 59926672416805) (lf 59926672416805)) (node (lf 647239) (lf 96767761055776) (lf 647239) (lf 647239)) (lf 15101321377)) (node (node (lf 51129237069837) (lf 3211591) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123829) (lf 1949806) (lf 16980123829) (lf 16980123829)) (node (lf 6107603027) (lf 122057602613296) (lf 6107603027) (lf 6107603027)) (lf 15638233288))) (node (node (node (lf 10000375941) (lf 16040935598) (lf 10000375941) (lf 10000375941)) (node (lf 122606352326811) (lf 3178861) (lf 122606352326811) (lf 122606352326811)) (node (lf 98530627489893313900199942) (lf 96766553096206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967070875) (lf 129757271130206) (lf 14967070875) (lf 14967070875))) (node (node (lf 783713206178758790) (lf 2105473) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1026913085091496068) (lf 10201579544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695949) (lf 130851816718356) (lf 1695949) (lf 1695949)) (lf 1843297)) (node (node (lf 5838675991) (lf 3326235) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 1163278) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 129753110380576) (lf 6375989319) (lf 6375989319)) (lf 1876069)) (node (node (lf 88521223397517) (lf 3293515) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248559281) (lf 81373255860236) (lf 17248559281) (lf 17248559281)) (node (lf 14832804037) (lf 120959433146436) (lf 14832804037) (lf 14832804037)) (lf 893035)))) (node (node (node (node (lf 1106053) (lf 1639378441399517228) (lf 1106053) (lf 1106053)) (node (lf 121506572230797) (lf 3260753) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 107761535320076) (lf 1614019) (lf 1614019)) (node (lf 14295834777) (lf 122059079008326) (lf 14295834777) (lf 14295834777))) (node (node (lf 13355835527) (lf 8121131093) (lf 13355835527) (lf 13355835527)) (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (node (lf 113263053914246) (lf 127552879132686) (lf 113263053914246) (lf 113263053914246)) (node (lf 8265136760400524181660) (lf 140753327095916) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 270351) (lf 17249042656) (lf 270351) (lf 270351)) (node (lf 1342130966160048162) (lf 12080627764) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 108861986488346) (lf 1925339) (lf 1925339)) (lf 6510338081)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12886352040) (lf 1441840) (lf 12886352040) (lf 12886352040)) (node (lf 13893165199) (lf 120957285662756) (lf 13893165199) (lf 13893165199)) (lf 130307766132901))) (node (node (node (lf 1335431) (lf 138554371817676) (lf 1335431) (lf 1335431)) (node (lf 121506840682637) (lf 3195229) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 129751768203276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376104027) (lf 140750776959046) (lf 6376104027) (lf 6376104027))) (node (node (lf 3020136461) (lf 2072701) (lf 3020136461) (lf 3020136461)) (node (lf 1008911880453079196) (lf 3449251) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7047028807) (lf 87970862596116) (lf 7047028807) (lf 7047028807)) (node (lf 69825498701911) (lf 9445732885811436437596) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 401441) (lf 3514795) (lf 401441) (lf 401441)) (node (lf 3020201997) (lf 13422805064) (lf 3020201997) (lf 3020201997)) (node (lf 15906611405) (lf 129752707727386) (lf 15906611405) (lf 15906611405)) (lf 8657838113)) (node (node (lf 18143888236565) (lf 3260741) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 1818718) (lf 8120639513) (lf 8120639513)) (node (lf 794697) (lf 107763951239216) (lf 794697) (lf 794697)) (lf 61029942616135))) (node (node (node (lf 4630618117) (lf 13503516619794991923246) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 3162463) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 84671925010446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255135771) (lf 130856648556636) (lf 8255135771) (lf 8255135771))) (node (node (lf 112159649513604) (lf 16980484317) (lf 112159649513604) (lf 112159649513604)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 120956211920916) (lf 15638012101) (lf 15638012101)) (lf 123160269373646)) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59926403915789) (lf 1032294) (lf 59926403915789) (lf 59926403915789)) (node (lf 778319) (lf 107762877497376) (lf 778319) (lf 778319)) (lf 17248821469)) (node (node (lf 51129505521685) (lf 3162443) (lf 51129505521685) (lf 51129505521685)) (node (lf 138550948823196) (lf 2097280) (lf 138550948823196) (lf 138550948823196)) (node (lf 1744981) (lf 129754184122416) (lf 1744981) (lf 1744981)) (lf 128108407095464))) (node (node (node (lf 11074117765) (lf 131407344681134) (lf 11074117765) (lf 11074117765)) (node (lf 122606352326799) (lf 3244397) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217785703672605851654) (lf 107761669537806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122060556427418) (lf 130856782774366) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 927828394254614662) (lf 70927023808609) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1026919682362613892) (lf 10470015004) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794253) (lf 87971265249306) (lf 1794253) (lf 1794253)) (lf 6510338141)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 15973351599) (lf 1212436) (lf 15973351599) (lf 15973351599)) (node (lf 7449731143) (lf 130852622024736) (lf 7449731143) (lf 7449731143)) (lf 57731139264581)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 17248559265) (lf 84671790792716) (lf 17248559265) (lf 17248559265)) (node (lf 14295802005) (lf 127556503011396) (lf 14295802005) (lf 14295802005)) (lf 909419)))) (node (node (node (node (lf 1204357) (lf 13429788191944845590572) (lf 1204357) (lf 1204357)) (node (lf 88521223348365) (lf 3293521) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 108861046964236) (lf 1630403) (lf 1630403)) (node (lf 15101141145) (lf 127556637229126) (lf 15101141145) (lf 15101141145))) (node (node (lf 1155211) (lf 7852433461) (lf 1155211) (lf 1155211)) (node (lf 6509830175) (lf 3391859) (lf 6509830175) (lf 6509830175)) (node (lf 1646665) (lf 129751902421006) (lf 1646665) (lf 1646665)) (node (lf 9298167940976811344028) (lf 140753461313646) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 401423) (lf 17248813248) (lf 401423) (lf 401423)) (node (lf 1342130966965354530) (lf 123158187999296) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8634058124478226382986) (lf 120956614574106) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8657838173)) (node (node (lf 8043492070650799079562) (lf 3178821) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482805) (lf 1605700) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 122056797306916) (lf 16040845519) (lf 16040845519)) (lf 128108474179749))) (node (node (node (lf 1089541) (lf 138554371768524) (lf 1089541) (lf 1089541)) (node (lf 14832378013) (lf 3244381) (lf 14832378013) (lf 14832378013)) (node (lf 11953940565910645915652) (lf 130851279847436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6241869851) (lf 122060555403356) (lf 6241869851) (lf 6241869851))) (node (node (lf 1206988891270258692) (lf 70926889492573) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1008911880453079192) (lf 3506553) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7047028805) (lf 96766955749396) (lf 7047028805) (lf 7047028805)) (lf 69825364451415)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 14228111444) (lf 7315234853) (lf 7315234853)) (node (lf 14832738445) (lf 130852219371546) (lf 14832738445) (lf 14832738445)) (lf 15101321437)) (node (node (lf 15944730714125) (lf 3293509) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1900648) (lf 1531963) (lf 1531963)) (node (lf 184724396556360) (lf 108863462883376) (lf 184724396556360) (lf 184724396556360)) (lf 61029808365639))) (node (node (node (lf 4630683653) (lf 13503584176538449985582) (lf 4630683653) (lf 4630683653)) (node (lf 52229017165851) (lf 3211615) (lf 52229017165851) (lf 52229017165851)) (node (lf 56630687899719) (lf 87970459942926) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967087323) (lf 140752253354076) (lf 14967087323) (lf 14967087323))) (node (node (lf 112160656171146) (lf 70927023726687) (lf 112160656171146) (lf 112160656171146)) (node (lf 88255274414894044026257412) (lf 3441023) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127556839325892) (lf 122055723565076) (lf 127556839325892) (lf 127556839325892)) (lf 123160269373598)) (node (node (lf 7822230220957885309074) (lf 3162395) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433647) (lf 1032312) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 120957017227296) (lf 909391) (lf 909391)) (lf 15101304993)) (node (node (lf 51129237020685) (lf 3195211) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351476380) (lf 108861046964236) (lf 138551351476380) (lf 138551351476380)) (node (lf 51132995510293) (lf 130853695766576) (lf 51132995510293) (lf 51132995510293)) (lf 1925227))) (node (node (node (lf 13221601413) (lf 16040706222) (lf 13221601413) (lf 13221601413)) (node (lf 122606218076303) (lf 3309933) (lf 122606218076303) (lf 122606218076303)) (node (lf 113263121064130) (lf 108861181181966) (lf 113263121064130) (lf 113263121064130)) (node (lf 68725987057749) (lf 140752387571806) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 927837190347636870) (lf 70927023808577) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 128104984289445) (lf 13422362668) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925325) (lf 90170288537626) (lf 1925325) (lf 1925325)) (lf 70925010329693)) (node (node (lf 1261038683667218452) (lf 3162411) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 15973343374) (lf 1261594) (lf 15973343374) (lf 15973343374)) (node (lf 7449862223) (lf 140748226822176) (lf 7449862223) (lf 7449862223)) (lf 59930430971973)) (node (node (lf 121506840682651) (lf 3178833) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197630113) (lf 87970325725196) (lf 141300197630113) (lf 141300197630113)) (node (lf 1540282755446358038) (lf 129755526299716) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16040960235)))))
set_option maxRecDepth 524288 in
private def p10383 : Prog := (q (q (ReplayFast.packedGroup 6 0x816090835b03f6032c102832d048b0074048420586ae0f1c0bb826f053e0814159822d06be0b0415f81810489027e0de835880a3027c02844178606013417f4411831e0ffa0b8c41102dd034e0f08412817300640f080d30171024604880308047008c0b8441583f6033c062441383f202e20e2c155038a05ba203c3eb02520ba21f5c165080d0ebe14f80cb075d0f4e0fc83ea856306440e0425f81a607ec12f41c182020f4a03ac18d038201d40bb82b088230ffc13f425f84be103a1e2c04d06dd097e12f80c480cb06441e28064812f01d404b4139831a01d409c82b5012f05dc04b440f83c2034c101440d81ba0f22205c12f02520e1a204c01d010600c2106c12f074103de074808901f203da0a2c13d028a0832203c025023d10160c7818d0691095e1e3825705250e7e0ab81530715071e0de81c7073d0fbe0a9815507090f0e0ab816e875b0554104c191037107960c681fd078505a60e281cd075903ce0b4809d008100260f28265017e0824079800885ab07b411b82d484a3092c128415b82b609fa130c15f04c10efe0ab83ee82c3058408f42a9802e0aa2126c14f077d02e605c810c8243053c09042178542085a063c1fd018d04960a68124825703e4072411d825604720d9c24d03650f460668238843f0a240b7421b82520972099c067028200f201dc1330075066e01283d080cb01b4032415b820606340ad81b880f3066c03c411582920452042c14f0109050e10f81430435049611a820c8067026403d81250066002c09d803c8353024c0d4412181260f3a083c1070241100e06d83c887c7033401740af87c605ba006c0050019017602e81bb015d0fe6045803084c307f420140f582ae0f1c14483ee81cf011419340b780320984137824b053e078405980cf03f602dc1fc820701ce03bc11680f48333027413c4085810a0662201c23704250fde012816382ca048a01dc1630075077e0ef812f02190946128802e87770eec1fb4401825e04b41bc43bb808e0eea1ffc1f902ae06e2090c025024106ae0c6815504ed069e0d3813d03550efe049803680ff03e4071402b80fe00aa149c18f077d096e12d829287fb093c01743fb8216072c0d043f983f6031a107c15100690826104813f041d0fde17c804b063506960a7808d03490f2601283c887eb05540b7824d03610fce0ff820c837f06340df43f1837a05ba1f7c1c702dd0fb60d281ab031608b41f5c1b9053608121f4c01d006906660cc81a4810305140d240518102014203cc07901360142153c1e3054d0f9e0b4809d00790f9607f80b087c706e413f43df83fe087205ec10101790a96152827487a7034c0fc83df07a507a60ae81e887c307ec065820307bf0a7c13a43dd82d200f2087c01903c2043a1edc1fb03710f660fd827687af053c0428032817b077c05e43d182660f421eac10702660482032c04f00c90f1e00b83c687a707840fc82028787057c0dc409783820f0a032c0970322019208ec15d0239051e083814687a3058c09143cf803a00ca0a3c1ff028d0f360a88036854705ac151411982ba07b408c43cb83fa06e20f4c1fd04ed04460ed810c80b305240f4811080af016400380568793059401f43c782ee042a124c1d90491045601081e902290f1612c81388417076c10543c3831a06821e0c01d00610efe027807100c90ece046814f006d031605980c4856f099c0c781b8856708bc102423984720312158c28b034108e6131827c8297052c00f8032844708e411182b6855b04cc09142a982ee043a152c299042904760f6811c80a3014403342a381b600fa13dc0db02d6010213cc165004a00f2132c0bf01c904860b0812082170404085410f8202043a086c101021904660818118823b040c08e411b8206046a0d1c1690345088e156822284c70994131425b84ca096a13bc2b304ed06e615881b884470aa4111413984f204e213bc277027109d613d8138837309d409c412580f600cc09e8066820b04140dc402b80560eca034c02b00d1047e08381248077041c08f4029805200ea033c02b00cd00de01380368063009c0184115820a0452089c105022500f6014803c806b009c01a4033804e00ca0a3c163028d0a6614c82a4843b05ac06d821c852307e410b40bd821a02e614e8202801302f400480b8834700a40cd809f0345044608280210221072e14882a304d9068e1df80668177072c0d1400d801a02ea1dfc00b00790a360d0828d0501095e12b82b104cd01060148040837f06fc0d1425f84be0a6a146c2b305190abe0a78029011a00ca0dac13d027606d212cc2a304b10a7e14c829e8373008408941b7837205040db429583ae06a213ec27d02710a261408269856609a2126c295056209fa02fc05f049a0aba12ac04904a905c61448170877b0d74024830e84ab010c18b424d849a09521ddc0430605045e08b8378877303440fd8204876f010c18f43b5860a04a418342538546094a1d9c19900cd021e0438027003600ca155c02702a2007401a429d853a09ae155826a8247041c09143b1804e007c0a58034807f00a401f425f8562097a15ac2a30521098608081e10219097608081e100320432125c24b04c102de00c8101021a02dc137829904b90a9e0ff820a8513088c14482b5054d09c61588270875f07ec101417f8562095a0b8c17102fd) (q (ReplayFast.packedGroup 6 0x92208cc17702020684145828f037209ac0fb820b055104160f381350209044e146816e8223024c1e6410d83fa057413e40c982520322015c02b082d03c612a80f0821700041dd40cf8802033a07dc047064103c617c804505fd033e205837c80ef06340de807681930f1c13582830389029611781be80ef01dc008812902ee0fea00bc071002d020609f8080801b0294006402b809600aa061c1d1018502f60a880bc8187065c0d2405d81fe092200bc01700b902fe04181a2817b08c41f940b98192092a059c08b079902a600d820e814f0064019408585360a2c10181a103b605d40894063804a0594098812280670124183401985c200360068091016500360ae8103018e00cc006835b065a07f40a8803707620d54094824d01060d5c08d833c801b00cc00680c706a2033c1d8835502520062028c1ab05020712019c0c700660ec4173404f81060f32019c2dd0252057408580f105d5008e0ba8084801b0b8406383e9029e0ec41e082ab001a0574081833106720cd409481c902de09fc20880830655003606383e9029e0ec41e082ab001a008c094812d06f9008e011837f00a20e4a011c06b02ba040c0418023039205bc140827f04d20f1c088402383f20574081837b07220d1c00b80bd0046013c03281df0786099c05480a702fe00cc0618062801b031c1f4814f078201ac1d882ab02060034094837b06fe020c1a1811101f6063c14580b90701003606382ab05e2031c1f4814f017e04ec1d8815d0206102407d810d02de0a0413f8269001a04461bd84110685003600b8111001904360e681c9072d0036006803d012a0bac12b82de821707240d440f1849a031a011c1fd03da005c094815d02060a04143827f04d207a414c8271021604340b98213023a04640bc81dd045606bc0114051839201441e340d3817e079c09a81f4818f0b84059c04905b1024600d809080db08dc0d94069828201a202ac1fd01660f42029c0b3018d00ce027806d02ae09bc133826d04d60a640bf83ff04a60a0c148803300c606540c9805300aa05bc0f780f1044e073411140198032034a0cfc15702aa0ea20c5c0990315066e11b81c303ae0b4a0b4c1c902d101761e3826d056a094c0bb8257009e000c04a805d00a906660e3838f03860e5a0b1c04302c60c9a07dc0fb04c9058e024801505c1056e07d80e281e704a41c6401581e604ac0ad801481e703cc00a8127040204240b1418b80fa02aa00ac12b02660054179416383d607ca00ac01501a204240c58162817b07e405e418b87d604aa00ac0f30029058e09b82be82b704a4097812707ee0e1a00ac01501a2104c0f082e28267036c03f412b80860b6a08dc2b7078d03ce05f812a8177018404480b0817308bc05d405185120f0a01fc1d9048d00ce0ab813280030004172402b80920d4a000c04b0001007600e83f88003014416c8001024e04a401583f706dd00ae01f8129024e00cc002801d00560f9c05c82f102c60e141c5834505620d8a06ec00304b60a4a019c03f0252049c01982af017203cc06e83f7023504ce0fc8214823704041c1838507160d1420281bd0822070414583630006091419940f3825208341c48025040d00fe097812901e605ac093811b000a007401f80d704be0d8c0cd8368823700cc157811b026610140ad8155055e04cc01983f7068a062c08083e103c209141b1418b837a04041998003051607ec1d6415b870a066c1cc41338722066c1c1411b83320ba2079c20d03360e2206cc3c70396000a03dc09504f100ae0028007013201ec0994003831e05dc03881a08003014416c82e5000600ac00080d88173055c0aa839f03320e72000c001003a07ec05c840d06c500060808033055e03740798405000205540e740018002055c1ce40f3881a0e0a06cc10107120e8c0cc839b07660e4c065c1c503ca09fa015c2f102d604041fc8007000a003c00e83e7007e035c0d6815504ee0554015400385e206dc0a98003000e0014007801d07ce03640fd80b900560d940ad81c48057032c0a781d7011a00ac08081fb07da02e40ba833f0216082413340d9835a03641ce400382a6040401982af01ba00041028153072a0d1c0fc80d90196064410482750472062c13f8299000609cc0b7811b05210006080839d06920e3c0fc80d9031e1044065823904ce09fc1e9800102de067c08540dd81ba03ca0dbc25d05e2054c0db4277840a09da0dbc101036e0814175427784be0d920dbc2ed013b02740e981b684bb05ac17882af000a00fc06b825f055e007417141ad84be0d9a08dc1ad0235092e06c81fd016608e2074c3c70796099a02bc08901d2015a103c165055908160c681cf838a0f6414041c582aa0fc2015c099005506a610f83c6831707e40ae827680a3101c20b82c1040a01440c5836104ba09bc12583c901ae10520c5c35303520dcc0aa81fb003a04040c581c4835300940b04051840a0d4c160836f02a601441b0825d04d60a0c0d481c506e506a612e826b05060d7c0e78197029e0974137829f03c207ec0678207045a06a2028c35306de01440a9812106bf0dc40e4816e80a307ec00e836f02a6040414083d9031601441b9418b84fe0a040d5820906e20f5c1a04051831609a40908371078e063c197805106810b061ba8205809a0d6c1028351056709740f083af04dd) (ReplayFast.packedGroup 6 0x27c0a88059008a0144189405986b2046c196405786760064199405383520e22028c11b0645010619e8045062900be0938107071500b618580150735007e094801e804f0c2400a839280270bc400a82d8801f00240b8400388220a2c001400b85ca0b9c00582eb00de002c175800f028603c400980e2801f003c071802705c2029c1de402780160bac07c808f0246075c01382f4801f0ec4007402186ae0114190400f80160084007806301e1008601083eb064100860218308802705ec0eb821d011e0202007c13103ae003a008c23100b9003e0bd818880170b941738053076201040058133018d002e1748041001600641de400b85d2010400582d905e60104028809d0206003c1a4839b0822016414d824f06ce03441dc8011045a03dc19b400f8206003c01080570026034c03981bd0206032c09683a101a20212009c34d06560794068824f0021003e0de82df00e6004c1b581e501a2093c042800f005d004e039801300590166009807301a90146020809d02a6040c0208039080a014402d80ff03da04b40fe80af054a045c0e3405181f2054c02d8051010e016408a817d030a05d4058806b022501460de810303ca093c13f806906960da4039801307c500b60f2805080170b64179809901f201f405681bb0346062c08180a5005a0bb400581e504fe01a40c180d6801702640c6810d04c6002c17140a5818a01f40d180a505da026407c807d015a06ec081818d03ca09fc1458069034205d406bc10505dd029603e81a3013202941cd836701a2004c128800a814b026407c807d015a040c0f2828b03b20bc405282f4818b026407c807d015a06ec0d1810305da079413f805b00d20bba042c1f9031e1044042814080d304b41e1405385ce018c020c3b101c500f61938043061900a60b280250079002e0fe80c500a6035c07780290082002c03440b584f202541498259050a02d208bc0d702b5035606a841107f9044e0de811281d704a407a40df82a604a410f821a8137026c03e80ac819f0f6c14540cd87b6099a060c1f9032502d61fb8127038901fe0fd80ae80f70ec4060405f82560dda02dc1e3026a07ca02ac18f0231014606683fc8013002416c404986ba0114194400980920024176404b80f60372004c051019e002408e80b5046e070c16983eb0166012c1da8309059a063407a8187030204dc1fa82bb05ae0b3c0f8805a80130024028c19b0239002602f8009019e047405a837101660c0c0c6810102be07f402a805101ae0f240bf405f8012033c08e823700fd016e02d805e80ff04040af80b300fe0b0c06b80cd01be0c22067c0ed023a02d411b837b057206340fe81c302be08dc06780510356035c14b82a1079206c408b8260801303ac08e80b501660c040598009060503ae076814505ce040408e823706c2057c0758364828b047411b8145011e051a0a2c2e7023a08dc05a8009028a02240a3c2c3005a0af20a2c32f06e203d409383f702fd002600483eb05de0b54174412b80960c3a08ec01b05e502d605983bb016602d208dc18d023102d605a80ed829a08d40478145052902d605a830506120c2c080801b061e08dc00d830f033e03ae03f80d701bf07f4067c1ab042d02d611d81990036010c1948323046e010c0678319058600b415e808901be02d407582c4819f0aac0674027804e03b4121824105ad03b601382cb047a0b22067c0cf0775038e09582d8819f03e406740df80860c8c1908313063a063408e40cf8036037c07140bd8202046a043c12700b2033a013c2d305a208fc163401b839e044400d81ff01d9006e0e7801b0166009c04382e107be0f12013c1cf079a020c0a88027033a051a043c151017a0e0c18f8385008a06340de82e107620f34043837900d60464199414982e601340d2409f8392027a024c04905c100f6050803c824b0114170411d8552072c05c40bd82aa05641d5401f876e0bda00dc1ff02d602f4078815105c20114107801b003e00dc189831d0222020c19083150392052a05ec0bd055604741ef80c0823b04ac05e82ab05b102f605e80b30181039602582d881830b6402582e4817b0f7c0e680b3017a03e406080e4817b06fc0ff8201023a07440ea83df02a2083c0a48037003603b409280bd01060b840b4831d062606bc0a581b683ab074408e814301e1074605981cf83fe05ac0df812b05f1047608e802b079a083c05481110106007c170804d06e20724197834102960db208ec11d039b02cc1dd41bf808a0b84059804305b105ae0b5821880af018402b412383aa048a0bec0590302045202bc17d00ad06e60ec83e4824708cc09140ff864a02741cc403f81fe00fa0a1c0db028506de1a6831507be00641a741b383920b820d7c32100320e4c1ef8394823b05ac08e41ad8626006419741a9864e00641d141a7816e0d42089c18d0225069618b804706a5052e09480d8817305dc0d04085824e0212049c0b9031e0cf2037c09302950046008806f005d039e073835a832f04a41c2419582520e220c9c10f053a103a0bcc00102f105ce0b9835282ff04a41b74179808e0c9a0b9c04506350436081810c82930524153417182560c420aec39506420a8c1b840ed82ce0862072c0e50775017e076805f044a08a20a0c15702e1048e0bd81a6823b07fc10c406f80de0b7a07ec0fd0462))) (q (q (ReplayFast.packedGroup 5 0xa4170834500ae01941c24011800600440064003801a00241268091001e04040108041062e0c4c0e4800280230024172824d0122003c108810100320044093816d020e0e0c1a2800300ad0046172800f003207e4004824d0122055c10883eb07060d1405e8056801b0024172824d0122003c108801b06b60c9c029833907260d340e4804a8013006c004810b001a038400840098036002400fc0e10215006e00d80270056007c0888394803f006c00f802700560e2c094802d036602a41e6833b010603641a7402d8036009c059802b80be038400783bc804f00ac08880268057009c027802702a200ac1708045009a0b9405483cd00d600b400c8129035a0c8402081b301b100b600d801f073e0e0c1a2833303660152015c0b3004f007c013800d85c200ac078800d0065009e0728008803f006c00f80270652011c0078048804f007c031801b0072009405480b306760d74026811104f20f340ae80950106072406e834e803f018c0888063003e009c02680b306ad009e013801f00c602a4023804d01660f341ac832d062e020c05a833c804f007c0168027005a007c070815700c604040a4804d055602fc0498350805b02cc0314027809a0d5a00fc063001e007c01380a902ae00841e6806b00a1009e1e680830051007e031820f000a058200bc12707ed0046007801080270d7419e841106b500461f580f0801f0b94005810100d20024059824d0116024400e803700220fbc0078129032a065c1c1833306c606340bb80cd021d003e0458037002204fc09d821907de0074048808b049a02cc009800f002a005c00f833b01920e7200fc10102de037c13f81e506cd005e01f8198802b02dc1b1401382020e4c1cd833907460634074401183a606d2007c0b706c9002603482e5001600240768012801303e4004800f007a009c03980150252004401681bd031a0172008c1d3002d003e0048109001e002400f81d301f2004400bc0bb0136016a008c1d3001203e402180bb0136005a004c09d0012009c039802d02520b640de818d013a0fbc07c8015026601bc1d1808900c202ac0dc8095074a01b41df4009813a04240088077001203ca03bc01b002201dc03e82f305d60b7407582f480fb0e0c1c5833301ea0e3203bc01b013a0fbc07c81090202022403080bb031606e40dd807700fa00241d3407d8202032c1754077803602741c7839d080a07f40574073860e00541c4406f802a0ce403b838880d3018c1fc808b006e04ec002811e80b3056402c400f81fa003a031c3eb01c501760b1830d0202055403f401786420c5400b831280b70c2417e801705f501660aa832280a3) (ReplayFast.packedGroup 4 0xcec1ca80bf0366052c1a7400d825e00ec192400987160ca40178025017e0f74048824d069e025419d82570729001e00780c68007006c00180e1000205240018047001a001c00d800301c2000400481570646004407d814f011a00541e783150632075c01180c08023006c00180e10002003419180070012055c0c68010802b038400081910382048418c400d8036000c07080010292000c0238003000e07e4004800d018605d40c9808d029e006c0708001079e0c62006c003008e001c0fc801b0006038400080090642005418a8079062605dc0c9800c802b006c00180e100020c84003800902ae063c008c1c1001b007418c40078006006c0708178800700240078003010600c401b8007000a04f40338011001a04bc09480a3024a0c941ea831e801b004400680090006020c1e0800f002601140d34013816e0c62008c00d03f2000c004808305ca0934048800f02ae084408080190346004400b82e10706015c09c83848023003c00482e50006020c00c800d07820fac00a400d8012000c041824d0122003c00d810106b6039c19c839303460e6c0f28074800700241268091001e055c108801b0202000c01c804501ce00840208013065a07e4038818f017a0a2c0b680b8800700241728091001e055c1088101001a07e400180190022)) (q (ReplayFast.packedGroup 3 0x1c002801b01c20004193814900060c7c094800880070014070801b00020524003832700060ca40068009803a0acc18c40078036007c002c007049a00440048007001e0b9400d8101000a0c9c18b832100b20c8c0c680910626033c04b4005854609ec002803101060282008c009000e003c001801b02020e741ae83a302aa0244126833b072a07ec09c400985ca001c007801b012209340048013002a0c9c18f8321062604a40d98010802b059c06d82a3000a00d409f8220802700241728007049a0244007801b08060c9c18b8321001a0c4c0e4801181b20c5404183c100250026003824d0122003c00183290012) (ReplayFast.packedGroup 0 0x105ce000400580e100f50006000804505c20004023800e8003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10383 : (runProg 5 (evenMask 217) (s10383,get4 s10383 0) p10383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h56 h68 h85 h86 h94 h104 h108 h120 h123
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u92 := (R u123 (R u91 Z1382 91) 123)
  have u95 := (R u123 (R u91 Z1389 91) 123)
  have u83 := (R u123 (R u91 Z1391 91) 123)
  have u75 := (R u123 (R u91 Z1392 91) 123)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u25 := (R u123 (R (R Z5874 u4 4) u68 68) 123)
  have u21 := (R u123 (R (R (R Z5980 u4 4) u68 68) u85 85) 123)
  have u40 := (R u123 (R (R (R Z6000 u4 4) u68 68) u104 104) 123)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10383 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z702,Z3690,Z702,Z702⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6717 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2260 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z2858 u115 115) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z773 u75 75) u95 95),Z3820,(R (R Z773 u75 75) u95 95),(R (R Z773 u75 75) u95 95)⟩,⟨(R Z1813 u107 107),(R (R Z6742 u4 4) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2351 u38 38),(R (R Z6878 u4 4) u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z350 u72 72),Z3274,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R (R Z1039 u68 68) u83 83) u92 92),(R (R (R Z5477 u56 56) u86 86) u120 120),(R (R (R Z1039 u68 68) u83 83) u92 92),(R (R (R Z1039 u68 68) u83 83) u92 92)⟩,⟨(R u101 Z1895 101),(R (R Z6767 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2439⟩,⟨⟨(R u108 Z604 108),Z3524,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1201,(R u123 (R (R Z5972 u4 4) u68 68) 123),Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R (R Z6794 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2560⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2801 u86 86) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z709 94),Z3718,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1712,(R (R Z6725 u4 4) u68 68),Z1712,Z1712⟩,⟨(R (R u108 (R Z2270 u107 107) 108) u124 124),(R (R Z6853 u4 4) u68 68),(R (R u108 (R Z2270 u107 107) 108) u124 124),(R (R u108 (R Z2270 u107 107) 108) u124 124)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3076 u44 44) u59 59),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z795 8),Z3837,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u40 Z1819 40),(R (R Z6746 u4 4) u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2379,Z7029,Z2379,Z2379⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),(R (R Z3316 u120 120) u124 124),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u21 Z1096 21),(R (R (R Z5747 u56 56) u120 120) u124 124),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1937 101),(R (R Z6774 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u40 Z2450 40)⟩,⟨⟨Z670,Z3633,Z670,Z670⟩,⟨(R u94 Z1350 94),(R u123 (R (R Z5996 u4 4) u68 68) 123),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u101 Z1999 101),(R (R Z6802 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2586⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z714 94),Z3746,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1761,(R (R Z6730 u4 4) u68 68),Z1761,Z1761⟩,⟨(R u37 Z2291 37),(R (R Z6870 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u94 Z3199 94),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z829 u72 72),Z3866,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u108 Z1846 108),(R (R Z6754 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2403⟩,⟨⟨(R u65 Z437 65),Z3378,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1105 21),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1941 101),(R (R Z6779 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2465⟩,⟨⟨Z678,Z3642,Z678,Z678⟩,⟨(R u21 Z1461 21),(R u123 (R (R Z6020 u4 4) u68 68) 123),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2067 57),(R (R Z6823 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2853 u115 115) u120 120) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z752,Z3756,Z752,Z752⟩,⟨Z1786,(R (R Z6734 u4 4) u68 68),Z1786,Z1786⟩,⟨(R u101 Z2311 101),(R (R Z6874 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z300,(R Z3234 u59 59),Z300,Z300⟩,⟨(R Z931 u86 86),(R (R (R Z4719 u56 56) u120 120) u127 127),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6761 u4 4) u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z511,Z3446,Z511,Z511⟩,⟨(R u21 Z1152 21),(R u123 (R (R Z5956 u4 4) u68 68) 123),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6788 u4 4) u68 68),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u108 Z2480 108)⟩,⟨⟨Z698,Z3666,Z698,Z698⟩,⟨(R u94 Z1646 94),(R (R Z6713 u4 4) u68 68),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2137,(R (R Z6839 u4 4) u68 68),Z2137,Z2137⟩,(R u37 Z2703 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2776 u38 38) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u94 Z705 94),Z3691,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6719 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2262 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z775 u75 75) u95 95),Z3823,(R (R Z775 u75 75) u95 95),(R (R Z775 u75 75) u95 95)⟩,⟨(R Z1814 u115 115),(R (R Z6743 u4 4) u68 68),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2353 u38 38),(R (R Z6881 u4 4) u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3283,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u21 Z1044 21),(R (R (R (R Z5505 u56 56) u86 86) u120 120) u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1896 101),(R (R Z6769 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u40 Z2443 40)⟩,⟨⟨(R Z639 u5 5),Z3525,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R u123 (R (R Z5976 u4 4) u68 68) 123),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1996 101),(R (R Z6797 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2579⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2802 u86 86) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z711 94),Z3742,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1734 u38 38),(R (R Z6726 u4 4) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2276,(R (R Z6854 u4 4) u68 68),Z2276,Z2276⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u57 Z3117 57),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z824 u72 72),Z3854,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1821,(R (R Z6748 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2381,Z7140,Z2381,Z2381⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3326,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u21 Z1099 21),(R (R (R Z5749 u56 56) u120 120) u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1938 101),(R (R Z6775 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2451⟩,⟨⟨Z671,Z3635,Z671,Z671⟩,⟨(R (R (R Z1357 u89 89) u92 92) u122 122),(R u123 (R (R Z6008 u4 4) u68 68) 123),(R (R (R Z1357 u89 89) u92 92) u122 122),(R (R (R Z1357 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z2000 101),(R (R Z6803 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2827 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z717 94),Z3749,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1762,(R (R Z6731 u4 4) u68 68),Z1762,Z1762⟩,⟨(R u37 Z2294 37),(R (R Z6871 u4 4) u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R Z295 u72 72),(R u94 Z3200 94),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3868,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u108 Z1852 108),(R (R Z6755 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2406⟩,⟨⟨Z480,Z3417,Z480,Z480⟩,⟨Z1108,(R (R (R Z5849 u56 56) u120 120) u127 127),Z1108,Z1108⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z6781 u4 4) u68 68),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R u108 Z2468 108)⟩,⟨⟨Z680,Z3644,Z680,Z680⟩,⟨(R u94 Z1539 94),(R u123 (R (R Z6024 u4 4) u68 68) 123),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2070 57),(R (R Z6824 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R (R Z2694 u115 115) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2854 u115 115) u120 120) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z754,Z3810,Z754,Z754⟩,⟨Z1787,(R (R Z6736 u4 4) u68 68),Z1787,Z1787⟩,⟨(R u101 Z2317 101),(R (R Z6875 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3264,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z932 u86 86),(R (R (R Z5053 u56 56) u120 120) u127 127),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1889 101),(R (R Z6762 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2435⟩,⟨⟨(R u27 Z522 27),Z3449,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,(R u123 (R (R Z5960 u4 4) u68 68) 123),Z1184,Z1184⟩,⟨(R u37 Z1969 37),(R (R Z6790 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2541⟩,⟨⟨Z699,Z3668,Z699,Z699⟩,⟨(R u94 Z1647 94),(R (R Z6714 u4 4) u68 68),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u108 Z2154 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u37 (R u21 Z2710 21) 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2777 u38 38) u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z706,Z3692,Z706,Z706⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6721 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2264 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z2949 57),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z777,Z3824,Z777,Z777⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z6744 u4 4) u68 68),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2377,(R (R Z6882 u4 4) u68 68),Z2377,Z2377⟩⟩,⟨⟨(R u40 (R u8 Z362 8) 40),(R (R (R Z3311 u120 120) u124 124) u127 127),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z5649 u56 56) u120 120) u127 127),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6770 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u40 Z2444 40)⟩,⟨⟨(R Z640 u5 5),Z3613,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R u123 (R (R Z5984 u4 4) u68 68) 123),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z1997 101),(R (R Z6800 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2580⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2803 u86 86) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z712,Z3743,Z712,Z712⟩,⟨(R Z1735 u38 38),(R (R Z6728 u4 4) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2278 37),(R (R Z6855 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R u8 Z261 8),Z3158,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z827 u72 72),Z3861,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u40 Z1824 40),(R (R Z6749 u4 4) u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2388,Z7836,Z2388,Z2388⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z3337,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u21 Z1101 21),(R (R (R Z5785 u56 56) u120 120) u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1939 101),(R (R Z6776 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u40 Z2455 40)⟩,⟨⟨Z672,Z3637,Z672,Z672⟩,⟨(R u27 Z1404 27),(R u123 (R (R Z6012 u4 4) u68 68) 123),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u40 (R u8 Z2029 8) 40),(R (R Z6819 u4 4) u68 68),(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,Z2600⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2829 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z3750,Z724,Z724⟩,⟨Z1763,(R (R Z6732 u4 4) u68 68),Z1763,Z1763⟩,⟨(R u37 Z2296 37),(R (R Z6872 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u94 Z3204 94),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z901,Z3875,Z901,Z901⟩,⟨(R u108 Z1858 108),(R (R Z6758 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1114,(R (R (R (R Z5865 u56 56) u115 115) u120 120) u127 127),Z1114,Z1114⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z6783 u4 4) u68 68),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R u108 Z2473 108)⟩,⟨⟨Z684,Z3661,Z684,Z684⟩,⟨(R u94 (R Z1551 u86 86) 94),(R u123 (R (R Z6028 u4 4) u68 68) 123),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2117,(R (R Z6826 u4 4) u68 68),Z2117,Z2117⟩,(R (R Z2699 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2855 u115 115) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z759,Z3813,Z759,Z759⟩,⟨Z1788,(R (R Z6738 u4 4) u68 68),Z1788,Z1788⟩,⟨(R (R Z2325 u105 105) u125 125),(R (R Z6876 u4 4) u68 68),(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨(R Z348 u72 72),Z3270,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z935 u86 86),(R (R (R Z5189 u56 56) u120 120) u127 127),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1891 101),(R (R Z6764 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u40 Z2437 40)⟩,⟨⟨Z565,Z3495,Z565,Z565⟩,⟨(R (R (R Z1196 u83 83) u85 85) u95 95),(R u123 (R (R Z5964 u4 4) u68 68) 123),(R (R (R Z1196 u83 83) u85 85) u95 95),(R (R (R Z1196 u83 83) u85 85) u95 95)⟩,⟨(R u37 Z1970 37),(R (R Z6791 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2544⟩,⟨⟨(R u94 Z700 94),Z3670,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1648 94),(R (R Z6715 u4 4) u68 68),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u108 Z2158 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u37 (R u21 Z2716 21) 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2778 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z708,Z3694,Z708,Z708⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6722 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2267 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u57 Z2956 57),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u8 Z786 8),Z3835,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1818,(R (R Z6745 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2378,(R (R Z6883 u4 4) u68 68),Z2378,Z2378⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R (R Z3315 u120 120) u124 124) u127 127),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5734 u56 56) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1904 101),(R (R Z6773 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u40 Z2449 40)⟩,⟨⟨Z666,Z3632,Z666,Z666⟩,⟨Z1307,(R u123 (R (R Z5992 u4 4) u68 68) 123),Z1307,Z1307⟩,⟨(R u101 Z1998 101),(R (R Z6801 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2583⟩⟩,⟨⟨⟨Z35,(R (R Z2805 u86 86) u120 120),Z35,Z35⟩,⟨(R u94 Z713 94),Z3745,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1737 u38 38),(R (R Z6729 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2285 37),(R (R Z6869 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3172,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z828 u72 72),Z3863,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u40 Z1830 40),(R (R Z6752 u4 4) u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2394⟩,⟨⟨(R u1 Z411 1),Z3372,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1102 21),(R (R (R Z5813 u56 56) u120 120) u127 127),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1940 101),(R (R Z6777 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u108 Z2462 108)⟩,⟨⟨Z676,Z3639,Z676,Z676⟩,⟨Z1447,(R u123 (R (R Z6016 u4 4) u68 68) 123),Z1447,Z1447⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R Z6820 u4 4) u68 68),(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,Z2606⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2830 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z728,Z3752,Z728,Z728⟩,⟨Z1773,(R (R Z6733 u4 4) u68 68),Z1773,Z1773⟩,⟨(R u101 Z2304 101),(R (R Z6873 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3219,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z908,Z3883,Z908,Z908⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6759 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z508,Z3441,Z508,Z508⟩,⟨Z1148,(R (R (R (R Z5870 u56 56) u120 120) u124 124) u127 127),Z1148,Z1148⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6787 u4 4) u68 68),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u108 Z2474 108)⟩,⟨⟨Z689,Z3663,Z689,Z689⟩,⟨(R u94 (R Z1552 u86 86) 94),(R u123 Z6068 123),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2135,(R (R Z6827 u4 4) u68 68),Z2135,Z2135⟩,Z2700⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z2857 u115 115) u120 120) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z765,Z3816,Z765,Z765⟩,⟨(R (R Z1812 u107 107) u115 115),(R (R Z6739 u4 4) u68 68),(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨Z2341,(R (R Z6877 u4 4) u68 68),Z2341,Z2341⟩⟩,⟨⟨(R Z349 u72 72),Z3271,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1028,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1028,Z1028⟩,⟨(R u101 Z1892 101),(R (R Z6765 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2438⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3517,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u95 95),(R u123 (R (R Z5968 u4 4) u68 68) 123),(R (R (R Z1200 u83 83) u85 85) u95 95),(R (R (R Z1200 u83 83) u85 85) u95 95)⟩,⟨(R u37 Z1972 37),(R (R Z6792 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2553⟩,⟨⟨Z701,Z3689,Z701,Z701⟩,⟨Z1652,(R (R Z6716 u4 4) u68 68),Z1652,Z1652⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6845 u4 4) u68 68),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u101 Z2729 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10383 ok10383)
