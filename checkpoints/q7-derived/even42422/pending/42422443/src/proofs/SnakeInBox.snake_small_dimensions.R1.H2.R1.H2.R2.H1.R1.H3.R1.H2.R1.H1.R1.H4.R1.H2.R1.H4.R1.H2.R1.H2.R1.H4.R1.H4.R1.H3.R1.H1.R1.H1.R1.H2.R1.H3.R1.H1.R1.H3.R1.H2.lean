import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s16991 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1112511167710609488) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 936838893184614436) (lf 59926672416805) (lf 59926672416805)) (lf 14295834777) (lf 3227913)) (node (node (lf 1155085) (lf 8191291192222633558024) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 114361826410556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 17248821457) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 8781641047976964751372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 9445804952201567518828) (lf 4362592315) (lf 4362592315)) (lf 1144045712428351662) (lf 138549740404776)) (node (node (lf 122608365592719) (lf 8191093040436098662420) (lf 122608365592719) (lf 122608365592719)) (lf 6375989319) (lf 2072701) (lf 1112467182681440268))) (node (node (node (lf 1335435) (lf 6493893499862860808200) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025444) (lf 1062946279820984368) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14967070931) (lf 3162395)) (node (node (lf 7600842271574514024582) (lf 8707502790911056789516) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023615) (lf 140751448047696) (lf 2023615) (lf 2023615)) (lf 15906676901) (lf 16644137080)) (node (node (lf 33537050976269) (lf 10738581518) (lf 33537050976269) (lf 33537050976269)) (lf 141300197744801) (lf 1056849) (lf 139654620758136)) (node (node (lf 15235063971) (lf 8117414150532183326740) (lf 15235063971) (lf 15235063971)) (lf 14027440328) (lf 9445872513900345131196) (lf 806225706689396750))) (node (node (node (lf 1155205) (lf 6493947543058389352456) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 114360215797796) (lf 1450033) (lf 1450033)) (lf 1008927827197329564) (lf 3424567)) (node (node (lf 117110136348821) (lf 936836692819181580) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 8191291214212866113584) (lf 12416524441) (lf 12416524441)) (lf 827433) (lf 900825487919087680)) (node (node (lf 103914654638221) (lf 8191147080333092323342) (lf 103914654638221) (lf 103914654638221)) (lf 14228717700) (lf 7852433461) (lf 7084324435803647606824)) (node (node (lf 8412526040113556504708) (lf 10738679834) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832804051) (lf 2105473) (lf 1112485875990003748))) (node (node (node (lf 9740205143286557491204) (lf 120955406614536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 483379) (lf 8707854084876131860516) (lf 483379) (lf 483379)) (lf 53332690051153) (lf 3178833)) (node (node (lf 1253401) (lf 792710504929165324) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1153035862406725702) (lf 68723570860061) (lf 68723570860061)) (lf 13429788191944845590572) (lf 1135030260728823904)) (node (node (lf 10551960982613777399830) (lf 8117261028144852451348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14027399305) (lf 2023639) (lf 9150620998433449492552)) (node (node (lf 3288670217) (lf 7674638252865355120666) (lf 3288670217) (lf 3288670217)) (lf 52232641470535) (lf 70926620958785) (lf 16577593424)))) (node (node (node (node (lf 286727) (lf 1112519963803762768) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 12617777212) (lf 59926403915789) (lf 59926403915789)) (lf 1117015867253227672) (lf 3244301)) (node (node (lf 9887652997285959254020) (lf 8781641045777941495816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857884217955877012) (lf 130854501072956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6913024035) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 8781713105571002810380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953575583) (lf 7449976881) (lf 109963645616186)) (node (node (lf 8191210140627843104910) (lf 96766955749396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7449731087) (lf 141304224768237) (lf 12013633548))) (node (node (node (lf 872488965) (lf 5682263782215928414216) (lf 872488965) (lf 872488965)) (node (lf 34637904994319) (lf 1062952876890751036) (lf 34637904994319) (lf 34637904994319)) (lf 16846119067) (lf 3440927)) (node (node (lf 10403094675) (lf 720657313635139596) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361316282518) (lf 140752253354076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913024071) (lf 954858787842981934)) (node (node (lf 88521223397525) (lf 999887087736700942) (lf 88521223397525) (lf 88521223397525)) (lf 141300197695665) (lf 111830139851395718072385586) (lf 6641602571436743295004)) (node (node (lf 55528894308389) (lf 8117504222524730900500) (lf 55528894308389) (lf 55528894308389)) (lf 102157552558725185994768402) (lf 9445872510601273245884) (lf 12013699092))) (node (node (node (lf 1105927) (lf 8117261021547782684680) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 8117360116132747804708) (lf 3288703017) (lf 3288703017)) (lf 1826911) (lf 3309885)) (node (node (lf 7822230218758660702340) (lf 1153009474933358604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 8781641067768174051376) (lf 105016045559963) (lf 105016045559963)) (lf 598057) (lf 1135012668542779456)) (node (node (lf 121506572181645) (lf 8117414147233648443406) (lf 121506572181645) (lf 121506572181645)) (lf 98531217821735768226848834) (lf 16712114357) (lf 9298023796645367906344)) (node (node (lf 11342766243) (lf 8191093043734633545754) (lf 11342766243) (lf 11342766243)) (lf 121510330785941) (lf 8658083961) (lf 1112503468176310308))) (node (node (node (lf 92919001325701) (lf 140746616209416) (lf 92919001325701) (lf 92919001325701)) (node (lf 1532083) (lf 8781650068370359042084) (lf 1532083) (lf 1532083)) (lf 15101321437) (lf 3342673)) (node (node (lf 1261038683667218440) (lf 8707655913298387664908) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 95509714830349899516968988) (lf 8191345275000580702288) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 130307833233580) (lf 105563585773596)) (node (node (lf 122606352326811) (lf 10738630676) (lf 122606352326811) (lf 122606352326811)) (lf 12175328519692063621130) (lf 1153058410315284664) (lf 806234502379896840)) (node (node (lf 101716705222821) (lf 990876586591436826) (lf 101716705222821) (lf 101716705222821)) (lf 1108007568553951382) (lf 141304359002305) (lf 16577822828)))) (node (node (node (node (lf 1106053) (lf 720652915320127496) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 14899478622) (lf 130304007577765) (lf 130304007577765)) (lf 6376104027) (lf 3162383)) (node (node (lf 94568470126730) (lf 5682236762817187397644) (lf 94568470126730) (lf 94568470126730)) (node (lf 1515687) (lf 14898937926) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 81373390077966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12819226783) (lf 8657952817) (lf 139650862661696)) (node (node (lf 864779649745649816) (lf 129752305074196) (lf 864779649745649816) (lf 864779649745649816)) (lf 16040845519) (lf 141304224719085) (lf 936847138179645452))) (node (node (node (lf 2483134469) (lf 6493920521460625080328) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 1153035864554602576) (lf 131403519221927) (lf 131403519221927)) (lf 68725987057749) (lf 3309861)) (node (node (lf 7748434236364146507923) (lf 8117234002149041668108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 140753327095916) (lf 3825541145) (lf 3825541145)) (lf 135255434215590) (lf 1008905281906409524)) (node (node (lf 86322065875085) (lf 9530032142) (lf 86322065875085) (lf 86322065875085)) (lf 9445602264933595545776) (lf 2056439) (lf 6862999529118679597084)) (node (node (lf 88255274414894044026257412) (lf 9445669795834234535956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14698602707) (lf 141304358887647) (lf 936847139119169562))) (node (node (node (lf 9597689991) (lf 936836692550746120) (lf 9597689991) (lf 9597689991)) (node (lf 864788446912544936) (lf 8117414159328276348964) (lf 864788446912544936) (lf 864788446912544936)) (lf 140202833862815) (lf 3162439)) (node (node (lf 5838675991) (lf 96766418878476) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 999902477678067772) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8255283307) (lf 963886877818667092)) (node (node (lf 8117288054694580748428) (lf 8781587005880947834894) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1646665) (lf 16443547861) (lf 9150620980841263448104)) (node (node (lf 15503515811) (lf 96767358402586) (lf 15503515811) (lf 15503515811)) (lf 14832803989) (lf 70927023611969) (lf 12013928496))) (node (node (node (lf 900812294652502150) (lf 8191147077034557440008) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339638464533) (lf 103365904662576) (lf 31339638464533) (lf 31339638464533)) (lf 17248821471) (lf 3359063)) (node (node (lf 10805780629) (lf 990868890010042380) (lf 10805780629) (lf 10805780629)) (node (lf 106115557138589) (lf 8707863116264642429008) (lf 106115557138589) (lf 106115557138589)) (lf 1957999) (lf 116558836432926)) (node (node (lf 122606352326799) (lf 990879888884596756) (lf 122606352326799) (lf 122606352326799)) (lf 1794187) (lf 16980599019) (lf 1112485874110955528)) (node (node (lf 828759099802173604) (lf 9445669799132769419290) (lf 828759099802173604) (lf 828759099802173604)) (lf 15101255881) (lf 1157564758855778496) (lf 98418102419504)))) (node (node (node (node (lf 1138823) (lf 7674476113383164837896) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 96767761236016) (lf 130304812884133) (lf 130304812884133)) (lf 14967087323) (lf 3227925)) (node (node (lf 783713206178758790) (lf 6936615359831718608908) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466535) (lf 120960238452816) (lf 1466535) (lf 1466535)) (lf 7315693605) (lf 13422911560)) (node (node (lf 51129237069845) (lf 8781316789903305113614) (lf 51129237069845) (lf 51129237069845)) (lf 70922862567473) (lf 892977) (lf 136352864600136)) (node (node (lf 1008911880453062808) (lf 8117360107336654782484) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1712209) (lf 141304224522429) (lf 1112518859728715788))) (node (node (node (lf 11074084997) (lf 8117233999950018412552) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 1153052357229019246) (lf 131403384938639) (lf 131403384938639)) (lf 139103053766869) (lf 3391797)) (node (node (lf 83417800140907063963435012) (lf 7674539165976971395084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 990888681219342384) (lf 16711622837) (lf 16711622837)) (lf 843849) (lf 1135006070465912884)) (node (node (lf 121508719730843) (lf 129751902421006) (lf 121508719730843) (lf 121508719730843)) (lf 9445602263833815416992) (lf 1859795) (lf 9297996768450533867548)) (node (node (lf 125906229502117) (lf 8781650059574266019860) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 140204578824383) (lf 1466528))) (node (node (node (lf 11208351879) (lf 96766150443016) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961000) (lf 8191291207615796346916) (lf 105564995961000) (lf 105564995961000)) (lf 9371954918371161129118) (lf 3162443)) (node (node (lf 10671546503) (lf 120955675049996) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 990906273405468742) (lf 35738222026805) (lf 35738222026805)) (lf 16846266603) (lf 1144030862913814612)) (node (node (lf 1302559) (lf 720660612706942996) (lf 1302559) (lf 1302559)) (lf 5436416009) (lf 974935) (lf 9150593972437638709312)) (node (node (lf 2751782921) (lf 120956614574106) (lf 2751782921) (lf 2751782921)) (lf 14832803989) (lf 8658067521) (lf 2023494))) (node (node (node (lf 221195) (lf 990866690986786824) (lf 221195) (lf 221195)) (node (lf 93091568007182266614972436) (lf 129754184122416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 15101305041) (lf 3318163)) (node (node (lf 12416458905) (lf 8191291194421656813580) (lf 12416458905) (lf 12416458905)) (node (lf 7084401006900703232156) (lf 9445804936808404729936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1144045712696983758) (lf 102265856147496)) (node (node (lf 105014032031887) (lf 6493992585651732906004) (lf 105014032031887) (lf 105014032031887)) (lf 5436465223) (lf 17114816731) (lf 936823497270362120)) (node (node (lf 828759099802157192) (lf 9445795899922336022554) (lf 828759099802157192) (lf 828759099802157192)) (lf 15101239497) (lf 3416479) (lf 130853897093190))))) (node (node (node (node (node (lf 286725) (lf 1062963873282097232) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 990882088713158692) (lf 33538393350157) (lf 33538393350157)) (lf 16711950537) (lf 3326217)) (node (node (lf 1206980094170578948) (lf 8707800026287440527368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002857885867424759972) (lf 120958896275516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101206689) (lf 3482023)) (node (node (lf 85232590957988797898440714) (lf 8707863078881247084556) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 8523341883) (lf 9372022478413690945710) (lf 109962706092076)) (node (node (lf 7010483411371519295630) (lf 8707601874500905631764) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7449731143) (lf 70926889492573) (lf 98417029251084))) (node (node (node (lf 1335443) (lf 639585918575034376) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025420) (lf 1071953479075741744) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16846151899) (lf 3195163)) (node (node (lf 1204243) (lf 8781289767206029213708) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 122060555403356) (lf 1368215) (lf 1368215)) (lf 16443547813) (lf 864774700667502616)) (node (node (lf 51129237020685) (lf 792721504877281294) (lf 51129237020685) (lf 51129237020685)) (lf 106115557105825) (lf 1056817) (lf 139654889193596)) (node (node (lf 1017911383462019235) (lf 8781496937186935144468) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 15034097870) (lf 9445872513900345000124) (lf 135800424611854))) (node (node (node (lf 11074183301) (lf 6936669400828223897608) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365801) (lf 120957285662756) (lf 26941189365801) (lf 26941189365801)) (lf 1135030266232520860) (lf 3473719)) (node (node (lf 6641530511650192507012) (lf 990879888347725836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622825) (lf 8707800048277673082928) (lf 16711622825) (lf 16711622825)) (lf 6778593321) (lf 954868683447631936)) (node (node (lf 121506840682637) (lf 8707655914397899292686) (lf 121506840682637) (lf 121506840682637)) (lf 15302459524) (lf 16980582645) (lf 7084360464600666636328)) (node (node (lf 3154452519) (lf 936836693758705690) (lf 3154452519) (lf 3154452519)) (lf 1745107) (lf 8658083965) (lf 98417297113124))) (node (node (node (lf 9740205152082650513412) (lf 122054918258696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417827) (lf 8781641061171104284708) (lf 417827) (lf 417827)) (lf 70925010329693) (lf 3211601)) (node (node (lf 13745439023113) (lf 7674638245168773726220) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311925) (lf 999920069864292422) (lf 68723839311925) (lf 68723839311925)) (lf 139104127639781) (lf 1144037459983581280)) (node (node (lf 88521357615255) (lf 8707556838504631844884) (lf 88521357615255) (lf 88521357615255)) (lf 745551) (lf 17249018101) (lf 9298276029010826690656)) (node (node (lf 3825541129) (lf 8117360110635189665818) (lf 3825541129) (lf 3825541129)) (lf 12618104422856248672278) (lf 8657838145) (lf 14765416540)))) (node (node (node (node (lf 286739) (lf 1112518865097424988) (lf 286739) (lf 286739)) (node (lf 59927477723149) (lf 1310790) (lf 59927477723149) (lf 59927477723149)) (lf 1117015867253129368) (lf 3260685)) (node (node (lf 774704907278172292) (lf 9445723832432693313544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123072213014) (lf 140750105870396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504023779) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 9445804899425009385484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 17114341567) (lf 1056879) (lf 109964048269376)) (node (node (lf 8191210140627843072142) (lf 103364025614356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14966989007) (lf 139105067180253) (lf 16577036300))) (node (node (node (lf 1409359877) (lf 720657313366704136) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 999913477223727184) (lf 61026184060943) (lf 61026184060943)) (lf 9224371956933029675162) (lf 3457315)) (node (node (lf 14161191059) (lf 6493920523659648335884) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 129757271130206) (lf 4362543157) (lf 4362543157)) (lf 7449927751) (lf 864790093830291508)) (node (node (lf 88521223397517) (lf 1153009475067576334) (lf 88521223397517) (lf 88521223397517)) (lf 141300197695649) (lf 2056437) (lf 6862963500321660567580)) (node (node (lf 88253503491431971867082756) (lf 8191291198819703324692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430150867) (lf 2089087) (lf 1112518860265586708))) (node (node (node (lf 1006706695) (lf 8707556831907562078216) (lf 1006706695) (lf 1006706695)) (node (lf 11215908654132681343016) (lf 8191147092427720228900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 53332690001951) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 90169349013516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001528627387) (lf 8781650074967428808752) (lf 138001528627387) (lf 138001528627387)) (lf 1925227) (lf 1144019867797536832)) (node (node (lf 121508719730837) (lf 990869989521670158) (lf 121508719730837) (lf 121508719730837)) (lf 98530627489893313900199942) (lf 16980549861) (lf 8265042157312772997160)) (node (node (lf 11745435815) (lf 8707601877799440515098) (lf 11745435815) (lf 11745435815)) (lf 14295916693) (lf 70927023808609) (lf 1112510065246175268))) (node (node (node (lf 900803497552822404) (lf 792708305905909768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466531) (lf 9445732855025110859812) (lf 1466531) (lf 1466531)) (lf 141302345490653) (lf 3342675)) (node (node (lf 88520954929289) (lf 8781442889593360089100) (lf 88520954929289) (lf 88520954929289)) (node (lf 139100906021045) (lf 8707854109065387671632) (lf 139100906021045) (lf 139100906021045)) (lf 138554371817644) (lf 109961632350236)) (node (node (lf 88521357582479) (lf 846764700808478740) (lf 88521357582479) (lf 88521357582479)) (lf 1794255) (lf 2056315) (lf 12013600776)) (node (node (lf 97318121808009) (lf 8117504225823265783834) (lf 97318121808009) (lf 97318121808009)) (lf 14430150857) (lf 141304224751809) (lf 15972810803)))) (node (node (node (node (lf 1138821) (lf 76974940848136) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 15839002732) (lf 103915728511117) (lf 103915728511117)) (lf 6241869907) (lf 3211535)) (node (node (lf 1171471) (lf 720654015100207116) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 15838576710) (lf 1515671) (lf 1515671)) (lf 15772442787) (lf 3383707)) (node (node (lf 1286173) (lf 6493920524759159963662) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 7449747505) (lf 117661166649416)) (node (node (lf 8265006124671624773784) (lf 130851816718356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14966972559) (lf 141304224719069) (lf 1112503466565697548))) (node (node (node (lf 2483200005) (lf 6936642379230459625480) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 1071977668331552860) (lf 105015240155279) (lf 105015240155279)) (lf 12839366271999406669852) (lf 3457327)) (node (node (lf 1220629) (lf 720660612170072076) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 846773491667009584) (lf 12953526453) (lf 12953526453)) (lf 135255904018598) (lf 1026919680415924276)) (node (node (lf 103914386186389) (lf 114358739402766) (lf 103914386186389) (lf 103914386186389)) (lf 9445602264933595545760) (lf 2023651) (lf 7084360458003596869660)) (node (node (lf 88255274414894044227608580) (lf 8707854076080038838292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14430134419) (lf 141304358887615) (lf 936833392875012122))) (node (node (node (lf 10134560903) (lf 90169080578056) (lf 10134560903) (lf 10134560903)) (node (lf 864788446912544936) (lf 936838887815823396) (lf 864788446912544936) (lf 864788446912544936)) (lf 9371954918371161194702) (lf 3211591)) (node (node (lf 10671562903) (lf 103363488743436) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 1071960072789737532) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13355992209000642732130) (lf 1008922874092453972)) (node (node (lf 8117414157133615939732) (lf 8707854072781503954958) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5436416071) (lf 16443547829) (lf 6862999537914772619308)) (node (node (lf 15503581351) (lf 103364428267546) (lf 15503581351) (lf 15503581351)) (lf 2007253) (lf 8658067577) (lf 12617932860))) (node (node (node (lf 900812294652502148) (lf 8707655911099364409352) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538661720085) (lf 11811733552) (lf 33538661720085) (lf 33538661720085)) (lf 15101321377) (lf 3195229)) (node (node (lf 10268876937) (lf 999876089399001100) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472885) (lf 8781650092559614853200) (lf 139101174472885) (lf 139101174472885)) (lf 140203773452495) (lf 117658348077086)) (node (node (lf 122608365609119) (lf 1062937482922655764) (lf 122608365609119) (lf 122608365609119)) (lf 1925259) (lf 16980599003) (lf 98415418064904)) (node (node (lf 792726454291169416) (lf 8707854079378573721626) (lf 792726454291169416) (lf 792726454291169416)) (lf 16711868617) (lf 1157563659344150720) (lf 135801497763888)))) (node (node (node (node (lf 1204359) (lf 8781280757807751200776) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 936845490254381104) (lf 130303739076749) (lf 130303739076749)) (lf 14832853203) (lf 3326229)) (node (node (lf 927828394254614662) (lf 639588117598289932) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466519) (lf 122059750096976) (lf 1466519) (lf 1466519)) (lf 15906676963) (lf 13422362691)) (node (node (lf 33537051025421) (lf 693632412638461966) (lf 33537051025421) (lf 33537051025421)) (lf 96718788228421268288241712) (lf 8657936465) (lf 136354475212896)) (node (node (lf 2617548835) (lf 8191147083631627206676) (lf 2617548835) (lf 2617548835)) (lf 1513262256791076936) (lf 139104664527069) (lf 1071955127001006092))) (node (node (node (lf 1122437) (lf 8707529810309797806088) (lf 1122437) (lf 1122437)) (node (lf 131404458745999) (lf 96768029491236) (lf 131404458745999) (lf 131404458745999)) (lf 123709890928797) (lf 3506485)) (node (node (lf 83418980732527781374738436) (lf 8117261023746805940236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526441) (lf 999895880608301104) (lf 12953526441) (lf 12953526441)) (lf 843817) (lf 864793392365174842)) (node (node (lf 88521223348365) (lf 792711604440793102) (lf 88521223348365) (lf 88521223348365)) (lf 581699) (lf 1859763) (lf 9298023790048298139676)) (node (node (lf 6641602578041397330052) (lf 8781713109969049321492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 51132995624981) (lf 140203773386943) (lf 2023584))) (node (node (node (lf 747680011046158471) (lf 103363220307976) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 105564995944616) (lf 8707800041680603316260) (lf 105564995944616) (lf 105564995944616)) (lf 9371954918370892693662) (lf 3195211)) (node (node (lf 14429708439) (lf 122055186694156) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 999913472794427462) (lf 68723839311931) (lf 68723839311931)) (lf 16040943843) (lf 1008923973604081750)) (node (node (lf 34636696870927) (lf 6051225691885624573972) (lf 34636696870927) (lf 34636696870927)) (lf 1712329) (lf 2040055) (lf 9298167925027583557696)) (node (node (lf 26940786647049) (lf 129752707727386) (lf 26940786647049) (lf 26940786647049)) (lf 134705007206549) (lf 70926889394241) (lf 13959299123))) (node (node (node (lf 1155211) (lf 999873890375745544) (lf 1155211) (lf 1155211)) (node (lf 93091568025196665124454420) (lf 130853695766576) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 17248821469) (lf 3514795)) (node (node (lf 12416393353) (lf 8707800028486463782924) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697964) (lf 8781713149551467921500) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1144045712696983726) (lf 105564391079976)) (node (node (lf 122606218076303) (lf 6936714443421567451156) (lf 122606218076303) (lf 122606218076303)) (lf 6376005711) (lf 17114816699) (lf 1112503466297262088)) (node (node (lf 1417261) (lf 9445804907121590779930) (lf 1417261) (lf 1417261)) (lf 16711950549) (lf 3383707) (lf 990906273405468723))))) (node (node (node (node (node (lf 548869) (lf 1112518864292118608) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 1062939682751217700) (lf 59926672416781) (lf 59926672416781)) (lf 15101141145) (lf 3178765)) (node (node (lf 1206988890263601156) (lf 9445669789237164769288) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424759956) (lf 122058407919676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17248821409) (lf 3391859)) (node (node (lf 87421711769747) (lf 8781650055176219508748) (lf 87421711769747) (lf 87421711769747)) (lf 4228243487) (lf 909421) (lf 109963242962996)) (node (node (lf 8191075032088930599054) (lf 8781388850795878055956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5302181903) (lf 70926889361469) (lf 135800424595468))) (node (node (node (lf 729663413244969092) (lf 7674485120582419595272) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1062952877763625100) (lf 103364831002684) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14967070875) (lf 3293467)) (node (node (lf 1812111379) (lf 9445372553860781031436) (lf 1812111379) (lf 1812111379)) (node (lf 2023591) (lf 129757136912476) (lf 2023591) (lf 2023591)) (lf 1099008066820260004) (lf 963853892469833752)) (node (node (lf 51131384569877) (lf 846764700405825550) (lf 51131384569877) (lf 51131384569877)) (lf 141300197728417) (lf 663601) (lf 6346436651858344083484)) (node (node (lf 1351717) (lf 936830091722801172) (lf 1351717) (lf 1351717)) (lf 15034097864) (lf 9445872513899808129212) (lf 12013649934))) (node (node (node (lf 1220741) (lf 693629114103578632) (lf 1220741) (lf 1220741)) (node (lf 3288719405) (lf 129753378816036) (lf 3288719405) (lf 3288719405)) (lf 1135028616763703452) (lf 3522871)) (node (node (lf 7822122132367603810436) (lf 999887087602483212) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 8781587024572645507120) (lf 16711622809) (lf 16711622809)) (lf 991305) (lf 963875882702389312)) (node (node (lf 121508719763613) (lf 8781442890692871716878) (lf 121508719763613) (lf 121508719763613)) (lf 125358554284164) (lf 16712114405) (lf 7379508369780556333096)) (node (node (lf 6912548903) (lf 990879889287249946) (lf 6912548903) (lf 6912548903)) (lf 14295916693) (lf 70927023841377) (lf 135800692457508))) (node (node (node (lf 92919001325703) (lf 129751499767816) (lf 92919001325703) (lf 92919001325703)) (node (lf 417811) (lf 9445723847825856102436) (lf 417811) (lf 417811)) (lf 70925010329681) (lf 3244369)) (node (node (lf 1261038683667218452) (lf 8117360102938608271372) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570810909) (lf 1153042459476590662) (lf 68723570810909) (lf 68723570810909)) (lf 139104127590573) (lf 109961363914776)) (node (node (lf 88521357615247) (lf 8781343814799604269076) (lf 88521357615247) (lf 88521357615247)) (lf 745539) (lf 16712114361) (lf 98415686901772)) (node (node (lf 97318121824421) (lf 8117414153830718210074) (lf 97318121824421) (lf 97318121824421)) (lf 14967038163) (lf 141304359002361) (lf 16577691740)))) (node (node (node (node (lf 548883) (lf 1112519964609069148) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 13959954512) (lf 103915728511141) (lf 103915728511141)) (lf 1117015867118911640) (lf 3293453)) (node (node (lf 85771370446980) (lf 8707863076682223829000) (lf 85771370446980) (lf 85771370446980)) (node (lf 1515699) (lf 13959299142) (lf 1515699) (lf 1515699)) (lf 15772459235) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 720657313769357326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12819325087) (lf 909393) (lf 123158187999296)) (node (node (lf 8191210140077751713934) (lf 114359142055956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16040730831) (lf 139105067180221) (lf 1112485874379390988))) (node (node (node (lf 2483101701) (lf 6051198663690790535176) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567662002214) (lf 1062963872007028816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1810525) (lf 3195173)) (node (node (lf 10403111059) (lf 6936642381429482881036) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 140752387571806) (lf 3825639465) (lf 3825639465)) (lf 6912794663) (lf 900818890849321012)) (node (node (lf 103914654638235) (lf 7674584203072756809742) (lf 103914654638235) (lf 103914654638235)) (lf 141300197630113) (lf 2007251) (lf 9150359765465805717532)) (node (node (lf 88255274414894044227608610) (lf 8707800032884510294036) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14698586323) (lf 141304358985967) (lf 1112519959777230868))) (node (node (node (lf 4764803079) (lf 738678308946083848) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 8707655926492527198244) (lf 97318524526761) (lf 97318524526761)) (lf 140202833862875) (lf 3375425)) (node (node (lf 7822230220957885309060) (lf 6493992581253686394892) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001394393243) (lf 8781713125362212110384) (lf 138001394393243) (lf 138001394393243)) (lf 7449976939) (lf 963880280748900424)) (node (node (lf 121508719730829) (lf 999877188910628878) (lf 121508719730829) (lf 121508719730829)) (lf 98531217785703672605851654) (lf 16980549845) (lf 8486403086197690269736)) (node (node (lf 11342766215) (lf 8781388854094412939290) (lf 11342766215) (lf 11342766215)) (lf 1810645) (lf 70927023808577) (lf 1071955128611618852))) (node (node (node (lf 900812293645844612) (lf 7674638242969750470664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466515) (lf 8781713118765142343716) (lf 1466515) (lf 1466515)) (lf 123710025212065) (lf 3391829)) (node (node (lf 10805780631) (lf 8117414146134136815628) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 8781641085360360095824) (lf 139100906021037) (lf 139100906021037)) (lf 1135037413930598572) (lf 92369580261406)) (node (node (lf 122606352326807) (lf 87970862907412) (lf 122606352326807) (lf 122606352326807)) (lf 1925327) (lf 8389615723) (lf 16577003528)) (node (node (lf 101716705222793) (lf 8191291202118238208026) (lf 101716705222793) (lf 101716705222793)) (lf 16711868629) (lf 1157564759124410592) (lf 15973376110)))) (node (node (node (node (lf 1204357) (lf 6493884492663606050824) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 15973220462) (lf 130304812916909) (lf 130304812916909)) (lf 6241869851) (lf 3244303)) (node (node (lf 9961593097067773902854) (lf 78074720927756) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023609) (lf 15972810822) (lf 2023609) (lf 2023609)) (lf 1053968771944571042) (lf 10470121500)) (node (node (lf 15944730714125) (lf 7674512145478718750734) (lf 15944730714125) (lf 15944730714125)) (lf 17114325151) (lf 1056877) (lf 123158724870216)) (node (node (lf 1008911880453079196) (lf 792714902975676436) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16040714383) (lf 141304224653533) (lf 1112511163147206668))) (node (node (node (lf 9463472261) (lf 666607516339306504) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 1153042461624369244) (lf 131404458762415) (lf 131404458762415)) (lf 12839492374438441861148) (lf 3244337)) (node (node (lf 29138736029715) (lf 6493947545257412608012) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622761) (lf 8707709976285125509168) (lf 12416622761) (lf 12416622761)) (lf 8121016421) (lf 1035926879670681652)) (node (node (lf 121506572230805) (lf 120955809267726) (lf 121506572230805) (lf 121506572230805)) (lf 9445602264933595480224) (lf 2056419) (lf 9297969746852769595420)) (node (node (lf 125905692598437) (lf 8781641052375011262484) (lf 125905692598437) (lf 125905692598437)) (lf 14698569875) (lf 141304358756543) (lf 1112503467505221658))) (node (node (node (lf 11208302727) (lf 6493992579054663139336) (lf 11208302727) (lf 11208302727)) (node (lf 97318457409704) (lf 1153011673150832676) (lf 97318457409704) (lf 97318457409704)) (lf 8265145767599913156766) (lf 3227975)) (node (node (lf 10671546515) (lf 9395814412) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8781641074365243818044) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040960235) (lf 1035944471856726100)) (node (node (lf 8117414155484147122316) (lf 8781641049076476379150) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120453641) (lf 16443416757) (lf 9297969755648862617644)) (node (node (lf 15503515783) (lf 10335338522) (lf 15503515783) (lf 15503515783)) (lf 1745045) (lf 70926889590849) (lf 16577429564))) (node (node (node (lf 106507) (lf 8781442887394336833544) (lf 106507) (lf 106507)) (node (lf 64324987297813) (lf 114361021104176) (lf 64324987297813) (lf 64324987297813)) (lf 123710025113761) (lf 3277149)) (node (node (lf 101715631349897) (lf 1152998479011299340) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100905971885) (lf 8781713142954398154832) (lf 139100905971885) (lf 139100905971885)) (lf 140203773452463) (lf 94569274638376)) (node (node (lf 87421577519247) (lf 1071944682177413140) (lf 87421577519247) (lf 87421577519247)) (lf 128657491869834) (lf 16980598971) (lf 936823494652878856)) (node (node (lf 828755251310133384) (lf 8781641055673546145818) (lf 828755251310133384) (lf 828755251310133384)) (lf 14430052505) (lf 3162371) (lf 1112519961656279088)))) (node (node (node (node (lf 1335431) (lf 9445363544462503018504) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 990888685782925360) (lf 130304812884109) (lf 130304812884109)) (lf 16846135515) (lf 3375385)) (node (node (lf 927837190347636870) (lf 8117206980551277395980) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564839) (lf 129756331606096) (lf 1564839) (lf 1564839)) (lf 15369789605) (lf 15301959780)) (node (node (lf 51129237069837) (lf 7674539167076483022862) (lf 51129237069837) (lf 51129237069837)) (lf 106115691323553) (lf 8657936433) (lf 139653010145376)) (node (node (lf 6644080675) (lf 8707655917696434176020) (lf 6644080675) (lf 6644080675)) (lf 123159329751240) (lf 139104664395965) (lf 1112519959240359948))) (node (node (node (lf 10000375941) (lf 8781316786604770230280) (lf 10000375941) (lf 10000375941)) (node (lf 855780697969049742) (lf 103365099356196) (lf 855780697969049742) (lf 855780697969049742)) (lf 139103053717661) (lf 3359031)) (node (node (lf 83418980840616371454885892) (lf 10738565132) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 1062946276331012144) (lf 12953526425) (lf 12953526425)) (lf 6912811049) (lf 954865384912748602)) (node (node (lf 103914654638229) (lf 7674638246268285353998) (lf 103914654638229) (lf 103914654638229)) (lf 15369674953) (lf 9224480056518695862450) (lf 6641602578033813061672)) (node (node (lf 8412490009117514285188) (lf 9445795896623801139220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 64327672045589) (lf 9445881521099733975230) (lf 135803645984848))) (node (node (node (lf 1122313) (lf 9127378952) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 8781587017975575740452) (lf 1466419) (lf 1466419)) (lf 9371950412022486253726) (lf 3244363)) (node (node (lf 14429642887) (lf 129751768203276) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 1062963868517138502) (lf 33539064504349) (lf 33539064504349)) (lf 16846282987) (lf 1026938372113596502)) (node (node (lf 52228882915343) (lf 6936669407425293664276) (lf 52228882915343) (lf 52228882915343)) (lf 14027399305) (lf 2089207) (lf 9298276011418640646208)) (node (node (lf 3288670245) (lf 140747824168986) (lf 3288670245) (lf 3288670245)) (lf 16443416725) (lf 8658034785) (lf 13960110160))) (node (node (node (lf 1171595) (lf 1152996279988043784) (lf 1171595) (lf 1171595)) (node (lf 134702591025301) (lf 140749300564016) (lf 134702591025301) (lf 134702591025301)) (lf 15101304993) (lf 3539307)) (node (node (lf 6789122479188201341064) (lf 8781587004781436207116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9298023808194401697948) (lf 9445804943405474496604) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1076488969238724782) (lf 125355600674856)) (node (node (lf 122608365592731) (lf 7674584206371291693076) (lf 122608365592731) (lf 122608365592731)) (lf 7449747535) (lf 16846250171) (lf 1071955126732570632)) (node (node (lf 33538393350181) (lf 11007164452) (lf 33538393350181) (lf 33538393350181)) (lf 15101239449) (lf 3178761) (lf 990906279244038224))))) (node (node (node (node (node (lf 155655) (lf 1071971072536854608) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 11812470832) (lf 33538124849165) (lf 33538124849165)) (lf 16711950489) (lf 3195149)) (node (node (lf 1206988891270258698) (lf 8707854069482969071624) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9002839869819446395028) (lf 129754989428796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 141302345375905) (lf 3539315)) (node (node (lf 120407194837147) (lf 9445732841830971326476) (lf 120407194837147) (lf 120407194837147)) (lf 12953575599) (lf 8657952877) (lf 138550545711156)) (node (node (lf 8191210140627843104918) (lf 9445471637450629873684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6375989263) (lf 68726792364093) (lf 806234502648332300))) (node (node (node (lf 1089541) (lf 8707502788712033533960) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 990895282852692028) (lf 1433647) (lf 1433647)) (lf 14698569883) (lf 3326235)) (node (node (lf 5570207763) (lf 5682263784414951669772) (lf 5570207763) (lf 5570207763)) (node (lf 2023575) (lf 130856648556636) (lf 2023575) (lf 2023575)) (lf 1892455) (lf 1008889888743620632)) (node (node (lf 51131384569869) (lf 990879888481943566) (lf 51131384569869) (lf 51131384569869)) (lf 106115288670369) (lf 8657707057) (lf 7379454319987958022172)) (node (node (lf 29140078338083) (lf 1071938082557181972) (lf 29140078338083) (lf 29140078338083)) (lf 5839167571) (lf 9335178535360133824700) (lf 846775145766289422))) (node (node (node (lf 1351813) (lf 7674539163777948139528) (lf 1351813) (lf 1351813)) (node (lf 4362477615) (lf 7674638258362913259556) (lf 4362477615) (lf 4362477615)) (lf 1135030266232471708) (lf 3522875)) (node (node (lf 7822230220957885309074) (lf 1062937482385784844) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11585104751533025091634) (lf 8707854091473201627184) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 991273) (lf 1008911878976176192)) (node (node (lf 103914386137229) (lf 846754799969337358) (lf 103914386137229) (lf 103914386137229)) (lf 15302557828) (lf 16712114389) (lf 7084387486198430908456)) (node (node (lf 6912532515) (lf 7674584209669826576410) (lf 6912532515) (lf 6912532515)) (lf 14832804051) (lf 70927023841345) (lf 936838890433151012))) (node (node (node (lf 110512261111943) (lf 130851011411976) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482931) (lf 8707863092075386617892) (lf 1482931) (lf 1482931)) (lf 70925010313297) (lf 3260753)) (node (node (lf 10330428896601853558792) (lf 8191147079233580695564) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 95509714816837451367415836) (lf 1153043558988234822) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 138554371817700) (lf 95667980976156)) (node (node (lf 105014166282395) (lf 738678309751390228) (lf 105014166282395) (lf 105014166282395)) (lf 876635) (lf 17249018041) (lf 806221308240166920)) (node (node (lf 97318121824393) (lf 936833390257684506) (lf 97318121824393) (lf 97318121824393)) (lf 14967038103) (lf 141304359002337) (lf 15839158380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1112519964743286878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 14765260892) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3326221)) (node (node (lf 94567463469188) (lf 5460875833932270125068) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564857) (lf 14764703814) (lf 1564857) (lf 1564857)) (lf 15772475619) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 6051198666989325418510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 17114325179) (lf 909361) (lf 136352327729216)) (node (node (lf 123708011454621) (lf 120956211920916) (lf 123708011454621) (lf 123708011454621)) (lf 14027448463) (lf 139105067049149) (lf 98415686500364))) (node (node (node (lf 1409392645) (lf 81372987424776) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 1071971071261786192) (lf 97318524477583) (lf 97318524477583)) (lf 53332555816989) (lf 3227941)) (node (node (lf 14161240211) (lf 7674512144379207122956) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 130857722298476) (lf 3825639449) (lf 3825639449)) (lf 135255904018658) (lf 963869285632622644)) (node (node (lf 121506840682651) (lf 8707601871202370748430) (lf 121506840682651) (lf 121506840682651)) (lf 7121298999747529801888) (lf 2007219) (lf 9297933718055750565916)) (node (node (lf 88255274378863047984037892) (lf 8781587009179482718228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916691) (lf 141304358985951) (lf 936833390257528858))) (node (node (node (lf 4764852231) (lf 10738532360) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783081) (lf 8781442902787499622436) (lf 106114751783081) (lf 106114751783081)) (lf 140202833862863) (lf 3547567)) (node (node (lf 2080579607) (lf 7674584201973245181964) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 990895278289109052) (lf 855787295844221082) (lf 855787295844221082)) (lf 7315742819) (lf 1008916277022687304)) (node (node (lf 6936696433977169445004) (lf 1152999578522927118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 98531217821735768159698950) (lf 16980549813) (lf 9150485872852442087464)) (node (node (lf 15503532199) (lf 9445471640749164757018) (lf 15503532199) (lf 15503532199)) (lf 16443482325) (lf 8658083905) (lf 1112519960850972708))) (node (node (node (lf 7379454317793297612932) (lf 8117360100739585015816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 9445795905419894161444) (lf 1482805) (lf 1482805)) (lf 15101321425) (lf 3490133)) (node (node (lf 10268893321) (lf 936825693676290060) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138605) (lf 9445723872015111913552) (lf 106115557138605) (lf 106115557138605)) (lf 138554371768492) (lf 98966650126366)) (node (node (lf 105014166282383) (lf 936836693356052500) (lf 105014166282383) (lf 105014166282383)) (lf 1925339) (lf 17114833147) (lf 806241099449761800)) (node (node (lf 6789194545579406164104) (lf 8781587012478017601562) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430150809) (lf 1157564759124213952) (lf 16577839214)))) (node (node (node (node (lf 1335429) (lf 630578719320277000) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 17181180032) (lf 130304007577741) (lf 130304007577741)) (lf 6376087579) (lf 3195157)) (node (node (lf 9961593105863866925062) (lf 6493893502061884063756) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564851) (lf 17180917830) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 11275427880)) (node (node (lf 33537051025429) (lf 8707529813608332689422) (lf 33537051025429) (lf 33537051025429)) (lf 1581121) (lf 893009) (lf 126457259802696)) (node (node (lf 1008911880453079192) (lf 7674638249566820237332) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1071978771065200782) (lf 141304224653501) (lf 1062947927746248716))) (node (node (node (lf 10000343173) (lf 7674512142180183867400) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 1153043561135997022) (lf 131403519221903) (lf 131403519221903)) (lf 12839492372788973043740) (lf 3375413)) (node (node (lf 46732801155093) (lf 6936669403027247153164) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 936845484885590064) (lf 12416622745) (lf 12416622745)) (lf 991335) (lf 1135006071473012788)) (node (node (lf 121506572230797) (lf 122055320911886) (lf 121506572230797) (lf 121506572230797)) (lf 9445602264933327044768) (lf 2056371) (lf 7084387479601361141788)) (node (node (lf 125906229469349) (lf 8707863083279293595668) (lf 125906229469349) (lf 125906229469349)) (lf 981902380739747986) (lf 140204578824415) (lf 1153057304628690970))) (node (node (node (lf 10134610055) (lf 7674584199774221926408) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961004) (lf 8117504231320823922724) (lf 105564995961004) (lf 105564995961004)) (lf 9371954918371161194654) (lf 3342663)) (node (node (lf 14429642899) (lf 114358605185036) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 9445795918614033694780) (lf 1548349) (lf 1548349)) (lf 15906726115) (lf 1135023663659057236)) (node (node (lf 8117414157133615890572) (lf 8781650056275731136526) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4899528713) (lf 974951) (lf 9297996777246626889772)) (node (node (lf 1384489) (lf 114359544709146) (lf 1384489) (lf 1384489)) (lf 16443482325) (lf 8658067553) (lf 1466438))) (node (node (node (lf 122891) (lf 936823494653034504) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337364) (lf 120958090969136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 141302345490593) (lf 3342685)) (node (node (lf 10805780617) (lf 8117504218126684389388) (lf 10805780617) (lf 10805780617)) (node (lf 139100905906333) (lf 9445795929609149972560) (lf 139100905906333) (lf 139100905906333)) (lf 140203773255855) (lf 98967321215016)) (node (node (lf 122606218076311) (lf 1153009475470229524) (lf 122606218076311) (lf 122606218076311)) (lf 1695823) (lf 17114816747) (lf 936847137911209992)) (node (node (lf 828759099802173576) (lf 8707863086577828479002) (lf 828759099802173576) (lf 828759099802173576)) (lf 16711868569) (lf 3227907) (lf 114361222430790)))) (node (node (node (node (lf 1204363) (lf 78074452492296) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 999895885037682736) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832853147) (lf 3408153)) (node (node (lf 927837191354310794) (lf 8190993956846249820172) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564823) (lf 130855843250256) (lf 1564823) (lf 1564823)) (lf 16443613413) (lf 15436177510)) (node (node (lf 51131384569883) (lf 8117261024846317568014) (lf 51131384569883) (lf 51131384569883)) (lf 141300197744817) (lf 7315529777) (lf 136354743648356)) (node (node (lf 10699552943005363372067) (lf 8781442893991406600212) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 123159329751240) (lf 139104127525053) (lf 1153019920293822476))) (node (node (node (lf 11074117765) (lf 84671522357256) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410598) (lf 11006427172) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1135030266232520916) (lf 3408183)) (node (node (lf 117108525670547) (lf 846764700271607820) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8117504237917893689392) (lf 16711688377) (lf 16711688377)) (lf 991333) (lf 1008908580441292858)) (node (node (lf 121506840682645) (lf 8117360104038119899150) (lf 121506840682645) (lf 121506840682645)) (lf 15302557896) (lf 8389566549) (lf 6862963506918730334248)) (node (node (lf 8412526037914533249156) (lf 9445804903823055896596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12544308438262509879316) (lf 9445881518900173848766) (lf 12013830180))) (node (node (node (lf 40134926082057) (lf 114358336749576) (lf 40134926082057) (lf 40134926082057)) (node (lf 434227) (lf 9445669804630327558180) (lf 434227) (lf 434227)) (lf 1843297) (lf 3342667)) (node (node (lf 7895918115861830975622) (lf 130851279847436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 1071971067906097222) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 1135024763170685014)) (node (node (lf 52228882882575) (lf 7674539170375017906196) (lf 52228882882575) (lf 52228882882575)) (lf 1646729) (lf 2023655) (lf 8486511190180933402696)) (node (node (lf 2751766537) (lf 792718201510559770) (lf 2751766537) (lf 2751766537)) (lf 1761367) (lf 8658034753) (lf 13959618640))) (node (node (node (lf 1269899) (lf 8117504215927661133832) (lf 1269899) (lf 1269899)) (node (lf 103915996881045) (lf 12617039932) (lf 103915996881045) (lf 103915996881045)) (lf 141302345474209) (lf 3309933)) (node (node (lf 1269787) (lf 9445669791436188024844) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9445804944504986124382) (lf 1564735) (lf 1564735)) (lf 1144045712696787118) (lf 136350717116456)) (node (node (lf 122606218043535) (lf 8117306064141126238228) (lf 122606218043535) (lf 122606218043535)) (lf 5436465167) (lf 16846119099) (lf 1153057303420731400)) (node (node (lf 26941055082509) (lf 90170691469348) (lf 26941055082509) (lf 26941055082509)) (lf 16711852233) (lf 3211529) (lf 990906275217506384))))))
set_option maxRecDepth 524288 in
private def p16991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15415446ab80f61aaa4aec391083211b422a46038c96180a039c209147901c6038801100e516862a585a091770f34023834091670134352409d80fa016411c809c82eb05d4154482d883614f2387c8c10236270a322c28b0c9e1912311c68f0c451c362ff86078d1e181a371c6070d1e17fc36b46e1808e0d0a36bc0290dad1b7e2bc85bc8c4300a43104313862608fa36ec5b3047613fa36dc53509ba12c428145cb8e221c342e5870e8db303dc0cb46d783c22cba342c6850a511b4601e81310152032a339c6730cc5185e3478616878f10fc1eb83c70da11b5605e86198d121862168c26905a11ade2d886b68c53106431446d380a200d403646d186ea1b3e26e84db0a79027e03e809e8d9b0f6422346cb80760d7c1a141a988321acc0d484588d9304fc22046c780f62d02351c4770d451b162dd84588d8716c427f45758aea0b42360c46308691afe24383a28c1f192c30746bd879a110235dc051166119ce34786728d6f11c422c46b588321162359c4190b6211ac22c46af80f61aba2d2c07f01521692358c07d0d5f014404d46ad80fa1aae0a1808c8d5300a4042445d8ac2157422e46a78ac21574229462181061814303868d0d1e18842ff8101000e018a352c02900c51a8e2d8845880df00ec037467f81e20f54062432b86420cac154467184da09ac01245f3865617ca336c04507b20d0232fc16b02de0aa2320c03b0685116e33c867e88af116c1b584568b7b15742de463d80760d7c1a24639858607da308c6110d1a17f231bc293051e0632314c46d0885187e32f83688c0302142fdc39b0c1e192c33445f9810a18242edc0630b8f1a2430045c5882e0574080418f831e0cd22b4c1010acb2c34302454987a203122a3c6550d121852079c0f300d5130e0e5823d051e07c20e7c1cf096112f600f801301e20312127c3070396093c11e44b38a4e14742888af48863006400983e381ee01aa1b8c0f703250c0e2ad82c3169d0b3e18984fc858b0a7414781f68573156c1618568855b156c2b4416182c20a2c3208628853f049445d428584ce0bcc159854f05090a262af85da80430084263869684f30acc0df42778a96168a0e2c267051106a62b785a08313099c1598284830b27f450982091179039e0c2829f0311039608c88b2816f257408e89a080431a840108697016e017c358855b01ca15a415f85e30d5503962a185d70d6d02de02f84030d5a12f435a80b709861aca05bc55b0a8a176c148856880bf156c2a482b90ad100862ad8013004215a42a28547068d008634b82ad04de00842ac855b003e004c146828f057e159416281a908060ffc064805f01ce1b0c36386a30a8202dc06881c50d7609dc36582790ade16f422483e30ce217ec30e80e484f31b0c3638371087e1b24218898e84ef15641818278838b01fc16a85750af61b242e286ca81cf0f7c00f8371076e0a3c14685590d4e03442f186d30a8202dc0e2853501ce1afc2ba8b490dc2171c37140e78a82156407341c580fe0b5435f80e7860209e202fc02103520ffc20182c5057e1a5c156855b09661a9c148828f051a0ab412f855900fe034407386d3038a017c2e880e90db218742b785fb05aa18f435e83010515039e068825f0ab201fc1d38541016e039c30e861f0bf617e433886390cda0f8c13b83bf05ae0b6423182cf0d7d12ce2ac86c30d8e1a8c1d38541016e0344073861d0c3e17ec2fc86710cda0f8c23183be83530afc34b81a907f6132425945db891612c2259c6c10bc61b3a0e2c1c503861b5435484b309ea173c36c4279855a097c0ef81d90c6e09e2203c5fb0c7a0a2a010c01300420fec20183408043156c0108569057e101c1f986c4880f156c0108569057e06a41f686c48353004c1a0405f8dae176c36140218d2e15142a480210d5e1acc1f984c30d5900862a2802107e62d32010c5430d2e1b7c01085d70db500862a286dd0352151c36880210a92004c0df801f0032101c20180c90d4a01bc36680b700be20b2362c6c50bc61b6a353c5e30d4d1a4e072828b0d2618725a7c5430ad12d360098342969704744b84b4984d215742bd853c8507099c141428784ce0a1a2d4ca3b14f2082446842c784c20b1a2d2c41f02150a0613382808a5716a429585a4968f152c2d3853509490b3e13482ce8c9b15342d3433985161a4c326433586720a3c19a4b45851e0a740fa4b43827e0f642204b41828601040464b3f807e2cb259ec13b167701ec01e808c86530ca418f82a8811f01ec10d803f011d0cc614e8330967300f40a4808c8d1701041a146418d16190259bc07b0082023a59ac2bb0582065a599c20f011d18ce341863283f3073c25941f383e60a440fc4b3180fa0272597c35716392cb603d808e8d03182c33ac6810ce92cae01681df00c52ca626a83748c6319e43184b27884214f2592c4d509d12c8e115809696430e3c1d04b1f884a0dd20d7c031035e021603a8084963b0134031409780ee025a58dc2c103e1194634686508c6f0a2c31b86938d2618f258cc1eb00d92c5e0278096962b0e341d04b07862a15bc5834b138c0a2c463468610961f03ac1544b0d8d1a1882585c6230d1e184a0d7c1af0c5f1824344862e96130e3c04e43e3874e0f8a583c55d08a2179c2de4b0587221402581c55f039e0aa218dc39501410aae15582d90635) (ReplayFast.packedGroup 6 0x1102194c05706512ad601e814901152ace09886da9513050c5de40ed81f203b415444538722114a514cb730bf9274e09481690db5003e007860893170e4c0b8809a84b70cb412d437d95020df45388b910a2e2a1a1b4c529099a0da2334c6030cd1251e2d8845686fb0d44540837d008a234c4c58a7e8fab0de4559437d95a6274c1a888d31502216c1be8a7f00522b440fd850d0a42251c304866501060e6c089845f14520f541a38a090faa1f4c5448a8b01e2135406284eb015616245ee4a2994522ad456b80f1065a06625f7c595087d251e1bc8946976b1284108834709ae13a21bec37f06f92b461bc8029176a2b42569cad311a52ea626a8237072a02745d484e895a729fc1a8898b1501251e02685c70c86251a568c04d0bfe194c4a342518d1e0164128498b86f2216c4c58029156701340418a258c0a182432885c7128f0d3425d88b286fb0de41bd837d144a2b4c559894715a22d560b8868689b305c426c42518d0e08dc32f832703d209424e9c5171501262e08988d31412262c08a812313a62d545414bed89aa13fa0dcc041037105fe0bf809a97d7122c29e4be9884610845ee4be7809e0e1404a43698c860da202fc05f081106e605486d10372022a5f2c6af06221aea2bac10f0aea042a5f1c137011908ae1158b170c2a190c2944be1861a043a5efc2171659109e214842717bb126c24f853c97b717f4328852897b311a421f4bd782b21b6a07dc03b0c820d0424d84d717ae2c3a077c0fb01de0aa25a7c09b169e2cc230dc61b0ced2d3e1888b4e963300e40288b1897af10a41ba4bd58bfe181c3594bd3851e061a5e8c47b087d2f3e02b805905512f360238429084e0f841a3417582f205d25e5c0450c670f541a0422d8c6608b2589c3e5076d166e04a8b1301050f6e2cd83db08892f2626a8b1f80fe2c7a5e3c445021e15d61868574974f2e9c29e4b9f89422e7a5e2c1df165d2f0e025806097830d342a38094977f00d40464bbd842e02425ddc1ff01092ee60ae85688d6305c41c986b0976f11fc221468f872a1a3a5dac60701092ece2c08bb1881e10da5d7c55303892eb605281150b892eae1a68227094e13f25d4c28909f92e6e1c38b9a974f02ac1db41bd804606f2370c4a10dc12e961b58b52819b0d342a38b16818f033400a80c697471aa438686a489c700240d7433d8936127c19e882d088a138c1ba4ba183fe2e765ce86d696e304545b84b9f89aa08442744b9d8e1a1aa233fc0450cfd2e6e0ae80949733011c2508b4c972f0b0c0f84b9586be01aa5c9c59509cd2e4610b8b36971f18140444b8d808e12841a34b8580522e125c5c5e50b4514a61c185289713026c02b82a8970f0f541a34b858dc60222591c389164513661c9845889af136426b8b0f87860f4c29e4103882a040a07ac0f5161d2e0e3078082970318140414b7f80760f5457a4b7d8ca6181c0414b7b8a9a168a5bcc03f041e022a1d7c3af0161114e2d8845296ef029408c810096eb035406c802496e72c4404a4b71814a04025b7c58109c12db60208b4c96d7006c0354b1f87222c7a5b4c227012d2d9e1a0855109492d9601981b3017a125c1dc8346837303142a981b9056e0a0a5b1c0f700e12d86020808c96bf0cb40ca4b2380962c8a5aec32d032d2d6e09486da969711cc22a4b338a06115c1a7c4a707be0d3a51ec32d04b11a0e091802f011119ae0228346894704a434143e1893a128c29e43a9884a19aa053c3bb07c2029c1d446dd8b6217ba075c0eb0cf1191e20a80a5020514a6255834c858f14a432382c68db702a408546c5863a28f2359c02901051a8e1ef84568d2301141ec83468d1f08dc598468d882e15a2344c04b01291a1e11b8395013d1a1602580968d0702a4062457b8836107424e853c833f067c145430f8af60c3c168467d84562c5a33dc15d0b8a001c04a467983ce07b415441a9872206a2298c5310db515a601785688cdf0e5436e466b87221a8a32ec3910d89171603c85c48cb704545a5464f80f62cca1a7c33b069d040e03c810286930cec1a4434d86760d32080c079020109ee12f827a812b01dc04a434b86760d2a155c3010555020e03a8082810f01d4043408980ea02222bac2690ae9192e1c886b28c8f193c32346278c96189a30dc64b0c3518fe347863e8c5b1a3c31646598cf619ba0cfc683033d195634886848c9319e4324400f8d12003a321c6890ca918ae346862a8beb1a342fa45298d0e14a2269c67d09a50ea633583a886d319741b4463f8cb60da2315c65906d10a2e321828a8bef18fc145419f8c56067a007c5f7001d17d62fa800e96b304ac0464b17870a01dc58b41cf8abe073a0fcc55f03f1043603f810c821301fc084410f80fe043a088c07f0221026603e8098863701f418d40a180fa028216ac26905a90b4e13482d2821701fc085409180f60242045c07b011516fe2ae85be816309b405844b18abe12c2257c55f095d068e13581a2813701f404d4b0980fa2c22046c07b01190fa62b083e8813b0e5404e4b57871e1ac2010c5c100412ce603d8b388ad301d408a80a50ad202225aac41f16a50f5e02383d709460d1a5a9c47d0d7920b620e882c82c707b40f3816702c60aa25a8c36b08812d3e11782a8969b0f341a34b49872a08dc27e4b4180760f3457ac35f068128f619389a180a6)) (q (ReplayFast.packedGroup 6 0x8cc2398171166a262c02c839301da197c1938ad697132e243054017803a005c0354a29809628a2644c55d09f5321e1c68c36990b11f46364c8386d60e82518c0f1027e0f4451886cc99031aa43868bc298ff044c0444c7d83d62d8a63dc55b0aba17c263cc487074931de08e8bd498eb08d42d984fa832705640c9413384fe04ca639c115010531c624285ee8d9b11f436642f381e211f409f844703260bcc0634c6981e20f446344c6f83c22f6a4a3c26701910f9e238894681bf0f9c06f4c6d828a111a635c1ff1489312660b845c96b331245ac446d88da106432e4c49802200540b2812b18912cd62b0855d08ad09e659a8278850b0a140df427984f2065a634c13f0189319e0788c65827a09fc0634c638ab6102a518cc33018d0c6618c8a30892b13341c1862a878b0f1424a4c61844e13ea62fc5930ce515f61ba857d05a5191e21f83ed0bd9125605586468343068424a4ab587ca114a559c14908891cae0a3808a81a7034c15446d184fe1caa17ac6d10262107c55a82f51565303e00580bc826702a40998c0e8b3b0f3c220859d10590f3e2218447079e20b24e2c12112dd2566119809f0612095a32dc65b12b2048c4e249598cb625620dec01503792d3e1038a4082ff015c0bf44eb86de13aa513c059169d25c6119809e92d725c4093812312d525c6513812112e120a608d8121105105be119816f013114de11b85530e4613541ca84ff01b2095c29b832d0b79301610a8c0498bb139c1b7843e98b7105420889ec986b11941cd4bd782662f5a276c36f09d92e2633a86c08aa70e4c0b8809e8507154c141465f8cbe2e2206cc237072a13545a4868f09fe095412b809f01b20c5415d8b029823054417c40db8ac2036c1544c0d8b2e2fc2604c25504ae0aec0fa46298b3e0514314475180661d425fac11d18192ee620b8bb88fab00a43ea41b983720efa053c33b014d097e105825e8973082c60842e589720b92039c20b00e52b461ab8ad096270e14604476188fe1d82391c39517e9191e2108b12875305a41d442f18232191a060c2f101810bce1798c348e2301041a0436d86da13aa2eac7210e221754391426181a6062a081c11d04ca098408142cf859e13e262cc41918af11b422046d58daa18222d2c1350b490b9e1ae864084bf098412f81270b0e0b9a62ac41d17b9314e1bc835518452f6620c8bd898a3107c09c844481eb04b41648167021103ae07a806b01d601b207ac05500a603d433c8070989f05a4212812d0215313610e8b2c98971044340422b809e08aa1f1c05107c508861108b369893042c1b5809a988f0dec230839a978f11e41d14ab3829202a420f8bc7156531161b185fc984300a436b870d1841310e19d8411070218aa228c4fd09f60c5426e84510b790da61ab8368970f01145c349d3884a274a620c41f025e2d4a2fdcb7b09cd10ce219837b0cea17ea61fc041079a0d0261ec387012930ee01e808a98730e2c1d14b5789060e92584c3570a511406028868e81e701445ab80f3161113ee280836d09f511561f38454986f120c1d14c35856630ce2a7828296e70824520462f96e61aca0d8c62f0361303620a8c0d0aca021a2a4c5990885004e009801f0a912f56014804b17aa018a0dbc2b50aa606dc1434189831204021b1c38508dd0bd617a844483130d8c04a40c18aaa03040c44c318b2e13aa602c59f09d503ce1888c04806f00dc0794bbb80622eea617c59d0a7930b60988b3a8d130e1c34446738d9e2fba11fc059047d10d63398434945328a40304c2b81c2064a5e2c02d178912be24584ae961301445844c29806a2cb25edc04d06ae2f6c5974c278c0e2fe2612c1410426022a140c2b50501303608e810086970e141a54bab89aa2fbc36f837488df013c58886511756025a1cfc46f073d2bd601a8af486971944588804f069602541ef8c0c984701341a64c21840a0212195c09b032e015c02c832a970712041d24677886a2e0c33b4c1f8b2e13ba60ec2a303ed306e33d86048ccf046c33d43bf80820d1a1d3c3a7077d17ee333839a866717ec04142bd857a0cca1cfc38b073d1d5e01181be8eab0e141a5475386fe0e6a3a7c00903551a260ae86888e9b081c044472b8296031a0a6c14d01151ca61f08047068d13161058c1a85cb13143a784b70e990b860258a2900c50b7613382e505ba1d54170872885bb0b9416f82dd0e5d0b9613482670eae1d4c172872a9837081c5224c1986fe025a3b0c1450b32111a33dcb0d16220e1c33d475183ba09cc0d940d781ae0092264c36f09cd131626384bb0ec112e625c84c509921d4260bc36f06d630562af855d09f1304e02580629823046c0434c0f8086030a2e2cb0b0b89037e00a801101bd0e761c6839c96e7012c5b98604981b056422a468182462fe4340843298170cb407b81989813013c1a64c0780d601b40e58b1a980b01ac03681cb01dd300e01a8bde98030e3c1cf4bff829a084c0484bfd8646095a1a5c04f06952fee212816908a92dde20a8b7697f300bc091808297ef01341a546bb80d601b406986788ae70e5435d45718ae215cc1ba4bf5847605bc04f4bf389aa13aa5f8c56f0b791b0620886c097df10645f0c39106e92ef6018820901090da619d8368960b16c4582464f88f62fba01fc03f0c9d1b6e5f086da95af05c40cb4ad386de) (ReplayFast.packedGroup 6 0x24427284448c8f08dc51e448d807619041a08551091a1292311cc8f09cd03ee03f80fa8bf30f6462b459188d6106422985b107ca317c323457d86b62c5229bc4770db914a6210842306de0e442d88bf309d213e42c88bea896b0874248c59717e5113e08e86b2889b0b4c2bf857c875f00a404441d183a21244258410591da22b408c88b681ab16ac38e40bf81aa041405f83ae87db113c2268374867316545f94301823a020a155c11b04060222135c3910d6d09761c783a284a7012c61e41f58a2e003a0f7c13f01e2031a080c623020107060ef8c12818f0f4406341bf884a09a41368c9a83770e4436141a78b3e31b205ac2030fa1019e26a8bee804f04ac5df400f8fce009c0f7800f096a019c0d2876b00960dfc1ac8c9503be17f45888097044e02d45d181f5169902d625a8b910375019e3df806585320a340e081bf042207da007c027001e019c3df400f86be07bc03b80270f7209ac13684b500ca094c34c80250092099c382869b006203dc5a08b7f0dca09740d387e30f522fe405a800e84bb099c3828703042a14a2032cb910682317429b87650f72090429d829904ba09a413386990e121c1403284b10f1e1b9438b82af095a148425b879f0e320cb41f6870b0e260c0415580d1067114de5b187b8896b14943e8425386a61f5a0f7c25303de1e92033c53b053212845c686e1037e019c1ff84b10d1a1a8434f84b50d3907be01387e700d20a6414681f70a6e07bc135826d00fa00940248069037e312c3b5802906b217e229bc1ef00d2075c0df8c4b0a6e2b443b481dd0edd14de61987f0837f09ac13384a1037d07be0f7853718221efa29bc1ef04d601a414c828d04ce1e1c2508c2e83df01a40dd828d053206940f787b9189a2cf43e8876b03b6099c37b852998aa1f4a129c7a5004e1f9c3dc82530a6e1fb2129c253172214a43c780370ece14ec14c84b10d762c243cd452983f6094c135826d00fa009402480370a760a6401880850c12171c2588b090e760d4c294473b992a1dca294c031010a18242e386050ca22f14294877c84a72e4401b825303f608443c3876915a21f0a129c7b9038214dc28687cc804f1cec3d280270fce011c01d87a10e9d07d614c828d03ea094c3dc47a1844e1ee414c828d03ea14943e88253842a0c8c129474f86fe011c01d876b0f7e012c04b86150b8e3252013c0410376011c3df8c930e7601140138b4d010a183430486310b8e32643d087a704e61d3a64dc16902211d3e0ef874f192932660138b4d010a18242e38c93192f012c64ac35916551cee39d8c9380761daa648c26904da05940968108991f165c10f473b808206ec023873b0022312c34787ed8a1a1fb2625c7d103fe1efa39dc73b15a214943f847f988c2312a39dc0110d1e2b4428687f880d301f439d406584d609b40348065004931761a9878e98ab09cc3d44c338ee6076c3e14c2f83ee06fa608c04104360702338c07b008219c25f0c3d50e212f6e59b8b6116fe2e9e109815296df13545f04039842200e20e0c26b04ce12840e0403983d600e25a6c2070fa506ee14c8297051a0a6c0dd4b19894a0d1a584c237072a135427e4333805e0cca39dc0510d191cde39d82df0e6d282610e808a887f125c5b7843e89c3082c27049e5815e0f824e1c50d141925861a88bca924b12845c3472b807a1caa0f4c0af03d1210e0238b4c8fdf00dc427464f879a11ec2ca864f18ba1e2e20d8c548ebf0f34327474d809a2c221c1c079082a0da6026838306d1153e016854e8d7700b40ef8bda8a9f0824280c0850c12171c5e2424d8a9e071201bc03706be2c6201bc037049a14043f743e380760d7c1f1424d806e1f6412680370abe12ac1a9835f0e2d0936126838f06ba0e82126c7e1006f014403e868d00a2093401b8501142900de028807d006e1a3601d867082eb046c186403782ea01441af8036861b00c43a6417580a205d4126c16f01d700ec1af80ea82eb0c3459b821316c201441af8b410da6054c0f681e7049a05d404c430d81e60c3446a830d00a2140446b84ab06a61e2c598839300760d7c5a0806d00d60d0446181f907fa210c3af430d8d1a07ec028878b013200ec1af8b410d7601b41a18179061a0c240db8c1114111a3628688c100a21e2c04c815916620e4c01d896f14560d7c35d81790d1a270a3c5c051045e08cc077c03b06be03ba079c03b06ba03ca077c0ef00d506c6090827303620222395c2130e5505fe1c9817e83771e2c3c482a8807300e40dd484388c22312419c11513c906460b28190905303dc2428b5c8b1f158420440b7816e046c093896085070a0c61984ee85a30444085812d05a10ede2c78c2e80e701cc1db43c9924a249a062c3c901560312262c8291086045441941bd83ca06f21dbc4c5150d07a61e083b683cb07a40f282a8969f2d3c5404a099412081c4fe469390b6081c429468589060d841d240958562012c342809503861a4a1edc3db088a162c5d34c57883204fc62b4925824e2492630c323033127162c286c08d27033c18286928cbb162429e417d82fa19724a3c4a718c10c2e18584fe8b9b2714540446f870a0e4423742318462173238dc26d128d06ee133826b037517461b0839e8b9b08d415445ab8b56172c2e685d10e3506460968190991b049c08d89ea991710ac1ba4ad78aa6))) (q (q (ReplayFast.packedGroup 6 0x171c0d68c528fe327f43f187ed173e284a3f6c50d14291f9e0268b110ca230644a38c528b2316c42f5437386e61642107c20f046e0e5412a47e38a4a281a334c64f14f90ad63348c4684cb098c13285f4850f155415a82868faf186460747d596ce19023e9c15d070e04742cd45778dbe15dc2de476b86aa1daa0c3c02f022a0222050c18701410e761ad839c80c700a40314751839613f232cc659158e143c57d46598a321414564458f8ab6163a2a1c56f0a862e2a276c293183906c601981b0807300e432c447f828a11fa032c215186100e601c806481d3150c074435d86ba13b2066c385019906c610381b08cb3011c5da40fb86be03ea31dc1fd0ea10e9e0ae89c086170e9c32c863a860f0c1c18547cd860e08f2198c29106611ede2db85ea8e7315540e241ab801606aa39bc34b170119e61c9807d08d7108c235448784da19e2171c73705b20b8c39c430d82420c3212ec48704b91e2e1bd8c348f07148453e4761871a17ae2ce828909f110f614e84b1059d0b0629d834281a70b04069432f92d60cbc454812511850cbe4b588be81d317ac07442ef887a1932159c2b305de0cba037c35f00dd1a0e55c8119132902865e780a08b3b13e40e984fe8a931284274420184021a0c46e42018d060802276c03b068113164d086c2888f1584631441d89aa0e5460a882d01b5034e0e580d28783086427743778d222d0c1eb857a83eb10742b88444822b07d408a8377078202cc2628447138213b429bc59f079a3212276c8470a2e212a23fc47f0a910f3e192853687832d04223437783ea04544e0812309da1a1442441f583ea04541bb89d6876f0f3c2ce83c1076d0dde1bb84ed822a27040898ba5186d120e3c584ec86ef048c08a81f513d627041bb891f071f0e3c61b4377822a048c0fa89eb06ee278c01781e1090627cc4f487a906ae27d41c684d500c5120e61089e886ef048c0fa811513d6020405980b7138200bc089832309060d6c61b8199032a30041bb80e102b227a448f83571451111e091811513b107d608a81f5024627620fac113024204544e081f508fa0f3422385170a4206cc54341f5822a2704017811306b22d4c1e68419083610743b08c8503ea167c1e687830a2e27dc4fc837b08ca18023c1c7830a3608243db8729139d1e0e2cf89da8ce30b04161840a8a772fa45b7452f86be01ae239806a8867118420884328a03079412c41018d12057420b80a50202184a247cc6f141510ee1ad86e08747036c20e841b17ba2db21d0c4d518090e7e0188500857f2cdc5d38b60837b123c258416d871a05b412e4063809a311403140ad815a06f212acb3100ae09544ac81e481d30afc15640d38622034a06ec0d101d1035e06e80d685370cb429b4297899a0e2430f426d8f4e1a143dc418b82ca1a1a088c7b90f861e9a046c35b1641016e0fa805b0f220d6c0fa805b0f220e94241878280b70a5c14d826904da010433887dd172218cc01f8b37011a084c297805b0876120c1ad839f02a60e84641838f0316044202dc29905360e941d1835d071e016a297c53b0a5e2c623e1c4830f7f0d6c1d247a9805231ba3a3c26904ce0c9417e474384d2099c3a182df0e8d1e9e0fa87dc8f4b07ac29c474b82822d82396c86f102a048c418406d80aa01b232dca1f0e9628722d4c4c70e59039632d88c301ca22a2100c5a90402232a341c6830b511e861e684468ee70a94513409b902a077c466405980b2026a3a5c46114350c265408125023e257a14fc125113104161848186816f0a7c08280b7024620ca082c29f02091cbe3878a808abb156c2ae85ec8d8312ec3a541d583aa12c214fc6c1053e229c08f88b0853f045c14f46c1824202da346c029190108be10585870e5d026602c822f0131073602c809881bf073406f45a182461cea29cc0f706be01c2235c4dd06e90c762c186c083cf106403d81490d220f643468441156611ac2b885a0839305742b241b38b2a2a2a0d6c4bb165d05b626a809d046e2c24144809f09fe2c1c27340df8392009206dc07d072a2ca2035c0f716c607b40f3806b02e605b406d8c630cf101ae5b180f7166a065c362831d00d6037c33c40038366000c0d644938a7214d421541a3834614e429a84931915122e5a28258839f122c0e74147828e1dca3cfc15d05c11e6e0148b7d16251e3e5d68b0b0d111e1e1ad839e8efb0d2c1b7836285030a04382423b84760c6a3b9c21d18751dbe180811d18351dae01681db1639019602380648ed30e341d142f387a20bca0dcc1310371029e20880a68db702a436d41e9883607a2079c06901e511b60b9846c8ecf0e4462446cd827e1b323b2c00f100518861c88b3280f301e431045778aee0dd23a7c35b11750e76240839c82f710940bd826a8e770d543ea471d808a03c41ea84a2819b013c2d8839109fe13e411384a7019911d623a8c388cbf0e5404e87230cbd125619d84948e170cb46384161805a076c03140e3860a0ac40e180e302c10ca6347809d0651129629c84a48e13086c2744633808a18ca36ec35b187d1b0e01d8b948d6f00545b54683840a31aa2e7c1230d06160c5c445c9860e0c440cb45c38b92173c2e1875c8c670d6c31946a182ba2ddc5858be68d3f018c04a8bc2826b107c09a84408acb00bc5b8856518e51a7609b8b608d3716545db468d877e) (ReplayFast.packedGroup 6 0xa2438b84b70e32156c15680eb17ba16cc38542319036006c007835f00d62aac3f484610fa603ac30089db01ea01ca0fcc35f16c607b440d805300aa00ec55283410c821f9424383c3051208c45ee80dd8b7213ea068c50d10ce14343f580850eda0d4c28b800f06be00ec40d80f716c601ac02986e503f21c5c2ab84ad154e2f2c1a083b907860a1c1f487050e260abc06880dd0c3a101c17f80eb101e1fe43d645ad8b5a018a229c45312a916b6042876d0a2e003c28685ad0c4620cc40f8ad716121a1c04e80db0962059424946238a2e1db4042800f006e0d7c01d806b126a2f2c1a083b912221fe449b45ad90ce003c01b835f0076255403583411796255c1dc87f912310cce0328a84810b1db429280630c462164292850d06be00ec07b83330d460d0432083c3010a07ec1038a710a42124453e408586f20d4c2928517001e00c404286010c0a148422f8b110ca229f42238b1716262f7411384a70b5a13ea351c5250d4d0cce01d835f009e0de41a985250a2e003c0188ac90fea2b345e583410c82267c1dc83c302462fe419987f917ba166c302852108be2b2c0ac865114fa1d542d786a28c471db41a985250a2e003c018850d022e1fc439686070cc6148453e87a310de1dc443a8821188e135406d887117d2188c29447a387c60d7c49f89450c82311c26a854712811db628b87a30a2e003c2908b410eda193c43448338a2e21920d9c5210365206e07b86c28e5b2eec041881b07c61cb443780f107aa011418084a31081206e410893f16fe2fe448947f192860f8c43947ef97ba2e1a385c5890e151df61c8877c8fdb2c44328883317cd1f9e0888ad68aeb00542ba47e39396274c4c147bb828a0eda075c11101d51ede10a8bfc8f472d044324715890a1c52269c003035e09c40cd819d09a50d3e1f1881a812f0e440278b110ca2025c5f3822702b213f41a7895c8ed73104031475382b22d6a39cc127138918de26a81ba8b8b013c5888651012e17145f345598c6e239a244c59f17e5067e244819e822f0d4c08b43c98c62000a0d5cb5900c505064c289831792260208bc063022e04ae0958b60827726cc4de8c47075226da08bc0630d8e018c28b81ab022e1d4c5214117822e06ac09d8c03154904ee0d283c9022e2d840a0813b0a4a1eea1e4c11700ba06ac09d87390a4a266208bc517008206ac08b8bdf1549045e0d589d90356010409d898f14ee218455280a50f722a0c08b83c9011e290a1e4c1db0ed607f43db41ab827606ac15f81ab0fc60f2428b89da8793145c2ac803f0082309409d8a8713220f2452245598a2e2cdc0fd803f008230945438b610226010409d8991148a219405282730ab2077c3d147e3972206ae29281ab0d4f145c53c41ab811e06aa2afcb3706be14e40da868a835714944e881ab0d4e149409d855f00c628ec02087b90f770f24538455f9476018c02087b914e209cc08c80a5008221640ef8bc50bfe2cdc0fd855e835708840314033806604940fe8273035607f41398b648f73050450447b784e61e8e2af85fe8f0b218c21a886884431d2c11046a78a4a1a9a3a9c08f15491916286899e89a71914269457f809e15fa39cc9b3180620e2353c13b131118de21a8a7c8b2317e42c2c2f30c6e28c22acca45178a219209dcb3b0276018a2a8cc4714cd151e1c8859088d70e442354453806e2222150c4d51725060e15382a103062cd2135c0cd06de114c2a3826a830b08dc0c243498aae15641a4454787be05645fb854717cd14f61c88c170d4d11be1c8857108dd13de10b8ba888df0e4460a8b2706e9018e50580630a2e284a031c4f706be2d0403187e3117a1fb401b803b09aa2f2c1a08641077215441e1849b0a7a0d4c4b48a0f17f2048c302846f0b0914f63dc87a3124e243429e87f91252196e1c887b68c4308542c68bf28c070e441bc80850c02181422f877c8b8b0564113862084570d7c370406380c608ac5a0884e8aff17145cd422b941613dc11585170afd0f2613983c88aff2cdc109803517be00fc5438a0517b630b44b9827306a60f261af8af50e721c12115ca0b166e08ac10e857f140d08ae301822b0a4a2882115c22b16c2044c27b84d507922c7c57a83b9141e16165088353086515fe28f8a128793270407783990a4a28644918a1d14e2105408f8353079229f421a865b143e1d4c33d8660886b135406643c98b0a119c21a8752845708ac2868a22845703bc4908a1514160d4c11540ef80c61fbc1e484f7072a2f94028809d0f721eec07742d38afe0b4a301c51f140d157e30b862d16c913de031884e8793281c2898a1486db129c5a440638a2e018a0c2c55f19110536109814c80c71fc40d28a0b114e061403188a70fe21f8c505836d10961354602839f03f6081c19c852115150db63dc87850a42193c4644063914e1fc40d28a0b00c60616463818515a1018e3f8802d0fc6282c1bc83550fda1354301889307922f140ef8ad10bfa018c17081ad0a4207ec32887e707220db41cd8bf709ee112c12b85e9146d0f2639d83c90a4201944954893805a0d544618893178a06b42908c470bfa232446286578b621f9a301c7ed0fe21f8c505804d1612129c62986570c063252453ca1317221f8a425c6bb1429212608b81009067112c5fb47f18a2e1fc2401c5990f4106b633086650ca2)) (q (ReplayFast.packedGroup 6 0x95a15ccad711190abe0fd8ad0855b21bc293888a853f1cec04242878a4a21ba08bc517022d07ae48b812312a5045e010811703d614e40314117822e149453c42318b3e0f020eac42516dd06ce26a84f8835b16dc298411784560082066c6e107f22e32042c517022e03340108b9f0109045e08b852511a1050623985b709b104661ea8c6481a3073c0ea806e819b045c28688de815704b4166810c80e700543ab405d9732008602e8021022e232a02ec11700420174055835300e62f142fe85c70cca0de41cd845f019a1df446d40cd8042017435d8118815701745e285fd00e60de41a985c70cca1fb41cd40738a2e003c01081170156033403988a112062b5c0314073815601cc02e8bc506f20d4c2fe86511846129c010811716122252066c0ab00e601745e2835306f217f43288c23094e171c3328517001e008408b8c470f162374584889d0f02193c45240ab8a2e008408b80ab0a4a23a2055c0ab0a2e003c01081170a4a1484472878d0cd102ae039805d06a60de45e285fd0ca22fdc1ef85c70cca008408b8521188e14940318a7d11ce225c0b883e680e7017435d8021022e228c08b805d0d7600843ce85171212003c03985211202193c485407380e601745e285c70cca145c00786bb00420d4c08b8c4700c62b5c48240738042017435d81170a4a23aa02ec021022e204c02e8073028202ac06884d5085a137c0078021022e14840318b7f06be01ac3ca80cd120d03460558073028203440108353022e14942908558815701cc068805d06a6311c3308063162219445f38b1302b206b41af86cb1052127c25b80aa835b03441a9805d188e19845888be702b2013c5cd803b00e6137c0078021022e0d7c5bf86cb0682126c1dc84330a4a044c3c688b511562c3c2148125021a0b3453841418a1a008408cc11711bd034602e807300420d4c08b80d1023200ec26f800f06be05043c0889f0d320b0208cc03b09be003c08c80370f020d7c5bf86cb0682223c24d83b9161e10cc310829e8233311c331862d00760d7c1a083b9086604640a0c3e300c5046608986cb0936125c01d835f06822dfc26f800f0f02225c4478b0f0c76046444c8063112203dc16684290d6e043a068c021022e1434451834f00c50336075882901a201940b3815480e7145c03940ab96c60ae438c4085822e2372039c1170042237202ec021022e236401081171682204a010c3530a1a0214066802915a21cec0fd8113022200842d0811d00c6017403984df09aa2fcc592854b093606b462380ab07aa011407884bd094611bc4e440ab8282256a039c0cd0042018c39d811d0b4200a404283530a2e06b43f1855080bb261438e89cc8043033439d811102262b440fd80850a1a01cc1438bf3164a01743e5802112fe1484532858917ba02ac33f80628043021406680730a1a0a1c010805d09aa1cec0908a5100ca1484532405d95a207ec592849b17e6152c292873b022201741cc848903f210740d9811b00c631042c8895a8043149439d811102262b440fd805d03e61f0452483cd067207e453e8979004219b4348833d09360dac1188b50850f1cec08881130f9e298c1e681f9130a19b4348849f093620b4220823187e20f6a0fcc73b0ed60452039c0cd0e76044c56880850a2e14845308a6f08f6200c03941b386fa19b44bd40cd810a214c0fc81b302220214286835306be00ec14381fb019a2f2c1a0864107720f4c1e1849b04622fcc0318b63039e1c5c25b87190ab6197418140cd83f2143404280cd03650a1e0d9803700760d7c0fc8111010a14341a9811706f214840668bcb06820ee411884d5050e243c4c38065086a25ec4c0812708650a1e1af803b06820ee45e5842d005e048c3fc860108be018c07b8b6300d6206c22387030dd607b453589a1042a05540b38b5c846326143fc8a6900d6018a066c5210a2e00dc1af8353091a29b44978a6f019a299c230871500c507e60428853010a2d0452141b3846206cc04281f9010a0d7c01d828709be13541a08bcb001e190429283b9078625e43e08bdd0ff2196c5254287810a149428b8a4c846302142868525149d06ce04281b303f3149442a41b3810a2d042928a4881a3121460540858a1a0d4c1bc85170a4a0214568873b178a07ec10385ff0bfa171c30386510cca1484611839b094e07e40d9823109aa2c24068828700ca2aa42278c4713ba2c7c556428789aa01741a9811706f20e641be8bcb016e2c7c54284610fda2522118c50d010a06cc1a9851706f2149456881fb040e1cec0898bc50bfe171c332852103f20e6c22f85fd0ca2308c253807506762a1c1188aa5188e10bc31f84cb16922aac49c8657156108c64018ab083670d4c28b83790a4a2b440fd82070e76044c5e285c70cca14840fc839b08be2abc0d9823100c60d4c1bc8bc50b8e19941cd85210bfe181c39d807506762a9c22785a1188e10bc31f84cb00ca26fc57f89d313f508c602e839915aa0df42d08bcb134506ce3d0859f036507e65388a7d14f6124453c40d189aa0ce46028a8a810b018c2d6804f010a1db4018835306f203440fc88611066135411885210f0908c6027835306f2118462387d30c02198c330883f0d26181c588836317f22f9c1b58bd7105d07e628b800f00620d7c01d881b16c601540f681f904620d0432083d30786) (ReplayFast.packedGroup 6 0x15e40a3803d01162fcc39f81310bce17a42f2842b0e820f2c1d882d90e7a0a0c15b840881372a0426a8395066a026c3a084e5010a1d243a1816a8137026c540416b81b613541ca807d182a04242f5853b0dbd02c6047805c81370c6450d405d8c6607d2012c02509ee05b40fa4025813615f4058805d0049054624f84e5038a03ca012c0db004a07cc01080e502a20efc34583ff02a71bf425f86fe82a32cdc1ca84d500422a0424f84e50bd6071418780f381e61c02084c3bf09ce15342b885a281e71bdc16f86f880bb086c02e40b189aa0e5403e8021043a12d460a84e917e617ac04285710b7a1f7429d4025872a01f402885730d5e00d45df8239020e054c358816b034600941da80b081cb078442f409b81a607d421d8151164a087c3e1839509aa3054079843b02a2139c2cb8b2505ee07e417688a9021213e425380e517922044026802b06ae026c59785fd0ca20d341c088da83f307cc0fc835701360d6c39341f9902a148c40e41098b2e0e5403e857109aa036c0848201053a16ec0fc82ce8403135460683ed0ed104265e485bd02f208ec00d810882a30e5426a8c1501e6036c21d81f300fa1d84042823102a2055c197821f17e61c942a185a882a313543b0820109ca15e410c815105aa08b2118c25d08ea1b7a116c39d0dbe14ec133828d066e0bf210cc57917920e742de420197e6165c606853b1792099c134828d02a20cdc17c41f9892612c20e1c1c3040107860f081df148d026e0f0809a83eb008446b40d383f6034c0fa820103f22e4444a4201806e08dc04e8c0883eb2e7c0fa81c3973e2cdc0e141f5807e22820e1c237072a1e5c3cc825481a7034c0e181f483f32cdc45041f583f62cdc44a41c383f62cdc10081fb03862cdc08880db09aa0e5403e802111c61e345928761010a14ec1ce86de838707ec0108b37038507ae0108a40838713541ca807d03f6235c5928c1517e61d8404288cb03fa234c3c4853b1819045e03d853b0d95034e0fd80d300ba2cfc45040d383f60e54069805d186e284a069c1fb0042017454e4085853a0a24167405d89422c92010c517022e0084007806300ba03144928aa480bb07d40f5808500ba0d541bc80d3045a070c1cd845f0d66044c01083d7001e011c1e681f90d7a0d1c3d5857a83eb045c55281eb80422e64010805d010a08b435481fb0a9213545c6800f022e135c286880c81a7003c01080d303d6018c062c13f01e203120f5c1eb00c5031602383d9018a004c23e858f16a207d439441eb8a4a07ac007811700ba254c12d8ac683d708c4069c5250432003c04280d30486018c0f5824502420454543841f08fe14342908b0083d7003c08b805d03d61962069c117010a017401086e1171a2e641fc80630a1a1cec5688ac9022607ec06942198a4a045c02e8085004209244c880630e76045410c8c41158d09265cf8b990276266453881210e750866620800f022e01740f5c25b12a504ee26a82190a91045e28b828703d609040428245024e048c089813b00c6045c010839904861b845c6837d07f2100463042438a1a26ea0f5c085048a048c09d85250c8904ee28b805d06aa0214031802103d608b414f86a9024e090c09d826b173e0922135c11914e104ee042805d06aa0de40f5822d03860e6c2338c4700520c045fc8063085a00841358b9f0276258a135c08500ba0d541bc822d03860e6c22f86a90486266c1358a7c83d707ac143c08500c600844928245024e092608c8a86848b0a7c02e41eb848a01740428063085a00845cf829f03d6048c08e868702ca258a122c05d010a1684010808500ba091426a82af0a910916292899c80bb0d4c08b805d0a1a219a02ec51700b90466078811880bb008402e8b9f05fd017608b88590a3e017401081170a4a2e64439405d822e017442c81170a26219a02ec34f048a0172118c92500410176042811704920b34118805d050e311c156802f0c06149443842ad822e149441842498462045c01083c1055908c61188245822e00845c384a107a508c63318607022e02141188bf910c108c608b82450041017628b8117004201745cc8864842311ec401405d80ba044408b82310cc608444138887188e0ae4031421180ba00845cf8249004201741088549171a0de41cd845f0222045c233806307b60cb463d803887b71dfc26b4231822e181c4328021173e08c4124c50d08a508c60108b9f094202145fc8117170e143441e405d8a2e045c1e9805d022e0a1c08b83d3010a0924118860b0cea045c01084a1171a0ee4292882114e2049c1ed850d10e90f6e26a80db1766139a118c5170492181c3318021022e0f04156823107a50f061bc839b022e008423383c107a7149443943c184320f02156c2ad0432221a1e0c4a109de165c4344231894208c2156c887055a128460f4245848a20ea124c249069f045c28f8858867b021c166c2cd10b1092608b824910c90a2e24e81a08493045c0428021048a2fe45cc8860848b12845c3882e8487092412288b30c222c5a116c085009a0d541bc8a24838702143548029009a0d5403a8379067619843328b110ca209942e38b1717ce0d2435280610486070c067830505620a2c286822c85ff045c43242cd8406216a12dc80b010a00842868ad115f607ec12840d38a1a148457e880d065a096c0ca819901a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f426a805d0542139c2bb8439062a0d1c008831a80d300940488591004224cc01088d700422d3c034409180fa08dc1ca8b09013a1c8c5f6828905422eaa013c57f0cf600045c74025804a023c0134085823e22e2013c02703e900960058021004e00940fa89330fba1f841d14025804e009434e802118822302012c02109aa2d040f980e5004a1a5c5f7402580422d0407281f30126009407386ed074e026a012c02115362d04013847d0042009404280a701221e842728b6c814f0084467881911722f143088688810b044c0a188191172040445740699536275c5dc898c8067125c1504027804e2d040054027804e008450d800b0042009c5cc8a47010a17fc3038b99148e21b423e8025079a31044cb81a7022a2a0410383ae804f00cc01088510066009c0ff81a50016076c0f986f5009a00841e6806906ae1a942ff8607075e17342cf8c51022a25ba034c3cd0cda19ac1a8849709ca1a942ff86070c5a0ebc001811304de1e8420280c68067002c01080330eee1dec3278523110900ce026802703fe00c40d2800b004211f40f98025079a31040d38a8100660d440b085ff0c0e0ebc155812112bd00ce0108a81079a076c01881a5067e127c0e283570dae1d142ff82730c0e0aac4af40278042217c013800b00422e6450040278052002c010847d079a2e3462081a7138e2a0436b870d0555009623e83d10d9a07bc07886c90b1e162c133841b0fdd002e0848021004a013c088800b006601a4492802700d6029c018804f0042258405487d313ad02a644089ed03be31da053c857138e2964050c0290fa502160108bc510d9009e4928b870222021c09484d50042258401386050bfa0214054804510ae1f2401486a91786109c04181fb01c2043c0938bf301860bac540409b804228aa035cb8709aa0e4460a85eb0b6e0f145ee406996fe002e0198021004a002c04d8b9f00d202840538bf90c0a02c41c8806a81631354010836306ae217a053c97d106e257c0ef835718ed0286034800b004a00cc04d8b9f17920284035cbf90c12171c010806b010a2fe430780a70c0a01dc621802f070a013c091859b02be10445888b17060a18242e3833b04ca008442b87c706ae2cbc3cd87ed03c6076425486770d0217dc29f856d0ca901ae0108881178a2962034c00b004a00cc04d8b9f01020444027838509aa0084043806900d600bc0918bf90b3618140ac8b11162e089c3db8a8102aa1a540588a9b17f2182c33a802f070a013c091859b02b2008435089c5105227c2058c4d50ece18dc29d846b0bf618f2035c04f004225f44af803106021f4c30289ab07220d8c1a8806a80d3002c01280330136021c01080a117f218145888b17044e1edc540860b0cea182430c802f070a013c091859b02b22f2401d8a9b138a02c4139806906a219041a084970772303c0d8406980160094019809b010e2fe43028b11162e089c3db8b9f00d102c65cf80211052297a050c0211319021e0108a0c806700840198b9111ad01a61af828116c5009e588836317ce0dac3a9402589be009401080b1150201a45cf8027010e008449680bb1049021e03484df004a00840588a81024e044426a80d901b607ec20780870c1619d402e84e70b0210dc1dc834700221a3a042cbc510bd01761ca823717da135460a80db161201f429d805d010a073c14486df05460a4432380a0804f009c034c02101622a0426f8025001601a44cb8b7f124a21b452380bb840e0e7a034c00b004224f406d840f09be00940588a81024e2fe4304860b0b8e19d4034886d178a291c2508b8d077210dc2c084c880d3002c0108069127902c608880210066085406c89328137008453a40338042002c53a4027804200dc499400b80422a64005807b01a6026c0278021004e051c5bf8be107aa2e1c1a881b9148200cc30a85c71656217a019c0210fba1f8442f89d70a761a2454d402780160104069809b0482008401380e503d631345408021131a217c01985ff1789009e01080b1004e2832058c0210fc21f7408b81308017026c0fa80d309e2013c1c2807709be008419d80b1173a217c3ed87e10fbe1f74520803b06be1b2c5bf81dd00622eec1a084970936263430686050c120ee40d78b0f024618c45888619001615ac2cd8b17017608a4067800304e209d40d7819d0336134c2fb862b08261952069c08f01a504c6010898d13ae1a8454d40d383ea249411580d28213008454c406980760d7c3658341078601a204dc1090262137c04d80248263008401d835f0d960d041e1893300d313541ca80db00d230542f5857917d2109c215410989be009426a8021124a08ac250813b0a92139c54081fb0b0204244d4887f02422e12084c02115022e341dc8241024e2e7419e88250c16036c33a8bb081a700844c6885f15321b8c5fc409b8042026c01080b183fe290204dcb9d10bd022e09d8b7b171900ce30b862d006500960128939011601ec26a802501360e341ba89210e9611d435f81090ec2021436f409b804224ca045c0251129017603f842706e90096012808d00422a72012c0d3004a01740b681c3042e07d202ec63300ba051c06d8b3d016213541ca802115022dfc0f980e5170e026c33785eb061e022c272813109ca051c1ca84d50bd60c3c0108a810e021bec16d86f882630acc079408b8b62) (ReplayFast.packedGroup 6 0x1ba412386e6810b0b1427685e5058618e458181cb09f5019e0638019171a019c03e839501b615c421c808a80cf00645cc801900ce031c5cf808b027614d42b7833109620352033c085018e0064080807d0cf2019c045410180322e6400c80850722031c5cf84d5011614d42b7843d00c903ce14a82a503ed021600c808f00322e6400c8b9f01de030400580c70d962e341dc8303124a0b1406b80cd17e202142928ae081df030400c8b8d0dc20ffc03440dd801e1fda06cc1711695035e55b88e101ba2ae206ac7cd09f5034e1d980b0818f135406084e68187065c0cc810702a903062508018816f2e7c00c40b181ae0fa2054c30700c902462c682cb05f501e62eb8078810b172c2d580d50bc21c82029c2c50576014a024c049150101fe03f80b680f317742f1875c80df01bc3b185df0eb501be2ec85d70ba61d62035c2e30e621cd416d873280d3054c26384c10e3d01962ce823d09fd00ce0198a8080a713b402981f680c70c5418884fe80a72c0c3a84049809223dc09288ae8093049c09089a88067323404288f6806316c423b85f0804f170c2ea40198066002c51f80190016217400580270062012403d8067005a014c03181df06b214940618abb13be1e7c49d40638016009c03d803100ce014c0168049083e04dc0ef852506b22aec49d8c1300c6171c34d86650f1629f2029c00b004e00c426f800f0fb20e8a024ca8900c500c60058a3f004e00c402087b900c500c6018800b00322172018c02709be003c018804900161494539404989aa01ec1c8837508d6085c60a8052806300c40058a8f1262042454840318016006442e8069004e036c0328bc905a6002c27b80b1003207cc53980ef03b62cf42a98b3713161be41138151009200c4125868b0c6a0d442e3816080d3009c27b852514e1019600c800b10ba009c00c800b00ca036c53f84f7072a29cc0ed82d300f607cc0318b3d16c22cdc37c815100620efc37d83ad018210ac2b880f280cb06ac013405d82e616ec22b4053815213a413b84ea804f009c019c00b151900c616c82db0dee09343804027801600c401387c509be003c290864f14a900c600c806b018e0d64013800b00ba00c401981fb06720342018c37b005a0e8402986a90c02182423285c700c602440ef80311826125c150894e80bb009c00c800b00ba07cc0ef869700ce149455d405d805a009c26f800f00160e8402986a90c12171c02e81df182624c202ec07d00ce0172019c1df006200cc068403189c62e8a013c027001628fa013c02700162a3a013c06f018e00640328069072a01f426f800f001600c423380630a4a0e5403e84d50fe62aec53e8375004e087c29440318062149426f800f001613543f98abb06ea14ec5e4840f170e277c34186770b02139a037c0c700320194034806f001611841bd803106b2034c300406f80161494435406980d60d640ef84df001e03640fd8069174501ae005885c80d3012434740658a4a006400584d500d2045c00c800b00d20404087800b023e0d640ef8065127631dc4ef406583be0d6400584df001e01bc4a6891b00d6047420a807902b214844a7806500c501be0ef835900de2f5208fc00b09be003c43d884510d6105403588350aca018c0ac80650a4221f2032c47309aa0cb403281550329043e00584d5021e045e43c894b022e2ae2087c00b0822043c4b08359106a21140e48822821f00c462386630cca181c2e38301107e070448d4101801613540878101163e2aea080c00b020213545e4887b129a077c1ac8bd50a42049c1998ae6821f002c087886b1276042455c410f8016043c26a88791296045e02581df06b22e8c290820715ca0194567410980960422087c00b021e0d6442e410f8016311c33285c710ba325c4984069913623c440b804b06fe325408485fd00d223cc5888b690c6d042664a8359056900660058a8d00160064292803714e5001e003859a8033002c546801900c5040603f81d515c502c651f8a7f03fa29ca034c52111e9014e51f806911a9006602980191806002c0688a8c80a7006407b8c03090a02c407b835f017614e4361805500a607c41f4867081a314943c1406f823a275200ccb41003101a61038a7e8033002c546800b151e137c007806900761354080839101ee0d7c36584730682126c0688447161e0b042db80190a06130c0374101801601a401d80c706be2dfc1a083b90a4a037655d87f91329034e0ff8a72818f002c46a406984da002c03440b782aa02dc34a40698fb201a2061c37b06fe253205dc03b06be0f0c1a040b188ee0e4426a81bb0b6206cc0e985c9047902a626a83910a520dd2053c15d16ed01a601d835f0a721b2c0758341039e126c0348b0e812f07142aa849f0c79021e139830d03621f5c3044069846a0372013c597079d009606f81f080170094013800b1512021a013c025173e009426a8027180a002a013c00b010e310400580271382008454080271172271c1038031004a13540348b55123a025c3028089022a17e44af40278016009c053811100d5029e26a802717de008454088d70236029c0a78694814f2fbc03e80211502046c5a7809b0112181404b8932813700c4017897c812f0e1404b402780422a04034870f11ae00940888021169e009c02e8932804f00840138a2a80bb08dc1ca8bed01b6)) (q (ReplayFast.packedGroup 6 0x1a14509423b800e051a007c1690222003a050c04b0141081610280b683cf0e440f3423984561aa20e2cb39023502165d781c50aaa0efa018c07b006101762b0805c8077324401d40678842021200fc29100cd005600f801482db05b40054235840a0762055c4290155003e212800f189d00ce1d381b280430084019404980420122072c02101c9026e010809a8463008462d422f80421cba116c021061108ae0108b72845300843d9422780421eba111c0210ee9087e01087b484330084402421780422a0210ac02111f9083601088fa840f00843ff420380421fea100c0210fed07fe0108a2e83fb008440341f9804220620fbc021118107d601088b883e3008440441eb804220020f1c0210f790786010888283bb008452d41db80422b720ecc021153907560108af083a7008457b41d1804228b20e7c021135907360108abe8397008447b41c980422baa0e1c0210ff907060108ae8836f008447c41b3804228aa0d8c021110106b6010898c835700844d541a7804226ba0d1c021135106860108836833b0084457419b804226c20ccc02112dd0656010899683230084579418d80422bb20b9c02115f105be01087e082d700844af41678042275a0b0c02113dd057e01089c682af00843d84153804227aa0a8c021108d053e01089e6828f008442f414580422a620a1c021151905060108a0c82770084499413980422a7a09bc0210fbd04ce0108ade8263008456d4129804221da093c02114a5049601088ee823f008456c411b804221fa08bc0211109043e0108850821b00843bc410980422962083c021148d03de0108a5e81eb008442b40f38042290206fc02114ad037601088ce81af008452e40c18042238a05fc0210f2502de01088d680a300dc0284091842a0c8c1af86cb01762d8c07581b7012102d622c84570842108c02e40af883e04dc5f185750885021e0a28c588043021c01083990016145c54940ad862e30aa043c0210a1a2a52032c3a704a5018e1ec813480bb011c39483e107d60d0a029c54b0cd50066031801880770c8c0b28191013203b40b7801b01e900c62b882ef002f2d1c1df400f815602bc1f0820d084a02fc0568c4e800712640014007801e002c00385c10181003e0078107000e149c54e800f800e146c53a851d000f00c40848031000e137c007801706be00ec1a1849b068211dc07b8447161e16bc2c485ed0bde159c19084c4800f001c0798030800f00c406e851f0061000608e8bf50002001a018c031002e014c5508477006a2cb4047807b01ee1b2c1af85390d6e139406f8b970be607c2029c0310abe0882018ca7500a600c4005850f11f9014e0188017010e044c029862908322a0434d805c80a7021c018801700ca2bbc091811d00a50196032811308ee165c192855d0e8e17bc2d780ba810f2a840438031002e11dc2cb83250aba17bc2d787dd0175021e018801716fe2a0400586b1007608ac365835f092e0d041dc80b50136080c0448605162202dc33e892d010e245205bc09b134a021c52940b58136297404389ae815310fc1a340658066274c024405d82360484029c9f113a626c2018c03100a600c454f85091539014e5628505158500c600b84730d620e4429e803115421f742d88a9908da0dcc0324031802e11cc29e83910d622a842d88053064a00c42b187dd015201942a3805d07e61902058c3850b8902a61b780b70d9d014e00b8aa1075202c4059842d02aa088c540842d002e02a457b88ff0a56014a054c223150210b4239853d07221ac42d880a909ba136c01d835f06822c3c3268791016a0b72054c0650152018c1b840b196fe263200bc0d501ae023c058801714f902c629280d701622a8206bc0d501ae29f4292810c81af0d7c1f180f7090a111c01d835f06820ee45bf8b41021e008429280d6821f2dfc5a0800b072e043c3e88ab7157e24f44cb8ac101f61a844f0410f8a1e002c1cb8b7f1682254456f8aed15e626bc40386a101f627ba086c00b0a1e2be2084c021152d041e56180211579035606a810194ea03ce0108a728163157c00b405584e60f243124017806a01ec24280f70a720d7c361801700aa2e5c05840ef86ae2fda06dc139083e036a074c6670c0a12e206dc5a50db6098409940b1881a102c1d580b081ab036c06a80dd80422a4a06dc51f01a9036609e867e81ab146454e40c78a5a129205fc1670592031a028c35f0d162bd459b8b61008201ec02886d30d8606d458d8c0701be02fc0e6406d8512073c03640878242021a00ac023002903460688a9a817b02f430d8436819b142c29080cc817702ec5ee86ca81a70fec201871081a3008454840cd80162a7a060c0d10181031e096810c81872a5c0108aa08183142c2918ac4816f11c455a408587ca0212045c391035902161c980d8802b0054069407f88460502033c29900cd01a603b829680cf0a8c3b94053824e08ba00ccb750319002e26f800b01ba006426a80c700ce02dc03f85e9008e1284034839509f208ac49281d100a60a12034c01909421b2c03f84df001603740638067003202dc2f484a101d201a415d84ed058a093c58184fa80ff030436584df001603740638067016e03bc04280f30032135406087090b12165c2ca8b8d0dc224941dc807f019a2c3c20085f1034216c427984f501ae0dd40618157065e) (ReplayFast.packedGroup 6 0x1c004805580022852004c05b00aa1aec003805f00120184035874f141d01ae2828a0480c3018421d8a0280c31d3c4fe405f800e016c5fc86050ca21d34505405b80b6001c427405b80120d840008007008a0d745a0878707720e9422f805b146a142c519405b800e1a042088a1080ab001c505404586c22e0a017c45b09c1008623c87be80330e2c5e3401383be035a004c141000f00643e1800700261814328800880331f0c018401397f21f0c017808303320452003c7c3028e001c0888021001602cc0408093008a085c090801300322d041af881b012e0e5c218816f01761b1407d857102aa113403540458042001c08880b302de0242010c0450a0a00840ec4045804200c6000813880431a141ad802080470004433402190ca31e428a8868802b085c0ec820b016d003e4e181fe80131d340a140038012176a000c0e7190e002c0ec800101ce003c0598015008a085c10580030032051c354860d0c92008c12f86a90c12171c3028b11005204dc010814280471aa430485c70c0a2c4401482070406047c010c38506ae0254597400f802a011410b820b001e0204001802101ce000400c847302aa016c30686050c12192458686190062026c011805f0b0e058c02a40318062005202ac0f5034209cc0528b7705d202e40ac80ac808b039c000801908e6000c00a800f008a0154078813d01b2028c115802300be051c0558bf50646064a02ac045002a08ac00080e7002a01140018023003211cc007805b00be058c20a86050c1e0b5c03b812900aa0cec1c285b10c3e132c05840238032008a02fc01902be05441cf814e80ab182c33a8605161a183c03b811b044604340d08129022e047420a82f116ee0cec1c285830c3e10dc0ad84cf09a20ef41dd82c6808b039c00a8119006300c4022802900be047418086050c12171c014804b034a01dc0d68143014a015202fc0030289015619d83570bea01843cd404581ce000400c81468063039c00080190892000c00a800f0452089c0b5815302a200bc5fc814f0c0a182458885c701c50066003826d0a5d000606880150002085c07480308003006400a80e70232036400d881b045600040d88109073e04c2000c03102ba0e1c073801901b2006c40d8119000600540008023825a046a00cc031002a008c0d6822b0031008e0018015001e039c0098167004606ac0d080a10345008e0738013002a051c3c780d080332ee406840138f4a001a001cb4101ce004c2fc8015079a021c10b820b001e016c306845b17b211f400c81ad02ce02943028b0d162218c462c8113028e012c0c481590c9614540014019842e082c20c800b008e0f5c05481a906ce05640b385690359004e1e680e708fa003c0498055008a03c45a1813f18d21c6c009858f06d60dbc011837700320bca02acb41002a003c02a405b830e1aa40d04055828e03440b3878f035900c60078166802b005400580d4802b002c0738015072202dc02086c7184a00fc5b080310536090200ac0e7002a2cf405b4015802a016c00780e700be01046128b37007e085c0fd806d028a051c07981df01a2059c0d6849902ba01545bb406d81ce010401f800b06be14e440d86410faa07b40368533134231d4120405f80e6072a00ac05b001e039c049847d079a02fc02281ef01e2031409f8c690b0a084400a805e817f039c363819d001e039c36381f5036e11f402d8125168207e41ab802b014a0e1c0ae80bf079a21242bf804305c2085c08984a703be0edc569828b01b901ce0ce81f5036e1a84092400f8016076400781b300e602ae0808c21028501ce073823b001f06cc0738c410e3a002c055839108e605a4212817d08ba03ac00781cf039207840ed802f02460d5c39b400f815610941c880e708e605dc0be816917f60f9422c85b70366310438e80f700520514039800f035a0d445fc86050696050a039c22b02c5003e0a28391084a05a422e81110102011c00781e507c20d1416881ad00920ee4051807317f209bc36a40f781560e44073816908e6109422e817d01d6051a055c0ab06be0d440d980e718821c740a381450052050c0d68c2703ad02ae00581d9036602ac11580e7021612141968c7b01ee051c0b1c143073e03ca07bc11102c5000e0cd80f704e6000a096c11f0a9e037a085c0e70e3a06cc055819f045603440d685cf018502ae08881b301ce310438e800b18fa08bc0ea8219039e07240f08387005e048c317808302b2181c05581d3090a071c0ed40ab824600bc041860b0cea104402384630e721a0410b83b9025a02ac5e6834513ca042a117c1b301ce31f4620871d0286051406881ad028e00bc09180830c16181c33a831d018612140e340e386ae038a083c273020d058e29c81630db1000e0ef800283af17fc3298c1309762c4a0e3c61304a6194c2ff838506ae2cbc0778b1303ae112c36041b381ce04ac05b419f81ce0666620814482fb10940be40e78afa050206dc04b165603ca065c199109206ca04ac0950d19013e342800680870e140278bc080670f442168043034a02cc04982d704fe036c0a580e70066032c37886ef002a1504379830b04f5033e0408033045e166a030c1c7070a19441a48b1104c62c5c5f3806118260c1406782b1033d090e00581d884831454061417782ee1152071cbe7162e2f0c0718c12847b))) (q (q (ReplayFast.packedGroup 6 0x22cc09384990005011e05b86a50e1a08e200cc001007a014c01380430222006201ec001022205941968485013231ec0cb80ed046600f412b8259008e06d41a384010685014e013800e80a3009c0a0404b804e00045ac8140808700044e1818503e100f6000803704660c7c245403384b2095c0f28224804f0234000401d80fa0002006c2bd0191000e1048029177a06bc00186088013213c006838f028d001e3c3800708ea00240b88393003a1f9c02c83130aa5007600e87e7020100760b8847308ae13642118067022201740048027026600740b986b1028e035c5d08215005612ca013c027003b044400e80330fce1ac4021803d02e211dc59a80090726012c1fa832a809707cc19f84af05c9010e01e817108ee2cd41c983f7065500f60b88477166a0e4c195817108ee115c2da8393166a0164076403387261afc019401d803a0fbc0b88477166a0e4c1954033803a00cc0b88477166a1e9c1c983ef065500ce0b88477166a00243588393171a019c0198147007a02d42d78728807b06fc0fe8157038608041c18764806705c423b8067008e2cd41c986b5068e16bc08883e0803b1f9c4c5847702e2115c2da8009047e154a004c00900560072004cb55071e002c00486b10066051a011c64d00a6169a004c02300110076088807f16aa05c42398b3500ce010432f898b044203e400e83e104f100d61c9807d08320f3433983c70a960d1a019c0b702022e740a14031830225c2017c369028500ae000808d00562cf40a0402b801604e40008051172200bc16b808f010a07cc07286f7006200ac0838194805706b4015827318de049a018c00100a2051a017c041189a000404682168003001c3e1800080430e040774019846e0e54347809f0652015c0bc850080030004490400d8002207a004c0c1040a0832003c0010275001604e8237160a06f40dd40018042001400680070002002448280190429003601886dd000b00240028aa30f0e00ca004c0430c6600d40218001000a002459c818c801300342848008801b010c004800d0a0a00040038633042900360218633000a00bc0e68005008600340a983d50e5606e2006c001000a0634025815d023e12ac006402f805e010c1e882f5009600f435580650c2a171c0a48b7917c20d4406d404b8086001400386330096072c5a081f880970f54319800515ea0712021c04300961b7401a405597fe02ba021c04b0086002400080050042145457e404b806600bc02580551682043a02ac03500961124020814d042e1a7406589c0809700d43638032808b137c06a404386b62e0a01ac001000e237c010c5050013008400280090f86283a010c021001100ce0028144804f14440614025854e0a5407e858e802711f43dd4005802600142828054800b284c0028a07172200ca002c025000a10ec509402580aa0094013884d16461854321874d13fd009e02a8027005a123a013c84f004b010c012823d000900960198035000a2efc34283610ba230a4000807b0436087460183a505ce0d7424080d3031e13941fe86b700e2009414785bf004e285a021c0050d0a0d840008b830a0a145451c4033800e22f4009c7c3000900361ab8042800b004c0178b9103b2050459e814102560014018803304620344034862702ce029c0d64005805e05043a5812b007e2cf4116808501e606b410b858706ca003400284df085a09cc05e86b90772005a019c78700121414018402f8062143c0804009800204e40048013800e02da004c50f03b22e44080400780be0444022800900b60f140098093000e11a41e885f9026a2f640c1858b0fdd001e0a28007035a01140a38141006601140178008806700a41808605161a040c03583890c0e04dc4b0804a805f274c0b34013805e004c0228009000e00cc0e785f903a100be009802f008a0064004402f808a051c03580450012004c2668061005211a41e884190d221af45ec84970226052c2c08083042e00bc3064061800e06b4019c04500120064009c0330026001c319898e80670514009c045002600cc0ec863300c200ce02280090f0e016c0198045001201ac014807713a618cc036860502ce105424a814280db0c040b34033828218cc019406b8062017e0228787001101165bf805b008a1a1400080070c66017c285897680bf001c4ba4023846a0402004c0230c66017c030850500110186003899080bf008c1ad8b57087618cc0098009000e25b435d8966809700a402580070bfe184c34f4033800e25a2011c03301e6034400980230d12184c303815d00c200cc0048111071218bc0ba86a90226085c0fd83cd00be167c29b844503c6120a011c02302cd018601181670026034401980290d121dbc30a80df0b8e2f1408f4033800e06b40688023002600cc01481670ede0512019c02302ce0f4406880130d12184c303892500c2085c633803280c312e40ec405f8472076202dc0070359008e0a080070e3a06b2009c147000e18cc1ad8b571055002601180010052012c003800900261f4c4dc86330321004e0118001001203fc014804b00b618cc1ea819103fa06341c3868902ba19b4099861506a2171c5978a290026038406286d1019d016e0048007034e26e44da86890e9e18544c285c7178a269a004c007001205843198964801300240038992801318cc38e81fe800f) (ReplayFast.packedGroup 4 0x8dc343868f013a008402b82a9020a122a002c00f0002001406180010726007c0218111006205fc1548237041e00943478011003600143438003001a0afc5b680c708d200d2006c00101160e4c0f38023170e0a2406384fd08a21b3c2a2827d07ba003400c4025800200dc1098c0880430a4c5e9401d805602da001c051003a1c74001401d804a0002001c01d0006009c0618027019900760008037001200a402881650d0e001c02580270042000c01d8049042e0054044860b0cea007401e8507027100f62828172807731040284025804e2d6405b4021800200840c5805080430004013816f0076003a00ec1d3039227140ea401980f201ba001c001000611ec02a801902ca04bc5af40198002000c23d8027006e0f34031802503ee009c0078001003a00dc0048029004e000c20f847b0d7a044c01e85930b320064088839502f60dd400a86cf03d20f7c04486050ca2050c01080d0807b000c20f83cd17a10066001841f0ebd000e000804b007a014c0bd80470032000c0008027006e00241ab8142808f00f402980270485000e01380470456000a023c001004e00dc004812501ba01340ef8046800700040138037001201d400186a90c0a19440ef810901be049c621804d07020d34265836c800700040138037001208ac35486090b8e)) (q (ReplayFast.packedGroup 3 0x40088051000e001403a8003006e002400981dd02be0424007812680270044000800300a2001c0098015006e00240028075005e076200ac2310382105c0a9401390861274009850503b5004e0008051000e001403a8003006e00243a686530c0e004c10f81eb001e0862009c00107ae01440888037001200140148081105a004c5a9801518fd0046079816f007100160138004801f105c1b4400d84a20002002c0b7007e000c0b38001003a02dc00280410d5a309410b81d9000e000c01b800916c22cf40898085028a08c42c380f3035a00b40528273017a0ee400b8706800b00fc0078001000a010c0888003006e) (q (ReplayFast.packedGroup 2 0x9c001400180020112003c001009d001600080d480070404000c00100a20e3c0008051001e1a1c0ac868f00ae006c3918111046e05b400380050102000c0b7816701a2197c20b8327001a15a40d680d90065003600080510222003c0b681d902de00140fd800d0455003e09c8143000200dc00486bb0272) (ReplayFast.packedGroup 1 0x9c000800300160012001c051000e050c00181388003007400480270001002601381d8800f001c00440038f52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16991 : (runProg 6 (evenMask 217) (s16991,get4 s16991 0) p16991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h72 h85 h98 h99 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16991 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6612,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z7403 u16 16),Z1108,Z1108⟩,(R u108 Z2264 108),Z3353⟩,⟨⟨Z247,Z6858,Z247,Z247⟩,⟨Z1354,(R (R Z7580 u21 21) u85 85),Z1354,Z1354⟩,(R u108 Z2478 108),Z3823⟩,⟨⟨Z640,Z7025,Z640,Z640⟩,⟨(R u27 Z1554 27),Z7852,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2857 u120 120),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z770,Z7210,Z770,Z770⟩,(R u37 Z1969 37),Z3158,Z6032⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6736,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u85 85),(R Z7431 u16 16),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u101 Z2313 101),Z3441⟩,⟨⟨Z352,Z6898,Z352,Z352⟩,⟨(R u91 Z1389 91),(R (R Z7611 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u98 Z2586 98),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z688,(R (R (R Z7069 u16 16) u21 21) u85 85),Z688,Z688⟩,Z1642,(R u56 (R u52 Z2876 52) 56),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7242,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z2060 u72 72) u102 102) u120 120),Z3206,Z6102⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6767,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1201,(R (R Z7493 u21 21) u85 85),Z1201,Z1201⟩,(R Z2377 u102 102),Z3575⟩,⟨⟨Z504,(R Z6938 u16 16),Z504,Z504⟩,⟨(R u91 Z1428 91),Z7662,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u56 (R u52 Z2660 52) 56),Z4514⟩,⟨⟨Z711,Z7113,Z711,Z711⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u57 Z2956 57),Z5316⟩,⟨⟨Z934,(R (R (R Z7294 u16 16) u21 21) u85 85),Z934,Z934⟩,(R u108 Z2144 108),Z3264,Z6356⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6812 u21 21) u85 85),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7554,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2437,Z3689⟩,⟨⟨Z565,(R Z6973 u99 99),Z565,Z565⟩,⟨Z1510,(R Z7775 u99 99),Z1510,Z1510⟩,(R Z2778 u38 38),Z4666⟩,⟨⟨(R Z747 u16 16),Z7182,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u108 Z1862 108),(R u121 (R u91 Z3041 91) 121),Z5780⟩,⟨⟨(R u52 Z1008 52),Z7335,(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2181,Z3283,(R (R Z6420 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6624,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,(R (R (R Z7412 u16 16) u21 21) u85 85),Z1114,Z1114⟩,(R u108 Z2272 108),Z3375⟩,⟨⟨(R Z272 u38 38),Z6872,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1358,(R (R Z7586 u21 21) u85 85),Z1358,Z1358⟩,(R u57 Z2503 57),Z3854⟩,⟨⟨Z665,Z7034,Z665,Z665⟩,(R u91 Z1585 91),(R u56 Z2863 56),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z774,(R (R Z7215 u21 21) u85 85),Z774,Z774⟩,(R u37 Z1974 37),Z3186,(R (R Z6050 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6748,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1156,(R Z7441 u16 16),Z1156,Z1156⟩,(R u101 Z2322 101),Z3463⟩,⟨⟨(R u65 Z437 65),(R Z6902 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1393 91),(R (R Z7622 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2597 52),Z4386⟩,⟨⟨Z698,(R Z7077 u16 16),Z698,Z698⟩,Z1650,(R u57 Z2929 57),Z5089⟩,⟨⟨Z898,Z7266,Z898,Z898⟩,Z2086,Z3210,(R (R Z6182 u21 21) u85 85)⟩⟩,⟨⟨⟨Z88,Z6773,Z88,Z88⟩,⟨(R u56 Z1214 56),Z7506,(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2382,Z3603⟩,⟨⟨Z509,(R Z6945 u16 16),Z509,Z509⟩,⟨Z1476,Z7676,Z1476,Z1476⟩,(R u56 (R u52 Z2666 52) 56),Z4546⟩,⟨⟨Z715,Z7122,Z715,Z715⟩,Z1786,(R u121 Z2976 121),Z5371⟩,⟨⟨(R u91 Z964 91),Z7315,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2150,(R u56 Z3269 56),Z6372⟩⟩,⟨⟨⟨Z181,(R (R Z6817 u21 21) u85 85),Z181,Z181⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7559,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2462 108),Z3696⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6979,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1526,Z7803,Z1526,Z1526⟩,(R (R Z2802 u102 102) u120 120),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z754,(R (R (R Z7189 u16 16) u21 21) u85 85),Z754,Z754⟩,(R (R u37 Z1888 37) u38 38),(R Z3100 u116 116),Z5974⟩,⟨⟨Z1026,(R Z7364 u99 99),Z1026,Z1026⟩,(R Z2222 u99 99),Z3294,(R (R Z6440 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6716 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,(R (R (R Z7418 u16 16) u21 21) u85 85),Z1134,Z1134⟩,(R u37 Z2278 37),Z3382⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6885,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u91 Z1380 91),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3875⟩,⟨⟨Z670,(R (R Z7040 u21 21) u85 85),Z670,Z670⟩,(R u91 Z1596 91),(R u56 Z2868 56),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R Z7224 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u101 Z1998 101),Z3195,Z6070⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R Z7467 u16 16),Z1181,Z1181⟩,Z2341,Z3495⟩,⟨⟨Z455,Z6911,Z455,Z455⟩,⟨(R u27 Z1402 27),(R (R Z7631 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2644 u99 99) u116 116),Z4442⟩,⟨⟨Z702,(R (R (R Z7098 u21 21) u85 85) u99 99),Z702,Z702⟩,Z1654,(R u121 Z2935 121),Z5115⟩,⟨⟨Z908,Z7271,Z908,Z908⟩,(R u121 Z2102 121),Z3245,Z6262⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6785 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1248 u72 72),Z7516,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2418,Z3642⟩,⟨⟨(R u27 Z522 27),(R (R Z6959 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),(R Z7700 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 Z2708 37),Z4590⟩,⟨⟨Z719,Z7150,Z719,Z719⟩,Z1818,(R u121 Z2980 121),Z5409⟩,⟨⟨(R u91 Z977 91),(R (R Z7320 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u108 Z2156 108),Z3274,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z6824,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1321,(R (R Z7567 u21 21) u85 85),Z1321,Z1321⟩,(R u108 Z2467 108),Z3716⟩,⟨⟨(R u108 Z604 108),(R Z7003 u99 99),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1538,Z7809,Z1538,Z1538⟩,Z2806,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z759,(R Z7196 u16 16),Z759,Z759⟩,(R u101 Z1902 101),(R u121 Z3136 121),Z5984⟩,⟨⟨(R Z1037 u116 116),Z7376,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2254 108),(R Z3315 u120 120),(R Z6458 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6723,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z7425 u16 16) u99 99),Z1139,Z1139⟩,(R u101 Z2304 101),Z3415⟩,⟨⟨(R Z347 u72 72),Z6890,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1384 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2554 52),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨Z678,Z7051,Z678,Z678⟩,Z1621,(R u56 (R u52 Z2872 52) 56),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z7232,(R Z829 u72 72),(R Z829 u72 72)⟩,Z2011,Z3200,Z6092⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z7488 u16 16),Z1193,Z1193⟩,Z2361,Z3564⟩,⟨⟨Z480,Z6924,Z480,Z480⟩,⟨(R u91 Z1424 91),(R Z7654 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u56 (R u52 Z2653 52) 56),Z4463⟩,⟨⟨Z707,(R (R Z7104 u21 21) u85 85),Z707,Z707⟩,Z1658,(R u121 Z2942 121),Z5136⟩,⟨⟨Z927,Z7285,Z927,Z927⟩,Z2117,Z3252,(R (R (R Z6298 u16 16) u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6806 u21 21) u85 85),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7541,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2432,Z3661⟩,⟨⟨(R u91 Z555 91),(R (R Z6965 u21 21) u85 85),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,(R Z7770 u99 99),Z1501,Z1501⟩,(R u101 Z2734 101),Z4618⟩,⟨⟨Z724,(R Z7173 u16 16),Z724,Z724⟩,(R u52 Z1837 52),(R u57 (R u27 Z3015 27) 57),Z5735⟩,⟨⟨(R u52 Z999 52),(R (R Z7326 u21 21) u85 85),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u98 Z2161 98),(R u56 Z3279 56),(R (R (R Z6416 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6850 u99 99),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1331,(R (R Z7575 u21 21) u85 85),Z1331,Z1331⟩,(R u108 Z2472 108),Z3756⟩,⟨⟨(R u108 Z610 108),Z7011,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1547,Z7817,Z1547,Z1547⟩,(R Z2853 u120 120),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z764,Z7203,Z764,Z764⟩,(R u37 Z1959 37),(R u121 Z3143 121),Z5999⟩,⟨⟨(R Z1041 u116 116),Z7396,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2260 108),Z3331,(R Z6594 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6618,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,(R Z7405 u16 16),Z1109,Z1109⟩,(R u108 Z2266 108),Z3359⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z6860,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1355,(R (R Z7582 u21 21) u85 85),Z1355,Z1355⟩,(R u108 Z2479 108),Z3830⟩,⟨⟨Z643,Z7028,Z643,Z643⟩,(R u27 Z1566 27),Z2858,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z771,Z7212,Z771,Z771⟩,(R u37 Z1970 37),Z3172,(R Z6042 u16 16)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6739 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u85 85),(R Z7432 u16 16),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z2316 101),Z3443⟩,⟨⟨Z406,Z6899,Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R Z7618 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u98 Z2587 98),Z4078⟩,⟨⟨Z689,(R Z7070 u16 16),Z689,Z689⟩,Z1646,(R u56 (R u52 Z2877 52) 56),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),Z7246,(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R (R Z2061 u72 72) u102 102) u120 120),Z3207,(R Z6112 u16 16)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6768,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1202,(R (R Z7495 u21 21) u85 85),Z1202,Z1202⟩,(R Z2379 u102 102),Z3577⟩,⟨⟨Z506,(R Z6940 u16 16),Z506,Z506⟩,⟨(R u91 Z1429 91),Z7664,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2663 52),Z4518⟩,⟨⟨Z712,Z7115,Z712,Z712⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u121 Z2973 121),Z5341⟩,⟨⟨(R u27 Z941 27),(R Z7299 u16 16),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 (R u98 Z2145 98) 108),(R u56 Z3266 56),(R Z6366 u99 99)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6813 u21 21) u85 85),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7555,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2438,Z3690⟩,⟨⟨Z567,Z6974,Z567,Z567⟩,⟨Z1513,(R Z7782 u99 99),Z1513,Z1513⟩,Z2784,Z4670⟩,⟨⟨Z751,Z7185,Z751,Z751⟩,(R u37 Z1879 37),(R u108 Z3090 108),Z5850⟩,⟨⟨(R u52 Z1009 52),Z7337,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R Z2193 u44 44),(R u56 Z3284 56),(R (R Z6426 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6664,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R (R (R (R Z7414 u16 16) u21 21) u85 85) u99 99),Z1115,Z1115⟩,(R u108 Z2274 108),Z3376⟩,⟨⟨(R Z294 u72 72),Z6873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1377 27),(R (R Z7587 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2516 121),Z3861⟩,⟨⟨Z666,Z7036,Z666,Z666⟩,(R u91 Z1586 91),(R u56 (R u52 Z2864 52) 56),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z775,(R (R Z7216 u21 21) u85 85),Z775,Z775⟩,(R u101 Z1986 101),Z3192,(R (R Z6052 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6749 u16 16),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,(R Z7463 u16 16),Z1158,Z1158⟩,Z2325,Z3483⟩,⟨⟨(R u65 Z441 65),Z6905,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1395 27),(R (R Z7624 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2600 52),Z4426⟩,⟨⟨Z699,(R Z7081 u16 16),Z699,Z699⟩,Z1651,(R u121 Z2931 121),Z5090⟩,⟨⟨Z904,Z7267,Z904,Z904⟩,(R u121 Z2093 121),Z3211,Z6224⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6776,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1222 u8 8),Z7507,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2389,Z3613⟩,⟨⟨Z510,(R (R Z6946 u21 21) u85 85),Z510,Z510⟩,⟨Z1477,Z7680,Z1477,Z1477⟩,Z2700,Z4550⟩,⟨⟨Z716,(R Z7139 u99 99),Z716,Z716⟩,Z1787,(R u121 Z2977 121),Z5375⟩,⟨⟨(R u91 Z967 91),Z7317,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u98 Z2152 98),Z3270,Z6380⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6820 u99 99),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7560,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2464,Z3706⟩,⟨⟨Z596,Z6980,Z596,Z596⟩,⟨Z1533,Z7805,Z1533,Z1533⟩,(R (R Z2803 u102 102) u120 120),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z755,(R Z7191 u16 16),Z755,Z755⟩,(R u101 Z1895 101),Z3105,(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z1027,Z7371,Z1027,Z1027⟩,(R u108 Z2251 108),Z3303,(R (R Z6441 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6718 u21 21) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,(R (R (R Z7420 u16 16) u21 21) u85 85),Z1135,Z1135⟩,(R u37 Z2281 37),Z3384⟩,⟨⟨Z300,(R Z6886 u16 16),Z300,Z300⟩,⟨(R u91 Z1381 91),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2532 121),Z3881⟩,⟨⟨Z671,Z7041,Z671,Z671⟩,(R u91 Z1597 91),(R u56 Z2869 56),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z7225 u21 21) u85 85),Z826,Z826⟩,(R u101 Z1999 101),Z3196,Z6072⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R Z7477 u16 16),Z1182,Z1182⟩,(R Z2351 u38 38),Z3540⟩,⟨⟨Z459,(R Z6917 u16 16),Z459,Z459⟩,⟨(R u91 Z1421 91),(R Z7634 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2645 u99 99) u116 116),Z4446⟩,⟨⟨Z703,(R (R Z7099 u21 21) u85 85),Z703,Z703⟩,Z1655,(R u121 Z2936 121),Z5116⟩,⟨⟨Z909,Z7280,Z909,Z909⟩,(R u121 Z2106 121),Z3246,Z6263⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6793 u21 21) u85 85),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1249 u120 120),(R Z7531 u99 99),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2429,Z3644⟩,⟨⟨(R u91 Z544 91),(R (R Z6960 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),(R Z7703 u99 99),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2722 u21 21),Z4594⟩,⟨⟨Z720,Z7160,Z720,Z720⟩,(R u52 Z1824 52),(R u121 Z2981 121),Z5431⟩,⟨⟨(R u91 Z980 91),(R (R Z7321 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 (R u98 Z2157 98) 108),(R u56 Z3275 56),(R (R Z6406 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6826,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1324,(R (R (R Z7569 u21 21) u85 85) u99 99),Z1324,Z1324⟩,(R u108 Z2468 108),Z3743⟩,⟨⟨(R u108 Z606 108),(R Z7004 u99 99),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1539,Z7810,Z1539,Z1539⟩,Z2849,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z760,(R Z7199 u16 16),Z760,Z760⟩,(R u101 Z1903 101),(R u121 Z3137 121),(R Z5994 u99 99)⟩,⟨⟨(R Z1038 u116 116),Z7385,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u108 Z2257 108),(R Z3316 u120 120),(R Z6460 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z7426 u16 16),Z1140,Z1140⟩,(R u101 Z2307 101),Z3420⟩,⟨⟨(R Z348 u72 72),(R Z6892 u99 99),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1385 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u98 Z2573 98),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨Z679,(R Z7059 u99 99),Z679,Z679⟩,Z1628,(R u56 Z2873 56),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u1 Z833 1),Z7233,(R u1 Z833 1),(R u1 Z833 1)⟩,(R (R Z2033 u8 8) u38 38),Z3201,Z6094⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6761,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1194,(R (R Z7489 u21 21) u85 85),Z1194,Z1194⟩,Z2368,Z3569⟩,⟨⟨Z481,Z6926,Z481,Z481⟩,⟨(R u91 Z1425 91),(R Z7655 u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u56 (R u52 Z2654 52) 56),Z4470⟩,⟨⟨Z708,(R Z7109 u99 99),Z708,Z708⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),Z5146⟩,⟨⟨Z930,Z7290,Z930,Z930⟩,Z2124,Z3257,(R (R (R Z6300 u16 16) u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z6807 u21 21) u85 85),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7543,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2433,Z3663⟩,⟨⟨(R u91 Z557 91),(R (R Z6966 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R Z7771 u99 99),Z1504,Z1504⟩,(R u101 Z2738 101),Z4622⟩,⟨⟨Z738,Z7174,Z738,Z738⟩,(R u108 (R u98 Z1855 98) 108),(R u121 (R u91 Z3029 91) 121),Z5736⟩,⟨⟨Z1001,(R (R Z7329 u21 21) u85 85),Z1001,Z1001⟩,Z2162,Z3280,(R (R Z6417 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6851 u99 99),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1332,(R (R Z7576 u21 21) u85 85),Z1332,Z1332⟩,(R u108 Z2473 108),Z3763⟩,⟨⟨(R u108 Z611 108),Z7013,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1548,Z7840,Z1548,Z1548⟩,(R Z2854 u120 120),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z765,Z7204,Z765,Z765⟩,(R u37 Z1960 37),(R u121 Z3144 121),Z6000⟩,⟨⟨Z1095,Z7397,Z1095,Z1095⟩,(R u108 Z2261 108),Z3341,Z6605⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,(R Z7408 u16 16),Z1111,Z1111⟩,(R u108 Z2267 108),Z3372⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6862,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1356,(R (R Z7583 u21 21) u85 85),Z1356,Z1356⟩,(R u108 Z2480 108),Z3835⟩,⟨⟨Z645,Z7029,Z645,Z645⟩,(R u27 Z1570 27),(R u56 (R u52 Z2860 52) 56),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z772,Z7213,Z772,Z772⟩,(R u37 Z1971 37),Z3174,(R Z6044 u16 16)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z6740,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1146 u85 85),(R (R Z7435 u16 16) u99 99),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u101 Z2317 101),Z3447⟩,⟨⟨(R u1 Z411 1),Z6900,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1391 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2589 u116 116),Z4090⟩,⟨⟨Z690,(R Z7071 u16 16),Z690,Z690⟩,Z1648,(R u56 (R u52 Z2878 52) 56),Z5073⟩,⟨⟨Z883,(R Z7257 u99 99),Z883,Z883⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),Z3208,(R (R Z6118 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6770 u99 99),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u56 Z1205 56),(R (R Z7498 u21 21) u85 85),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R Z2380 u102 102),Z3579⟩,⟨⟨Z507,(R Z6941 u16 16),Z507,Z507⟩,⟨(R u91 Z1430 91),Z7665,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u56 (R u52 Z2664 52) 56),Z4522⟩,⟨⟨Z713,Z7116,Z713,Z713⟩,(R u98 (R Z1762 u97 97) 98),(R u121 Z2974 121),Z5342⟩,⟨⟨(R u27 Z945 27),(R Z7301 u16 16),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2147 108),Z3267,(R Z6368 u99 99)⟩⟩,⟨⟨⟨Z175,(R (R Z6815 u21 21) u85 85),Z175,Z175⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7556,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2443,Z3691⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6976,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1519,(R Z7786 u99 99),Z1519,Z1519⟩,Z2797,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z752,Z7186,Z752,Z752⟩,(R u37 Z1882 37),(R u108 Z3094 108),Z5879⟩,⟨⟨Z1016,Z7347,Z1016,Z1016⟩,(R u108 Z2197 108),Z3291,(R (R Z6428 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6668,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1132,(R (R (R Z7415 u16 16) u21 21) u85 85),Z1132,Z1132⟩,(R u108 Z2275 108),Z3378⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6875,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z1378 91),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2519 121),Z3866⟩,⟨⟨Z668,(R Z7038 u16 16),Z668,Z668⟩,(R u91 Z1591 91),(R u56 (R u52 Z2865 52) 56),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z776,(R (R Z7219 u21 21) u85 85),Z776,Z776⟩,(R u101 Z1987 101),Z3193,Z6056⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1170 u21 21),(R Z7465 u16 16),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2329,Z3489⟩,⟨⟨(R u65 Z443 65),Z6906,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),(R (R Z7626 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2604 52),Z4430⟩,⟨⟨Z700,Z7087,Z700,Z700⟩,Z1652,(R u121 Z2933 121),Z5099⟩,⟨⟨Z905,Z7269,Z905,Z905⟩,(R u121 Z2096 121),Z3239,Z6228⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6779 u16 16),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z7509,Z1228,Z1228⟩,Z2411,Z3614⟩,⟨⟨Z511,Z6947,Z511,Z511⟩,⟨Z1483,Z7685,Z1483,Z1483⟩,(R u37 Z2703 37),Z4558⟩,⟨⟨Z717,(R Z7140 u99 99),Z717,Z717⟩,Z1788,(R u121 Z2978 121),Z5377⟩,⟨⟨(R u91 Z970 91),Z7318,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 (R u98 Z2154 98) 108),Z3271,Z6394⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6821,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7564,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2465,Z3708⟩,⟨⟨(R u108 Z598 108),Z6986,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1535,Z7806,Z1535,Z1535⟩,(R Z2804 u102 102),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z757,(R (R Z7193 u16 16) u99 99),Z757,Z757⟩,(R u101 Z1896 101),(R u57 Z3110 57),(R (R Z5980 u21 21) u85 85)⟩,⟨⟨Z1032,Z7372,Z1032,Z1032⟩,(R u108 Z2252 108),(R Z3311 u120 120),(R (R Z6442 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,(R (R (R Z7421 u16 16) u21 21) u85 85),Z1136,Z1136⟩,(R u37 Z2285 37),Z3385⟩,⟨⟨(R Z322 u8 8),(R (R Z6888 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1382 91),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2537 u97 97),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z676,Z7045,Z676,Z676⟩,(R u91 Z1598 91),(R u56 (R u52 Z2870 52) 56),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R Z7229 u99 99),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z2000 101),Z3198,Z6084⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6755 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1183,(R Z7478 u16 16),Z1183,Z1183⟩,(R Z2353 u38 38),Z3547⟩,⟨⟨Z462,Z6920,Z462,Z462⟩,⟨(R u91 Z1422 91),Z7640,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2649 52),Z4450⟩,⟨⟨Z704,(R (R Z7101 u21 21) u85 85),Z704,Z704⟩,Z1656,(R u121 Z2939 121),Z5125⟩,⟨⟨Z922,Z7281,Z922,Z922⟩,(R u121 Z2109 121),Z3247,Z6264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7538 u99 99),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2430,Z3645⟩,⟨⟨(R u91 Z550 91),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z7721,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u101 Z2729 101),Z4602⟩,⟨⟨Z722,Z7161,Z722,Z722⟩,Z1825,(R u121 Z2982 121),Z5441⟩,⟨⟨(R u91 Z982 91),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 (R u98 Z2158 98) 108),Z3277,(R (R Z6408 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6827,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1327,(R (R Z7570 u21 21) u85 85),Z1327,Z1327⟩,Z2470,Z3746⟩,⟨⟨Z608,(R Z7008 u99 99),Z608,Z608⟩,⟨Z1544,Z7815,Z1544,Z1544⟩,Z2850,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z761,(R Z7200 u16 16),Z761,Z761⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R u121 Z3138 121),Z5997⟩,⟨⟨(R Z1039 u116 116),Z7386,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u108 Z2258 108),Z3317,Z6488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R Z7428 u16 16),Z1141,Z1141⟩,(R u101 Z2310 101),Z3432⟩,⟨⟨(R Z349 u72 72),Z6895,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z7609 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u98 Z2577 98),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z680,Z7060,Z680,Z680⟩,Z1640,(R u56 Z2874 56),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u1 Z840 1),Z7235,(R u1 Z840 1),(R u1 Z840 1)⟩,(R (R Z2058 u102 102) u120 120),Z3203,Z6096⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u85 85),(R (R Z7490 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2374,Z3572⟩,⟨⟨Z484,(R (R (R Z6933 u16 16) u21 21) u85 85),Z484,Z484⟩,⟨(R u91 Z1426 91),(R Z7657 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2657 52),Z4478⟩,⟨⟨Z709,Z7110,Z709,Z709⟩,(R u98 Z1752 98),(R u121 Z2945 121),Z5314⟩,⟨⟨Z932,Z7291,Z932,Z932⟩,Z2136,Z3260,(R Z6320 u16 16)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6809 u21 21) u85 85) u99 99),Z141,Z141⟩,⟨Z1254,Z7544,Z1254,Z1254⟩,Z2434,Z3665⟩,⟨⟨(R u91 Z558 91),(R (R Z6968 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R Z7773 u99 99),Z1506,Z1506⟩,(R u101 Z2740 101),Z4626⟩,⟨⟨Z739,Z7177,Z739,Z739⟩,(R u98 Z1857 98),(R u121 (R u91 Z3038 91) 121),Z5750⟩,⟨⟨(R u52 Z1002 52),(R (R Z7331 u21 21) u85 85),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u98 Z2163 98),(R u56 Z3281 56),(R (R Z6418 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6855 u99 99),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1349,(R (R Z7577 u21 21) u85 85),Z1349,Z1349⟩,(R u108 Z2474 108),Z3809⟩,⟨⟨Z612,Z7014,Z612,Z612⟩,⟨Z1549,Z7842,Z1549,Z1549⟩,(R Z2855 u120 120),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z766,Z7207,Z766,Z766⟩,(R u37 Z1961 37),(R u121 Z3149 121),Z6022⟩,⟨⟨Z1106,(R (R (R Z7398 u16 16) u21 21) u85 85),Z1106,Z1106⟩,(R u108 Z2262 108),Z3351,Z6606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6622,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1112,(R (R (R Z7411 u16 16) u21 21) u85 85),Z1112,Z1112⟩,(R u108 Z2268 108),Z3373⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6871,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1357,(R (R Z7585 u21 21) u85 85),Z1357,Z1357⟩,Z2481,Z3841⟩,⟨⟨Z648,Z7030,Z648,Z648⟩,(R u91 Z1584 91),(R u56 Z2861 56),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z773,Z7214,Z773,Z773⟩,(R u37 Z1973 37),Z3178,Z6046⟩⟩,⟨⟨⟨Z35,Z6745,Z35,Z35⟩,⟨Z1148,(R Z7438 u16 16),Z1148,Z1148⟩,(R u101 Z2320 101),Z3449⟩,⟨⟨(R u1 Z415 1),Z6901,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1392 91),(R (R Z7621 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2594,Z4094⟩,⟨⟨Z691,(R Z7076 u16 16),Z691,Z691⟩,Z1649,(R u56 Z2879 56),Z5078⟩,⟨⟨Z888,(R Z7263 u99 99),Z888,Z888⟩,(R u57 Z2067 57),Z3209,Z6126⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6771,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u56 Z1210 56),Z7504,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2381 u102 102),Z3596⟩,⟨⟨Z508,(R Z6943 u16 16),Z508,Z508⟩,⟨(R Z1469 u21 21),Z7675,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u56 (R u52 Z2665 52) 56),Z4526⟩,⟨⟨Z714,(R Z7119 u99 99),Z714,Z714⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z2975 121),Z5352⟩,⟨⟨(R u27 Z951 27),Z7312,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u98 Z2148 98),Z3268,Z6371⟩⟩,⟨⟨⟨Z177,(R (R Z6816 u21 21) u85 85),Z177,Z177⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7558,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2449,Z3692⟩,⟨⟨(R Z589 u44 44),Z6977,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1525,(R Z7790 u99 99),Z1525,Z1525⟩,(R (R Z2800 u102 102) u120 120),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z753,(R Z7188 u16 16),Z753,Z753⟩,(R u37 Z1885 37),(R u108 Z3097 108),Z5954⟩,⟨⟨Z1021,(R Z7362 u99 99),Z1021,Z1021⟩,(R u108 Z2203 108),Z3293,(R (R Z6438 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,(R (R (R Z7417 u16 16) u21 21) u85 85),Z1133,Z1133⟩,Z2276,Z3380⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6884,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u91 Z1379 91),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2525 121),Z3868⟩,⟨⟨Z669,Z7039,Z669,Z669⟩,(R u91 Z1592 91),(R u56 (R u52 Z2866 52) 56),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z819,(R (R Z7221 u21 21) u85 85),Z819,Z819⟩,(R u101 Z1988 101),Z3194,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6751 u21 21) u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,(R Z7466 u16 16),Z1180,Z1180⟩,Z2333,Z3491⟩,⟨⟨(R u65 Z450 65),Z6909,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),(R (R Z7630 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2641 u99 99) u116 116),Z4438⟩,⟨⟨Z701,Z7092,Z701,Z701⟩,Z1653,(R u121 Z2934 121),Z5100⟩,⟨⟨Z906,Z7270,Z906,Z906⟩,(R u121 Z2100 121),Z3240,Z6261⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6780 u16 16) u21 21) u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1232,Z7510,Z1232,Z1232⟩,Z2416,Z3620⟩,⟨⟨(R u27 Z518 27),Z6951,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),(R Z7699 u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 Z2706 37),Z4562⟩,⟨⟨Z718,(R Z7144 u99 99),Z718,Z718⟩,Z1791,(R u121 Z2979 121),Z5379⟩,⟨⟨(R u91 Z971 91),Z7319,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2155 108),(R u56 Z3273 56),Z6396⟩⟩,⟨⟨⟨Z191,Z6823,Z191,Z191⟩,⟨Z1307,Z7565,Z1307,Z1307⟩,(R u108 Z2466 108),Z3713⟩,⟨⟨(R u108 Z600 108),(R Z7001 u99 99),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1537,Z7807,Z1537,Z1537⟩,(R (R Z2805 u102 102) u120 120),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z758,(R Z7194 u16 16),Z758,Z758⟩,(R u101 Z1901 101),(R u121 Z3132 121),Z5982⟩,⟨⟨Z1036,Z7375,Z1036,Z1036⟩,(R u108 Z2253 108),(R Z3314 u120 120),(R (R Z6444 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6722 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R (R (R Z7422 u16 16) u21 21) u85 85),Z1137,Z1137⟩,(R u37 Z2291 37),Z3413⟩,⟨⟨(R Z323 u8 8),Z6889,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1383 91),(R (R (R Z7604 u21 21) u85 85) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z677,Z7050,Z677,Z677⟩,Z1606,(R u56 (R u52 Z2871 52) 56),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z7230,(R Z828 u72 72),(R Z828 u72 72)⟩,(R Z2009 u99 99),Z3199,Z6090⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R Z7482 u16 16),Z1184,Z1184⟩,(R Z2354 u38 38),Z3563⟩,⟨⟨Z475,Z6921,Z475,Z475⟩,⟨(R u91 Z1423 91),(R Z7652 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u56 (R u52 Z2652 52) 56),Z4462⟩,⟨⟨Z706,(R (R Z7102 u21 21) u85 85),Z706,Z706⟩,Z1657,(R u121 Z2941 121),Z5127⟩,⟨⟨Z924,Z7284,Z924,Z924⟩,(R Z2112 u97 97),Z3251,Z6292⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6798,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7540,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2431,Z3651⟩,⟨⟨(R u91 Z554 91),(R (R Z6963 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z7731,Z1500,Z1500⟩,(R u101 Z2732 101),Z4614⟩,⟨⟨Z723,Z7165,Z723,Z723⟩,(R u52 Z1828 52),(R u57 (R u27 Z3014 27) 57),Z5452⟩,⟨⟨Z989,(R (R Z7324 u21 21) u85 85),Z989,Z989⟩,(R u98 Z2160 98),(R u56 Z3278 56),(R (R (R Z6414 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6848 u99 99),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1330,(R (R Z7572 u21 21) u85 85),Z1330,Z1330⟩,Z2471,Z3749⟩,⟨⟨(R u108 Z609 108),Z7010,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1546,Z7816,Z1546,Z1546⟩,Z2852,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z763,(R Z7201 u16 16),Z763,Z763⟩,Z1958,(R u121 Z3142 121),Z5998⟩,⟨⟨(R Z1040 u116 116),Z7389,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2259 108),Z3321,(R Z6570 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6735 u21 21) u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u85 85),(R Z7429 u16 16),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u101 Z2311 101),Z3433⟩,⟨⟨(R Z350 u72 72),Z6896,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1388 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u98 Z2584 98),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z681,Z7062,Z681,Z681⟩,Z1641,(R u56 Z2875 56),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R Z852 u21 21),Z7236,(R Z852 u21 21),(R Z852 u21 21)⟩,(R (R Z2059 u72 72) u102 102),Z3204,Z6098⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6766 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u85 85),(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2376 u102 102),Z3574⟩,⟨⟨Z492,(R Z6935 u16 16),Z492,Z492⟩,⟨(R u91 Z1427 91),Z7661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u56 (R u52 Z2658 52) 56),Z4486⟩,⟨⟨Z710,Z7112,Z710,Z710⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u57 Z2952 57),Z5315⟩,⟨⟨Z933,Z7292,Z933,Z933⟩,(R Z2140 u44 44),Z3262,(R (R Z6350 u21 21) u85 85)⟩⟩,⟨⟨⟨Z161,(R (R Z6810 u21 21) u85 85),Z161,Z161⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7545,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2435,Z3670⟩,⟨⟨Z560,(R (R Z6969 u21 21) u85 85),Z560,Z560⟩,⟨Z1507,(R Z7774 u99 99),Z1507,Z1507⟩,Z2753,Z4642⟩,⟨⟨Z742,Z7180,Z742,Z742⟩,(R u108 (R u98 Z1859 98) 108),(R u121 (R u91 Z3040 91) 121),Z5769⟩,⟨⟨(R u52 Z1005 52),(R Z7334 u99 99),(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2170,(R u56 Z3282 56),(R (R Z6419 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6857,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1350,(R (R (R Z7579 u21 21) u85 85) u99 99),Z1350,Z1350⟩,Z2477,Z3816⟩,⟨⟨Z618,Z7015,Z618,Z618⟩,⟨Z1553,Z7848,Z1553,Z1553⟩,(R Z2856 u120 120),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z768,Z7209,Z768,Z768⟩,(R u37 Z1962 37),(R u121 Z3150 121),Z6028⟩,⟨⟨Z1107,(R (R Z7402 u16 16) u99 99),Z1107,Z1107⟩,(R u108 Z2263 108),Z3352,Z6607⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16991 ok16991)
