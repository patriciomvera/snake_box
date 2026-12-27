import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s14820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1071971072536854608) (lf 155655) (lf 155655)) (node (lf 16711622809) (lf 9445732879214366670928) (lf 16711622809) (lf 16711622809)) (lf 7047258153) (lf 3342667)) (node (node (lf 1220629) (lf 999877191997833230) (lf 1220629) (lf 1220629)) (lf 1035945575395639430) (lf 132507057856721) (lf 1144021517937393688)) (node (node (lf 8117414157133615890572) (lf 720657308803399700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1744981) (lf 16980598971) (lf 1026943873429831776)) (node (node (lf 1433647) (lf 14899609694) (lf 1433647) (lf 1433647)) (lf 1843297) (lf 141304358904001) (lf 8855446067257749012544))) (node (node (node (lf 4630585349) (lf 8559928836122088685576) (lf 4630585349) (lf 4630585349)) (lf 1135012671898681500) (lf 1925227) (lf 3514795)) (node (node (lf 5838675991) (lf 12617613380) (lf 5838675991) (lf 5838675991)) (lf 1794253) (lf 2056439) (lf 1080971124227833896)) (node (node (lf 122608365592719) (lf 120956211920916) (lf 122608365592719) (lf 122608365592719)) (lf 1108007568553951382) (lf 141304224719037) (lf 1117024662070427760)) (node (node (lf 131954281685166) (lf 15973449838) (lf 131954281685166) (lf 131954281685166)) (lf 141302345375905) (lf 3547567) (lf 9150666049822886068324))) (node (node (node (lf 13355901063) (lf 12617580552) (lf 13355901063) (lf 13355901063)) (lf 17114325167) (lf 1135039063399366860) (lf 3375485)) (node (node (lf 828750302635278484) (lf 1044949472155336784) (lf 828750302635278484) (lf 828750302635278484)) (lf 7449747535) (lf 16712114357) (lf 1008913530995081268)) (node (node (lf 106113677910169) (lf 8191291202118238208026) (lf 106113677910169) (lf 106113677910169)) (lf 16846119067) (lf 141304358887615) (lf 131956428636256)) (node (node (lf 1515699) (lf 15570108484) (lf 1515699) (lf 1515699)) (lf 129757943210210) (lf 3326235) (lf 98418103009294))) (node (node (node (lf 918820095354028164) (lf 120955406614536) (lf 918820095354028164) (lf 918820095354028164)) (lf 9445602264933595545760) (lf 9372026984762365821102) (lf 15033172035)) (node (node (lf 10478164982626875818004) (lf 9530015758) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16040714383) (lf 13872528070710259515496) (lf 1080971125838446656)) (node (node (lf 11745435815) (lf 120957017227296) (lf 11745435815) (lf 11745435815)) (lf 1826911) (lf 70927023611969) (lf 8265096193911231774748)) (node (node (lf 3825639449) (lf 120959567364166) (lf 3825639449) (lf 3825639449)) (lf 9076870067985174806694) (lf 3522871) (lf 135802974158916)))) (node (node (node (node (lf 1204357) (lf 16577790056) (lf 1204357) (lf 1204357)) (node (lf 9224227824150620029082) (lf 127558113624156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506789404901) (lf 3342673)) (node (node (lf 46732801187861) (lf 1044916486806503444) (lf 46732801187861) (lf 46732801187861)) (lf 4765294601) (lf 132507057660081) (lf 1116999920441557020)) (node (node (lf 34636831121423) (lf 891794094777991188) (lf 34636831121423) (lf 34636831121423)) (lf 134155184283858) (lf 16846250171) (lf 1117015865977405536)) (node (node (lf 131404458762415) (lf 17181311104) (lf 131404458762415) (lf 131404458762415)) (lf 70925010329681) (lf 141304224751809) (lf 9150666030031676768320))) (node (node (node (lf 10000343173) (lf 8559955857719852957704) (lf 10000343173) (lf 10000343173)) (lf 8523358271) (lf 16846266603) (lf 3285391)) (node (node (lf 14429642899) (lf 108861046964292) (lf 14429642899) (lf 14429642899)) (lf 1925327) (lf 2056371) (lf 878300895061114926)) (node (node (lf 1318945) (lf 720660607338283034) (lf 1318945) (lf 1318945)) (lf 1794139) (lf 139104664527069) (lf 1144050657881211000)) (node (node (lf 483379) (lf 999907975236206660) (lf 483379) (lf 483379)) (lf 1153045214564843680) (lf 3260687) (lf 9372081028500401651824))) (node (node (node (lf 83572078723204) (lf 9127362568) (lf 83572078723204) (lf 83572078723204)) (lf 1441222253865320504) (lf 69826572574823) (lf 3408255)) (node (node (lf 10404368998033204142098) (lf 15570403432) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7449862223) (lf 16443547861) (lf 1116999922052169780)) (node (node (lf 123708011454621) (lf 11812470816) (lf 123708011454621) (lf 123708011454621)) (lf 68725718556701) (lf 9445881521099733975230) (lf 138554572243056)) (node (node (lf 2023609) (lf 999920069864292420) (lf 2023609) (lf 2023609)) (lf 1892455) (lf 3211553) (lf 98416626008090))) (node (node (node (lf 1216014783430770703) (lf 130851011411976) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1630403) (lf 70926084202601) (lf 16107724912)) (node (node (lf 103914386186381) (lf 1152999578522910734) (lf 103914386186381) (lf 103914386186381)) (lf 132506252353741) (lf 141303956283625) (lf 963886881576763476)) (node (node (lf 15503581351) (lf 130852622024736) (lf 15503581351) (lf 15503581351)) (lf 105784551419033653416149022) (lf 70926889525345) (lf 9371954881531346681884)) (node (node (lf 8120705081) (lf 130855172161606) (lf 8120705081) (lf 8120705081)) (lf 7047274597) (lf 3506491) (lf 120958292295748)))) (node (node (node (node (lf 1597575) (lf 1153049059969204328) (lf 1597575) (lf 1597575)) (node (lf 139101174472891) (lf 15839510622) (lf 139101174472891) (lf 139101174472891)) (lf 132506789404841) (lf 3195229)) (node (node (lf 117110136316053) (lf 96767761809440) (lf 117110136316053) (lf 117110136316053)) (lf 7047094341) (lf 141303419117745) (lf 1026927928028200990)) (node (node (lf 88521357615247) (lf 129752304746516) (lf 88521357615247) (lf 88521357615247)) (lf 134155184283796) (lf 1711436586065756252) (lf 1080989267981631588)) (node (node (lf 1071961176731410598) (lf 127555966140484) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332555735073) (lf 141303956250849) (lf 9150666047623862812768))) (node (node (node (lf 4764852231) (lf 8191075019440519381000) (lf 4764852231) (lf 4764852231)) (lf 12953575611) (lf 139104396091627) (lf 3375481)) (node (node (lf 18143619751945) (lf 127552744915012) (lf 18143619751945) (lf 18143619751945)) (lf 8634058124478226382986) (lf 2007157) (lf 1026927929101942830)) (node (node (lf 35736342732825) (lf 103364428333082) (lf 35736342732825) (lf 35736342732825)) (lf 14967087323) (lf 9445872513900345000124) (lf 126455112319016)) (node (node (lf 1466515) (lf 1153030364848504900) (lf 1466515) (lf 1466515)) (lf 15504007331) (lf 3227925) (lf 129754385678344))) (node (node (node (lf 92369178402948) (lf 108860778528776) (lf 92369178402948) (lf 92369178402948)) (lf 141300197744817) (lf 110621361578709332567638062) (lf 13087604776)) (node (node (lf 8043492070650799079562) (lf 666610814739972110) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14966989007) (lf 1040503) (lf 1026927929907249210)) (node (node (lf 124256760676515) (lf 990879885126303776) (lf 124256760676515) (lf 124256760676515)) (lf 12839492372788973043740) (lf 70927023841393) (lf 139654889193596)) (node (node (lf 1564839) (lf 1071978764487606340) (lf 1564839) (lf 1564839)) (lf 128108608643271) (lf 3457321) (lf 12013928516))) (node (node (node (lf 927837190347636870) (lf 8781641045777941495816) (lf 927837190347636870) (lf 927837190347636870)) (lf 11953940565910645915652) (lf 141303419363565) (lf 878297595049787416)) (node (node (lf 103914654638221) (lf 122055320911886) (lf 103914654638221) (lf 103914654638221)) (lf 1080987069898670284) (lf 1153058410315284664) (lf 1080980471888609364)) (node (node (lf 97318121824393) (lf 1540272) (lf 97318121824393) (lf 97318121824393)) (lf 123710025162911) (lf 70926621089857) (lf 8486529186987256873000)) (node (node (lf 12416622761) (lf 8781695123058330501190) (lf 12416622761) (lf 12416622761)) (lf 8121032807) (lf 3440961) (lf 15839158340)))) (node (node (node (node (lf 1597603) (lf 990868892963012616) (lf 1597603) (lf 1597603)) (node (lf 864795044787683484) (lf 140753058660456) (lf 864795044787683484) (lf 864795044787683484)) (lf 136905372803241) (lf 3162463)) (node (node (lf 7822230218758660702340) (lf 114361021595728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 745551) (lf 2056437) (lf 878307491728326696)) (node (node (lf 87421577519247) (lf 8560181044298291658772) (lf 87421577519247) (lf 87421577519247)) (lf 12618104422856248573974) (lf 139105067180253) (lf 1080990367493259366)) (node (node (lf 132504104607919) (lf 14765490268) (lf 132504104607919) (lf 132504104607919)) (lf 141302345490653) (lf 9482770506746634698944) (lf 9372063005305799114848))) (node (node (node (lf 13355786375) (lf 11812274184) (lf 13355786375) (lf 13355786375)) (lf 12819325103) (lf 1135039063399416036) (lf 3473785)) (node (node (lf 101715094446217) (lf 1044943974597197894) (lf 101715094446217) (lf 101715094446217)) (lf 15906611405) (lf 8389566517) (lf 1135014320159031342)) (node (node (lf 10625756967207516225564) (lf 129752707399706) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14967070931) (lf 115457138711704186634616894) (lf 136352327729216)) (node (node (lf 9002857885867424759956) (lf 1044949469739221060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 130307766132963) (lf 3162395) (lf 114361222922320))) (node (node (node (lf 85771370446980) (lf 8781541966586139164680) (lf 85771370446980) (lf 85771370446980)) (lf 106115288670369) (lf 140203773485231) (lf 13087801408)) (node (node (lf 18143888236565) (lf 720654010268516366) (lf 18143888236565) (lf 18143888236565)) (lf 16040714439) (lf 2089207) (lf 954870336271843392)) (node (node (lf 827445) (lf 114359947362336) (lf 827445) (lf 827445)) (lf 9298167940976811344076) (lf 70927023808609) (lf 7084306412609045069848)) (node (node (lf 2023591) (lf 8191291226307494019142) (lf 2023591) (lf 2023591)) (lf 9076870068535266394310) (lf 3391797) (lf 15839158448))) (node (node (node (lf 10403094675) (lf 8781695088973470040072) (lf 10403094675) (lf 10403094675)) (lf 127008023044231) (lf 132507192074417) (lf 1008913529116033048)) (node (node (lf 121506572181645) (lf 8781641049076476379150) (lf 121506572181645) (lf 121506572181645)) (lf 14430150867) (lf 8523833403) (lf 1008923977362178134)) (node (node (lf 128104984289417) (lf 1044943977013116998) (lf 128104984289417) (lf 128104984289417)) (lf 9371954918371161194702) (lf 141304359002353) (lf 8412580084404233699374)) (node (node (lf 12953526425) (lf 15839395920) (lf 12953526425) (lf 12953526425)) (lf 7584161893) (lf 3227973) (lf 129755661099078))))) (node (node (node (node (node (lf 548883) (lf 1153035865829670992) (lf 548883) (lf 548883)) (node (lf 1531963) (lf 1062977069367754832) (lf 1531963) (lf 1531963)) (lf 8121098345) (lf 3178833)) (node (node (lf 29139004497941) (lf 1071934786035892238) (lf 29139004497941) (lf 29139004497941)) (lf 8486466157489704943750) (lf 132507057856689) (lf 1008913529384468508)) (node (node (lf 1302559) (lf 87970862596116) (lf 1302559) (lf 1302559)) (lf 51132995510293) (lf 17114816747) (lf 1035951072684589152)) (node (node (lf 7449468943) (lf 15570698344) (lf 7449468943) (lf 7449468943)) (lf 53332690051153) (lf 141304358772929) (lf 9150593972437638709312))) (node (node (node (lf 4630683653) (lf 7305577260705321746440) (lf 4630683653) (lf 4630683653)) (lf 4362592315) (lf 909419) (lf 3457383)) (node (node (lf 5838725143) (lf 1540236) (lf 5838725143) (lf 5838725143)) (lf 1925325) (lf 2023603) (lf 1116999921246863400)) (node (node (lf 7010483411371519295630) (lf 15838904340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1108003719927611542) (lf 141304224653533) (lf 1135039060579942512)) (node (node (lf 1080969475564880040) (lf 17181409408) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1153045214564942032) (lf 3383707) (lf 9150666050922397696102))) (node (node (node (lf 13356032135) (lf 1071960074534895624) (lf 13356032135) (lf 13356032135)) (lf 17114325151) (lf 1957999) (lf 3416479)) (node (node (lf 828750302635262088) (lf 1071971069919608912) (lf 828750302635262088) (lf 828750302635262088)) (lf 5436465167) (lf 16980549861) (lf 1026927929504596020)) (node (node (lf 123705863954585) (lf 122056126218266) (lf 123705863954585) (lf 123705863954585)) (lf 9224371956933029675162) (lf 141304358756543) (lf 136354475212896)) (node (node (lf 1564857) (lf 1933380) (lf 1564857) (lf 1564857)) (lf 134155989721314) (lf 3490077) (lf 98415820701710))) (node (node (node (lf 1171471) (lf 122054918258696) (lf 1171471) (lf 1171471)) (lf 9445602264933327044768) (lf 9372026984762097385646) (lf 15033983072)) (node (node (lf 88521223397517) (lf 1044913185855406094) (lf 88521223397517) (lf 88521223397517)) (lf 1712209) (lf 113643749955258445950943288) (lf 1116999922857476160)) (node (node (lf 15503532199) (lf 122056528871456) (lf 15503532199) (lf 15503532199)) (lf 69825498701911) (lf 70926889590897) (lf 8855392004271011168284)) (node (node (lf 8120639541) (lf 122059079008326) (lf 8120639541) (lf 8120639541)) (lf 1908841) (lf 3359035) (lf 135803645329476)))) (node (node (node (node (lf 1597573) (lf 1933491) (lf 1597573) (lf 1597573)) (node (lf 1126004372998078618) (lf 15839494236) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136904835916005) (lf 3359063)) (node (node (lf 83418980732527781374738436) (lf 103364428922906) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7047094343) (lf 141303419314385) (lf 1135014318951071772)) (node (node (lf 52229017165839) (lf 936830091722784788) (lf 52229017165839) (lf 52229017165839)) (lf 120960574963860) (lf 16846119099) (lf 1135030264486920288)) (node (node (lf 131403519221903) (lf 108864268189764) (lf 131403519221903) (lf 131403519221903)) (lf 53332689952801) (lf 141304224686305) (lf 9298239982621621616704))) (node (node (node (lf 10000375941) (lf 8781316786604770230280) (lf 10000375941) (lf 10000375941)) (lf 4228341791) (lf 16846282987) (lf 3309935)) (node (node (lf 10671546503) (lf 114358605185092) (lf 10671546503) (lf 10671546503)) (lf 1794243) (lf 1859795) (lf 878307492130979886)) (node (node (lf 35736342749213) (lf 87971265249306) (lf 35736342749213) (lf 35736342749213)) (lf 6376104027) (lf 139104664527037) (lf 1144052856904466556)) (node (node (lf 1482931) (lf 1044943972181000260) (lf 1482931) (lf 1482931)) (lf 6913040483) (lf 3293455) (lf 98418102960136))) (node (node (node (lf 92368171745412) (lf 1044909887320522760) (lf 92368171745412) (lf 92368171745412)) (lf 1441222253865320480) (lf 69826572574767) (lf 13087473688)) (node (node (lf 10404369013426501156891) (lf 1933452) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 6375989263) (lf 16443547829) (lf 1144021519816441908)) (node (node (lf 123708011454617) (lf 103364830986272) (lf 123708011454617) (lf 123708011454617)) (lf 12839492374438441861204) (lf 9445881518900173848766) (lf 139654083887216)) (node (node (lf 1564851) (lf 1044956066809086020) (lf 1564851) (lf 1564851)) (lf 61029942616135) (lf 3277089) (lf 936847139521822752))) (node (node (node (lf 9961593105864873598982) (lf 140746616209416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1728707) (lf 62129856913489) (lf 16644595832)) (node (node (lf 121506572230797) (lf 108861181181966) (lf 121506572230797) (lf 121506572230797)) (lf 1080987069898670284) (lf 141303956185273) (lf 1008922877850550356)) (node (node (lf 1384489) (lf 8191345248612301635616) (lf 1384489) (lf 1384489)) (lf 105785658228184424664121374) (lf 70926889525313) (lf 9372062967922403770396)) (node (node (lf 8120639529) (lf 140750776959046) (lf 8120639529) (lf 8120639529)) (lf 57731273498665) (lf 3350935) (lf 122057803939908)))) (node (node (node (node (lf 1204363) (lf 76974941306888) (lf 1204363) (lf 1204363)) (node (lf 139100906021021) (lf 130856782774366) (lf 139100906021021) (lf 139100906021021)) (lf 136905372803301) (lf 3244381)) (node (node (lf 117110136348821) (lf 103364831576096) (lf 117110136348821) (lf 117110136348821)) (lf 5436383241) (lf 9445818464107210014896) (lf 1080971123556745246)) (node (node (lf 88521357582479) (lf 1071938082557165588) (lf 88521357582479) (lf 88521357582479)) (lf 1761367) (lf 141304224768237) (lf 1117018065000661092)) (node (node (lf 1071961176664227982) (lf 130854501072964) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010313249) (lf 141303956250817) (lf 9298240000213807661152))) (node (node (node (lf 9597689991) (lf 8781370829800298774536) (lf 9597689991) (lf 9597689991)) (lf 12953575599) (lf 139104127639781) (lf 3408249)) (node (node (lf 10330428900450345598996) (lf 130851279847492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 14832771277) (lf 8389599349) (lf 1035935128356700206)) (node (node (lf 53330676293661) (lf 936833390257668122) (lf 53330676293661) (lf 53330676293661)) (lf 14832853203) (lf 2089087) (lf 136350717116456)) (node (node (lf 11363716797751741530132) (lf 13959299140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8634112179769926238370) (lf 3326229) (lf 12013928588))) (node (node (node (lf 1155211) (lf 8117459179931387346952) (lf 1155211) (lf 1155211)) (lf 106115557171377) (lf 140203907735783) (lf 13087653934)) (node (node (lf 8043618171440365453450) (lf 81373390077966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16040730831) (lf 974951) (lf 1080971125435793466)) (node (node (lf 434217) (lf 129753110052896) (lf 434217) (lf 434217)) (lf 139103322218709) (lf 70927023841377) (lf 7822122132363240767512)) (node (node (lf 1564823) (lf 129757942186052) (lf 1564823) (lf 1564823)) (lf 131407277777095) (lf 3522857) (lf 114361223217232))) (node (node (node (lf 927837191354310794) (lf 9445723832432693313544) (lf 927837191354310794) (lf 927837191354310794)) (lf 1630279) (lf 132507192107217) (lf 878300893584719896)) (node (node (lf 121506840682637) (lf 127552879132686) (lf 121506840682637) (lf 121506840682637)) (lf 131956429430990) (lf 1153058410315186360) (lf 1117009268907638868)) (node (node (lf 128104984289447) (lf 1441860) (lf 128104984289447) (lf 128104984289447)) (lf 140202833862815) (lf 70926620958785) (lf 9150611973642008690728)) (node (node (lf 12416622745) (lf 120960238452816) (lf 12416622745) (lf 12416622745)) (lf 66527500754985) (lf 3522881) (lf 135805658841156)))) (node (node (node (node (lf 7158066364012550996100) (lf 999876092217769992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1135012671898730676) (lf 15973843054) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1080992019110461608) (lf 3211615)) (node (node (lf 7822230220957683957892) (lf 1441932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1486246157188972610) (lf 2007267) (lf 954870334661230632)) (node (node (lf 105014032031887) (lf 114359142055956) (lf 105014032031887) (lf 105014032031887)) (lf 122609976631495) (lf 139105067180221) (lf 1117019164512288870)) (node (node (lf 132504104607913) (lf 14899707998) (lf 132504104607913) (lf 132504104607913)) (lf 141302345490641) (lf 9482770504547611443392) (lf 9372081019704308629600))) (node (node (node (lf 10134610055) (lf 1044931879700856840) (lf 10134610055) (lf 10134610055)) (lf 12819325087) (lf 1080994218402152652) (lf 3539321)) (node (node (lf 101715631349897) (lf 13959790672) (lf 101715631349897) (lf 101715631349897)) (lf 14832738445) (lf 16980582645) (lf 1144021519413788718)) (node (node (lf 10625756967207516209176) (lf 1071941381092048922) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 16846151899) (lf 115457138711701987074490430) (lf 138551351017536)) (node (node (lf 1098979476296319124) (lf 1071971067906097220) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 134706081112293) (lf 3195163) (lf 1466508))) (node (node (node (lf 918820095354028164) (lf 114358336749576) (lf 918820095354028164) (lf 918820095354028164)) (lf 141300197695665) (lf 9372026984762366017742) (lf 14228676692)) (node (node (lf 51129505521691) (lf 7305631307199385174030) (lf 51129505521691) (lf 51129505521691)) (lf 13893165199) (lf 2023655) (lf 1008913531800387648)) (node (node (lf 3154452519) (lf 8117504229121800667168) (lf 3154452519) (lf 3154452519)) (lf 8265136760400524181660) (lf 70927023808577) (lf 8486258962213521129496)) (node (node (lf 2023575) (lf 8560226107782356140102) (lf 2023575) (lf 2023575)) (lf 9076870068535266394278) (lf 3359031) (lf 130853897633902))) (node (node (node (lf 10403111059) (lf 78074721370126) (lf 10403111059) (lf 10403111059)) (lf 1035945575865442498) (lf 141303419363537) (lf 1026927927625547800)) (node (node (lf 121508719730837) (lf 693635711039127572) (lf 121508719730837) (lf 121508719730837)) (lf 14698602707) (lf 17114833147) (lf 1026938375871692886)) (node (node (lf 1044936280432255142) (lf 13960085584) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 8265145767599913156766) (lf 141304359002337) (lf 8486529190285791756334)) (node (node (lf 16711688377) (lf 130855843250256) (lf 16711688377) (lf 16711688377)) (lf 62129454227497) (lf 3260741) (lf 13960110160))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16577708126) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 11585104751532957909018) (lf 8781695128555888640080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 66528037642281) (lf 3211601)) (node (node (lf 46731190542357) (lf 891794099475628052) (lf 46731190542357) (lf 46731190542357)) (lf 5436399685) (lf 141303419347153) (lf 1080949679992627228)) (node (node (lf 18144022454287) (lf 11812372500) (lf 18144022454287) (lf 18144022454287)) (lf 121510330785941) (lf 17114816731) (lf 1080987063388209219)) (node (node (lf 97318524477583) (lf 1933488) (lf 97318524477583) (lf 97318524477583)) (lf 70925010329693) (lf 141304224751857) (lf 9298167925027583557696))) (node (node (node (lf 565253) (lf 81372987424776) (lf 565253) (lf 565253)) (lf 4362592303) (lf 16040960235) (lf 3539303)) (node (node (lf 10671562903) (lf 120958896668764) (lf 10671562903) (lf 10671562903)) (lf 1695939) (lf 2056419) (lf 1135014319756378152)) (node (node (lf 8191210140627843104918) (lf 130851816718356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1108007568553853078) (lf 141304224653501) (lf 1144046259834699888)) (node (node (lf 131954281685160) (lf 936857579513495620) (lf 131954281685160) (lf 131954281685160)) (lf 1153045214564941984) (lf 3162383) (lf 9298276037806919712880))) (node (node (node (lf 2751668233) (lf 891787497708224520) (lf 2751668233) (lf 2751668233)) (lf 1581121) (lf 69826572574827) (lf 3359103)) (node (node (lf 1269787) (lf 14765097052) (lf 1269787) (lf 1269787)) (lf 7449731143) (lf 16980549845) (lf 1035935128759353396)) (node (node (lf 123708011454623) (lf 15838953498) (lf 123708011454623) (lf 123708011454623)) (lf 1810525) (lf 9445881521099734106334) (lf 139653010145376)) (node (node (lf 1515687) (lf 15972810820) (lf 1515687) (lf 1515687)) (lf 134156258156770) (lf 3490079) (lf 98416223354900))) (node (node (node (lf 1216014782356905990) (lf 127552476479496) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 565315) (lf 9372022478413690945710) (lf 15302418532)) (node (node (lf 86322065875085) (lf 129751902093326) (lf 86322065875085) (lf 86322065875085)) (lf 7584096337) (lf 13872528070710259515448) (lf 1135014321366990912)) (node (node (lf 15503515811) (lf 127554087092256) (lf 15503515811) (lf 15503515811)) (lf 69825498701855) (lf 70926889590881) (lf 8855446047466539712540)) (node (node (lf 4362543145) (lf 127556637229126) (lf 4362543145) (lf 4362543145)) (lf 62129454243941) (lf 3391803) (lf 1466436)))) (node (node (node (node (lf 1204359) (lf 1112519964743286878) (lf 1204359) (lf 1204359)) (node (lf 106115557187765) (lf 130856648556636) (lf 106115557187765) (lf 106115557187765)) (lf 128108608659625) (lf 3490135)) (node (node (lf 99516339658901) (lf 10335911962) (lf 99516339658901) (lf 99516339658901)) (lf 5436399625) (lf 141303419314353) (lf 954870333990141982)) (node (node (lf 52228882915343) (lf 9932668948) (lf 52228882915343) (lf 52228882915343)) (lf 134154714497172) (lf 9372081034554964132026) (lf 1144037463741677664)) (node (node (lf 131403384938639) (lf 1540164) (lf 131403384938639) (lf 131403384938639)) (lf 70925010329633) (lf 141304224686273) (lf 9298276011418640646208))) (node (node (node (lf 1006706695) (lf 84671522357256) (lf 1006706695) (lf 1006706695)) (lf 8523341883) (lf 1126030764565946594) (lf 3482023)) (node (node (lf 14429708439) (lf 1146948) (lf 14429708439) (lf 14429708439)) (lf 1925315) (lf 1859763) (lf 954870335063883822)) (node (node (lf 35736342749209) (lf 936845489851727898) (lf 35736342749209) (lf 35736342749209)) (lf 6241869851) (lf 139104127525053) (lf 116558433779736)) (node (node (lf 1532083) (lf 129755660206148) (lf 1532083) (lf 1532083)) (lf 15504023779) (lf 3326223) (lf 936847137911209992))) (node (node (node (lf 756688309476966532) (lf 1071931485487398920) (lf 756688309476966532) (lf 756688309476966532)) (lf 11806492703664705568800) (lf 69826438291503) (lf 13087506460)) (node (node (lf 102815008792731) (lf 15973056622) (lf 102815008792731) (lf 102815008792731)) (lf 7449731087) (lf 16443416757) (lf 954870335869190202)) (node (node (lf 1008911880453079192) (lf 12617777184) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 12839366271999406669852) (lf 2105473) (lf 138555109113976)) (node (node (lf 1466535) (lf 1071977664975962180) (lf 1466535) (lf 1466535)) (lf 108203214782563847118798886) (lf 3326241) (lf 12013797408))) (node (node (node (lf 783713206178758790) (lf 8191345235418162102280) (lf 783713206178758790) (lf 783713206178758790)) (lf 1859779) (lf 70926084202577) (lf 16913031292)) (node (node (lf 121508719730843) (lf 8117459183229922230286) (lf 121508719730843) (lf 121508719730843)) (lf 123159329751244) (lf 1153058410315284712) (lf 1026937276360065108)) (node (node (lf 7046766601) (lf 9445723845626832846880) (lf 7046766601) (lf 7046766601)) (lf 123710025195679) (lf 70926889394241) (lf 6641611585233067819048)) (node (node (lf 8120639513) (lf 8560289158177139441734) (lf 8120639513) (lf 8120639513)) (lf 66528037642343) (lf 3375425) (lf 135804584968260)))) (node (node (node (node (lf 1597579) (lf 936825697434468360) (lf 1597579) (lf 1597579)) (node (lf 139101174472861) (lf 15839592552) (lf 139101174472861) (lf 139101174472861)) (lf 132506789388457) (lf 3277149)) (node (node (lf 6641530511650192507012) (lf 10738565152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7046995977) (lf 1007733) (lf 1116999920575774750)) (node (node (lf 105014166282383) (lf 7674737328758622568468) (lf 105014166282383) (lf 105014166282383)) (lf 12618104422856248672278) (lf 141304224768221) (lf 1135032463510175844)) (node (node (lf 106114751783081) (lf 13289095238) (lf 106114751783081) (lf 106114751783081)) (lf 70925010214945) (lf 141303956119745) (lf 9372026976508780085344))) (node (node (node (lf 10134560903) (lf 9445453616455050592264) (lf 10134560903) (lf 10134560903)) (lf 12953575583) (lf 139104396091621) (lf 3424633)) (node (node (lf 84122774184073) (lf 936857583540109382) (lf 84122774184073) (lf 84122774184073)) (lf 15906513101) (lf 8121131093) (lf 1080971124630487086)) (node (node (lf 53330676293657) (lf 10335322138) (lf 53330676293657) (lf 53330676293657)) (lf 16846135515) (lf 70927023726687) (lf 123158187999296)) (node (node (lf 134702859460757) (lf 990906273405468740) (lf 134702859460757) (lf 134702859460757)) (lf 1876069) (lf 3375385) (lf 12617932940))) (node (node (node (lf 1171595) (lf 8191246156226359771144) (lf 1171595) (lf 1171595)) (lf 106115557105825) (lf 132507192058031) (lf 13087703092)) (node (node (lf 8043618172539877081226) (lf 7305604285601620901902) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14027448463) (lf 974935) (lf 1116999922454822970)) (node (node (lf 827433) (lf 1071944679626932256) (lf 827433) (lf 827433)) (lf 123709890928797) (lf 70927023841345) (lf 8264843990133075312664)) (node (node (lf 2023615) (lf 1071984262045827140) (lf 2023615) (lf 2023615)) (lf 128108608413863) (lf 3195179) (lf 1466544))) (node (node (node (lf 7600842271574514024582) (lf 8781650052977196253192) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 6912925767) (lf 132507192107185) (lf 878307490654584856)) (node (node (lf 121508719763613) (lf 15838855182) (lf 121508719763613) (lf 121508719763613)) (lf 131956429430988) (lf 2056315) (lf 1135023667417153620)) (node (node (lf 101716705222793) (lf 127555160834116) (lf 101716705222793) (lf 101716705222793)) (lf 140202699612375) (lf 70926084087873) (lf 9371972902526925963304)) (node (node (lf 16711622837) (lf 122059750096976) (lf 16711622837) (lf 16711622837)) (lf 7047274537) (lf 3547567) (lf 13289021510)))) (node (node (node (node (lf 1409359877) (lf 1071933686255829000) (lf 1409359877) (lf 1409359877)) (node (lf 1135012671898730652) (lf 17181802624) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1117024664621465768) (lf 3318163)) (node (node (lf 1237015) (lf 122057602990174) (lf 1237015) (lf 1237015)) (lf 1695949) (lf 2007251) (lf 1008913530189774888)) (node (node (lf 122606218076303) (lf 8117504222524730900500) (lf 122606218076303) (lf 122606218076303)) (lf 122609976533143) (lf 141304224719085) (lf 1135033563021803622)) (node (node (lf 1080969475564880040) (lf 15570796648) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 141302345474257) (lf 9482761497348356702400) (lf 8855473108646722584676))) (node (node (node (lf 11208351879) (lf 1071953477465128968) (lf 11208351879) (lf 11208351879)) (lf 17114325179) (lf 1135039063399416012) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 990906276626792528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 15906480269) (lf 16712114405) (lf 954870335466537012)) (node (node (lf 88521357631641) (lf 114359544709146) (lf 88521357631641) (lf 88521357631641)) (lf 14967070875) (lf 141304358985951) (lf 139650862661696)) (node (node (lf 516153) (lf 14764703812) (lf 516153) (lf 516153)) (lf 1099008067021611234) (lf 3244315) (lf 2023564))) (node (node (node (lf 112159649513604) (lf 8191291192222633558024) (lf 112159649513604) (lf 112159649513604)) (lf 141300197630113) (lf 9372026984762366017710) (lf 14362894422)) (node (node (lf 51129237069845) (lf 87970459942926) (lf 51129237069845) (lf 51129237069845)) (lf 16040845519) (lf 2023639) (lf 1026927930309902400)) (node (node (lf 6912548903) (lf 8191291205416773091360) (lf 6912548903) (lf 6912548903)) (lf 9298167940976811278492) (lf 70927023743073) (lf 9150341748868272947224)) (node (node (lf 9076653869361316282518) (lf 1062963874556936262) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9076843046387410583718) (lf 3424567) (lf 12617932868))) (node (node (node (lf 14161240211) (lf 936826797214531598) (lf 14161240211) (lf 14161240211)) (lf 963883583311200390) (lf 132507191877809) (lf 1080971123154092056)) (node (node (lf 121508719730829) (lf 7674539170375017906196) (lf 121508719730829) (lf 121508719730829)) (lf 14430134419) (lf 16980599019) (lf 1080981571400237142)) (node (node (lf 1044936279962468488) (lf 1044949474571255888) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9371954918371161129118) (lf 141304359002305) (lf 9150611976940543574062)) (node (node (lf 12416524441) (lf 8191345275000580702288) (lf 12416524441) (lf 12416524441)) (lf 8121032805) (lf 3162443) (lf 1044949474772582480))))) (node (node (node (node (node (lf 1106053) (lf 15570722920) (lf 1106053) (lf 1106053)) (node (lf 1126004373065261234) (lf 122060555403356) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8121032745) (lf 3293521)) (node (node (lf 46732801155093) (lf 990873291277959188) (lf 46732801155093) (lf 46732801155093)) (lf 7047012421) (lf 141303419347121) (lf 1080971123422527516)) (node (node (lf 52229017165851) (lf 103364025679892) (lf 52229017165851) (lf 52229017165851)) (lf 134705007206549) (lf 17114816699) (lf 1080987068958376032)) (node (node (lf 105015240155279) (lf 15973351534) (lf 105015240155279) (lf 105015240155279)) (lf 53332690051105) (lf 141304224751841) (lf 9371954901322555981888))) (node (node (node (lf 9463472261) (lf 8117233999950018412552) (lf 9463472261) (lf 9463472261)) (lf 4362592287) (lf 15906726115) (lf 3211631)) (node (node (lf 14429659287) (lf 130854501318766) (lf 14429659287) (lf 14429659287)) (lf 1794255) (lf 2056403) (lf 1144021519011135528)) (node (node (lf 8191210140627843072142) (lf 1071986463619268628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9076798001593970114710) (lf 141304224522429) (lf 1135043458626453624)) (node (node (lf 434227) (lf 13288128580) (lf 434227) (lf 434227)) (lf 9445746397716005126304) (lf 3211535) (lf 9372063014101892137072))) (node (node (node (lf 756688309476966532) (lf 936823494653018120) (lf 756688309476966532) (lf 756688309476966532)) (lf 1441187619047669792) (lf 62129856929839) (lf 3383707)) (node (node (lf 32437673631771) (lf 14899314782) (lf 32437673631771) (lf 32437673631771)) (lf 5302181903) (lf 16980549813) (lf 1080971125033140276)) (node (node (lf 123705863938201) (lf 130852219371546) (lf 123705863938201) (lf 123705863938201)) (lf 53332555767837) (lf 9445881521099734106302) (lf 136355548954736)) (node (node (lf 1515671) (lf 17180917828) (lf 1515671) (lf 1515671)) (lf 134156258181349) (lf 3178785) (lf 936847138716516372))) (node (node (node (lf 1216014783430647814) (lf 15838806024) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 581699) (lf 1974385) (lf 15436636262)) (node (node (lf 121506572230805) (lf 1071934784022282254) (lf 121506572230805) (lf 121506572230805)) (lf 1513271053890756686) (lf 13872496543863466164280) (lf 1144021520621748288)) (node (node (lf 11745419399) (lf 15839002656) (lf 11745419399) (lf 11745419399)) (lf 69825364418591) (lf 70926889590849) (lf 9150593952646429409308)) (node (node (lf 4362543129) (lf 15839313990) (lf 4362543129) (lf 4362543129)) (lf 66527500755045) (lf 3440955) (lf 2023492)))) (node (node (node (node (lf 1335431) (lf 129757942800488) (lf 1335431) (lf 1335431)) (node (lf 106115557187741) (lf 127558247841886) (lf 106115557187741) (lf 106115557187741)) (lf 136905372803303) (lf 3178845)) (node (node (lf 117108525703317) (lf 999883789067599898) (lf 117108525703317) (lf 117108525703317)) (lf 7047012361) (lf 132506789224625) (lf 1008913529518686238)) (node (node (lf 86441664369572614550798358) (lf 1044916484390289428) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1098999269653364884) (lf 2072701) (lf 1035953271707844708)) (node (node (lf 855780697969049742) (lf 120958896275524) (lf 855780697969049742) (lf 855780697969049742)) (lf 70925010313297) (lf 141304224555201) (lf 9371981940512506298464))) (node (node (node (lf 4764803079) (lf 87970057289736) (lf 4764803079) (lf 4764803079)) (lf 8523341871) (lf 132507057873125) (lf 3252619)) (node (node (lf 14429642887) (lf 122055186694212) (lf 14429642887) (lf 14429642887)) (lf 1925339) (lf 9224480056518695862450) (lf 1008913530592428078)) (node (node (lf 53330676293663) (lf 11812421658) (lf 53330676293663) (lf 53330676293663)) (lf 6376087579) (lf 9445872513900345131196) (lf 125355600674856)) (node (node (lf 1466531) (lf 1071965570347876420) (lf 1466531) (lf 1466531)) (lf 15772475619) (lf 3178773) (lf 12013600776))) (node (node (node (lf 92369178402950) (lf 7674737322161552801800) (lf 92369178402950) (lf 92369178402950)) (lf 1441222253865271328) (lf 110620845065368920025317422) (lf 13087522846)) (node (node (lf 6862900449933387776138) (lf 17181016192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14027448519) (lf 991351) (lf 1008913531397734458)) (node (node (lf 15235080355) (lf 10737975328) (lf 15235080355) (lf 15235080355)) (lf 12839492374438441861148) (lf 70927023841401) (lf 139654620758136)) (node (node (lf 1466519) (lf 1044957166320730180) (lf 1466519) (lf 1466519)) (lf 108203214755541699262988326) (lf 3375401) (lf 12617932976))) (node (node (node (lf 927828394254614662) (lf 8560280116893024223240) (lf 927828394254614662) (lf 927828394254614662)) (lf 6778691653) (lf 132507192107241) (lf 17047249022)) (node (node (lf 88521223348365) (lf 114358739402766) (lf 88521223348365) (lf 88521223348365)) (lf 131955422773452) (lf 9445854497302812360888) (lf 1035944475614822484)) (node (node (lf 10920940896786378440712) (lf 9445732852826087604256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 140202833862871) (lf 70926621089889) (lf 8412499016312405999656)) (node (node (lf 12953526453) (lf 1062977068696666182) (lf 12953526453) (lf 12953526453)) (lf 7584161895) (lf 3408193) (lf 135805256138820)))) (node (node (node (node (lf 1597587) (lf 9396355080) (lf 1597587) (lf 1597587)) (node (lf 139100905971869) (lf 130857453863016) (lf 139100905971869) (lf 139100905971869)) (lf 136904835899561) (lf 3342685)) (node (node (lf 7822122132367603810436) (lf 1071944681640542240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7047094281) (lf 2023669) (lf 1144021518340046878)) (node (node (lf 122606352326799) (lf 8117459186528457113620) (lf 122606352326799) (lf 122606352326799)) (lf 12618104419007622332438) (lf 141304224768189) (lf 1144039662764933220)) (node (node (lf 132503030849705) (lf 13960183888) (lf 132503030849705) (lf 132503030849705)) (lf 123710025212113) (lf 9482770506747171700928) (lf 9298276029010826690656))) (node (node (node (lf 11208302727) (lf 96766150606856) (lf 11208302727) (lf 11208302727)) (lf 17114341567) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 88520954929289) (lf 13288702022) (lf 88520954929289) (lf 88520954929289)) (lf 14027432077) (lf 8121131061) (lf 1116999921649516590)) (node (node (lf 10625756950164884652056) (lf 999883785980379162) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14832853147) (lf 115457138711704186634747966) (lf 131954281152576)) (node (node (lf 1098981675520925874) (lf 999913472794427460) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 7047258181) (lf 3408153) (lf 16577036356))) (node (node (node (lf 1269899) (lf 8560181037701221892104) (lf 1269899) (lf 1269899)) (lf 141300197728433) (lf 140203907735727) (lf 13087752250)) (node (node (lf 1286173) (lf 84671925010446) (lf 1286173) (lf 1286173)) (lf 14966972615) (lf 2040055) (lf 1144021520219095098)) (node (node (lf 6778429481) (lf 108862389141536) (lf 6778429481) (lf 6778429481)) (lf 139103053717661) (lf 70927023808625) (lf 6420223625954293252120)) (node (node (lf 1368215) (lf 114362497499206) (lf 1368215) (lf 1368215)) (lf 131407143526599) (lf 3375413) (lf 127555362750568))) (node (node (node (lf 1812111379) (lf 9445732839631948070920) (lf 1812111379) (lf 1812111379)) (lf 6912794631) (lf 132507192074449) (lf 954870333587488792)) (node (node (lf 103914386137229) (lf 130851414065166) (lf 103914386137229) (lf 103914386137229)) (lf 5839167571) (lf 8389615675) (lf 1144030866671910996)) (node (node (lf 128105521225897) (lf 13288996934) (lf 128105521225897) (lf 128105521225897)) (lf 140202699579551) (lf 141304359002361) (lf 9150620980841263448104)) (node (node (lf 12953526441) (lf 127557308317776) (lf 12953526441) (lf 12953526441)) (lf 66528037642341) (lf 3178821) (lf 1112516664597741638)))) (node (node (node (node (lf 73733) (lf 78074452492296) (lf 73733) (lf 73733)) (node (lf 1135011022429913244) (lf 9445732885811436437596) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1117024664621449384) (lf 3342687)) (node (node (lf 2080579607) (lf 130853696012398) (lf 2080579607) (lf 2080579607)) (lf 1679555) (lf 2007219) (lf 1026927928699289640)) (node (node (lf 122606218043535) (lf 8191291198819703324692) (lf 122606218043535) (lf 122606218043535)) (lf 1108007568553951430) (lf 141304224719069) (lf 1144040762276560998)) (node (node (lf 131953275027624) (lf 1933500) (lf 131953275027624) (lf 131953275027624)) (lf 123709890896033) (lf 3227907) (lf 9150621013826612281444))) (node (node (node (lf 13355835527) (lf 103363220373512) (lf 13355835527) (lf 13355835527)) (lf 12819226783) (lf 1135037413930598604) (lf 3219847)) (node (node (lf 720660063086346376) (lf 999913475881549904) (lf 720660063086346376) (lf 720660063086346376)) (lf 6376005711) (lf 16712114389) (lf 963877534721294388)) (node (node (lf 123705863954589) (lf 8117504225823265783834) (lf 123705863954589) (lf 123705863954589)) (lf 14698569883) (lf 141304358887647) (lf 126458870415456)) (node (node (lf 93696104730989123072213014) (lf 14898937924) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1099008067021611234) (lf 3277083) (lf 15839158412))) (node (node (node (lf 112160656171146) (lf 8560226073697495678984) (lf 112160656171146) (lf 112160656171146)) (lf 9445602264933595545776) (lf 8855513644349823500462) (lf 15033524320)) (node (node (lf 51129505521685) (lf 11812323342) (lf 51129505521685) (lf 51129505521685)) (lf 14966972559) (lf 2039929) (lf 1035935129564659776)) (node (node (lf 6912598055) (lf 9445669802431304302624) (lf 6912598055) (lf 6912598055)) (lf 9298154428528259072156) (lf 70927023743041) (lf 9371702677753190219800)) (node (node (lf 4362543157) (lf 8781587036667273412678) (lf 4362543157) (lf 4362543157)) (lf 9076870068535266164902) (lf 3506487) (lf 16577429572))) (node (node (node (lf 7748434236364146507923) (lf 9530605582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035941177349128326) (lf 141303419347177) (lf 1116999920173121560)) (node (node (lf 8117414157133615939732) (lf 84672327663636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8043744303020015894674) (lf 16980599003) (lf 1117010368419266646)) (node (node (lf 163834346553390) (lf 14765391964) (lf 163834346553390) (lf 163834346553390)) (lf 9371950412022486253726) (lf 141304358969585) (lf 9371972905825460846638)) (node (node (lf 16711622825) (lf 9445723872015111913552) (lf 16711622825) (lf 16711622825)) (lf 66527500738601) (lf 3195211) (lf 129756332187728))))))
set_option maxRecDepth 524288 in
private def p14820 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ba55dc4870a4610f255cc335095e10a41584ab78536186a2c0c58108bd18f621282d908de18f255ac1f509e118a619f84ae8a3314a428c83350c5212ba559c30301152ac628e84ae955f148c21b4a6b877629aa317c2cd030618ba556c29d055210ea555c06f0076077217cc2f906412aa6212847508752a9e1da843a954b1094237843a816f02ec05b4aa380720122547c07701ba032253fc5170b520192536c0390035299e14e805a94ab05e40d14a4b86561802065c32d0195288618182708c8728bc19680c90006177231fc18b148d18f61e9845e8c6f00b4032462f805a019a000c00100c918861e9827e8c3305c40ba81dc8c1b0b6c01f806e8bff134c53f4539899a292a1e6c4d307990f3e26983ce84e30994138431589aa0c52272c4cf09c9138e26784e289cf133c273431789aa0c5a268c4d10a7114ee268853a8a6f134429b45f5844628822f5c1ad151d174e2fa85d28b3f18dc2cf45c18bd617022d9c5eb0b6516b62f585ac853718fc14d45fd8c4218322e1c6210b85179632185e4800b18bc00245dd8c7a17722efc63d0c310a6e2ff829a8bbb17f414d41bf8bbe06fa2cfc5dd037d00162cf8004949f136c536441189b610422a4c2fd0a911e9626c87a483ff07fc5334a39881629522c0c4db1471097e2c0825e8b0713642c143c780ae0f1a524c4d71491289e26b8a4e819f015c06740d380ae034a06ac05701a90a0e134828284f709a413d406d80aa01b203ac05500e9151626c8544841706b4105454789b2151a068c05701a10bfe13582fe80bf014c02f405980a60162277c4d709dd13b626b84ec8a9713642a5407f836201fa1eec4db07b9289626d8a2687c3136c1f043d989b60f62511c4db14490f6e26d83da87bf136c1ef428184d20a0213ec26904f90ece13683b282a306bc0a8406f80aa01ba17ac05505e90176029805c80b7014c02d45bf89ba288a18fc4dd063d0c9e26e832686431374190432589ba0c92038c2e100e1128e25185be950f0b545434a618b0a298207cc05301f1224e16c82b0866b0cd4449435b853a0a9c1ad462b830a077230ec61d0c5529c629a8450914b014c15d80f314e101460bc804f809e001c028418d85660e74178407180aa00f40c6807091270ccc25745e1837e17d42f045bb8c7e16ea2cec41f083a0eb41f0413b8b9204ea274c4e90b39222e449888b01b62292314c26b056109360d6824c8c2b1b6c37385590dc517ee30a86290bf52a8628281b8953f00cc0148046953b0adc1784a9b8e7a1cd42ac8738841306b410445c58c42171254cc0a5150516c631785b0952f05840c84207835a081a549c2bb00a62a4a2dcc5b90c7a171a54ac027009517362f585cc94df1374537407380aa01ca549c0f300bd2a46159839f05d92a3e2808206951b09b42574a71804e016a14cc29914e12a2e0198a468b9718a42e546118c7e1842191c4dd064514be262852e9513015c03c83c6950f0154019806e950b137426c837e86f3137426c83788b7f073425683da8a2f18a42df40618a2e148425740138026002415e80609507012c02481fd01812a06089811503b929fe0ae83cc8bb70aa4157837a8a9302a419041f389b208f42ed41b989b21522046c1ab011a07cc0dc4a5989160bc2300c601053513c626b84f089e7135c279464594b2191251ec4d7147929f620c8a7694f708dc2c08262840b06a4063820494f306a410246478c8e191253bc4d703fe13ba53ac32f021a0322539c1d304c529c603b80c894df0be419145e38c8e178a208c41114d925f64be8979050a25d2536c16307b929a61198a6894d70ee42574a5389ae07fc52940b3816606ca534c161032a063a533c4d7082e13ba532c23504c5298e0b0819294c3135c0ff84bb083213ba52fc24108bd097e0fb82370336097a52ec4cf096a0c54273860b94b2182a0d9c1a70365296e26c84fb0a8924a606e892894b3191c31845d183d6133c2e84a57835a141c10546358be218b631b86348be7130c29845d182de139c2e8862d0c7116862d085f28c4718b43114a5589ae12f451c81c509dd16de26b84c103ea13ba059c0b30bb216da51cc3ad07b9176632185d88bb7141c2a445a38b46176c0df45b5816606fc51c85b494a712ec27744cb899606ea528c5ed048d1e9e0d684d90a0e12ba0dbc1ab036d06ee0d581ba8f4b13ec2a343c7866e03421e0c4db02ca0ec41ed40c38782126c1e340bf8186071c05f41d1838607440be47898f121e942aa87a68b07160c11b854881df03bc12dc0530056016a128c25b04a207722fcc62f0bf10c6626a831881f30aec01580f900b5293e0fd84f284ff09a413f431189ae07fc279430b861612741884a4d8932129c1844a4b81220c32524c20109e5291e02a8070945b014c5164a4580620b1c0324a4389120bc22eac63f0ba9290616a82ee85a70b4c23b82ee947f120421d4a3d897613c251dc179009528e632385da946f0a244f54a35816204da519c2b508e628c616982ee9457090c27d8a2a8b4b18f42d240b7816e0772517c63d0b7128b615b805c85eb0b5403842f385e60a7417a431585ee0c52515c4d906e615ec2a44a2989b6058c0ee424d847a141c104412f844e04bc1264a2782d20f82512c16307b5288e053832082e705dc0b981dc9443077c12443cd87560f32270c4cf09c1) (q (ReplayFast.packedGroup 6 0x5a44ed45af973a16bc2e04b9d865a0c0c06e834c9737129c5ccc32306fd189e14d86268f4b15f43d24b978162246a56bc2370a9520c618189608c730e0c41846238c4618e20e9c1d315ad2e5607b8058972702940ee4b83872a233a559c2db1705008606d8021016201dc5594b7385be04745b980d496070a1445b49db8c1a2c0c579485f850a2792427c85f050e0a54427485f93b60a2442f4b9191820a1c45a4b7d96fa0a4c5c7c29110c92e3614888c880f30cdc03c4b8b830e01cc11a81a0823f00ec08f4b8984aa08825c3c2a1055e10f2315c03d0c552e160c38072822700fc30681130c552e0e26d84dd007e0a0a08ac187022a01b243bca29009d09661c1838f10ed05de12c8177034920d62968438906720cc236883492df0e0c1c7896e9703136c1414a2995e6061c30682db159200cc0bc817504fe09f425180ad14512ae615c8ab896ff21a4236886a8ea30a743a84b7d93ee0a5442d4acf8656108c5674b7b865a0cac4a04b79806600a451d4b77835606b410f4a1f87160e5450f4b7585be04740374b73801a01ba314c3410c512aae24c84a507852a065408aaa96e300fc16d827e94e30b245384b6f89860f0a595c25303492a7e05a8a9e95970b5424d4a218a6a1d2a268c3b50a1e10e2045c0db1595007600e808a831b12440c6402380462882116c22d09a12a3e1678b2a85770aec5474a6f856e017a273c1e309cd17fe1f585fe811b131c04640a7814e29ba2a4c4dd0a9107fe25e81fe8ea30aa421e473d8e9e1cf42b3875096370ae458d4b6d84aa06925b5c2cf16612da61688a4296cf0b3c1774b65859e126a5b1c44b06d52d86014804894bf297c22d4b4d80a2123c0bc8b4d05e52d7e1678a909513039c5444b5d872e0bc224dc2b509120bba20dc4f1093612f41f0841a96b708042784b59859e09f2541c02700720b3c5414a43856a290a563c02d158d2a361358a8c959b03645664b5786e606e2032c10b05960e1c195806496ab0b441784b5382860122564c0330c7d118e0858ac888bb118c154845c95cb0af402d44b783ca101425b857115c905be022816e96a312e40d9431188320c425a7c4c7036d28f62c481fb14792c9625b8b24969b052c0d24b4b89ee29e25a4c2410a9508e611c820a89a313e426849438216250a5a3c1f1099523c62438525087923765a388dd020e23c25a3c10d020a258a518c47d14612d1629688ca963714b421e465f84d209ac58d45778cc6197c00d43698aee28f2055c23f0092012c0558a99017205840ee406580ca0da230fc5ad0c3d096e072825a96330b2c58c4b43856e03ba5a0c39105cd2cfe1568464946b037c51a431385b600fc306827d02060c4c1b44a678072012a09ec03314ce04f403643c1894e1264186400f801e0f0413f4b3d859e2cee01c827e80cb187c2d6806496730a7402e4b37800e28b259ac03305e92cce0138a2c95cf0b0415f89d0879f0a8457343ab87560f3a598c481056a0bba597c42505720cc455082b0965b0cb406d80c88bf70e5c176434b8bf60d2a595c2b705d92a0e024827d014e2a0a17fc33d063601f417f4b2984a60672593c52508710c560518314964b078c2724b23856e2b12590c11d01a92c7658e89c2963f00fc16d827c963b0a4c4334b1b814e0c8a53ac07714e92c660868636962f12d4272459f86e6090c2a544cf857603f402d41ed899e07b404f859e962b0f4c22f818f007e0c84141451f93ce270c14289f889d3147c2744b139622275c14989a696230a2414689b29617270c4f3828910cd26961618066908f2c2c4d28846866b11c457642c787720cd2035c2c300d100c601882c700d5269614a828f13492b6625b8ad8961f136c26c845a961b010413f4b0b85160a5c4284b0980020322583c03904f92c1619582bf05352c0e11f819096030adc17740ab815602940244aff804e110257ec2d505d92bee29a836a951f03f402f461784aa06822e0c32d151d16be2e0861685330af412d408b8162036403b808b0b5e1694517829894cf009c5338a8a88830af402e443988720a8c2204af9850a0a2442d45d182d20f6a2c1c045080e174227fc4fb06de160a27ec4fd09fe0ac257bc22f0a6d2bd601c862089cf12dc2734af3807e0b6c5234af1893212741b7832103a606e2577c4530a95023610b808c95db109421e4aeb89f606e2175c481056a0baa198c33105ba0ac22c0c2ff0b012ba6210850f087903ae075805e95cf0abc21d4ae589c618d41244abd81e62b0a2c0c441087613f455e411785be045c0374071884a11d40c582e100e2160421d437b85be0dea571c32d05352b8619e812695bf16b430042098a02082256ec62b023f047c0374adb875a12ba56cc1e309c52b5e0eb8190959b01dc5664ad58a0e08f611e8546853300b414c4a9995320122569c1050c6d05460b283b102a12b460ee80b9153d2b3e16485dc8c5701bc3158a468b6716cc30b4305860a2afa315c23f0c5501e6073807901a52b36083832f019116e62dc813695970cb40828a7f0191173e2d185cf02dd224e134889295932b1c09b85cb0b512b1e1658ac68533041414c8064958f042c0324529857214a4183835e8c430b643104ac5804e016a449c42511252b0e15e805e8b6316c42de4ab589822ad2560c095099a025a31fc2e10c7d2afe2148abd884e) (ReplayFast.packedGroup 6 0x11fc1c944a591ba24ac4a188d687270e4c55f851d077610e21c9c43b087a0eec1dc8bc2864b12045b3429989220bba13cc4ab094a0d0a127c393071a281a052c0a506e60492125c02b1459049e2218a2481cf21944e040af8a92006c13c80af064902a61cd80a880f303dc14c4041951201e40738041024d07c60f88b4e837b093c0de824a8c6b092431a8ad88b73041c2dc484f95e6213a4b7c39112dd044e5598112843303c410c49ff856e28c22fdc2b30bf5165615e859493df0b445ae47cb890e2c9a17cc0ad05f106be0d787ca8fff1f343ff48f385b22c52475c1110c1916e6566838b01b202c42dc40018c0a000430147e787721f9a1e3c63f0076062c23c8b8b176d01c631f803f00e1063e52f818e80f7116c52f8aa08083010403d827d015a0f1a17cc37105f100ce543803316a522e655a809490ef23ac14388f28f53279c1438a148f1b115c12085468f170ad415b88ca817702ec456478985fa064239ec73d0f1a1e243d4878a8f1b155c2af85510f191fe625585be8f5315c42ad87a88f17155c2a7878a8f53159c3d447f1970e0d72000c5bb0b4a00022fdc2d10bf514fe08e837c866b0ce419d82af05ba14fc23883350876116c28e8ada8b2b149419a43b18c1a2bf41b88b1e82cb05941d883dc89e307ec25e859509e11fae3a1874485fb291c11f806e85b70ae4291833482270b6c08940a9856e2d5203fc2fd015201fa3f4c4bf09e11f7611b82310a191f562dd80c88f5705b43d547cd8f7628023e4c0f115851eee3dd880a8663109415c83308f772bfc3dd4219835a06ac10c47c381c62b1210cc25504310c861908b1e8f63009c02e41af8f8606bc3f882930f6106be3dd8053004e06bc3fc47c581f621da3e1c7bb0faa1f3457f89ff15fe1ebc3f487c307220b0c3e486370b52172c51a87c500562b9407b87dc8fd31fa445c87dc8f9306b40d88103020a042c3e489ef0fd528064ff87e48fab1f543f2804713ff0a4c3d747f98ff20a143f849f7805611020d7c1af036209a453649f1867a2dca4f7c33d01a9277603b808a917303f443bc52d16ed1f9e1dd8ab88b3316645c788488b330a4c3f344e9852622b21ccc48d063a0c6c1e883d50731094e12984f0873309441cc84e9095e14f42cc43af875e0f6a1c3c9ff070e280242fc29110511f9e14b89c08b6317042d88020858f0eec16347b580562e5230cc0e91585082e214820a883b0a34142884886f70b7c56e4185867a04741bd40b5890e0612055c0b5050a02aa139c2b9174d0616291843882eb041c566832f10bd02ae055828d016905c61ca846d05cd05060b98b2a822b041c1b540b7867a047406840b5936609cc0238af88157011c424406d81d229ba028c48f1601011e02380510fcd011e02380510fc9011e0238175005200cc0368b39148d01b60148033030a061c54f80b50c31011e019806d022a05d401380ab016e011a055c033022a05c430c406d82ea009c019806d0156050214ec469089d04f6154829d157502de05b8185027905d602888ac82e305c40ba8027006604540e781db16722a021e0c285052227c2028c051166601440138033009605e451483c0833f067c501828713b9067e142829113dd047e16f811e8283009c0198b3900dd01b60198a9900d902ee45b8287119101464658acb15fe014451481790a5d0146028819f15fe21dc2974051833e120c5b4814115160614019811515fe01445dd80bb0f6a2a020a0c2db02822bfc2974141833e120c20e81850282014220ec48305b600cc0cf811515fe01445dd80b7178e1ee20cfc41d033e2bfc24d88ba883b107457f8b8c90bf16ec30d836a883b2de40cfcaff05aa0b6c29782db159205e42418afb033e0ee4512848302f22f2420e452f97220a1414888b8878327dc148885e86b714bc1e0835a828300cc036814103452b4629a8744953f2a7c56848319062240a05ac0b500912e9e2968ba69793069451e875096f305e4019804f16f22f240374a1f8722287a5e5c39313f914be153829d06b614bc1ae4bc9814a120c06081f903492f1e14287f495c32b840694b2d8606282a000c10500022cb25acc03916b12db60eb81c5018121ce0e281c30325096612c886d071221ca5b4c17909062db21cbc39716d12f16157835e88370bcc5dd82b3073a0b4c20d859c8b030f3c2c04bc38a2612ba5e0c34f0406143c10e4afb89062ab2086c2cd065e043457d4bbf840203025dec23708c1049e11d81268b3314542cc4bbb89b6135c20e4bb9891e2d9a5dbc173033d2ed615982ee96bb0acc5ae4bb387020bca3a1c5331536156c2b0874295e70a44142829310ad21de019811515920b6c5598af310ee09fc0c284a3016d2ec6430828913c12ebe4fd829310d12be657c8b1310a12eb64fa829310c528de51b886a9757282414389e090cb2eac432828710a121964328bab852a0a244f24b0d854e0a84177485f90be27de4fb828713ad150626b84d90b3506262488baa8087123416c83d300862c340c4817280871234021445d8c520352021c2d907a6188420e8b0d008613ac0ee81898312150422e4bab87420bca5d4c2a5053e0bc25d3c33701da0d725d2c033166a02ac5434a5985660e7452c4ba38512279a502c3b7142917ae10885ea93bf281414389de974305a41ef4b9f807e0b6c13f8b9d95e6))) (q (q (ReplayFast.packedGroup 6 0xa941198bbc8e4b1cfc46541f386e607ca1b7c26d04d20dba067c0cf13851c7e108866687f70fec3ab471d812a0c320bdc011054a05ea22ac26d04d2115451240cf819e25ca38dc71b0e561584385471b8ada155438646998d321c9c2b9870a8dc71bc41a9c4c506a51b7e39485550e4d1aae1a586990ace15542cf87288d4b159c33546998ace15b438446758cfe159c33a436f88a60f6218fc36f063d0fde38d83f70e1d191626c84fb1519153e15682a50a7e07dc3b9846487d30fa437644478a9e19aa1f9c4470d550f8634c86a484230fcc32841db84da0f82067c1db019e22820edc00b0881033e371834b055a0a9432287ef019e1fcc23a8b0e819f09a43f084d909ae076c26d82ab054a005c1e584690e321c6c38f84890a9e156c29a871d0dbe1fb412a8211042a2a1405580ce8c8b1b8c39284890c891a8e3bd871c8c8b0a7c005805d04d21a8c14f800b00ba09a432241238096048a351c8a9051622aa34cc6990ace1a8a3bdc71b0ace1b7a371c34b09061dec3718725836217e2371c2ad053e10f426b84d90efa1b8c39287210ab61b823bec29f0016085402d87b68ef7002c22088a08eef0ab415581fb0fba09823afc75f0e461c842b386e08dc71b8c2af85710e511dbe3b7855f0ad61caa3b7c7250aaa1c8a371c6e70aae1b8a3b6c55f0cdd1d7e3af86e50ac61b8a3afc5710ad61c9a1a5c9c7069609a44f5800b0022262451d89c7050e28621f9c3f30cd51d7615582a50cbe0dfa1f0c4bd0785058e0b183e08eb7199c224866e8eb30044005804a8eaf1c4434f84050e251cfe14f800b00b91cc632a866502ae1942000c391000117e6156829f0bf11ae6266830c8d6f09a409146738032002c00880170aed17a634d86bd02ae1bb21a5c269146d0bb615282ec838f071c539406b830601aa011c3030696008a2e1cb7d1365164e4148289123108fe0fe823e8a7f07dc0cd8a7a888f1ae42b386b6888b0cf416f853e86d7027c11385a283c308cc0ca82628167078404184b9016508ee2c98a7c831b2adc1b540cd819a08ec0c643dd83fe10e2070cb4b01c2170c2f4431989aa06fc2fe8318821f031c087408581120214339416988b605a4230416582ca0f74136801a80d30cac161839114022c14223844500d2187c1b540018586000417345cf844a056c0f285ce862b1094237845a847f058411f42af8a5a2c6c15783148e5f1e443c985670f01184e2378aec84f7137426d827a8c1711d45764601856a28fa2fcc5c508791776289851d1519171628d852b1519096e15e825a821f08ac53c810f0b8a17a2294c30304ca0d3430786130bba17e42108aa7004513be308829b15d20d3a1bac98d06ea265c2778291133913be1ba899711ae21040bc88a3004e299c4ca828513190dd61ba899e89cb122415a877686eb0dd45b2899486eb2634144884115fe228a17dc2fb06ea0d0a260c4f7040912b63ea85a6893f0f2c39f43bb85a20ce41584305856a12041dd849f08790abe1578529060902be0298027015d128e17e812485a70adc16943c785c20f1a24fc51b095d0a3625a828d0c16139211fc23f1725121e25f8b5a841313040fa81ba831b084c104413d827a06321dfc50314b610f2192c0fd0a5a1fc210cc0fd158506c63f281af901606bc10c82b503620a54192880686a70d4c18442c588460b1430042198f761eba0d8c2890fe906be3e687fa835b1e2c5184191835a06c419e8b2082f7051403740bd817a1f6405e817b0fae1204398417b817a1f340c8817b0fa5064605e87ce82f706bc0c887c902f5064605e87b282f70f8c0e081af090a072c25484730a8e02f40e68191094605ec0d681ab04c6086c21a83bf04321e721dfc1ab0ede05540ac876c84330f8c0d78473094602f40e081cd02f6127c24284ef0396064459a87ab0e5d06be3ec80bd817a12243df80bd091e122424f84ad077e07340e08b3302fa1244277847d09460fe440740bd8952127c0e681cb0382073c3ff848308ea121c3e684a31002151c27788030ffa1ee44cb8aff043201e43d6817d035e1f1c05e816d01621d6c3af875d089a156c3ab81990eb11de614389c28edf070424f84ef0ede1de43be877f0ef6156c1f988108f3f0b543c582ec86db0db457e479d8fb6060c3e047338ab619aa398c7cd0fa51cbe399873107ce1cba0dcc377048602b40dc84a7064d14362868a8c8eef0b441774315862a2c6a3b9c2330332098a3b8c771125224023b8c0db01be23ea091c123109e211a02cc02700b1191629788b08c57076431544e1860623fa225c29f055a10fa102c22b040910de1528b3e880f112c57b44038ab21384200c64504590ffe15e843687fb1244178431585462f12146c3670629048e427884b13560a344dc40cf846a033c09143fb876a0ffc1fd43f987f20fa420083fd0eed0fe61fc83f107ea1dca1fcc771080e1e7a1f7c3f907de1e74201879e87df0fc41f787a087f30fa41fc83fd0f45033e57080ce87ff0ffc1fb86a087f71a8c39083fb0e25212e427884a868f0d1c4cc4a0383d629722edc45703211166157837f0bb61164120839b0a8d0c4e19583129403042c19582c30722169c302861b00d22d8c5a049438b5a2b1a46ec2d51485235e149898c8a770d4c185422f8896155c11784e30c8a14ea281c5030a8915261328ace8727) (ReplayFast.packedGroup 6 0x5243264095846e295a049c37102490116022866d088e0d2a048c1ef04620834130408784d614e2026c00b002209a40258864808b033c1a58093008a01340428087012a13c404840958696011402680850aa2024c06784f10479021e37a85510de1013602685510aa61c1a026c7230aba1c2a022c09b008a1c5404981fb019e09bc3f486f4808b026c04981fb0a660d2c15682a504d2154c04a8701156a01140a58a490ee6197c20786b108ca1bec387844d04ea27a2022c09b0d860214376800b0022005c33d8099010e289c20c804d0d3e011441240958696154c04981fb012a02743f486ea813b2ad404286bd012f0c443c840938a66020c067834b0dca1b9c2a880850dc21b6404d826f0db9020e067834b048a020c29985550dce156c3b7808501361bd4048c26f0e29020e041866c811310241b74085801609ac00b8487097e1fa404881f50e39020e1a5856d01061a9404280890d061c6c30a878d013612643808a7d0d3a02741db81570d8207d404981ba8113021404186a5019e029404b80a708aa030418f824108ae1e342cf854b0932141c1b08b5b14fa022411380b30d361bbc33b86e901421b32059c26f0d3e1c3c33d86fb0da202860f2815d014209d40d48318814f025c1a5856b047a033a04bc34b0ad609b4135826903fe12f451c8b5b01361dbc37886a10cfa1c6418f87a703ca134c0ae86fd0da60bdc05081a9044606fc2fe8275062d021604186a5069615ac06780970166029406380850ede026c0604085869615ac06782ad054a09a418f81f30b3e021424c8b5b014e28e404d845e814f08f422980e104de1ac434f870f0cf61bec36884d307ea029a070c6ad0d361bbc33b83e90dd21b3426980a7808a028405340c7819e07fc060808509320d7453b40c18e2e09bc37b40b3869615b4134871b0c2a1abc0dc86f906220d2c30a869d013a07940ad83e3081e104c3818701076e09d424383ab0cf218942e9816e812f1a941a5856d012e1854357868f06221a74059809d813a026c38040b38696185438d826d04d60f8c207870309a60edc24384bf0cf21e9c04f80450d9e029e0d485ce813b1a742db86c4812f020c35280970622020c35280a5012e026c067809d0d3e054c55a86c2813b09bc04e40a584d612fc0488689061102760aa869a8137104c0ed40978d4a0d2c2b5826d04d61a1c3b786b50d26024418f82250de21bf426a80950e2207fc25e86a116b61e9c0f2815b0cfa1b4c09681a906d6294204ac26f019d024613583550ead0226348826f0d19020e1a58567048a002c00b80d701060204052875f0d32156c36f8091012a19fc5608097036a04c436a822301361a54121837315de022204dc26b018e03841a283088123035c1a580a50d32156c36f80810ace027434a812b0136089c04886c903be2d442ec85ef048d026e095808101ae002c00b809b0de606d41a486d50446031c07040a581ae002c00b80a5090e2ad404d40a581ae002c00b88b881131a8c04484d301ae0d2c34c855b0dbe09143af80810ace09b41358345060e1e9c36a81a904460294048867f03ce04c407080c70d2a1aac17c84570dfe0fcc050815f0b69029604080d70016005c364809503be2d442eb85e309821a5404ec24302860292044c4d30696156c34c82450ebe159c1358309149a1334578878d0d921bfc1f981a703be2d44112815f0bae168c0518695010b090c5ab408381060274060834b0ace0c2c04480850d9102261a586990ab609143af856704da09ac13481a703be2d442eb80b30cea029c37f830d09aa1264264878d0e260fcc112815707c210440fe86a30112057c2d140b38696159c34c855b04d604c41868af10dfe028405940c181ae0d2c2b382ab053e0d7c37983490971027604180c1156a035c386830b069615ac06783cd013a106420985e909730a7c005805b110d027613486f10692027448b43cd81ae1c34185834b0ad6002c008835d00950ede067834b0c2a1bac209826f0e010d7606781ff083208f6388826f0de1030604180d7019e002c13480c11112164c5728b23033d03061438295052222144118b231229027614488268107020c55a86a4810b035c155829f04d61ae2041c0d70696159c12280cf05560a7c136826b04d202141a2835d06be1c343af855b0d92069c0ef84b9010619d405386ff061a135424c84c90f1a1c4c1f9822502ae0f8420881fd0d46057c04485a30bc2190431283b70a220f3427b8443047a1b52044c09d014603040a18694810b0d2c2b6856b0e560c2c363808516b6022425e83110bd30d242f44089810a09a45ad8a49097a0c4420785e901121afc4f0479182ae1a6a395c5670d92022418586f2810b021435e80830ced1b1e37880890d8d1b9e38d86e70dca154c36d470d85560a7c135835f097e0c3230ac6150e4615d438546158ad615b4383424d8e1a18520dac26d04d609340da87a68dbf0aac00b80d303e603422adc6df0ace156c39546b98d720d7a3c5c4d909f602f4546477f898a1df613583088ef709b425e841307791c363bd870d0ab61c223bdc5730ac21ca2362c1570d811a96352834a863f09ac134831e8d7f09ac13486c10d961b1413a831f0d7d1d5e25f83088d1709b425e83c48d130d2c155829f001609ac00b868b06be159c3448487156a12fc38e4727855a)) (q (ReplayFast.packedGroup 6 0x2463c5866e8113011432c80330a4212ec1a5805b8ae619aa025c0330032002c00880170c9a15dc3bf83470cb50116022804b12e1011601980450cb6131414f800b0112016c5a2877c80970a7c005808900b6011401982ad055609b400c826b00220a9400b80910b1a15f42c7825d04ae06c432d85770cde193433484c50092028c25784db161e0de402540a38556005c280851501a6222a048c033019e06bc04884c50c8a19bc05180330696156405340a38146198a059c03304d60d4a051c03304d60d4c048408f84d61b8a026c08f00990246022865a809b1314026408980660114135865b098a0d5c184404d84d60d5c187401584da09a400a83d8808b0114019826d0032002c1358011002e01341a5809109b213ec04480a30aee030433480b30ade12bc087c4bb0cd50306221803309f613640b5826d04d602f422984af0cce130c25d84c70422199433586550bfe188c27340a38066024411b804d15d60d84044804502d60c0451584ff0c9e197405180c10cd2026c229866b0e3e280a060c033012228ac32784ff0cba028c11b804d15d60d8427d84d9008a05ac136826b08ce02cc25784c309760fec501866a816706bc0674091809a0d2c019866f012219a42ab80a7947a19aa048c03304da024404ec4c3086a0f12048c301009a024204dc09b019d013602280330032002c00880170b1a15f42c785890cd219bc2bb866b080a07ac25a8049045e100c3298657046617aa025c75b1019012602680c0808b0c040198651008a0224024866f009619a404e858f175200cc00c8017001600442c7857701121d6c17289fa813b00cc1a580cf0aae19ac5298417012d012e019819b0b1a012c04840458ca200cc1368269013a02f4208858d14c2153c1a5866b014e011432240a78cde10dc2ac8a6902f6198a04ec651060200cc156829f0032002c00882a5002e19a404e801508b610341778097019e163c2bb82e513650276393809d03ee00cc156826d00220a94134857d15d6033c131811714d2117c527840d012d027601982ad04da0a94134819b032a118422f857d149e1034048404b882a10d424940458066125c05e825f0e7e171446540338066002c008804b013a02cc13682690cda0114053848b090a11ec1ec8667021e25e44ba82891075043e0198651013a0fac108877b0cc901361b08363009a1972060c3650c9d0056156800b002a0044152801704d205a40b2845a806700cc04e406580ca1c84032871907ce1c42032c3f707ca0fb4389404984da09a40b140338cda03041368269082202f40228049021e16441ce83a1073619ac333800b04d20fc44048a0f13822794504896501ce09d413b8065006621da091c287129d043e14f82ed009101361358269015a0c9a024c10f018209b41348411017a14cc156800b00220a9413486670d6e01240918125047e1194329844d009a27544d7828b13750496333853304d609a4327875d0b7e197413a83671352276414889ec824709a426e84d70cba19ac13a83f10fed043e02280c104da09a420880b30cde15fc13486670cd60fc44be40e18032002c00880170cb215dc09a864a818319b4022847f130a02ce060866d01c205e405380b300890386134826d0182293c333866d008a031c334829f054a043c17780e0821f0fb41f2866b03b61992070c2690cda011406382ad053e10f40cf89d2818f0a7c0058269091a124402e852f115903063368045053e0a94060848d0eb20bbc053c2691626029a060c00b002209a409180b3853e0a9414c40a795f22122019c0331749029613583ba8143099c162409f85aa0ff204cc047108100ce019879e812b0dd44b84089846e1e92043c1af0fa101162878044810b0a8419a40839776167203ac2c102e101361e089de808b0114042866a808b0d2c02285630cd101160418095008a0aac1358011054a005c134804d03ee066c29f81e1038e098c11a82310d2e01d406a8b99094901360428083012a021c04f8651019e002c008808903f229ec0258269009a123c57c4089811219ac259809902b6160c3254099896602640cc86710d6605742c1409994f607bc04c81530d51026653d81c5046e176a043c0850106025402280cf01321ca406087170d4e12cc05087730d76056c0ab86cb010e160c34040a18e2e1a9c0f780a08133020c04a809903de1cc204cc0cf001600441348a7b0096024457c823708fa2b5c2a385fb1499024604b80ce810b033c04880850132026e04d809681330244042808303f6135c04a8045019e02643bb8261039608dc54684bd018102860ab86ca81330244067808509ae06bc2fc868b012f1994137865a81230d2c00c800b0022005c04c8083012a026c04b80910a7e02843284091813602f426b8083012a011406782ad0556030436584bf01221432050c1550cc9025e0418095013601140678097060209bc060853f02a61a7a04bc0a1013612fc04b86ec8143020c11d81530ca1027e022866e812b027404a809b08961c9204ec73f055a0a7c21e88ca813319a42b485768107020c32c4095810619641a5866b0aca011400c800b0022005c2bb834b0aca026406b81290556005c0a2814b01a2193c337864b013a025432b409d813e08dc1a585630cd206a427b822b040a043c2f3836103da2b5c57784570cce057c32940998ce6) (ReplayFast.packedGroup 6 0x52c0a9804b857a109402982dd01020ce42378b0f014d008e0a5804b0b2a01e415e8131025a04ac12c80e510a62154411832b024e215c5528613108a0ed42878022824f0a4442240e58262052c02581270256165402982bd1126053c072412b9626052c025859500a60af4449812b029f0b64212846f07a601ea095c12705260a5c4ba412780a60af444982d90b2a109423a8aa90c1601ec29583d307ae0f0a025c04b02aa012c58940e380a60af444982d9084a18f423780e2809b014c15e8893067e0d0416c842508de0f4c587807b14d60ffc28e804d0c51049602982bd11260cfc1a08ab308de29ac1e740e5906e0a4441d40e387a602140b38124810b0b641e983150506141417d4067887617cc5c3404b809625c2026c2d907ae0ecc0a781248097052c098804d0f9a2b0c02982d9084a11d458782bd11262e1c043843b098614c4042804b024e035c02982bd170e021c21d83290f9a0cfc07180e514d620fc03382c302560a44437412b825614a442f412b872218e2033c291104101360a58ac301ae1f340a5805305b2109423a8b0f057a224c5c380870876130c29880430296014c15e88930f9a0b642128475161e2e1c043843b098614c4042804b0a1e0a4c0958425161e1f3419f862914d60eb422f818102ae0b0c01680670b4e184414b89cf009a272a0abc29711c5049e02181268297052c45d4155825a04c44284089884a11bc58782b901020224163809682a704c42cc414d872222520a5c4e90262205a0a1c14b0526050a0a5c12d10a10516251806e828704b44d341358b92171c2dd85a5161104c657f8131117504ce5c688ac826322b40988af5171904c609688b6825f04b44eb4085884a0b740428080825b04bc57f812c825f024445d40a7814e29ac552412d81222c4442d412b9556049e13c8343093a0f0a092c18f08bd005e00b89c2822f1e24523410f8a9a0ea204bc2b908e2025a080c8191026152440d40e182061172067c81d008e220a066c869008e23da04ec09d11f1032e2568a44818f144c2cb40c1852a21a205ec33f01a502ce4938aff105502be00a8970814f0b7419d842b0101028e2118ae2813b011c4384097884a2aba048c091012d026e5df808280b303a402c4097850a270a048c41d050a01c657f88ac80970af402580708017002c057408f80160cc2046c00b0fcd02260058b2e810f002c27e408180160ac200dc00b003501a64b7896c80cb035c294406186060d3202ec4ef0b4d016e53f80ca809b0cac1c1834e809718fc00382e108f20f1c02e82a3161d01263138a70808b092c4624033821601a200cc53d14d5005e5968922802b03a45724011850a25da005c011002a002c04d800b0022005c067400b8166002a00bc097018200441a58733002a00cc2618090802b00441a580450066196433480150ae219ac25d864503820da200ac0110696011432c876d0cd1004600580330a9a162c2c3857b0182004400a81e9002e131c024866f045200641244049879209b41f183c300c900662f686470be218b40608229002a07a400880330016162c2a684e3092a12d429b8449011d005e00580330af619bc0608229002a00441e4800b0066161c2c5854d0caa07a4136863507c62dbc0324015801600cc2c3866a8023002c01985870cd60044019800b0b1619a2008c0150022199c00b80190182002c019857b0cde19543288229096d006600b840d0caa05643324017801600cc2bd80c109b6131c136826b035612bc28080a709ea153413480170c62191c33784070a6e049c32940178066136c263826d04d606ac2578515018207a42a684e3096a293432d4011801600cc2bd858b0021005600580330af6162c1f18011802a199a005c0450cb2012401980190016004400b8577009a0d2c291804a809b00cc0518573021d012e1a580330092149c4cf404980160a7c02e803304da09ac024804b09ae12ec044834b03621774030899e8097006400b800b002215dc0228659006619ac2b9834b009619540d584c70c8a031c2cd404b808a196433581e90ae600cc592863b0b4204bc2fa864f0cae0334326813303790126024826b008a016c1a58541006609b4043806112e1012602d834b0102012c01985850af2030404e80bd008a00cc155826b054a0124066814d06fa01342df866b0cde193c32d808d0cb9012600c800b0022005c2bb866b0cde195c024865508022c9205ec033042e07c2053c22904461b5a04ec05b0066012c04e82170066131c1a580bd036e07242ee88ca813b00cc136809d0e6102360f4828c80b70114046865900b6198a046c03309760222040c11701020226051866281030204022803304da09ac1a58971011215040438060811300cc2c2866a8103045c044834b01022242044c4df008a00cc12680a70c8a15bc2b98088810300cc025804501c2013404686590a9a00cc0f4865b0caa2c5c25a86330bb206cc04081010a4a232a08bc0330976045c3358663069601142b98658822f012c08b8033098e195208bc0330a42040425d866b010215342588b2503c618cc2ec81b28183011432c40a7808a1b6c019824d0e1219142b880bd0e0d022605e86e08097012c0438019002e002c00885770112028c1a58033055609b413582a500c219141bc866f00922012051c0450cb200cc2ba85610cd2)))) (q (q (ReplayFast.packedGroup 6 0x2444bb407f852620e203dcab30fc1002e5838b3b02a2002a03ac091116d01961c5889480c30e0c430404b972e216a021cbad137d0046032889d0022010c15c806501d6266c07c852d163620d407e804d00f6082a024c2cd15a5004603289f500860194008854d009203d44cd4049804601940088963115e284c02480750c06223c44085a5020a01aa021c065002215340118043074e021415e8aff077e01fc04489b713fa2174030825b123e037c18180b1013215343b2804b0ec2121c3aa406195fe21745bd8941004227dc48f402181b601842d980208113022430c899a813303a44cd408993ee2bfc15e8089019a03ba044cae713a2272449b846d0ee20cb438284ef0c0a01d2042c065117e0194008854d00860e9c01180cd142501fe008896300cb0274032801100fe265c087827280ff019404c807f019e03ec21182c90a6a09941c68089125901fe04e809900ca00444cb854d00fe1534011838d016614d41d4808481130cbc083818c810b0ae42a683bf0a5a2e1c41a808906b21e6c2648563010a094c3cc40cf80ca02642a68011071a027401189bb0a6a265c01189bb05921f8c071890b02ea03d4499409d80ca02744cb40898a9a049c3ca824514b62d2404483dd0339027604c838d00ca027406782bd15fe01e4092853505922b0c06b80e9025e044c48e8175127d044e132852909de23f430d8114819f019445d40b38046230a04ec0110a9a0e9c04c838d00ca008c4dd89b50a6a0b2445582bd00f20efc48580df02ea1da40748932813300440328958811b140c2a28505010101fe1d4809c80cb0044032854d075201fa032c0650022008c236808d0046026457f854d05262dfa04ec2b906490266011846d1199023615c88b312aa2bfc42680f9122616e4075893a80cb00442a683a700fe00442a683a7004611b4089808d00ca227c15e87b101650196236806505260262032c04700c60afc1c48293019e027415e807900c9023623682bf0712153445989cd12aa0af457f832b0882213402f83bf0056035c04689130cc213bc12280b10275044e236813108da1534089846d0712050c149884315fe229a0a1c2bf0526050c57f88cc8287207443882bd00f220ac096c0df0259044e44b8aff022504c615f838911ce22cc4e6895502162bfc42686370b52172c51a899300f2244a089c293106503d61d48272819b11b43a0407f87121d02008c011133600443e488c68093011c149881a8023012400880f4809300444bd807f0022033408982650092265a097cb7b065e24fa024c2c90f92185c45e818108460cac02440f5957a22ea03fc011132e03d4097801100fe1f2444c88b5008e0a2440a40f581ea00444cb40f5819a11a40d8801100fe1f2444c80f5118104be00889b28227265c3e488aa81eb05dc089401180fe04bc07a8023173e0042097c97301eb033429a846d0a9a008c3a58ad716920682066c02313f6008c07a8993130e01fc031802305260332032cac30656019441540f580fe1f240d8802301ea0a4444f8023008e0a4c43c817702260a1442c40f58f9222ca03fc07f01ea1f244b841278f2a2b5c3c040f580fe226a059c293107901fe03f87c9132e01fc15e854d00460efc3e480f50166266a077c29310e902ce15e854d00460efc56180d701de2af41c480b308da049a059c389057e2bfc15e829310e202cc096c32b0a5103d64cd812d132501fe03f802301ea025207dc02313f503d62a6852d163603d412a8b890a062ad439e407f81f604bc03f8b69132d01fe07d812f004622fc4618535118211a403f874a825f03ec011807f118e2334096c46d144101fe2a68ad70a8a296c5a48a55093201fc53b81a281f704b413280fb0046205445e887d118604bc45f410d9632187c086412f85920cac2118adf0c5d04b607d88aa82030a4c40b40fb81f61534092846d05820a4c12c82e70202180a092c023175d03ee0118ae701f6049417386030b4a204c43d88b3025700b40c189a4824f14d41d18794824b008c23688b28097012c2b7855d0ed503ee1c783891391038e3e280e2810b15ac04240c7839a031a072c3b90609038e07d82ae818f075c315409785521162047c147009d010e021808f012e2f2c4ae407f80fe031c2b585710e99031e39c85630e75010e021838712bd029e54d87430fd615cc3a74097871a0e144ad408f872a25bc1c4896a811b1cd43a0855f0e8901fe3a487470ace1cda00dc07f0035022639780890f2e15c43c240898ad615a42b18782810b15442b4878680d313745c04067818e2ac42cb404b8ece155c3b44043943e01a2011c023025e052c15e8053084a0b644498043011e0ccc025808d08de0f4c18a8a5f00ce022203dc04d038608c42658220809b087c10e81ef0995012e0d8807a8087052c02982bd1126008c04680430b2a053c3fd804a8087052c046804300a60af4449804d010a00fc071404d88de0b6421283d314be014c15e8893067a0cfc0268067839e073447940438296014c15e889305b202341e983150a0a11bc2128b0f0362010c033408d8262170c011c1310286052c0298023011e1f3415e842505b2224c199815308de053c587808d012d01ee02982bd11260b64047842508ea182c58782db0a320f5c03d404d814e013407140a780a60af4449803f024a0212011c7cd0046) (q (ReplayFast.packedGroup 6 0x258401a897f001600d40258061011e02245d889bc811f123c5918179011e0bca025c8c5006b002c0258895006a25240198089859e014201ac949112a00cc2218035105e255c144894e806b123c125802702f228ec0278037006a026a025ca930016012c0094085902e22b414488b680970e7c179848f11350006000804a80ff00044cb407d800224f203dc00113f101d600089b280e3000448d4069800227ea033c00111f9006600089d68023000442d400f800223ba005c00b12c2002c504800b001e218414a89bc801f002c0338443118a2d0c0078bab00160044033400b80ce01a444a800b12ca20bc14a894e801703e45418b2301fa2bfc4a58019001501a6549806880d722b414a881680d3019c5af80ba80cf00044f9800112b2019c009400f856e014c167802700721f0c0074015958612245218149034a00540d04067800222942e140658912126c556875109861f240c4853080c300044f94043800225ea019c00112b1002e4bb800b12ad0066143898300162592009c001117500464a88b2301e2263a005ca9101e60e7c15d818906b500060098001008e0272000c07f0002004c57f887e8003004c03f8aff00c2010c0088001019a0064132800b00662602005c00b002225fa021c00108da00444c4807f0f9a004c021889b010a0af401c82d701122c1c18d839280870044000846b130500664b980118016004c03f8aff0002033403882650022231c01988c48023004c03f8aff00ea00e4000846d08d6119c3e682d700d22324583827f063a0c6c1e888cf07aa094400c854300ce102c3e58374801701fc000846d00862624291801108ce004c03280850ea2002a032c89b0087004c03f8aff000211b446780cd000200440388265002601fc57f84670586148c5c681791776108c0c188c7021601ac2d385d5053602d404a817f065e038c101807b1119004603f801315fe226c000846d00e22c0c009803905ae01a43e68b8d00fa233a000c0430022033403f80131136009c4bf8001015e24ba021c0130022010c008889a8087009c26789708023004c03f8aff016601c4032801300fe2bfc066812905860b8c02182e70c0a181c30185d50c3a169403a8039171a120c211818300d605fc2278451020a042c08484f914f20f242f2827f0c920b5c008822c80cb01c4009807f15fe033404882c30522019417386070c3a232445b84830846060c22788a3079214b43a88b3a80cb004c03f8aff02521f340328b830f7a232406888b68033004c0bc803900fe1f3416b8b0704fe0c7418d83d104a20774275841f0032019a068c03900f90336068801300fe02740668b690129034644a801315fe01fa066c01300fe2bfc09940b385c6033403f4071802601c403fc9851386004c17182910a3e2854465803902f22a5203ec2d704fe0e6413e407b81da013202dcaff116d010e0a688c48027004c58e8043052602ca021c07d0202010c10c8094808701ec080809500f201fc06882c1057a0a4c171805b16fa010c430882f104a120c096407b85ae040404a807900fe034416082bd05261f34171830b01c201ec5be827b10c22094241830301be14a4196882d01d2034c236876280f701ec43040e1852620ba03ec29300f9018617180cc80b7016c03040d1812a03443e48b1c81a70c2c43582ff072503460808012819f13441a840cd8046233205ec2951429028e21180a280c301844364013915a004c4de82bb1319022626e808880cb01944634013802625ca059c09110a1028e0c18a7080fb0b8c011886880f70e44417405b8706218a00dc509003500560e88a62802721244568013131a1f244e14013816622b40d88013002a253c1a2805b133e017615e844100be00ac07f405b87220b8c05582c10f6a1dc449a805b0882001c03d842300b901ee03d89090b720a5c4d489ab05be047c1bd848305fa050202ec3910582183408186430b8e28d4486405b935a244430684230162040c09b86430b8d00564a781b1115a02cc00982c1002a238401689310092022c2d380030145005600983910582005403c80f711ca24e40168049065a041406d85a7026a04e402d8611048a2f0200ac01307220b043b888e1005a0a5c00a891111f6243c15e8049065a022c241805c802b00b416089dd1269004e00982e3015600544a982bd00be03a44a54015802a270c220825b000e2dd4160898b0722033c1c885c70bbe0c4c4cd401581d22b0c4e140138026252c00a825b1385005600a846d11c2004c4e182bd052e0e44211812b0306169c2d487df120e268c4c885d50b960e4c0bf8a35093a12ac03e820301c1005606688e08027110c068846708da03ac23580e90122108c09581830b4e17540bf8203002a26b43f089ab13620af400980bd0725005607489c3002a004c00380d3054e0d0419f83cf170e09fc13d83ad14d614ac1e140eb81d22394474825b0a4a1f2c12b822109962d1c4398b2881a3034446c80cd8256169430180cc81a303a41608b410c12173430185a50c0a0e4409588e5057a096c00988d101be28d414b810311c6034424183290d0a13ba066c2c10199033e4c589070c1a040c51a40cd9682253a059c0b313890176001805c81670b8c01189c28037142c040400f84fa003c00d409d930a2bfc44d40998b5a00c203fc07f12e5022626d8280810b) (ReplayFast.packedGroup 6 0x14c0038429001601fc16a8087087e001c000800b00fe0b545988aaa801710a425484a709420af428d843f002e00dc5554007802e000416a849b000e08644b84007800e0252004c24100e5001e00080170016109415487c915861104074800705ea00240a2849b03a5002600582a90002005c220800700de0bd43e48427084a0af40048b6b0ba20a0c1b8837711ba0bc44ed8485038a299427980a71311002600b80010882001c17a800b05522b0c074823909360004220800705ea109c2128a2505520bf457f80790f92045c54b81d9039a071400e8009090a12042188773043608241fc80e680130004220800700de002403c82bd000610e41b8852b0a76160200ec001084a0aa42208007022e071403780790f9210bc21984cb0152299410d400b802e000415e805305aa020400580a5067e008400e89708043000416a87c90882001c0a281d700461224010402380021f2415e8003087a14941d2402185aa00e408b401d857a014c00082d501021224586400b857a014c00082d50102002c0078970802b2cdc037400f95960002005c00105aa0af4561844101d2001c1a1836d00dd000604a800f0496008c57f8019001e002c03682bb0f920054244828909360bcc167838100560074010800111a900ae00088ec8053000443f40238002234a00ec00111b50066000881e801f000400740178002006200ac00111c1004e00088f48017000446f400385aa2a72000c0030002018c01a8003002e005410c80231341000e00180150026000459988608007002c000801d00522484001897e805300040224003802e00540098a6f0912035c001401d8002281c00982d1002e0054000804112fd002e000800b00462832005c0010015005e00080631416008c01a8a1a802b000403180290055004e0008061004601a400080630069000e01680b11766118a000c0010026092c0118003002a005c4348925016204a405f83450616017c181872c802f000c00980011646005c00e83750006024200ec0e90046251a00bc013000201ac0018015065a02ac04d802313d1000e00980011666000c1a2801300860054000824b1246005c00e886680070d140098043018a0054094804f0002092c08282cd08860adc029806300ba2bfc537805b05521084521838100ca00b4024808b0b4e000c5714065909216bc412405b891223c421e8215034206944398161032605f40ea81cb006e029402cc3a505e5013e00a8043059a004c0278985107200b44ee89f71209013e0098b330001010e02780130002092c57f8043068a0c2c00a8129017e23fc41689350162138439640438026010c000404f802600044a2804380da0252018c4ab085a0292012c09d10cd0056018801512ca00044b3802512c60b4459840258062004c000802500da2532012c32b006200544b280130002259c4a7802509020d14495894d00f2240c41880dd14ea28bc02140318062004c000804d133d00c600987c901290056018801500260004011805f13d225a403280c080630054143805e802b00543bc805902450056018844307c6004c000834500c6013c4b98015129d013e1f18001002601644a48aff009d016622183e3002600041a280630f9200544b84031802600044f3896700ca00c2020c489160100ce1cd849105e5004e465889b002600ae01188cc802700042118033118e0cac009881700b223244568265008222540c488cf08d200aa02cc01300020ad45dc8084802700cc463832b0002016c0098b4d112a042c04c40138002004c02d403389ca0002009c8c9050e22b2000c001002500ae16684230c4e028a000c001011e01ea000c03300b200040508067059a00ac0388075065a01dc08280c90a2e16a431b801080eb000403e407195fe01ea02cc0a100e1000603f8033014203a402c834500e201d405f80010616037c181875281431ed403f40998306026405040ab8046249204eca15051e279a048c023130d019e011806880bf008c4e240438bee183c06782708057037c0334019801e0244021801300f601840238011057a1104015805f00ea01c4047803301560064306807f020603a42d8807c811f1f2403f406781b6019a020c2cb1286023a011c023013a01044fb8984813b226c011c1ad004601ea047c26514950106020808e80b72d9402d408f9386027405e808e813b01ec04788cb08ee0adc5b38ba2813701dc06c81050195023e4e1807b011e026c16987a88137226c4ff88ca8123004c15d807e811f01ec43388cb00d72a0c032c02716462a8c0a38a8e80af015c19b8080809f2d94432401595fe122400a8aad15560192026c0f114dd00861968020808b0114030404b838a031a020ca33004500e62398022806f0394300403580520aec04a403193860a544334029918a004c0058029113621fc46584890252205c04282cf00d623244f782eb14b2231c1c088cf0846060c563810d0b4e22342ea804106ea20d429680ed02fe080c0264029913621fc00982b3006200a401a8bb9091e05e451d804f006e02e420d4035888602ec0148b59167a00e45338b610bf61fe4511403180260acc0058129088600c45dc848f02f2013c5b680830402106a018c01300160acc4648031116e2d9c24488ca8063060c21182cd0796232c1cb88c7021600c42d5813d0c3a0a74467400b806a))) (q (q (ReplayFast.packedGroup 4 0x94247801b0a9600744b28a17049e2b4200ec001004a123c16a804b07be002401583a50036152c01089671436279c127801c805b000425583db16e100ae0008025091e0b5402582b300ae0ebc0008047005627045b88864805700040238011051e0a540008b71134d00a6000803b023201ba012c00105aa2ed400482f3074a04a400680219596000200dc00105aa061c08d8072801b0004023896711d62c2a005c00105be002c02880010016001c02382b707620092005c0071309000e0008003032e2cdc17a4009802e00c400082df023a01cc0c5833d005a003406a803b007e00cc56a8b9b000200b401d803f05be0474039818b00120c8c255849b093a0ef400680b7067a03540058207041e084c00d8ba10042151c27682e907de1cf450c400980020cf408e82df030a0dfc1cd800880370004009811d067a003406a803b007e0b7c014801b00560c8c04b403180020b7c19e811d150a00b401e803b0322002c0ee803f078e05cc00b848f034a07ec041402d96ea0002015c013094e00c2009c05500030004009401985aa11f45da401190ce004400c82b510721224520402980aa0b54040401d8a6a0072000c0010051008e01f860d163e0bf40568092804327c456a8444803b0f2c3c7400b82422e12004c54702420022003c001057a) (ReplayFast.packedGroup 3 0x400b824b008e004400f800913ce25144918267005e01dc002899f0b7a0aec0268acd0b822582001c00d002e000c000860d05aa0024537813f0045000e0008013001a005c04480c3056e0d8416a80470022000c04f89c3011a287450a8a1b140a14d40b68774801b232c0008acb002d002600b800105aa008400484911602232a004c0010012003416a818b00e60444000847d00320162006c021003604a4006401b80020094247800905aa00a4025801b005a0c8200dc001004a123c02380110036286414789ea80370004012848f05aa012c1ef800900560e9400d89631426283c4f1824f093d006e004802b074a)) (q (ReplayFast.packedGroup 2 0x9c00840018006003c00280010005001600180090c42003414a800480070034144800a8003000c5ce8000801f2dc4000400d800625ca005c00312ed002601f8000800f000c44d40059306000e006801713fe000400b8acb1196005c007800300162842001c00d000e0004006801705aa0054081800d0006) (ReplayFast.packedGroup 0 0x1c00b8a2d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14820 : (runProg 6 (evenMask 217) (s14820,get4 s14820 0) p14820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h72 h82 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6622,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1430 91),Z7811,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u36 Z2663 36),Z3670⟩,⟨⟨Z459,(R Z6896 u6 6),Z459,Z459⟩,(R Z1815 u100 100),Z2897,Z4120⟩,⟨⟨Z723,(R Z7192 u98 98),Z723,Z723⟩,Z2117,(R u121 Z3138 121),Z4652⟩,⟨⟨Z1148,(R (R (R Z7668 u24 24) u44 44) u108 108),Z1148,Z1148⟩,Z2435,Z3299,Z5734⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6744,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1552 u86 86),Z2700,Z3763⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6982 u6 6) u30 30) u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u101 Z1891 101),(R u121 Z2935 121),Z4300⟩,⟨⟨Z770,(R (R Z7272 u44 44) u108 108),Z770,Z770⟩,(R Z2219 u108 108),Z3197,Z4712⟩,⟨⟨(R (R Z1251 u72 72) u86 86),(R (R (R Z7716 u30 30) u44 44) u108 108),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,Z2481,Z3339,Z5857⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6832 u30 30) u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1597 91),(R Z2805 u86 86),Z3873⟩,⟨⟨(R Z614 u108 108),(R Z7012 u6 6),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u37 Z1961 37),(R u121 Z2976 121),Z4444⟩,⟨⟨Z809,Z7372,Z809,Z809⟩,(R u101 Z2322 101),Z3246,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2590 u82 82) u98 98),Z3449,(R Z6122 u24 24)⟩⟩,⟨⟨⟨(R Z298 u86 86),(R (R Z6863 u44 44) u108 108),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1655,Z2856,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R Z694 u30 30),(R (R (R Z7130 u44 44) u98 98) u108 108),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u101 Z2000 101),(R Z3073 u44 44),Z4540⟩,⟨⟨(R u91 Z967 91),(R (R Z7468 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2382,Z3274,Z5158⟩,⟨⟨(R u27 Z1397 27),(R (R Z7776 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2646,Z3579,(R Z6536 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6640 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1496,(R (R Z7819 u44 44) u108 108),Z1496,Z1496⟩,Z2674,Z3696⟩,⟨⟨Z478,(R Z6913 u6 6),Z478,Z478⟩,(R u36 Z1822 36),Z2901,Z4180⟩,⟨⟨Z732,(R Z7248 u98 98),Z732,Z732⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3149 121),Z4664⟩,⟨⟨Z1183,(R (R (R Z7672 u24 24) u44 44) u108 108),Z1183,Z1183⟩,Z2443,Z3303,Z5747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6760,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1560 27),(R u101 Z2734 101),Z3823⟩,⟨⟨(R u91 Z554 91),(R (R Z6992 u6 6) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u101 Z1896 101),(R u121 Z2941 121),Z4372⟩,⟨⟨Z777,(R Z7297 u98 98),Z777,Z777⟩,Z2276,Z3201,Z4728⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7736 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2486 u108 108),Z3386,Z5871⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z6841 u44 44) u98 98) u108 108),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R (R Z1628 u24 24) u30 30),Z2811,Z3882⟩,⟨⟨(R Z640 u5 5),(R (R (R Z7018 u6 6) u44 44) u108 108),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 Z1972 37),(R u121 Z2980 121),Z4460⟩,⟨⟨Z819,(R (R (R Z7427 u24 24) u44 44) u108 108),Z819,Z819⟩,Z2348,Z3260,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u91 Z1382 91),(R Z7754 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2594,Z3470,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6867 u44 44) u108 108),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u101 (R u65 Z1698 65) 101),Z2864,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z705,(R Z7136 u98 98),Z705,Z705⟩,Z2051,Z3089,Z4592⟩,⟨⟨(R u91 Z980 91),(R (R Z7472 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2404,Z3278,Z5177⟩,⟨⟨(R u27 Z1401 27),(R (R Z7780 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u36 Z2650 36),Z3595,(R Z6546 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6698,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1530,(R (R (R Z7824 u44 44) u54 54) u108 108),Z1530,Z1530⟩,Z2680,Z3743⟩,⟨⟨Z501,(R (R Z6934 u6 6) u24 24),Z501,Z501⟩,(R u36 Z1830 36),Z2905,Z4232⟩,⟨⟨Z752,(R (R Z7254 u54 54) u98 98),Z752,Z752⟩,(R (R Z2169 u98 98) u108 108),(R (R Z3183 u30 30) u54 54),Z4680⟩,⟨⟨(R Z1196 u85 85),(R (R Z7693 u30 30) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2450,Z3307,Z5847⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6788,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1580 91),Z2781,Z3858⟩,⟨⟨Z576,(R (R Z6997 u6 6) u98 98),Z576,Z576⟩,(R u101 Z1904 101),Z2946,Z4400⟩,⟨⟨Z789,(R (R Z7343 u30 30) u98 98),Z789,Z789⟩,(R u101 Z2304 101),Z3207,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7740 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2529 121),Z3415,(R Z6018 u54 54)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z6849 u44 44) u108 108),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1641,Z2830,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z666,(R Z7043 u98 98),Z666,Z666⟩,(R u101 Z1986 101),(R u57 (R u27 Z3012 27) 57),Z4492⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z7447 u98 98),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R Z2354 u38 38),Z3266,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u91 Z1387 91),(R Z7761 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2623,Z3512,(R (R Z6454 u24 24) u98 98)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z6872,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1737 u38 38),Z2887,Z4068⟩,⟨⟨Z711,(R (R Z7153 u44 44) u108 108),Z711,Z711⟩,(R Z2061 u72 72),(R Z3101 u108 108),Z4608⟩,⟨⟨Z1021,(R (R (R (R Z7636 u24 24) u30 30) u44 44) u108 108),Z1021,Z1021⟩,Z2415,Z3282,Z5403⟩,⟨⟨(R u91 Z1422 91),Z7792,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u36 Z2655 36),Z3616,(R (R Z6558 u54 54) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6725 u6 6),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1547 u86 86),(R (R Z7829 u44 44) u108 108),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2691,Z3750⟩,⟨⟨Z509,(R (R Z6974 u6 6) u24 24),Z509,Z509⟩,(R u37 Z1879 37),(R u121 Z2931 121),Z4272⟩,⟨⟨Z761,Z7261,Z761,Z761⟩,(R Z2195 u44 44),Z3192,Z4696⟩,⟨⟨Z1236,(R (R (R Z7712 u30 30) u44 44) u108 108),Z1236,Z1236⟩,Z2464,Z3314,Z5851⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1590 91),(R Z2801 u86 86),Z3862⟩,⟨⟨Z605,(R Z7005 u6 6),Z605,Z605⟩,(R u101 Z1939 101),(R u57 Z2953 57),Z4416⟩,⟨⟨(R Z801 u8 8),(R (R Z7359 u54 54) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z2313 101),Z3234,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1356,(R Z7744 u98 98),Z1356,Z1356⟩,Z2568,Z3441,(R Z6070 u6 6)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z6854,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1649,Z2847,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z672,(R Z7072 u98 98),Z672,Z672⟩,(R u101 Z1996 101),(R u121 (R u91 Z3038 91) 121),Z4520⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R (R Z7461 u44 44) u108 108),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,Z2376,Z3270,Z4941⟩,⟨⟨(R u91 Z1391 91),Z7771,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2641,Z3564,(R (R Z6482 u24 24) u54 54)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6879,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1811,Z2892,Z4096⟩,⟨⟨Z715,Z7161,Z715,Z715⟩,(R u121 Z2093 121),(R u57 Z3118 57),Z4624⟩,⟨⟨Z1034,(R Z7656 u24 24),Z1034,Z1034⟩,Z2429,Z3292,Z5536⟩,⟨⟨(R u91 Z1426 91),(R (R (R Z7800 u44 44) u54 54) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u36 Z2659 36),Z3635,(R Z6590 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6626,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1447,(R Z7812 u54 54),Z1447,Z1447⟩,(R u36 Z2664 36),Z3689⟩,⟨⟨Z471,(R Z6899 u6 6),Z471,Z471⟩,Z1817,Z2898,Z4164⟩,⟨⟨Z724,(R (R Z7195 u44 44) u108 108),Z724,Z724⟩,Z2135,(R u121 Z3142 121),Z4656⟩,⟨⟨(R u21 Z1164 21),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2437,Z3300,Z5735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6755,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1554 27),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨⟨(R u27 Z531 27),(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u101 Z1892 101),(R u121 Z2938 121),Z4304⟩,⟨⟨Z771,(R (R (R Z7275 u44 44) u54 54) u108 108),Z771,Z771⟩,(R Z2220 u108 108),Z3198,Z4716⟩,⟨⟨(R Z1252 u72 72),(R (R (R Z7717 u30 30) u44 44) u108 108),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2482 u108 108),Z3341,Z5863⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6837 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1598 91),Z2806,Z3875⟩,⟨⟨(R Z617 u108 108),(R Z7014 u6 6),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u37 Z1962 37),(R u121 Z2977 121),Z4448⟩,⟨⟨Z810,(R (R Z7378 u44 44) u108 108),Z810,Z810⟩,Z2325,Z3247,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u91 Z1379 91),(R (R (R (R Z7751 u44 44) u54 54) u98 98) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2591 u82 82) u98 98),Z3456,(R Z6130 u98 98)⟩⟩,⟨⟨⟨Z300,(R (R Z6864 u44 44) u108 108),Z300,Z300⟩,Z1657,Z2857,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z699,(R Z7133 u98 98),Z699,Z699⟩,Z2011,Z3074,Z4544⟩,⟨⟨(R u91 Z971 91),(R (R Z7469 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2388,Z3275,Z5161⟩,⟨⟨(R u27 Z1398 27),(R (R Z7777 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2647,Z3589,(R Z6540 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6642 u44 44) u54 54) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1499 u85 85),(R (R (R Z7820 u44 44) u54 54) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2675,Z3716⟩,⟨⟨Z481,(R (R Z6921 u6 6) u30 30),Z481,Z481⟩,(R u36 Z1824 36),Z2902,Z4184⟩,⟨⟨Z733,(R Z7249 u98 98),Z733,Z733⟩,(R (R Z2165 u98 98) u108 108),(R u121 Z3150 121),Z4668⟩,⟨⟨Z1184,(R (R Z7688 u30 30) u98 98),Z1184,Z1184⟩,Z2444,Z3304,Z5748⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6762,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1565 27),(R u101 Z2740 101),Z3824⟩,⟨⟨(R u91 Z555 91),(R (R Z6993 u6 6) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u101 Z1898 101),(R u121 Z2942 121),Z4380⟩,⟨⟨Z780,(R (R Z7300 u44 44) u108 108),Z780,Z780⟩,(R u37 Z2278 37),Z3202,Z4732⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7737 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u57 Z2490 57),Z3388,(R Z5982 u24 24)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z6844 u98 98),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R (R Z1630 u24 24) u30 30),Z2815,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 Z1973 37),(R u121 Z2981 121),Z4468⟩,⟨⟨Z822,(R (R Z7434 u30 30) u98 98),Z822,Z822⟩,(R Z2350 u38 38),Z3262,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u91 Z1383 91),(R Z7755 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2600,Z3472,Z6318⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6868 u44 44) u108 108),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z2865,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z706,(R (R Z7138 u44 44) u108 108),Z706,Z706⟩,(R Z2058 u100 100),Z3096,Z4596⟩,⟨⟨Z989,Z7474,Z989,Z989⟩,Z2406,Z3279,Z5191⟩,⟨⟨(R u27 Z1403 27),(R (R Z7781 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2651,Z3613,(R Z6550 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6721 u6 6) u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1536,(R (R Z7825 u44 44) u108 108),Z1536,Z1536⟩,Z2684,Z3745⟩,⟨⟨Z504,(R (R Z6935 u6 6) u30 30),Z504,Z504⟩,(R u36 Z1831 36),Z2907,Z4240⟩,⟨⟨Z755,(R Z7255 u98 98),Z755,Z755⟩,Z2170,Z3186,Z4684⟩,⟨⟨(R Z1200 u85 85),(R (R Z7695 u30 30) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2451,Z3308,Z5848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6791,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1584 91),Z2784,Z3859⟩,⟨⟨(R Z588 u44 44),(R (R Z6999 u6 6) u98 98),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u101 Z1933 101),(R u57 Z2947 57),Z4404⟩,⟨⟨Z793,(R Z7354 u98 98),Z793,Z793⟩,(R u101 Z2307 101),Z3211,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z1330 u30 30),(R (R (R Z7741 u44 44) u98 98) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2537,Z3420,(R (R Z6054 u6 6) u24 24)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6850,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1643,Z2837,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z669,(R (R Z7046 u44 44) u108 108),Z669,Z669⟩,(R u101 Z1987 101),(R u57 (R u27 Z3014 27) 57),Z4500⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R (R Z7450 u54 54) u98 98),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,Z2367,Z3267,Z4912⟩,⟨⟨(R u91 Z1388 91),(R (R Z7763 u54 54) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2626,Z3515,(R Z6462 u24 24)⟩⟩,⟨⟨⟨(R Z350 u72 72),Z6873,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1765,Z2888,Z4072⟩,⟨⟨Z712,(R (R Z7154 u44 44) u108 108),Z712,Z712⟩,(R (R Z2062 u72 72) u100 100),(R Z3103 u108 108),Z4612⟩,⟨⟨Z1022,(R (R (R (R Z7645 u24 24) u44 44) u98 98) u108 108),Z1022,Z1022⟩,Z2418,Z3283,Z5405⟩,⟨⟨(R u91 Z1423 91),(R (R Z7797 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2656,Z3619,(R Z6564 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6726 u6 6),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1548 u86 86),(R (R (R Z7830 u44 44) u54 54) u108 108),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2696 u100 100),Z3752⟩,⟨⟨Z510,(R (R (R (R Z6975 u6 6) u24 24) u44 44) u108 108),Z510,Z510⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2932 121),Z4280⟩,⟨⟨Z764,(R (R Z7265 u44 44) u108 108),Z764,Z764⟩,Z2207,Z3193,Z4700⟩,⟨⟨Z1245,(R (R (R Z7713 u30 30) u44 44) u108 108),Z1245,Z1245⟩,Z2469,Z3315,Z5852⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6825 u24 24),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1591 91),(R Z2802 u86 86),Z3864⟩,⟨⟨Z608,(R (R (R Z7009 u6 6) u44 44) u108 108),Z608,Z608⟩,(R u101 Z1940 101),(R u121 Z2973 121),Z4420⟩,⟨⟨(R Z803 u8 8),(R Z7360 u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z2316 101),Z3236,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R Z1357 u82 82),(R Z7746 u98 98),(R Z1357 u82 82),(R Z1357 u82 82)⟩,Z2578,Z3443,(R (R (R Z6074 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z6856 u44 44) u108 108),(R Z295 u72 72),(R Z295 u72 72)⟩,Z1650,Z2853,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z675,Z7073,Z675,Z675⟩,(R u101 Z1997 101),(R u121 (R u91 Z3040 91) 121),Z4528⟩,⟨⟨(R u27 Z941 27),Z7462,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2377,Z3271,Z4947⟩,⟨⟨(R u91 Z1392 91),Z7772,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2642,Z3572,(R Z6486 u24 24)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z6891 u6 6) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1812 u100 100),Z2893,Z4100⟩,⟨⟨Z716,(R Z7178 u98 98),Z716,Z716⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z4628⟩,⟨⟨(R Z1037 u82 82),(R (R (R Z7660 u24 24) u44 44) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2430,Z3293,Z5572⟩,⟨⟨(R u91 Z1427 91),(R (R Z7801 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2660,Z3637,(R (R Z6602 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z6636 u44 44) u108 108),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R Z1470 u30 30),Z7813,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2665,Z3690⟩,⟨⟨Z472,(R Z6908 u6 6),Z472,Z472⟩,(R u36 Z1819 36),Z2899,Z4175⟩,⟨⟨Z726,(R (R (R Z7231 u24 24) u44 44) u108 108),Z726,Z726⟩,Z2150,(R u121 Z3143 121),Z4659⟩,⟨⟨Z1180,(R (R (R (R Z7670 u24 24) u44 44) u54 54) u108 108),Z1180,Z1180⟩,Z2438,Z3301,Z5736⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z6757 u44 44) u108 108),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u27 Z1558 27),(R u101 Z2729 101),Z3792⟩,⟨⟨(R u91 Z544 91),(R (R Z6986 u6 6) u30 30),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u101 Z1894 101),(R u121 Z2939 121),Z4308⟩,⟨⟨Z773,(R (R Z7276 u44 44) u108 108),Z773,Z773⟩,(R Z2221 u108 108),Z3199,Z4720⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R Z7733 u98 98),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R Z2484 u108 108),Z3382,Z5869⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6839 u98 98),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1606,Z2808,Z3880⟩,⟨⟨Z618,(R (R (R Z7016 u6 6) u44 44) u108 108),Z618,Z618⟩,(R u37 Z1970 37),(R u121 Z2978 121),Z4452⟩,⟨⟨Z813,(R (R (R Z7380 u44 44) u54 54) u108 108),Z813,Z813⟩,Z2329,Z3258,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u91 Z1380 91),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2592 u82 82) u98 98),Z3465,(R Z6194 u98 98)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6865 u44 44) u108 108),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u37 (R u1 Z1666 1) 37),Z2858,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z702,(R (R Z7134 u54 54) u98 98),Z702,Z702⟩,(R u36 Z2028 36),(R Z3075 u44 44),Z4548⟩,⟨⟨(R u91 Z977 91),(R (R Z7470 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2392,Z3276,Z5174⟩,⟨⟨(R u27 Z1399 27),(R (R Z7778 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2648,Z3591,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1527,(R (R Z7821 u44 44) u108 108),Z1527,Z1527⟩,Z2677,Z3722⟩,⟨⟨Z497,(R (R (R Z6925 u6 6) u44 44) u108 108),Z497,Z497⟩,(R u36 Z1825 36),Z2903,Z4220⟩,⟨⟨Z739,(R (R (R Z7250 u44 44) u98 98) u108 108),Z739,Z739⟩,(R (R Z2167 u98 98) u108 108),Z3155,Z4672⟩,⟨⟨Z1193,(R (R (R (R Z7690 u30 30) u44 44) u98 98) u108 108),Z1193,Z1193⟩,Z2445,Z3305,Z5750⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6772 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u27 Z1566 27),(R Z2748 u85 85),Z3830⟩,⟨⟨(R u91 Z557 91),(R (R (R (R Z6994 u6 6) u44 44) u98 98) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 Z1899 101),(R u121 Z2943 121),Z4388⟩,⟨⟨Z783,(R Z7335 u24 24),Z783,Z783⟩,(R u37 Z2285 37),Z3204,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7738 u54 54) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2516 121),Z3390,Z5998⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6846 u98 98),(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1631 u24 24),Z2824,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z647,(R (R (R Z7020 u6 6) u44 44) u108 108),Z647,Z647⟩,(R u37 Z1974 37),(R u121 Z2982 121),Z4480⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7437 u30 30) u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,(R Z2351 u38 38),Z3264,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u91 Z1384 91),(R Z7757 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2616,Z3475,(R (R Z6322 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z6869,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u101 (R u65 Z1704 65) 101),Z2867,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z707,Z7139,Z707,Z707⟩,(R (R Z2059 u72 72) u100 100),(R Z3099 u108 108),Z4600⟩,⟨⟨(R u18 Z1005 18),Z7478,(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2412,Z3280,Z5327⟩,⟨⟨(R u27 Z1404 27),Z7787,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2652,Z3614,(R Z6552 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6723 u6 6),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1542,(R (R (R Z7827 u44 44) u54 54) u108 108),Z1542,Z1542⟩,Z2686,Z3746⟩,⟨⟨Z506,(R (R (R Z6939 u6 6) u44 44) u108 108),Z506,Z506⟩,(R u36 Z1834 36),(R u57 Z2915 57),Z4244⟩,⟨⟨Z758,Z7257,Z758,Z758⟩,(R Z2193 u44 44),Z3187,Z4688⟩,⟨⟨Z1232,(R (R (R Z7698 u30 30) u44 44) u108 108),Z1232,Z1232⟩,Z2455,Z3309,Z5849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6792,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1585 91),Z2790,Z3860⟩,⟨⟨Z593,(R Z7001 u6 6),Z593,Z593⟩,(R u101 Z1934 101),(R u57 Z2949 57),Z4408⟩,⟨⟨Z796,(R (R (R Z7355 u44 44) u98 98) u108 108),Z796,Z796⟩,(R u101 Z2310 101),Z3219,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1352,(R Z7742 u98 98),Z1352,Z1352⟩,Z2541,Z3432,(R (R Z6058 u6 6) u30 30)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6851,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1646,Z2839,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z670,Z7059,Z670,Z670⟩,(R u101 Z1988 101),(R u57 (R u27 Z3015 27) 57),Z4504⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R Z7451 u98 98),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,Z2368,Z3268,Z4914⟩,⟨⟨(R u91 Z1389 91),(R Z7764 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2630,Z3519,(R (R (R Z6466 u24 24) u44 44) u108 108)⟩⟩,⟨⟨⟨Z352,Z6876,Z352,Z352⟩,(R u36 Z1773 36),Z2889,Z4080⟩,⟨⟨Z713,(R (R (R Z7155 u44 44) u54 54) u108 108),Z713,Z713⟩,(R (R Z2063 u72 72) u100 100),Z3105,Z4616⟩,⟨⟨Z1032,(R (R Z7648 u24 24) u98 98),Z1032,Z1032⟩,Z2420,Z3284,Z5407⟩,⟨⟨(R u91 Z1424 91),(R (R Z7798 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u36 Z2657 36),Z3620,(R (R Z6574 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6729 u6 6),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1550 u86 86),(R (R (R Z7831 u44 44) u54 54) u108 108),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2698 u100 100),Z3756⟩,⟨⟨Z512,(R (R Z6977 u6 6) u24 24),Z512,Z512⟩,(R u101 Z1889 101),(R u121 Z2933 121),Z4288⟩,⟨⟨Z765,Z7266,Z765,Z765⟩,Z2214,Z3195,Z4704⟩,⟨⟨(R Z1249 u86 86),(R (R (R Z7714 u30 30) u44 44) u108 108),(R Z1249 u86 86),(R Z1249 u86 86)⟩,Z2475,Z3316,Z5853⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6827 u24 24),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1592 91),(R Z2803 u86 86),Z3866⟩,⟨⟨Z612,(R Z7010 u6 6),Z612,Z612⟩,(R u101 Z1941 101),(R u121 Z2974 121),Z4436⟩,⟨⟨Z804,(R (R Z7370 u44 44) u108 108),Z804,Z804⟩,(R u101 Z2317 101),Z3240,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u27 Z1363 27),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2588 u98 98),Z3445,(R (R (R Z6076 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),Z6858,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1652,Z2854,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z678,(R (R Z7075 u44 44) u108 108),Z678,Z678⟩,(R u101 Z1998 101),(R u121 (R u91 Z3041 91) 121),Z4532⟩,⟨⟨(R u27 Z945 27),Z7463,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2379,Z3272,Z4949⟩,⟨⟨(R u91 Z1393 91),(R Z7773 u54 54),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2644,Z3575,(R (R Z6494 u30 30) u98 98)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6893 u6 6),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1813 u100 100),Z2895,Z4108⟩,⟨⟨Z717,Z7180,Z717,Z717⟩,(R u121 Z2106 121),(R u121 Z3136 121),Z4636⟩,⟨⟨(R Z1039 u82 82),(R Z7663 u24 24),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2432,Z3294,Z5574⟩,⟨⟨(R u91 Z1428 91),Z7803,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u36 Z2661 36),Z3661,Z6614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6638 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1495 u85 85),(R (R Z7818 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u36 Z2667 36),Z3694⟩,⟨⟨Z475,(R Z6911 u6 6),Z475,Z475⟩,(R u36 Z1821 36),Z2900,Z4176⟩,⟨⟨Z728,(R (R Z7238 u30 30) u98 98),Z728,Z728⟩,Z2162,(R u121 Z3144 121),Z4660⟩,⟨⟨Z1182,(R (R (R Z7671 u24 24) u44 44) u108 108),Z1182,Z1182⟩,Z2439,Z3302,Z5737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6758,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1559 27),(R u101 Z2732 101),Z3820⟩,⟨⟨(R u91 Z548 91),(R (R Z6990 u6 6) u30 30),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 Z1895 101),(R u121 Z2940 121),Z4312⟩,⟨⟨Z775,(R Z7290 u54 54),Z775,Z775⟩,Z2222,Z3200,Z4724⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2485,Z3384,Z5870⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6840 u98 98),(R Z188 u72 72),(R Z188 u72 72)⟩,(R (R Z1627 u24 24) u30 30),Z2810,Z3881⟩,⟨⟨Z621,(R (R (R Z7017 u6 6) u44 44) u108 108),Z621,Z621⟩,(R u37 Z1971 37),(R u121 Z2979 121),Z4456⟩,⟨⟨Z816,(R (R Z7381 u44 44) u108 108),Z816,Z816⟩,Z2342,Z3259,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2593 u82 82) u98 98),Z3469,Z6202⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z6866 u44 44) u54 54) u108 108),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u37 (R u1 Z1672 1) 37),Z2859,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z704,(R Z7135 u98 98),Z704,Z704⟩,(R (R Z2035 u8 8) u38 38),(R Z3076 u44 44),Z4552⟩,⟨⟨(R u91 Z979 91),(R (R (R Z7471 u44 44) u54 54) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2401,Z3277,Z5175⟩,⟨⟨(R u27 Z1400 27),(R (R (R Z7779 u44 44) u54 54) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2649,Z3593,(R (R (R Z6544 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6690 u54 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1529,(R (R Z7823 u44 44) u108 108),Z1529,Z1529⟩,Z2678,Z3742⟩,⟨⟨Z498,(R Z6927 u6 6),Z498,Z498⟩,(R u36 Z1828 36),Z2904,Z4228⟩,⟨⟨Z747,(R Z7253 u98 98),Z747,Z747⟩,(R Z2168 u98 98),Z3158,Z4676⟩,⟨⟨(R Z1195 u85 85),(R (R Z7691 u30 30) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2449,Z3306,Z5846⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6786 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1571 27),Z2780,Z3854⟩,⟨⟨(R u91 Z558 91),(R (R Z6996 u6 6) u98 98),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u101 Z1901 101),(R u121 Z2945 121),Z4396⟩,⟨⟨Z787,(R (R (R Z7336 u24 24) u44 44) u108 108),Z787,Z787⟩,(R u37 Z2291 37),Z3206,(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7739 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2525 121),Z3412,(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z6848,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R (R Z1632 u24 24) u30 30),Z2829,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z665,(R (R (R Z7021 u6 6) u44 44) u108 108),Z665,Z665⟩,(R u101 Z1985 101),(R u57 (R u27 Z3003 27) 57),Z4488⟩,⟨⟨(R u65 Z872 65),(R (R (R Z7446 u44 44) u98 98) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,(R Z2353 u38 38),Z3265,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u91 Z1385 91),(R Z7759 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2618,Z3508,(R (R Z6450 u24 24) u30 30)⟩⟩,⟨⟨⟨(R Z348 u72 72),Z6870,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u36 Z1726 36),Z2886,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z708,(R (R Z7145 u44 44) u108 108),Z708,Z708⟩,(R (R Z2060 u72 72) u100 100),Z3100,Z4604⟩,⟨⟨(R Z1014 u24 24),Z7482,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2414,Z3281,Z5334⟩,⟨⟨(R u91 Z1421 91),(R Z7791 u54 54),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u36 Z2653 36),Z3615,(R Z6556 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6724 u6 6) u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1545,(R (R Z7828 u44 44) u108 108),Z1545,Z1545⟩,Z2688,Z3749⟩,⟨⟨Z507,(R Z6944 u6 6),Z507,Z507⟩,(R u36 Z1837 36),(R u121 Z2930 121),Z4252⟩,⟨⟨Z759,Z7259,Z759,Z759⟩,(R Z2194 u44 44),Z3188,Z4692⟩,⟨⟨Z1234,(R (R (R Z7705 u30 30) u44 44) u108 108),Z1234,Z1234⟩,Z2463,Z3312,Z5850⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6819 u24 24) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1586 91),Z2800,Z3861⟩,⟨⟨Z596,(R (R (R Z7002 u6 6) u44 44) u108 108),Z596,Z596⟩,(R u101 Z1935 101),(R u57 Z2950 57),Z4412⟩,⟨⟨(R Z799 u8 8),(R Z7357 u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z2311 101),Z3233,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R Z1355 u82 82),(R Z7743 u98 98),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u18 Z2557 18),Z3433,(R (R Z6064 u6 6) u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6852,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1647,Z2841,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z7061 u44 44) u108 108),Z671,Z671⟩,(R u101 Z1995 101),(R u121 (R u91 Z3029 91) 121),Z4512⟩,⟨⟨(R u18 Z898 18),(R (R Z7454 u44 44) u108 108),(R u18 Z898 18),(R u18 Z898 18)⟩,Z2374,Z3269,Z4938⟩,⟨⟨(R u91 Z1390 91),(R (R Z7769 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2632,Z3563,(R Z6478 u24 24)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6877,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u36 Z1775 36),Z2891,Z4088⟩,⟨⟨Z714,(R (R Z7156 u44 44) u108 108),Z714,Z714⟩,(R u57 Z2067 57),(R u57 Z3112 57),Z4620⟩,⟨⟨Z1033,(R (R (R Z7653 u24 24) u44 44) u108 108),Z1033,Z1033⟩,Z2427,Z3291,Z5409⟩,⟨⟨(R u91 Z1425 91),(R (R Z7799 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2658,Z3632,Z6588⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z6741 u44 44) u108 108),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1551 u86 86),Z7836,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R Z2699 u100 100),Z3757⟩,⟨⟨(R u27 Z518 27),(R (R Z6980 u6 6) u24 24),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u101 Z1890 101),(R u121 Z2934 121),Z4292⟩,⟨⟨Z768,Z7267,Z768,Z768⟩,(R Z2217 u108 108),Z3196,Z4708⟩,⟨⟨(R (R Z1250 u72 72) u86 86),(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,Z2476,Z3321,Z5854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6829 u30 30) u98 98),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1596 91),(R Z2804 u86 86),Z3868⟩,⟨⟨(R Z613 u108 108),(R Z7011 u6 6),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u37 Z1960 37),(R u121 Z2975 121),Z4440⟩,⟨⟨Z807,Z7371,Z807,Z807⟩,(R u101 Z2320 101),Z3245,(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2589 u82 82),Z3446,(R (R Z6090 u6 6) u54 54)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),Z6859,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,Z1654,Z2855,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z684,(R (R (R Z7111 u24 24) u44 44) u108 108),Z684,Z684⟩,(R u101 Z1999 101),Z3052,Z4536⟩,⟨⟨(R u27 Z954 27),Z7467,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2380,Z3273,Z4951⟩,⟨⟨(R u27 Z1395 27),Z7774,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2645,Z3578,(R (R Z6496 u30 30) u98 98)⟩⟩,⟨⟨⟨Z455,(R (R (R Z6894 u6 6) u44 44) u108 108),Z455,Z455⟩,(R Z1814 u100 100),Z2896,Z4112⟩,⟨⟨Z720,(R (R Z7181 u44 44) u108 108),Z720,Z720⟩,Z2112,(R u121 Z3137 121),Z4640⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,Z2434,Z3295,Z5576⟩,⟨⟨(R u91 Z1429 91),Z7807,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2662,Z3663,(R Z6618 u54 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14820 ok14820)
