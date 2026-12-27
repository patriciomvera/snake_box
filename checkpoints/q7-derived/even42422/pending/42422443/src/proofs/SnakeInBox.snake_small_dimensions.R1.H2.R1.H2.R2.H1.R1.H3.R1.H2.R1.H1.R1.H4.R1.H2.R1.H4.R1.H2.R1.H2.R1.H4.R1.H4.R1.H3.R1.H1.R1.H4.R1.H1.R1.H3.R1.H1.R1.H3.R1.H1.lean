import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38054 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 127554355527716) (lf 155653)) (node (lf 128104984289445) (lf 83572212760600) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744829) (lf 1144050654123114616) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731139018789) (lf 9298113871936450363438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95668115988618) (lf 3162383) (lf 129757942218856) (lf 95668115988618)) (node (lf 3288719401) (lf 783718703467708456) (lf 3288719401) (lf 3288719401)) (node (lf 15638077641) (lf 8486276978811053899804) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 9150611991234194735176) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12416393365) (lf 3326269) (lf 846761396367786010) (lf 12416393365)) (node (lf 1564851) (lf 1116999921649516590) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879316) (lf 9372062967922403770396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 110621361574202983892762670) (lf 15570722920) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 35736342749209) (lf 3244397) (lf 936845484885409834) (lf 35736342749209)) (node (lf 68723570810909) (lf 963880284506996808) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070875) (lf 9150611973642008690728) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 9529720846) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 141304358985967) (lf 107763951239216) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 878300893853155356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728707) (lf 8412526029114077249560) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 1135006070466281524) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 882783596853854222) (lf 82814444134824463330082835)) (node (lf 106114751783085) (lf 1035935127954047016) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794187) (lf 7084360458003596869660) (lf 1794187) (lf 1794187)) (node (lf 1117020816129425608) (lf 9298276022413756923988) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 8043492070650799079562) (lf 3227975) (lf 8117504225823265783834) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 1035926879670681652) (lf 8120705081) (lf 8120705081)) (node (lf 134705007206597) (lf 8412616104405159706654) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084186217) (lf 1112485875318915098) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 55528894308389) (lf 3506547) (lf 8117450194722365145136) (lf 55528894308389)) (node (lf 106115557138589) (lf 1144024269602144328) (lf 106115557138589) (lf 106115557138589)) (node (lf 14832804045) (lf 9371756731943835041836) (lf 14832804045) (lf 14832804045)) (node (lf 13872528070710259515496) (lf 90169885884436) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 107763146588293) (lf 70927023743041) (lf 130854501072956) (lf 107763146588293)) (node (lf 103365905588388) (lf 1116978478823964700) (lf 103365905588388) (lf 103365905588388)) (node (lf 47834058006599) (lf 1116976278525575192) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 9298194943326812946490) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980732527781374738436) (lf 3457321) (lf 8560136005003482988558) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 878307491996762156) (lf 1482805) (lf 1482805)) (node (lf 1062970472298815684) (lf 864776897878818844) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722712165) (lf 1144052852273938544) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 121506572230805) (lf 3490133) (lf 1071953475719790624) (lf 121506572230805)) (node (lf 33539064422427) (lf 1026927929907249210) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711868629) (lf 7822194198753371848744) (lf 16711868629) (lf 16711868629)) (node (lf 1007699) (lf 882803944261713956) (lf 1007699) (lf 1007699))) (node (node (lf 125906229436549) (lf 3473789) (lf 8781641074365243818044) (lf 125906229436549)) (node (lf 4362592315) (lf 117657073221718) (lf 4362592315) (lf 4362592315)) (node (lf 17114587351) (lf 9298059827641410191404) (lf 17114587351) (lf 17114587351)) (node (lf 8523833403) (lf 96767358402586) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 335897) (lf 17249018049) (lf 140750776959046) (lf 335897)) (node (lf 131403519221927) (lf 954849991749959710) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 6862945485923151052828) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1144019866925006912) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 3506485) (lf 1071938082556870676) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 878300895061114926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9371900838335818137628) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 12013928496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86440483642843358226989070) (lf 3293535) (lf 1071986461069115424) (lf 86440483642843358226989070)) (node (lf 35738222026781) (lf 1026926277485690944) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711753881) (lf 9150449844055423057960) (lf 16711753881) (lf 16711753881)) (node (lf 9224480056518695862450) (lf 1112503470323793988) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15503515811) (lf 774702708119928856) (lf 8707908145663846449220) (lf 15503515811)) (node (lf 17114325179) (lf 1144039662764933220) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 1116987273641852972) (lf 1859683) (lf 1859683)) (node (lf 70926889492541) (lf 13288128544) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 548899) (lf 139104664395965) (lf 11811553322) (lf 548899)) (node (lf 8560118009301034123428) (lf 1134990678310223896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197695665) (lf 6198808653873847435288) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280644) (lf 1116988373153480750) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 663567) (lf 3490067) (lf 140753327095916) (lf 663567)) (node (lf 7583703087) (lf 837761898996252712) (lf 7583703087) (lf 7583703087)) (node (lf 630795) (lf 9371720694350722990108) (lf 630795) (lf 630795)) (node (lf 66527500509225) (lf 9150620998433449492552) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 50031738707987) (lf 3440961) (lf 1044919782924877850) (lf 50031738707987)) (node (lf 1564823) (lf 837768496066019380) (lf 1564823) (lf 1564823)) (node (lf 14832804051) (lf 7379472335485979164702) (lf 14832804051) (lf 14832804051)) (node (lf 131407344877742) (lf 15973376110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 4362346525) (lf 3162479) (lf 1071953475719790634) (lf 4362346525)) (node (lf 95509714830349899516968988) (lf 1035937878545055816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810525) (lf 9298194933431208296488) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597603) (lf 140204578824383) (lf 122057602613296) (lf 1597603)) (node (lf 59926672416811) (lf 878307490923020316) (lf 59926672416811) (lf 59926672416811)) (node (lf 55531042086981) (lf 7379562404179991855128) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 9298023806540972556346) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403111059) (lf 3293467) (lf 8560027918612425900046) (lf 10403111059)) (node (lf 864788446912544936) (lf 1116999921246863400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436448837) (lf 9150395794262824747036) (lf 5436448837) (lf 5436448837)) (node (lf 1117020815994978472) (lf 1035953266137808996) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1286173) (lf 3195211) (lf 9445669799132769419290) (lf 1286173)) (node (lf 12953526453) (lf 1116991672963498036) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 9371846796239801221150) (lf 1761367) (lf 1761367)) (node (lf 70926084186161) (lf 12012830752) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88255274414891845003001860) (lf 3408249) (lf 9445615768031868780592) (lf 88255274414891845003001860)) (node (lf 139101174472861) (lf 1035944471856726100) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832738461) (lf 7896044227642150830124) (lf 14832738461) (lf 14832738461)) (node (lf 13872528070710259417144) (lf 107762072190996) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1543626759) (lf 70926621089857) (lf 120959433146436) (lf 1543626759)) (node (lf 129754989961380) (lf 1144000076588236828) (lf 129754989961380) (lf 129754989961380)) (node (lf 98531217785703672605851654) (lf 6198817663272125448220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 9372080998813587701818) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626131) (lf 3260715) (lf 8560181040999756775438) (lf 99516339626131)) (node (lf 64324987297813) (lf 954870334929666092) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465167) (lf 7822320292945868685340) (lf 5436465167) (lf 5436465167)) (node (lf 68726792429613) (lf 9530433550) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120956816408724) (lf 3490135) (lf 999906875724562464) (lf 120956816408724)) (node (lf 94905178124558541550665754) (lf 1116994971498381370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761433) (lf 9297933724652820332584) (lf 1761433) (lf 1761433)) (node (lf 2007267) (lf 130853897093162) (lf 2007267) (lf 2007267))) (node (node (lf 8412526037914533249156) (lf 3408255) (lf 8560181070686570725444) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 1135024763170685014) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 954857686519414828) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 114359544709146) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9740205152083657146372) (lf 3227907) (lf 129756331606096) (lf 9740205152083657146372)) (node (lf 131403384938639) (lf 1026927928028200990) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416069) (lf 8486258964412544385052) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 8412670170690432434248) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838725143) (lf 3424567) (lf 7231970434992514236436) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 900815592314437678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 1026906484464451612) (lf 14698586323) (lf 14698586323)) (node (lf 1135037413930401964) (lf 13154803780) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122606218043535) (lf 3375461) (lf 7231970443788607258660) (lf 122606218043535)) (node (lf 68723570860085) (lf 105562445316160) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869907) (lf 8486403086197690269736) (lf 6241869907) (lf 6241869907)) (node (lf 8121131093) (lf 1062957276212330564) (lf 8121131093) (lf 8121131093))) (node (node (lf 8486285992611741450374) (lf 878300893584719896) (lf 9445795923012080205892) (lf 8486285992611741450374)) (node (lf 1581121) (lf 1117019164512288870) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 9372062976718496792620) (lf 15369789603) (lf 15369789603)) (node (lf 114852675792889672658419772) (lf 15570108448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 9445872513900345000124) (lf 13959299114) (lf 1204357)) (node (lf 1044936280432255140) (lf 711654512359882780) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1153027620231151792) (lf 9297861658262689251352) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304034852) (lf 7084387492795500675124) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 401441) (lf 3227925) (lf 7674512145478718750734) (lf 401441)) (node (lf 4362477613) (lf 900812293779554344) (lf 4362477613) (lf 4362477613)) (node (lf 99740291233317385855844362) (lf 7895990175650529263644) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608659625) (lf 1144024264971518024) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 85232590957988797898440714) (lf 3178821) (lf 7674638252865355120666) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 900818890849321012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510330785941) (lf 9297933719155262193694) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202605) (lf 17181892736) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2886000675) (lf 3309935) (lf 1071964470836232234) (lf 2886000675)) (node (lf 139101174472891) (lf 1117002668079775816) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043788) (lf 9372080988917983051816) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1040503) (lf 120955809267726) (lf 1040503) (lf 1040503)))) (node (node (node (lf 303109) (lf 9445881518900173848766) (lf 140749300564016) (lf 303109)) (node (lf 33538393350181) (lf 954870333855924252) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 7822320290746845429784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705543946405) (lf 9298059835337991585850) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 29138736029715) (lf 3178789) (lf 846754799298101262) (lf 29138736029715)) (node (lf 105564995944616) (lf 1144021519011135528) (lf 105564995944616) (lf 105564995944616)) (node (lf 7315497029) (lf 7822257242551085383708) (lf 7315497029) (lf 7315497029)) (node (lf 7449960491) (lf 1144039658134306916) (lf 7449960491) (lf 7449960491))) (node (node (lf 33537051025429) (lf 3342667) (lf 891802890870751264) (lf 33537051025429)) (node (lf 12953526441) (lf 1144021519816441908) (lf 12953526441) (lf 12953526441)) (node (lf 12618104422856248672278) (lf 9298185920734395400222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926083956785) (lf 120958292295712) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 99517413531813) (lf 3506553) (lf 8781695110963702595632) (lf 99517413531813)) (node (lf 139100905906333) (lf 1117009265149542484) (lf 139100905906333) (lf 139100905906333)) (node (lf 52232909938719) (lf 9371783753541599313964) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249018089) (lf 122055723565076) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 11208351879) (lf 17249067261) (lf 130855037943876) (lf 11208351879)) (node (lf 61026184060943) (lf 878297595452440606) (lf 61026184060943) (lf 61026184060943)) (node (lf 963880284776317062) (lf 7379409283991684235292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608413863) (lf 9371846814931498893376) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 3408175) (lf 693635708623208468) (lf 117110136316053)) (node (lf 103916265447589) (lf 94567329038380) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449862223) (lf 900805694897848348) (lf 7449862223) (lf 7449862223)) (node (lf 110016824881924623630434348) (lf 417824) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1302559) (lf 3244381) (lf 1153029265336860704) (lf 1302559)) (node (lf 855787295844221082) (lf 1144016569262653498) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040021) (lf 7379508369780556333096) (lf 2040021) (lf 2040021)) (node (lf 2023651) (lf 1112518862144634928) (lf 2023651) (lf 2023651))) (node (node (lf 3154452519) (lf 3539327) (lf 8560226106682844512324) (lf 3154452519)) (node (lf 8523341871) (lf 1035953271707844708) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 9150548925446248644652) (lf 1827025) (lf 1827025)) (node (lf 16846250171) (lf 129752707727386) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 352267) (lf 3416479) (lf 127558113624156) (lf 352267)) (node (lf 1071953480082833550) (lf 1116979578335592478) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13490512069) (lf 9371702679952213475356) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 9371900862525073948744) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671546515) (lf 3391803) (lf 8560172037099036901396) (lf 10671546515)) (node (lf 516119) (lf 963877534318641198) (lf 516119) (lf 516119)) (node (lf 8043744303020015894674) (lf 1035913683719208988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574823) (lf 13959299123) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 999903581552459926) (lf 3539301) (lf 7305793448880598712356) (lf 999903581552459926)) (node (lf 35738221977645) (lf 1135012668542779456) (lf 35738221977645) (lf 35738221977645)) (node (lf 6107586587) (lf 9371846801737359360040) (lf 6107586587) (lf 6107586587)) (node (lf 8389566517) (lf 1112516664597741638) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825541157) (lf 900803497686532120) (lf 9445777909713082318918) (lf 3825541157)) (node (lf 70922862469153) (lf 136348770959472) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 864786793483468846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224768221) (lf 11006197796) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 15838576682) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 774704907143184412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 8412490000317058220056) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 900818889037381684) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1543675923) (lf 3408153) (lf 6493947546356924235790) (lf 1543675923)) (node (lf 62126769446953) (lf 963862688562855976) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679499) (lf 9150368772665060474908) (lf 1679499) (lf 1679499)) (node (lf 136904835899593) (lf 1035944470044786772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102814874558611) (lf 3293509) (lf 8560172040397571784730) (lf 102814874558611)) (node (lf 3825639449) (lf 963869285632622644) (lf 3825639449) (lf 3825639449)) (node (lf 14832803989) (lf 7379508364282998194206) (lf 14832803989) (lf 14832803989)) (node (lf 62129856913489) (lf 1112485874916261908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1017911383462019235) (lf 3482023) (lf 1071986461069115434) (lf 1017911383462019235)) (node (lf 103916399599773) (lf 1135017070347386952) (lf 103916399599773) (lf 103916399599773)) (node (lf 105181121517887267174711324) (lf 9297942734051098345516) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2089207) (lf 130851414065166) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630814725) (lf 70927023841393) (lf 120958896275516) (lf 4630814725)) (node (lf 103915728511141) (lf 1035913685531148316) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 8412670144302153367576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 1026922977138868282) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46731190542357) (lf 3309861) (lf 7305703364793423233038) (lf 46731190542357)) (node (lf 1482931) (lf 878300894926897196) (lf 1482931) (lf 1482931)) (node (lf 15906513101) (lf 9150422815860589019164) (lf 15906513101) (lf 15906513101)) (node (lf 16040943843) (lf 9298276032309361573990) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129505521685) (lf 3293521) (lf 882802288551657504) (lf 51129505521685)) (node (lf 16711622825) (lf 900827140340645946) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 1144001175227334686) (lf 14967038151) (lf 14967038151)) (node (lf 1007733) (lf 130853897093152) (lf 1007733) (lf 1007733))) (node (node (lf 125905424130181) (lf 3375485) (lf 8560172059089269456956) (lf 125905424130181)) (node (lf 9298023808194401632412) (lf 1144030862913814612) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12913288357382577569822) (lf 7896107278036934131756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2056315) (lf 140747421515796) (lf 2056315) (lf 2056315)))) (node (node (node (lf 891803995751956615) (lf 17249067201) (lf 122059079008326) (lf 891803995751956615)) (node (lf 91276186993368266130636814) (lf 864777999202385950) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1646665) (lf 9297870667660967264284) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 9298185939426093072448) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822122132367603810436) (lf 3375413) (lf 792714901499150356) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 1135001673426501676) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965257) (lf 8412670146501176623132) (lf 7583965257) (lf 7583965257)) (node (lf 130307900350637) (lf 12013830180) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 52229017165847) (lf 3162463) (lf 999920069864292384) (lf 52229017165847)) (node (lf 1126004372998078618) (lf 954868683447631936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711852185) (lf 837761897184313384) (lf 16711852185) (lf 16711852185)) (node (lf 2056371) (lf 1112519962461585468) (lf 2056371) (lf 2056371))) (node (node (lf 11745435815) (lf 702645114081869848) (lf 8560280149878373056580) (lf 11745435815)) (node (lf 12953575583) (lf 1117018065000661092) (lf 12953575583) (lf 12953575583)) (node (lf 2105565) (lf 9298185928430976794668) (lf 2105565) (lf 2105565)) (node (lf 70926889607261) (lf 344096) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 3154370575) (lf 3178761) (lf 127558247841886) (lf 3154370575)) (node (lf 26941189365801) (lf 1144001176099864606) (lf 26941189365801) (lf 26941189365801)) (node (lf 15638012103) (lf 7084324429206577840156) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 9298122893429356281928) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253401) (lf 3178813) (lf 8117504222524730900500) (lf 1253401)) (node (lf 1564857) (lf 1035935128356700206) (lf 1564857) (lf 1564857)) (node (lf 51132995510293) (lf 1116978477548830748) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361578709332567834702) (lf 14765416540) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18144022470681) (lf 3539303) (lf 8781532974780047196196) (lf 18144022470681)) (node (lf 68723839311917) (lf 954873077803057163) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846135515) (lf 9298113868637915480104) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 1153057309863182440) (lf 16980582645) (lf 16980582645))) (node (node (lf 97318121824421) (lf 963853892469833752) (lf 9445777921807710224476) (lf 97318121824421)) (node (lf 96718788228421268288176160) (lf 139647305891952) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 59930162520133) (lf 9150485876150976970798) (lf 59930162520133) (lf 59930162520133)) (node (lf 139105067049149) (lf 108862657576996) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155659) (lf 141304224522429) (lf 129753378816036) (lf 155659)) (node (lf 128105521160357) (lf 107212585173016) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 1144050657881211000) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328745918533) (lf 1026916380069101614) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 783713206178758790) (lf 3211535) (lf 130857453863016) (lf 783713206178758790)) (node (lf 62125695688745) (lf 878297596123529256) (lf 62125695688745) (lf 62125695688745)) (node (lf 1044949476249747652) (lf 774704905331245084) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642313) (lf 9298185943824139583560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 101165338640532) (lf 3350935) (lf 882790193923620890) (lf 101165338640532)) (node (lf 1466535) (lf 1135014320159031342) (lf 1466535) (lf 1466535)) (node (lf 12544308434414017740820) (lf 9372080982320913285148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773485231) (lf 16577790056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362346527) (lf 3260781) (lf 999895880608120874) (lf 4362346527)) (node (lf 68723570745373) (lf 1026930675532202056) (lf 68723570745373) (lf 68723570745373)) (node (lf 14698569883) (lf 9298185926231953539112) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 90169483231246) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597579) (lf 141304358887647) (lf 108863462883376) (lf 1597579)) (node (lf 1417261) (lf 837755301926486044) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 810731503327019032) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 1144013269855240244) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10134659219) (lf 3195163) (lf 936826793187606542) (lf 10134659219)) (node (lf 106114751783081) (lf 92368305782824) (lf 106114751783081) (lf 106114751783081)) (node (lf 1925259) (lf 7379508363183486566428) (lf 1925259) (lf 1925259)) (node (lf 1117020816129425576) (lf 9372081013107238862932) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 8043618172539944263818) (lf 3293511) (lf 8191291202118238208026) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 1035935128759353396) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 900806794409476126) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695761) (lf 882803943590625306) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 55528894341157) (lf 3539315) (lf 8560172052492199690288) (lf 55528894341157)) (node (lf 139101174472885) (lf 963886877818667092) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353237) (lf 7084387488397454164012) (lf 16980353237) (lf 16980353237)) (node (lf 113643749955258445950943288) (lf 9932455956) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1105927) (lf 70926889590897) (lf 140750105870396) (lf 1105927)) (node (lf 1062952877965025444) (lf 1116999920441557020) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 56630687899719) (lf 1134990677303492632) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 1116994970223247418) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 83418980840616371656237074) (lf 3162411) (lf 8560172033800502018062) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 900814492802809900) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465223) (lf 9150449837458353291292) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930661) (lf 9372081032898448162936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121508719730843) (lf 3539285) (lf 882808885621522464) (lf 121508719730843)) (node (lf 67624059232299) (lf 1035935129162006586) (lf 67624059232299) (lf 67624059232299)) (node (lf 14430150809) (lf 8486276985408123666472) (lf 14430150809) (lf 14430150809)) (node (lf 111830139851395718072385586) (lf 1112496871106445348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6641602578041397330052) (lf 3539325) (lf 7674737355146901635140) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 117660831318102) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 9371846803936382615596) (lf 14967038111) (lf 14967038111)) (node (lf 17114833147) (lf 103364428267546) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 598041) (lf 1157564759124410560) (lf 120960238452816) (lf 598041)) (node (lf 105015240155279) (lf 954870333990141982) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416071) (lf 7084306414808068325404) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 9298276011418640646208) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2080579607) (lf 3522869) (lf 7231862348601457147924) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 878304193596047406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 963856089681149980) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598604) (lf 16577331248) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421577519247) (lf 3318163) (lf 7231916400593078714404) (lf 87421577519247)) (node (lf 68723839311931) (lf 1026927930309902400) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117010369560772760) (lf 9298023796645367906344) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 999906881429028932) (lf 2007157) (lf 2007157))) (node (node (lf 11745419399) (lf 878296495538143256) (lf 8781695121958818873412) (lf 11745419399)) (node (lf 12819226783) (lf 126453166243942) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 1135001672419770412) (lf 6913040483) (lf 6913040483)) (node (lf 70926889361469) (lf 13959299104) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104127525053) (lf 12616957994) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 1135014318682636312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 869299194305118384) (lf 6346382606463792283672) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280612) (lf 1135002771931398190) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604687) (lf 3522835) (lf 140753461313646) (lf 3288604687)) (node (lf 35737416605737) (lf 878304193193394216) (lf 35737416605737) (lf 35737416605737)) (node (lf 745539) (lf 6862972507520915324956) (lf 745539) (lf 745539)) (node (lf 108807456308923179341512744) (lf 9371981927318366765128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 85231410240267290920763402) (lf 3473729) (lf 6936714446720102334490) (lf 85231410240267290920763402)) (node (lf 2023615) (lf 878304193998700596) (lf 2023615) (lf 2023615)) (node (lf 14295916741) (lf 7822194193255813709854) (lf 14295916741) (lf 14295916741)) (node (lf 139654017663150) (lf 16577839214) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 4362346521) (lf 3211631) (lf 882808885621522474) (lf 4362346521)) (node (lf 106115557187765) (lf 109958679560203) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718605909) (lf 1116985074618597416) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 107761669537806) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106334) (lf 127555160834096) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 900805696709787676) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943860034904130) (lf 8412580072309605793816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 134706081079493) (lf 7896107285733515526202) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161240211) (lf 3326235) (lf 8707601871202370748430) (lf 14161240211)) (node (lf 97318457409704) (lf 1134999474403246120) (lf 97318457409704) (lf 97318457409704)) (node (lf 6241787981) (lf 9297969746852769595420) (lf 6241787981) (lf 6241787981)) (node (lf 1925227) (lf 9150621013826612281444) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236565) (lf 3244363) (lf 9445777885523826507802) (lf 18143888236565)) (node (lf 12416622761) (lf 1116999922052169780) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 954849989938020382) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129722499121) (lf 135801497583648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88255274414894044026257412) (lf 3424633) (lf 8191291214212866113584) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 1035944475614822484) (lf 103915996946589) (lf 103915996946589)) (node (lf 16980353181) (lf 837764096207568940) (lf 16980353181) (lf 16980353181)) (node (lf 17249018101) (lf 108861583835156) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2617368583) (lf 14167680482238421401664) (lf 122058944790596) (lf 2617368583)) (node (lf 1433647) (lf 1144021518205829148) (lf 1433647) (lf 1433647)) (node (lf 127007083520135) (lf 6420178592157042720796) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608643271) (lf 900825486107148352) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283283) (lf 3309867) (lf 8560280120191559106574) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 1026915282369413164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989319) (lf 7896107269240841109532) (lf 6375989319) (lf 6375989319)) (node (lf 110016824881924623630630988) (lf 16577052686) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 120958896808090) (lf 3539287) (lf 1044942872669356064) (lf 120958896808090)) (node (lf 94905178124557991190806554) (lf 1116999922454822970) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711868617) (lf 9371720700947792756776) (lf 16711868617) (lf 16711868617)) (node (lf 2007251) (lf 135805658841130) (lf 2007251) (lf 2007251))) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8707755023276515573828) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 1135024766928781398) (lf 4228341791) (lf 4228341791)) (node (lf 1144036915530088606) (lf 9150539918246993887276) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816747) (lf 120956614574106) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1138699) (lf 3260675) (lf 130855843250256) (lf 1138699)) (node (lf 131404458745999) (lf 1035935127282958366) (lf 131404458745999) (lf 131404458745999)) (node (lf 7047028805) (lf 756690506821730332) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 954873079682203720) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268893331) (lf 3506487) (lf 7305793440084505690132) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 900827139535339566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9150611967044938924060) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 16577495108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122608365592719) (lf 3391845) (lf 7305757420083579682852) (lf 122608365592719)) (node (lf 33539064438813) (lf 107215269527616) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255152219) (lf 900812291967615016) (lf 8255152219) (lf 8255152219)) (node (lf 8121131061) (lf 1112519962998456388) (lf 8121131061) (lf 8121131061))) (node (node (lf 1384489) (lf 878304192119652376) (lf 8707800060372300988486) (lf 1384489)) (node (lf 35738221944865) (lf 1135033563021803622) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772475619) (lf 9372080991117006307372) (lf 15772475619) (lf 15772475619)) (node (lf 114852675792889672658288700) (lf 15838576672) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1335429) (lf 9445872513899808129212) (lf 14764703786) (lf 1335429)) (node (lf 32438747504683) (lf 878288799225069596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1153027620231119024) (lf 6641584554839210524696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132963) (lf 837768494254080052) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 663585) (lf 3277077) (lf 8559955861018387841038) (lf 663585)) (node (lf 62126769446957) (lf 900827139132686376) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679555) (lf 8412499009715336232988) (lf 1679555) (lf 1679555)) (node (lf 136904835915977) (lf 9298276015816687157320) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87421711769747) (lf 3195205) (lf 8781442897289941483546) (lf 87421711769747)) (node (lf 1515577) (lf 900827139937992756) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 9371720695450234617886) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 135799215751182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6644129827) (lf 3342703) (lf 936857579513495594) (lf 6644129827)) (node (lf 103916399665325) (lf 1117002671837872200) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839352759550854397980) (lf 7822203208151649861676) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 974951) (lf 122055320911886) (lf 974951) (lf 974951)))) (node (node (node (lf 565253) (lf 9408965512754617893054) (lf 107764756545596) (lf 565253)) (node (lf 59926672416805) (lf 963856091493089308) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 9150485864056349065240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 9371846811632964010042) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46730922074131) (lf 3195173) (lf 882783596853936142) (lf 46730922074131)) (node (lf 434227) (lf 783720902490964012) (lf 434227) (lf 434227)) (node (lf 7315628109) (lf 8412553052910864777244) (lf 7315628109) (lf 7315628109)) (node (lf 16040960235) (lf 1117019159479058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129237069845) (lf 3178833) (lf 999889283538255904) (lf 51129237069845)) (node (lf 12953526425) (lf 864793392365174842) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 9298194927933650157598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111225898279995991999184944) (lf 122057803939872) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 125905692598437) (lf 3539321) (lf 8781713125362212110384) (lf 125905692598437)) (node (lf 7084401006900703232156) (lf 1117009268907638868) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418591) (lf 9298023798844391161900) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 127553281785876) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13355835527) (lf 141304359002305) (lf 140750642741316) (lf 13355835527)) (node (lf 61026049810471) (lf 810734803673841694) (lf 61026049810471) (lf 61026049810471)) (node (lf 1035937878814244998) (lf 8412426952121298173980) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 9298113881832055013440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626117) (lf 3440943) (lf 7231817312605183361044) (lf 99516339626117)) (node (lf 103916265447573) (lf 107213927350316) (lf 103916265447573) (lf 103916265447573)) (node (lf 6375989263) (lf 9150485866255372320796) (lf 6375989263) (lf 6375989263)) (node (lf 110016824868412175078228012) (lf 1466400) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 18144022454287) (lf 3277149) (lf 990900775847247904) (lf 18144022454287)) (node (lf 1126004373065261234) (lf 1144021520219095098) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1745049) (lf 810740299420041256) (lf 1745049) (lf 1745049)) (node (lf 2023603) (lf 1112519961656279088) (lf 2023603) (lf 2023603))) (node (node (lf 6912548903) (lf 3277185) (lf 8707800059272789360708) (lf 6912548903)) (node (lf 8523341855) (lf 125353654616164) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 9298122878036193493036) (lf 2105567) (lf 2105567)) (node (lf 16846119099) (lf 130852219371546) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1171595) (lf 3514795) (lf 129757136912476) (lf 1171595)) (node (lf 1071961176731410574) (lf 1116999920575774750) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 128106595147973) (lf 6420241642551826022428) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500754985) (lf 8412679177889687191624) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642899) (lf 3440955) (lf 8707745989688981749780) (lf 14429642899)) (node (lf 319511) (lf 1026916381881040942) (lf 319511) (lf 319511)) (node (lf 1744981) (lf 9150620974244193681436) (lf 1744981) (lf 1744981)) (node (lf 62129856897071) (lf 13960110160) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 999903581552459918) (lf 3359079) (lf 7674728330355460833316) (lf 999903581552459918)) (node (lf 35738221977629) (lf 1135014321366990912) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 8486457129393218813992) (lf 8255135771) (lf 8255135771)) (node (lf 7852564565) (lf 1112516665268830288) (lf 7852564565) (lf 7852564565))) (node (node (lf 7046766629) (lf 900827138058944536) (lf 8707863122861712195676) (lf 7046766629)) (node (lf 96716463925156082222497824) (lf 136352529055856) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 9150449847353957941294) (lf 1876069) (lf 1876069)) (node (lf 141304224768189) (lf 96768029491236) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1335431) (lf 70927023726687) (lf 15972810794) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 878296495806578716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 9297933715856727310360) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 9371846808334429126708) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1812111379) (lf 3424537) (lf 7674539167076483022862) (lf 1812111379)) (node (lf 7583703081) (lf 1026913083346157608) (lf 7583703081) (lf 7583703081)) (node (lf 1794243) (lf 9297942725255005323292) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 1117009263874408532) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 102815008776339) (lf 3342661) (lf 7674737332057157451802) (lf 102815008776339)) (node (lf 8120639541) (lf 963877534721294388) (lf 8120639541) (lf 8120639541)) (node (lf 16443416773) (lf 810734801861902366) (lf 16443416773) (lf 16443416773)) (node (lf 62129856913457) (lf 882803943187972116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351717) (lf 3359091) (lf 7231970450385677025328) (lf 1351717)) (node (lf 139100906021037) (lf 1144024264971190283) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492372788570325020) (lf 6862999537914772619308) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2023655) (lf 140747018862606) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074183301) (lf 70927023841345) (lf 122058407919676) (lf 11074183301)) (node (lf 130304007577765) (lf 1035935127148740636) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 954846691403137048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 9150611983537613340730) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801155093) (lf 3326245) (lf 7674638246268285353998) (lf 46732801155093)) (node (lf 1532083) (lf 837764098019508268) (lf 1532083) (lf 1532083)) (node (lf 14832738501) (lf 9297996768450533867548) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 9372081023002843512934) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384602653) (lf 3375445) (lf 936845484885409824) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 954865384912748602) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430036119) (lf 9372062969021915398174) (lf 14430036119) (lf 14430036119)) (node (lf 958563) (lf 135805658841120) (lf 958563) (lf 958563))) (node (node (lf 99517413499013) (lf 3391869) (lf 8781532987974186729532) (lf 99517413499013)) (node (lf 9298010295745849426076) (lf 1144030866671910996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12913288357382309134366) (lf 8412616112101741101100) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8523849851) (lf 10335027226) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 204807) (lf 17249050873) (lf 127556637229126) (lf 204807)) (node (lf 91277957943850287122169894) (lf 878307491057238046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120453701) (lf 9371657643955939688476) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 9371972915721065496640) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7822230220957885309074) (lf 3391797) (lf 882786895388737556) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 1135014320024813612) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540220488) (lf 954848890426392604) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127639725) (lf 16577232932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 52229017165839) (lf 3211615) (lf 1071977664975962144) (lf 52229017165839)) (node (lf 1548349) (lf 954870336271843392) (lf 1548349) (lf 1548349)) (node (lf 2040009) (lf 9297996775047603634216) (lf 2040009) (lf 2040009)) (node (lf 1859795) (lf 891820490371940420) (lf 1859795) (lf 1859795))) (node (node (lf 11342766215) (lf 878287699444989976) (lf 8707854102468317904964) (lf 11342766215)) (node (lf 17114341567) (lf 1135032459752079460) (lf 17114341567) (lf 17114341567)) (node (lf 17248788689) (lf 1035922479812231212) (lf 17248788689) (lf 17248788689)) (node (lf 68727731888189) (lf 11811553312) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 81605370723245044522893318) (lf 3211529) (lf 129757271130206) (lf 81605370723245044522893318)) (node (lf 3288719405) (lf 1144021518340046878) (lf 3288719405) (lf 3288719405)) (node (lf 14027399365) (lf 7379472334386467536924) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 9371909869724328706120) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214797333) (lf 3195197) (lf 8781650059574266019860) (lf 2214797333)) (node (lf 1515687) (lf 95666840666158) (lf 1515687) (lf 1515687)) (node (lf 64327135043605) (lf 1134992876326748188) (lf 64327135043605) (lf 64327135043605)) (node (lf 110620845065368920025317422) (lf 16577691740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214846493) (lf 3309929) (lf 7674737337554715590692) (lf 2214846493)) (node (lf 68723839311901) (lf 954873081494143048) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853147) (lf 9371900844932887904296) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 1153057310131617900) (lf 16712114405) (lf 16712114405))) (node (node (lf 128104447402149) (lf 1026904287253135384) (lf 8781713149551467921500) (lf 128104447402149)) (node (lf 96718788228421268019740704) (lf 139651063988336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 55531981545509) (lf 9298059828740921819182) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224719085) (lf 114360215797796) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 286739) (lf 139104664527069) (lf 130852890460196) (lf 286739)) (node (lf 128105521225897) (lf 1116976279800709144) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171377) (lf 1144052853146370172) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 9150611976940543574062) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 270351) (lf 3391763) (lf 140753058660456) (lf 270351)) (node (lf 4362477615) (lf 810740301231980584) (lf 4362477615) (lf 4362477615)) (node (lf 745549) (lf 9150359765465805717532) (lf 745549) (lf 745549)) (node (lf 66528037642281) (lf 9371972920119112007752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3375425) (lf 891797393312579610) (lf 1269787)) (node (lf 1466519) (lf 1144009972192886830) (lf 1466519) (lf 1466519)) (node (lf 102762974726246480931749908) (lf 6346436652957855711262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 15839158380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830105) (lf 3309933) (lf 1044931877552914474) (lf 2214830105)) (node (lf 95509714830349899919687708) (lf 1026930679290298440) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16846119067) (lf 1035920280788975656) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 9529802766) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 114361021104176) (lf 1335443)) (node (lf 26941055131685) (lf 878304192388087836) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 9371756720948718764056) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 864793390553235514) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403094675) (lf 3244315) (lf 6493992582353198022670) (lf 10403094675)) (node (lf 106114751766697) (lf 107213658914856) (lf 106114751766697) (lf 106114751766697)) (node (lf 1053962173263921290) (lf 8412526031313100505116) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1049465172316979368) (lf 1135024762163953750) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 8043618171440365453450) (lf 3342663) (lf 8707800036183045177370) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 98965375549492) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 9150485867354883948574) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695729) (lf 936847139119169562) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88253503491431971867082756) (lf 3252619) (lf 8707746005082144538672) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 963886881576763476) (lf 106115557073053) (lf 106115557073053)) (node (lf 14832803997) (lf 7379535393577343860780) (lf 14832803997) (lf 14832803997)) (node (lf 13872528070710259515448) (lf 96766955749396) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 122887) (lf 70926889590849) (lf 108864805060676) (lf 122887)) (node (lf 129754184655012) (lf 1134992877333479452) (lf 129754184655012) (lf 129754184655012)) (node (lf 47833655336967) (lf 1143997876692451352) (lf 47833655336967) (lf 47833655336967)) (node (lf 108203214782563847118798886) (lf 1135009369001164858) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371656237060) (lf 3195179) (lf 8707745986390446866446) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 900827139401121836) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376005711) (lf 9298023790048298139676) (lf 6376005711) (lf 6376005711)) (node (lf 62129722662957) (lf 9529876494) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 121508719730837) (lf 3359063) (lf 891820483057057824) (lf 121508719730837)) (node (lf 67623924883483) (lf 102263910432826) (lf 67623924883483) (lf 67623924883483)) (node (lf 1761481) (lf 774711502401011752) (lf 1761481) (lf 1761481)) (node (lf 2023669) (lf 107764152565802) (lf 2023669) (lf 2023669))) (node (node (lf 8412526040113757855906) (lf 3359103) (lf 8117459212916736180292) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 1117010364661170262) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 7896161321232462676012) (lf 17114587295) (lf 17114587295)) (node (lf 16980599019) (lf 107762474844186) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 598057) (lf 3162371) (lf 122059750096976) (lf 598057)) (node (lf 131404458762415) (lf 963857191004717086) (lf 131404458762415) (lf 131404458762415)) (node (lf 7047028807) (lf 7379454319987958022172) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 9372062987713613070400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838675991) (lf 3359031) (lf 7231916391796985692180) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 864786795295408174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 9298122869240100470812) (lf 6107586579) (lf 6107586579)) (node (lf 1135037413930598572) (lf 12617932860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 105014032031887) (lf 3342687) (lf 8707655926492527198244) (lf 105014032031887)) (node (lf 33539064504365) (lf 1035933476740448320) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 7822320299542938452008) (lf 1794139) (lf 1794139)) (node (lf 8389599349) (lf 1044942877702815812) (lf 8389599349) (lf 8389599349))) (node (node (lf 15503581351) (lf 878297595049787416) (lf 9445777908613570691140) (lf 15503581351)) (node (lf 17114325167) (lf 126456924340326) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 1144008871808729132) (lf 7181475939) (lf 7181475939)) (node (lf 68726792364093) (lf 14764703776) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131228) (lf 13153894442) (lf 1106053)) (node (lf 1044936279962468516) (lf 1143997877564981272) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9445602264933595545776) (lf 7379400274593406222360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598382910851810972958756) (lf 9298276001523035996206) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5436088335) (lf 3178773) (lf 666610812324053006) (lf 5436088335)) (node (lf 3288703017) (lf 864783496760524840) (lf 3288703017) (lf 3288703017)) (node (lf 876611) (lf 7379481341585722294300) (lf 876611) (lf 876611)) (node (lf 136904835916005) (lf 1117002666804641864) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 85232590831888008332066826) (lf 3522881) (lf 792718200034115610) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 864790093830291508) (lf 1368215) (lf 1368215)) (node (lf 14295916693) (lf 8412490003615593103390) (lf 14295916693) (lf 14295916693)) (node (lf 139654017630382) (lf 17181335680) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10625612834976808796184) (lf 3260783) (lf 1044942872669356074) (lf 10625612834976808796184)) (node (lf 106115557187757) (lf 109960491827272) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556749) (lf 1134999473396514856) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298276040562678857908) (lf 108861181181966) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1089541) (lf 9445881521099734106302) (lf 129754184122416) (lf 1089541)) (node (lf 59926403964965) (lf 900827138327379996) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926090784102505085681668) (lf 864774698855563288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134706081079461) (lf 900822187572265018) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7748434236364146507923) (lf 3359007) (lf 8781388847497343172622) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1135014319756378152) (lf 105564995961004) (lf 105564995961004)) (node (lf 7315529805) (lf 7084387479601361141788) (lf 7315529805) (lf 7315529805)) (node (lf 7449976939) (lf 1117018059967430756) (lf 7449976939) (lf 7449976939))) (node (node (lf 33537319477275) (lf 3260747) (lf 90162772344864) (lf 33537319477275)) (node (lf 12416622745) (lf 1135014320561684532) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 9298113863140357341214) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084153425) (lf 107764152565792) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 99517413499043) (lf 3449251) (lf 8781587024572645507120) (lf 99517413499043)) (node (lf 139100905971885) (lf 116557561593940) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298154428528259072156) (lf 9150422824656682041388) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16712114409) (lf 114359142055956) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4764852231) (lf 14167680482238152966208) (lf 127556503011396) (lf 4764852231)) (node (lf 26941189349391) (lf 756691608145297438) (lf 26941189349391) (lf 26941189349391)) (node (lf 127008023044231) (lf 6641539521041959993372) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777095) (lf 9150485886046581620800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516339658901) (lf 3326251) (lf 8707908115977032499214) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 1026927928967725100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731143) (lf 8412616103305648078876) (lf 7449731143) (lf 7449731143)) (node (lf 110016824881924623630630956) (lf 12013699092) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 990895282651873428) (lf 3178845) (lf 1062957271447273504) (lf 990895282651873428)) (node (lf 105016045559963) (lf 1135009370007896122) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868569) (lf 7822203205952626606120) (lf 16711868569) (lf 16711868569)) (node (lf 2007219) (lf 882803945067020336) (lf 2007219) (lf 2007219))) (node (node (lf 8412526040113757855876) (lf 3473791) (lf 8781541999571487998020) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1144031962425442390) (lf 8523341883) (lf 8523341883)) (node (lf 1827037) (lf 9298113870836938735660) (lf 1827037) (lf 1827037)) (node (lf 17114816731) (lf 122056126218266) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 122891) (lf 3318163) (lf 140751448047696) (lf 122891)) (node (lf 855780697969049742) (lf 86870747643934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7047094345) (lf 9150341751067296202780) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 9150539933640156676168) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671562903) (lf 3522871) (lf 8117450179329202356244) (lf 10671562903)) (node (lf 516153) (lf 954858787842981934) (lf 516153) (lf 516153)) (node (lf 14698602707) (lf 9298185919634883772444) (lf 14698602707) (lf 14698602707)) (node (lf 1135037413527748780) (lf 13289021510) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 855771350710796430) (lf 3457381) (lf 8117414159328276348964) (lf 855771350710796430)) (node (lf 68723570860077) (lf 1116998270033264704) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 9150485872852442087464) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 1153029268759904324) (lf 8389566565) (lf 8389566565))) (node (node (lf 2751782949) (lf 864774700667502616) (lf 8707854103567829532742) (lf 2751782949)) (node (lf 70922862567473) (lf 1144040758518464614) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 9150422825756193669166) (lf 15504007331) (lf 15504007331)) (node (lf 114852565098911132447113276) (lf 15972810784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 14898937898) (lf 1597573)) (node (lf 32438613270563) (lf 756690508633669660) (lf 32438613270563) (lf 32438613270563)) (node (lf 1153027620096901296) (lf 756688307798474776) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474425541) (lf 9297996781644673400884) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 663601) (lf 3293461) (lf 8781316789903305113614) (lf 663601)) (node (lf 7583703085) (lf 954855489308098600) (lf 7583703085) (lf 7583703085)) (node (lf 1794253) (lf 8486285986010308657180) (lf 1794253) (lf 1794253)) (node (lf 136904835915945) (lf 9372062992111659581512) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 102815008792731) (lf 3227973) (lf 7231970438291049119770) (lf 102815008792731)) (node (lf 4362543157) (lf 954862086377865268) (lf 4362543157) (lf 4362543157)) (node (lf 14832804037) (lf 9297942726354516951070) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946225) (lf 806234503185203220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11208532131) (lf 3441009) (lf 1062970465587003434) (lf 11208532131)) (node (lf 103916399665309) (lf 1135017065582231563) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492372788973043740) (lf 783720900679024684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 127552879132686) (lf 974935) (lf 974935)))) (node (node (node (lf 2483200005) (lf 2105473) (lf 108864268189756) (lf 2483200005)) (node (lf 59927477755949) (lf 1026906486276390940) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 9298059816646293913624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041039229092) (lf 954865383100809274) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801122323) (lf 3227941) (lf 936826793187688462) (lf 46732801122323)) (node (lf 483379) (lf 878297596391964716) (lf 483379) (lf 483379)) (node (lf 14027432133) (lf 8486340029205837201436) (lf 14027432133) (lf 14027432133)) (node (lf 15906726115) (lf 1135033558256975974) (lf 15906726115) (lf 15906726115))) (node (node (lf 51131384569883) (lf 3211601) (lf 1071946878649925664) (lf 51131384569883)) (node (lf 16711688377) (lf 878307492936286266) (lf 16711688377) (lf 16711688377)) (node (lf 14967038163) (lf 1116979577060458526) (lf 14967038163) (lf 14967038163)) (node (lf 111225898279995991730552880) (lf 135804584968224) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99517145063557) (lf 3187075) (lf 7305793462074738245692) (lf 99517145063557)) (node (lf 9298023808194401697964) (lf 1135023663659057236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12913288357382577635406) (lf 9371810775139363586092) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 16712016057) (lf 129752305074196) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13355901063) (lf 17249067257) (lf 114362497499206) (lf 13355901063)) (node (lf 61027123585067) (lf 878300893987373086) (lf 61027123585067) (lf 61027123585067)) (node (lf 8486466154191170060422) (lf 711654510547943452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 9371900858127027437632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136348821) (lf 3457327) (lf 7674539170375017906196) (lf 117110136348821)) (node (lf 134702859493557) (lf 1116987274916986924) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449731087) (lf 9298059818845317169180) (lf 7449731087) (lf 7449731087)) (node (lf 110016824881924623227781164) (lf 974880) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 34636831121435) (lf 3293533) (lf 999907975236206624) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 900825487919087680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 7822257249148155150376) (lf 16711852233) (lf 16711852233)) (node (lf 2056419) (lf 882808893070671932) (lf 2056419) (lf 2056419))) (node (node (lf 6912598055) (lf 3309953) (lf 8781587035567761784900) (lf 6912598055)) (node (lf 12953575611) (lf 125357412712548) (lf 12953575611) (lf 12953575611)) (node (lf 17248805073) (lf 1026915280557473836) (lf 17248805073) (lf 17248805073)) (node (lf 9372081034554964132026) (lf 140747824168986) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1269899) (lf 3547567) (lf 130856648556636) (lf 1269899)) (node (lf 1071961176664227982) (lf 1134993976845107230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399367) (lf 6641602571436743295004) (lf 14027399367) (lf 14027399367)) (node (lf 57731273269289) (lf 963880278936961096) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14429708439) (lf 3473723) (lf 8781532965983954173972) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 1026927929101942830) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51132995625029) (lf 9298194926834138529820) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826572574767) (lf 13959618640) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 999903581552427150) (lf 3408231) (lf 8117450188125295378468) (lf 999903581552427150)) (node (lf 68723839311925) (lf 1144019867797536832) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967087323) (lf 954855487496159272) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 1112519963803762768) (lf 7852564533) (lf 7852564533))) (node (node (lf 7046832169) (lf 954846693215076376) (lf 8707908158857985982556) (lf 7046832169)) (node (lf 96718788228421268288241712) (lf 138547794247792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731139264581) (lf 9298023799943902789678) (lf 57731139264581) (lf 57731139264581)) (node (lf 139105067180253) (lf 103365099356196) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597575) (lf 115457138711704186634747966) (lf 17180917802) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 783712106397941788) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1614019) (lf 9371720692151699734552) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 954862084565925940) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570207763) (lf 3473689) (lf 78068144406542) (lf 5570207763)) (node (lf 7583834161) (lf 1026927928699289640) (lf 7583834161) (lf 7583834161)) (node (lf 1925315) (lf 9371729701549977747484) (lf 1925315) (lf 1925315)) (node (lf 128108474212521) (lf 1135023662652325972) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 120409073901723) (lf 3162439) (lf 8191246166121964421146) (lf 120409073901723)) (node (lf 4362543145) (lf 1026919680415924276) (lf 4362543145) (lf 4362543145)) (node (lf 14295802005) (lf 9371783745845017919518) (lf 14295802005) (lf 14295802005)) (node (lf 70926084202577) (lf 1112496870032703508) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 29140078370853) (lf 3391859) (lf 7305793455477668479024) (lf 29140078370853)) (node (lf 139100906021021) (lf 1144024265844047944) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832853205) (lf 7084360466799689891884) (lf 14832853205) (lf 14832853205)) (node (lf 2023639) (lf 84672327663636) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221666949) (lf 70927023808625) (lf 127555966140476) (lf 13221666949)) (node (lf 130304812916909) (lf 85771236016156) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670172895966150788) (lf 9298185917435860516888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 9298185936127558189114) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801187861) (lf 3375401) (lf 8191147080333092323342) (lf 46732801187861)) (node (lf 1466531) (lf 878304193461829676) (lf 1466531) (lf 1466531)) (node (lf 15906480325) (lf 9371783744745506291740) (lf 15906480325) (lf 15906480325)) (node (lf 1126030764565946594) (lf 1135043453861691504) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 51131384569877) (lf 3391829) (lf 990888681219162144) (lf 51131384569877)) (node (lf 1531963) (lf 954870335869190202) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 9372080983420424912926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958547) (lf 140749501890592) (lf 958547) (lf 958547))) (node (node (lf 125906229502117) (lf 3416479) (lf 9445615774628938547260) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 1026938372113596502) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14967070935) (lf 900814490990870572) (lf 14967070935) (lf 14967070935)) (node (lf 8389615723) (lf 90170288537626) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4899282951) (lf 141304224751809) (lf 129755660517446) (lf 4899282951)) (node (lf 91277957943850287122137102) (lf 900806796221415454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259987013) (lf 6346436651858344083484) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1116998268758130752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230218758660702340) (lf 3424565) (lf 936830091722489876) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 1144008872681259052) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 9150539909450900865052) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590605) (lf 1466410) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52228882915351) (lf 3244383) (lf 1071978764487606304) (lf 52228882915351)) (node (lf 35738222026805) (lf 963875882702389312) (lf 35738222026805) (lf 35738222026805)) (node (lf 1646745) (lf 7379562412976084877352) (lf 1646745) (lf 1646745)) (node (lf 1859763) (lf 1112497972765573188) (lf 1859763) (lf 1859763))) (node (node (lf 15503532199) (lf 756688309610414104) (lf 8781641078763290329156) (lf 15503532199)) (node (lf 12819325103) (lf 1135032463510175844) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 9150620983040286703660) (lf 2105553) (lf 2105553)) (node (lf 70926889558125) (lf 12616957984) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 86871016292486) (lf 3227913) (lf 130856782774366) (lf 86871016292486)) (node (lf 62125695688749) (lf 774711504212951080) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035269) (lf 7822194192156302082076) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 8486529204579442917448) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10330428900450345598996) (lf 3244349) (lf 84665214173210) (lf 10330428900450345598996)) (node (lf 1515671) (lf 107214061568046) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509879364) (lf 1144000075715706908) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110621361578709332567638062) (lf 14899634270) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 35736342749213) (lf 3178861) (lf 8707854084876131860516) (lf 35736342749213)) (node (lf 33538661785629) (lf 954873085252239432) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967070931) (lf 8486529186987256873000) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 81373390077966) (lf 16712114389) (lf 16712114389))) (node (node (lf 128104984289447) (lf 1035911486507892760) (lf 9445795936206219739228) (lf 128104984289447)) (node (lf 96718788228420168508112928) (lf 1135043454868357240) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930430971973) (lf 9371846805035894243374) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224719037) (lf 120957285662756) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 548883) (lf 139104664527037) (lf 140748495257636) (lf 548883)) (node (lf 828759099802173604) (lf 1116999920173121560) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728433) (lf 1144052856904466556) (lf 141300197728433) (lf 141300197728433)) (node (lf 64328208785445) (lf 9298194936729743179822) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 401423) (lf 3424531) (lf 130857722298476) (lf 401423)) (node (lf 62126769446959) (lf 878300894658461736) (lf 62126769446959) (lf 62126769446959)) (node (lf 876621) (lf 9297933718055750565916) (lf 876621) (lf 876621)) (node (lf 62129453998121) (lf 1035937872975020104) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 32437673631771) (lf 3408193) (lf 936833390257373210) (lf 32437673631771)) (node (lf 1564839) (lf 1144021519413788718) (lf 1564839) (lf 1564839)) (node (lf 12544308438262509764628) (lf 8412471989217083588638) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139654017663206) (lf 16577822828) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 35736342732825) (lf 3342701) (lf 1062946276330831914) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 1035937872303685643) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9224371956933029675162) (lf 9150620980841263448104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547861) (lf 96766553096206) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 120958090969136) (lf 1597587)) (node (lf 33538393350187) (lf 864776899690758172) (lf 33538393350187) (lf 33538393350187)) (node (lf 55531042054213) (lf 837753101091291160) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644005) (lf 9150449853951027707962) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161191059) (lf 3277083) (lf 7231862345302922264590) (lf 14161191059)) (node (lf 864788446912544936) (lf 1116985075893731368) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1679437) (lf 810733702350274588) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 9372081014206750490710) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 8043618172539877081226) (lf 3162443) (lf 8781587012478017601562) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 107214464221236) (lf 8120639513) (lf 8120639513)) (node (lf 9003002017000365523092) (lf 9298059819944828796958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186193) (lf 1112503467505221658) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88255274378863047984037892) (lf 3375481) (lf 8781532981377116962864) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 1026937272601968724) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 7822257251347178405932) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 103364025614356) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 581639) (lf 70926889525313) (lf 114362363281476) (lf 581639)) (node (lf 129754989985965) (lf 1135014318951071772) (lf 129754989985965) (lf 129754989985965)) (node (lf 98530627489893313900199942) (lf 9298275989428408090648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 9298276008120105762874) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516071190675) (lf 3244331) (lf 8781532962685419290638) (lf 99516071190675)) (node (lf 64325524299813) (lf 954857688331354156) (lf 64325524299813) (lf 64325524299813)) (node (lf 7449747535) (lf 9371810766343270563868) (lf 7449747535) (lf 7449747535)) (node (lf 68727060930605) (lf 12013649934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 103364630364308) (lf 3408215) (lf 990899676335603744) (lf 103364630364308)) (node (lf 94905178124558541550665770) (lf 107214866874426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2040023) (lf 9150359772062875484200) (lf 2040023) (lf 2040023)) (node (lf 2056437) (lf 135802839924778) (lf 2056437) (lf 2056437))) (node (node (lf 8412490009117514285188) (lf 3383707) (lf 8191246189211708604484) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 1117010368419266646) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 8486457131592242069548) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 108861986488346) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4899282969) (lf 3195139) (lf 127557308317776) (lf 4899282969)) (node (lf 131403519221903) (lf 1026907585788018718) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 8412471988117571960860) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 9372081002112122585152) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5838659603) (lf 3408183) (lf 7674638249566820237332) (lf 5838659603)) (node (lf 9002857885867424759956) (lf 878307492130979886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 9371909845535072895004) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 16577429564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122606218076303) (lf 3514795) (lf 8781442902787499622436) (lf 122606218076303)) (node (lf 33539064504349) (lf 1035935129564659776) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376104027) (lf 8412616109902717845544) (lf 6376104027) (lf 6376104027)) (node (lf 8121131109) (lf 1112516664463523908) (lf 8121131109) (lf 8121131109))) (node (node (lf 15503515783) (lf 810731505138958360) (lf 8781713136357328388164) (lf 15503515783)) (node (lf 17114325151) (lf 1117019160754192486) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 9298276000423524368428) (lf 15504023779) (lf 15504023779)) (node (lf 114852675792889672658419804) (lf 14898937888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131196) (lf 13288128554) (lf 1138821)) (node (lf 1044936280432255142) (lf 1144021517937393688) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1153027620231151800) (lf 8412417942723020161048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678058756990325784612) (lf 9372080992216517935150) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5436219407) (lf 3195157) (lf 7231790287708884205582) (lf 5436219407)) (node (lf 62125695672361) (lf 878307491728326696) (lf 62125695672361) (lf 62125695672361)) (node (lf 876635) (lf 7822203199355556839452) (lf 876635) (lf 876635)) (node (lf 128108608659657) (lf 1135017065582559304) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 85232590957989897477251082) (lf 3547567) (lf 846761396367867930) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 878307492533633076) (lf 2023591) (lf 2023591)) (node (lf 121510330785989) (lf 9150359766565317345310) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856946281) (lf 17180917879) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885984291) (lf 3285391) (lf 1062957271447273514) (lf 2885984291)) (node (lf 106115557187741) (lf 109964249923656) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556701) (lf 1144006672785473576) (lf 68725718556701) (lf 68725718556701)) (node (lf 991351) (lf 114358739402766) (lf 991351) (lf 991351)))) (node (node (node (lf 172037) (lf 9445881521099733975230) (lf 130853695766576) (lf 172037)) (node (lf 59927477723179) (lf 954848892238331932) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 9298023787849274884120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 9150485882748046737466) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1220629) (lf 3277089) (lf 792711602964348942) (lf 1220629)) (node (lf 105564995961000) (lf 1144006673658003496) (lf 105564995961000) (lf 105564995961000)) (node (lf 6241755205) (lf 7379535384781250838556) (lf 6241755205) (lf 6241755205)) (node (lf 7315742763) (lf 1135032458745348196) (lf 7315742763) (lf 7315742763))) (node (node (lf 51129505521691) (lf 3293515) (lf 792723697592205344) (lf 51129505521691)) (node (lf 16711622837) (lf 1144013270727770164) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248672326) (lf 1026907583976079390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70926084153393) (lf 135802974158880) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 125906229436579) (lf 3473785) (lf 8707908134668730171440) (lf 125906229436579)) (node (lf 139100905971869) (lf 116561319690324) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 9297996777246626889772) (lf 1826911) (lf 1826911)) (node (lf 16712114361) (lf 120956211920916) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10134610055) (lf 141304359002361) (lf 129755526299716) (lf 10134610055)) (node (lf 61026184060971) (lf 878296495940796446) (lf 61026184060971) (lf 61026184060971)) (node (lf 1035945575462789314) (lf 6862900449926877265948) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407277777063) (lf 9298059838636526469184) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190661) (lf 3359023) (lf 8781713106670514438158) (lf 99516071190661)) (node (lf 93091568007182266614972436) (lf 1035935128222482476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5302181903) (lf 8486403079600620503068) (lf 5302181903) (lf 5302181903)) (node (lf 110016382146554406048989228) (lf 16577101844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 120958896808084) (lf 3195229) (lf 1071964470836232224) (lf 120958896808084)) (node (lf 138001394393243) (lf 1135014320964337722) (lf 138001394393243) (lf 138001394393243)) (node (lf 1745097) (lf 9297942731852075089960) (lf 1745097) (lf 1745097)) (node (lf 2056439) (lf 1112496871911751728) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 3506559) (lf 9445624786226239815748) (lf 1368103)) (node (lf 4228243487) (lf 1035953267949748324) (lf 4228243487) (lf 4228243487)) (node (lf 14967087313) (lf 9371900847131911159852) (lf 14967087313) (lf 14967087313)) (node (lf 17114816699) (lf 127553684439066) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 221195) (lf 3326211) (lf 122060555403356) (lf 221195)) (node (lf 1071961176731410598) (lf 107212987826206) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912455614661) (lf 9297915703657241051164) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243881) (lf 9298113886230101524552) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893319) (lf 3359035) (lf 8191237155624174780436) (lf 10268893319)) (node (lf 466967) (lf 954870335063883822) (lf 466967) (lf 466967)) (node (lf 14430134419) (lf 9371972895929856196636) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 16577511494) (lf 1957999) (lf 1957999))) (node (node (lf 999886538786652302) (lf 3506533) (lf 8781496945983028166692) (lf 999886538786652302)) (node (lf 68723570860061) (lf 1116999922857476160) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 9298059825442386935848) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 1112503470458011718) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288670245) (lf 878307490654584856) (lf 8781650087062056714310) (lf 3288670245)) (node (lf 70922862567457) (lf 1144040762276560998) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 9297996778346138517550) (lf 15772442787) (lf 15772442787)) (node (lf 141304224768237) (lf 17180917792) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1138823) (lf 9445872510601273245884) (lf 15570108458) (lf 1138823)) (node (lf 58827831877675) (lf 878294296783290396) (lf 58827831877675) (lf 58827831877675)) (node (lf 1597507) (lf 9371702677753190219800) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 9298023803242437673012) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 3326229) (lf 693632410088325134) (lf 1204243)) (node (lf 4362477609) (lf 954870334661230632) (lf 4362477609) (lf 4362477609)) (node (lf 1925325) (lf 783712104586002460) (lf 1925325) (lf 1925325)) (node (lf 128108608430249) (lf 9372081006510169096264) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 120407194837147) (lf 3260741) (lf 8191237158922709663770) (lf 120407194837147)) (node (lf 3825639465) (lf 954870335466537012) (lf 3825639465) (lf 3825639465)) (node (lf 16443482325) (lf 7084360459103108497438) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202601) (lf 1112479277846396948) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 15235063971) (lf 3457393) (lf 1153049056546455594) (lf 15235063971)) (node (lf 139100906021045) (lf 1135017066589290568) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492372788972978204) (lf 9150368781461153497132) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2040055) (lf 129751902421006) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630683653) (lf 70927023841401) (lf 114361826410556) (lf 4630683653)) (node (lf 59927477723173) (lf 1026927927893983260) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 9371846792941266337816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8707908163813707907236) (lf 9298113878533520130106) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 29139004497941) (lf 3260709) (lf 7231916388498450808846) (lf 29139004497941)) (node (lf 417811) (lf 810742500255236140) (lf 417811) (lf 417811)) (node (lf 14832771277) (lf 837755300114546716) (lf 14832771277) (lf 14832771277)) (node (lf 16846266603) (lf 1144040757645934694) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537319477269) (lf 3244369) (lf 103358119886880) (lf 33537319477269)) (node (lf 12416524441) (lf 900822189384204346) (lf 12416524441) (lf 12416524441)) (node (lf 14430134471) (lf 1134993975838375966) (lf 14430134471) (lf 14430134471)) (node (lf 111225898279994892218925104) (lf 135805256138784) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125906229469349) (lf 3219847) (lf 8117450201319434911804) (lf 125906229469349)) (node (lf 9298023808194401697948) (lf 1135023667417153620) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913148743045081579550) (lf 7822320301741961707564) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445854497302812360888) (lf 130851816718356) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13356032135) (lf 141304358969537) (lf 120959567364166) (lf 13356032135)) (node (lf 61026049810447) (lf 878304192522305566) (lf 61026049810447) (lf 61026049810447)) (node (lf 1035945575395639430) (lf 9150296715071022415900) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 1026926275673751616) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6641530511650192507012) (lf 3522863) (lf 8781343814799604269076) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1116999921515298860) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 9371846795140289593372) (lf 1712209) (lf 1712209)) (node (lf 139104127639781) (lf 2023456) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 52229017165851) (lf 3342685) (lf 1044943972181000224) (lf 52229017165851)) (node (lf 1126003273486450842) (lf 900827140743299136) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14295834777) (lf 8486340035802906968104) (lf 14295834777) (lf 14295834777)) (node (lf 2056403) (lf 1112496872717058108) (lf 2056403) (lf 2056403))) (node (node (lf 11342766243) (lf 125353654517827) (lf 8191345268403510935620) (lf 11342766243)) (node (lf 12953575599) (lf 1117018061242564708) (lf 12953575599) (lf 12953575599)) (node (lf 1810641) (lf 9150611975841031946284) (lf 1810641) (lf 1810641)) (node (lf 2072701) (lf 11006148640) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171471) (lf 3383707) (lf 140752253354076) (lf 1171471)) (node (lf 1450033) (lf 1135014319085289502) (lf 1450033) (lf 1450033)) (node (lf 128107132035271) (lf 6862963500321660567580) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642341) (lf 9150548940839411433544) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14429642887) (lf 3522875) (lf 8781541973183208931348) (lf 14429642887)) (node (lf 1515699) (lf 1035923581135798318) (lf 1515699) (lf 1515699)) (node (lf 64327672045637) (lf 9371981903129110954012) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 16577593424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140077751713934) (lf 3424615) (lf 8707745998485074772004) (lf 8191210140077751713934)) (node (lf 35738221912093) (lf 1144021520621748288) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853203) (lf 9150539916047970631720) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 1153057309057876060) (lf 7852433461) (lf 7852433461))) (node (node (lf 89464347826477860678582308) (lf 954870333587488792) (lf 8781695135152958406748) (lf 89464347826477860678582308)) (node (lf 96718788228421268288241696) (lf 138551552344176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731139264549) (lf 7896107279136445759534) (lf 57731139264549) (lf 57731139264549)) (node (lf 139105067180221) (lf 107763145932836) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204363) (lf 115457138711704186634616894) (lf 103365904662576) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 878297595318222876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 7379508360984463310872) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 9298185932829023305780) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5570256915) (lf 3490073) (lf 846754799298019342) (lf 5570256915)) (node (lf 97318524526761) (lf 1035920282600914984) (lf 97318524526761) (lf 97318524526761)) (node (lf 1925339) (lf 6862999529118679597084) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 1144030862041284692) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6862900449933387776138) (lf 3211591) (lf 8560181047596826542106) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 1026927929504596020) (lf 4362543129) (lf 4362543129)) (node (lf 16443416725) (lf 9150449838557864919070) (lf 16443416725) (lf 16443416725)) (node (lf 70926084202545) (lf 1112518860265586708) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 55528357437477) (lf 3424627) (lf 7674728336952530599984) (lf 55528357437477)) (node (lf 106115557138605) (lf 1144024264971190339) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353243) (lf 9297969755648862617644) (lf 16980353243) (lf 16980353243)) (node (lf 2039929) (lf 9932374036) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 70927023808577) (lf 129754989428796) (lf 13221798021)) (node (lf 130304812884133) (lf 107212853608476) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630279) (lf 9150620972045170425880) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1035930176393625658) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3408169) (lf 8781442890692871716878) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 864785695783780396) (lf 1466515) (lf 1466515)) (node (lf 15906611405) (lf 7379562406379015110684) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 1144050653250650224) (lf 1941613) (lf 1941613))) (node (node (lf 103914386186389) (lf 3424597) (lf 1044931877552914464) (lf 103914386186389)) (node (lf 34638710399019) (lf 1026922978950807610) (lf 34638710399019) (lf 34638710399019)) (node (lf 1761493) (lf 6862963506918730334248) (lf 1761493) (lf 1761493)) (node (lf 1007715) (lf 140754065293344) (lf 1007715) (lf 1007715))) (node (node (lf 125905692565637) (lf 3441021) (lf 8560280145480326545468) (lf 125905692565637)) (node (lf 1564735) (lf 1026938375871692886) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 9150485875051465343020) (lf 17114587355) (lf 17114587355)) (node (lf 8389615675) (lf 10335109146) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4899151877) (lf 17249050817) (lf 130855172161606) (lf 4899151877)) (node (lf 97318524477583) (lf 900827138461597726) (lf 97318524477583) (lf 97318524477583)) (node (lf 4899528773) (lf 6420223628153316507676) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1135012667536048192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 999880487445200916) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 1144021519279570988) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027423944) (lf 9298113862040845713436) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590573) (lf 2023466) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882915343) (lf 3277151) (lf 1153049056546455584) (lf 52228882915343)) (node (lf 35738222026797) (lf 963877535526600768) (lf 35738222026797) (lf 35738222026797)) (node (lf 2039961) (lf 864783494948585512) (lf 2039961) (lf 2039961)) (node (lf 1728691) (lf 936856486645727300) (lf 1728691) (lf 1728691))) (node (node (lf 11745419427) (lf 878294296514854936) (lf 9445723865418042146884) (lf 11745419427)) (node (lf 12819325087) (lf 1144039659006836836) (lf 12819325087) (lf 12819325087)) (node (lf 140752388325584) (lf 9298194935630231552044) (lf 140752388325584) (lf 140752388325584)) (node (lf 70926889492573) (lf 13153894432) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 95667109314694) (lf 3326217) (lf 140752387571806) (lf 95667109314694)) (node (lf 35737416622121) (lf 878296496611885096) (lf 35737416622121) (lf 35737416622121)) (node (lf 15638012101) (lf 8412490002516081475612) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 1026930673720262728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268893333) (lf 3277117) (lf 792718200034033690) (lf 10268893333)) (node (lf 2023609) (lf 1116988374428614702) (lf 2023609) (lf 2023609)) (node (lf 12544200348022960848916) (lf 9298275991627431346204) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 110621361578709332299202606) (lf 16577708126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214846489) (lf 3195245) (lf 882802288551657514) (lf 2214846489)) (node (lf 68723570810925) (lf 963880280748900424) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846151899) (lf 1026913081534218280) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357))) (node (node (lf 101716705222821) (lf 1035935126880305176) (lf 9445804950002544263272) (lf 101716705222821)) (node (lf 106115691421873) (lf 1135043458626453624) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971941) (lf 954858786031042606) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224653533) (lf 122056797306916) (lf 141304224653533) (lf 141304224653533)))))))
set_option maxRecDepth 524288 in
private def p38054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac95352e3825604e47e552df85720e8c194878505cd4a9e03a92a6a5ab1a243d35279955e20f45514ae5973a20f45c64a098d0a1a245c649e180ea02e44f0814d144d278605c80bb25f5277603a801f001e036406e83af0295276600f800f01b201d4039816f144e2d644f6817914b12396553801f001e1e6450487c311ca17342d585a325ea499406c90d113ba289c5ac89ed02f305e44ec49dd803e003c06c8849140228f45d6818113b302e484648e5954e282403a8ae511ca277454683db13b24b7c207814b065228549758a8493b3277400f800f07520e8c50a8a8501ae4baa472caa7141223942e28ae525aa1a144ec90d113da460c4f092dea30701d40a48a2702f24b2494e49e193da01d44f08b0d075e0e5c5138b33221b05e44fac1071f7527861ad801f001e0b0496880d707622afa4ecc0610f860f6c03a89e125be103c0a58811065227643c189e7253a02f44fa49e18042007c007835b07520e8c1d380d713b2279c4f081c325c52b961f4884924f22b92472c7c30f324994417882b077e0f841f383e50dde434457288e513da21245004ae5951a212455148e581c60c9c3c7807511ca1e0440686df05522b944248b4515f62b4415a81d104fe084c92b910d02be460a572cb3315ca4b9455f52fb944e0ebc58648e58f1e4bec424868516662b945b082b503a2239297dc78f168a2bec5e982b503a219fc472c76711c9434652c884914d9423603a8073211a437c0af90d091cb0bd43d388e525f3271c4d34bf597ea21144218b6897eb2fd44248b70a5174a2c07e48c19332230297bcbb510862eb297ac07500e64bce2e2816ea5e301d4977c2bb0f9e0d62976ca45108628f2975c0b7253928265538a0900c24ba6555884315452826504884314014b9e48489ab935a26aa972c27904264022971c19d25a21a147d080b714014b863828274a5bf007c00787c310221e0c3c280dca5bb1e0440852db80f2495a96cc89f13610bae15c82eaa57701d415d92baa5af23044cc89aea5ab28040308aa2a5a7090436f81c8a5a30c943c782b30ed60674967c7a705964b3695689a897fb2ff45b6884717e14b2e28c80de82e703b41ec816c82df05bc1848172a20b4424881845d22094b267f292c782663eea94ec07525394af603a8149257a2902962c6330eaa203294bca41165201d4962838106ce4a5a962ca411652007c0078a0501ae02dc7d352c38f0a2042960c94b07e64afe43a890ca57b01d42ae8a0501724a7694e8f9c913726b444d52bb87aa0d4295cc0af01f94ade3cb877b255e0bec3db52b58f2e1dfc19787b6a5674ac407e499b90ee266c3a152b1a55a2262957c5e70cb54ab64de88daa5571f3c41752a990ee239417a4973938e25ca945c89b135a242293ec7790f6d2a9e93e928b154d265e4cc8996a517157c2ad928aa21f01d45248a79160a2b748878b50a54f0ea40a5510f820e0dac109910ea54b1d64188489d9182266444e52a38f861d82947c065172d49f693e928ea52b1e24174528fa52a156c030928ea5431e641f2882f10621d641308310a4fb15742af927ca53f1f0c406823d10214a767cf812f1f5d43de22190f6a5371e5437984430c8d4a6624084de913f21cc44f529797fa49bc5a4529580c22812949c2bb0f321f3c3b0528ba5162a42948c46908c6411255bcab7033e067458e4ab79596068455b528f80ca27c2946c2b905c90ba615c82e8a34346943ef91a0a517018c4ee5289977a109c5d152879fe64024942c22d20594a0e1e4821325031efc1a3c2b5068d49fe039925da4ba02240439024a4fb2a9c0328b90a4f73e0c0448ffaa4f301845005277938e2512139c7c3105909c6138830704e549d60ca81e8a4e7245c449c98f112549c62bd8120902f0aec1a9874f06210b8e15c82e29027205c3a38812a4df0aec3e48356a4db0aec1a84c2f985a30ac3618c2e9f1f3e040498f8e8c6f1e6c0f085ed0cb1105631b87490c79104620a82f9082149ae17c8307041949a672e8ebd10763afa933c7870c65499642c83db105d498e19b820ea4c310242018310a4bf14e4228497b92321a2c436c86d12f549767c780951f0d496e4c08915934a245292cc3070819495e12e88d385ea234c4d688e888a7107c22952558bfa1c8475652539f0e02447c048d593322352108c1dd0cb9082e10582fb04214946039807ea49f07942f38658843701c410d524d936a230a925c419096217f4019842ea4930ca42075247931e254a922c4190c0a10ba921c4190962181401c842e919721b44655241897200a4010923f8d66129291ec039083210bc0d5923b923222e64b188b8a47315f43b0523787c60c4291ac6b30dcd23164db88c4a467160425252318666104a917c8b1123b26d448e522d916626dc43d522b8d5e1b3a914c4b909bd48761f387c32439489e11d86e6910326d44405225936a228245ac9a51169488e17782f107ed48861e082b504260d7c1a3521f89c614c290ec7990b8a2144417521b8f360774188521987c21f3c1aa52178ee61b1490452158f321c14909c1e50cbd484637981d504b5483e9078eb30cf6361a907c6630cd2362a906c6630cce3a32905c1dd0cb1482633185e30c15481e18a82b303460dc41655205840a07f41884ded87820f0c6f65203862a0d741fa52018bc619123d0c78f0f41) (ReplayFast.packedGroup 6 0x2cdc46d88e110e221cc483894107e613f42818139015e2cee0a48a40966f0c5403a9207059a2b5405e8a410762052a574cbd70f86128c24c8ae90aa6168c29f8a05102220345e2831f01ca0d6c37383ad07622ca45208775030e2c6605b8b15a56614ba574cbd70f861e64250807500e6008c00f8bb1084e2ba44178aaf07ce13c45388549140a0604850910302be4522574c4a30932007c00785cd1022203437383ad0762037c31e8a40955f1f0c3cc882f15da0c04324876094a71f0c3cc85f10d421de42a8854709e2294c3b0880d060217344174aab9082212417784a30932008c00b800f18021e5c19c87790f6e1a7c34a855f0aa2151c54a866108722e74229870717da28345dc8bcd17be1e4c2f1877309c6110c07284270a6647344a2871110ee25a43044aa7a522411c834845f22f608b48c94a9983b20a8c1364a958f2e1a6c3db4a5d94ba104a548c79724f92a16284876094eb1e3c18d92ce94cb20bc5768a6187ca1c2252ec307040d294e3cc83390f6e1a5434d85f10dce1d841808303105a1c2414f826c949b1e3c3b4921f0f4e4be44a24a0981d2487a4facb2f017a2ee2472c13d1f9518f6964929c85df239455380750aba18f417781490b56282493c89f49413282454280651621282603a8a09028d28e603c8f8e94130d6c9748bf514120e949688ad910862b424a5c3e125e10bbe03a807305de05bc2a4855d0aa602bc066894b0ed21dac58a494b94721e3c4a58a9515222a645428a4d09c603a45178871128e26a429984650f4d28be159807511b624f4166850106b616240a5494b94721e3c4a58a53162a2c4458c80e90d12138c3d389a7135221dc4388945127a4c024a5c78f0566252c517835b059a297446d4a2f80ea052c2c485ab0f1e28bc2718501127a297643889a914121e9a517cbc910862f024a5c2b30f1e01d45bd86890f4e26a443888db059a0d6c0a585ab25ed0bbe2a4855d0aa61e3c03a85cd029605241ad80af019a03fc51c82ef152a2dec58a868911c70acc3b587a7259a0b32177ca390f1e1da4471894b145e1a243d389a710ee2514177852f1631252e471876914721e3c46c88db10ee21c44a289a905de1e9c3448b7e91c71da451c8a99150a0bbc159894b059a21d643a88e294730c9418d8a84945f2a4458883250a5f0acc16642ef89c616bc3c7807500e6487c29782ef01d228bc52e85c502da2e741ec90d0945f1da43c7807500e628bc0b683d9222e1a243d389a910e224f45c14a2f80ca293231ec8e50aa618f4517854914662a9c3b48a15064a1e3c2ae8a2b0d121e9c4d38877128a28e497649f593ea211497d8a8c93eb4a3c555463da5c623942a4855d0aa62a9c00f800f0c7a299453080df14ea27d45748aae95db1e643e1882a95d3126426f4aaf8bbe16240bd8aaf153201945bf4aaf801e126401184370f1e03a455787990f8620bc41583bf07c20f943778aed16e22a4459b8b55172e2ba2576c78f152a2d6459d8aed172f0c9414b82b503a24b6a5b8c0e90f1e01d4039876909c6140449d8877128a14cc98393092206116c8834aaf81d21e3c88e876909c6140449d893d10ee21c44a289a9243e16cc5578b9d064a4b524fac1510f0a008c00b8451094217442e685cb0f8620441cb817b001e1264011843700ea4c0c4fa8b3694eb239455385530aba152453a911716e2171488e8b9716ba20fc5e6511d977220fc5ac5117949a2a342e2883f155d2e5e2d78b710b8a2e5c5ce90d1907e2d525cbc32509c61da43c786890f4e269c4d4887710e2251449e852f1707117c2814b7180ca297253ac07500e605bc8684a618f1e01d40398a6094cb4b8c47285490aba154c553878f00ea01cc53a8a61a53a16242e6816f16e20c949728a6114ba1da434487a7135226f453284e3127a14025b8c07500e64a742e6816f25ca293253ac8e5066618f42a9800f0932008c2ae84370a92005c22884a100ea007c06f83a32576103c1ed83d90b9629d45488a9915122abc52681070b66445c22f911c94eb007c00788e50aa6037c19983a3081e0f6c2ae8aa700ca2b9231ed2e311ca154c55384a10932007c00785ad253a037c97b8aa711ca4ba419285490aba1e3c3b4863d14ea21142c78b5517062d7253ac769064a1e3c5cb8bc916e21a24271883f0f4e49ec4d389a925ea21dc4388a75128a24f407493018a06117c299463d954e239494e92e90a92157431e927b106e4a3a93dc769064a1e3c6028b9d179a163c5c1c68909c61e9c28089a9158726f449e463d954e23942a980ff02020ae4974800f0932008c2ae84370f320f6c188840f08260b6c16f839f0f3e128c24c80730556079437484df0d4e18f4032927b1586067c5c152e3a5c64c0450a52e391ca157498092e29473138c3c79305088628e43cd930b142203a490f85af0b6629243e19265144e212451e530b80ea01cc0b780ed0b8a05b452483d9107e289a984c0e902be487a983d0a308b64282982c07500e614cc29780e90b5e05bc50853039fc23f7c22d8fe2a6034b242eb930100ea01cc7bfcfbb010a3dfa980c07302563e040448fe2a5ff418c0448f90a5fb3dfc0448fc8a5f701945aa52e380ca28aa964c075259201d4971527980ea0e840a348e591ca2a9c93c8a0d107a2802975c0bd25cb05ec846527991ca2a9c0309278a54f)) (q (ReplayFast.packedGroup 6 0x4b9453c48db80ea01cc0b78bb116524bac53844e1803e003c95380df0c7a2512166c179254e0bbc24c8023003e005c007866109c21a6c348869d086e114c43b80df11b6276494b883d059927669538945074e18f42eb880b13b249fa4a2ca41107a292246dc2ef02f20cc425084990a9225141d388db09be040c4ec80ed101627862e585de91b70cc446d841293b308044ec8b91154e2b524ecc83d15ca2a9c56e49458662238e20788db8612040a43bc78106620ae41d181b705c9138633082ef02f20cc495384990046007c007843d09c220f45248bb917be0b342ae8ae5084e21dc06f82b90f0a0e8c1728201082121de96f89f51f510b365dc876914921e3c03a801f001e036450692df064e02e459787a7056626a443888db059a0d6c1b3926f16a1138695384a3094201cc00f800f10ee05444a2870713b2138406c92df13c21a7c2a385cb13da279c5d38bb916f6238c5d149ed89461c1c9538a35145629244718a3293cf4b9405c80bd13cd278600f800f01b201d40398c01176229045028b3713c202e486b909502be43ea4a2c0230932003c21e92a700ea01cc00f86950d2e2ec45eb8a411722109c4a280d9140a2cdc05c90ef21a6057c8474945980205442508549178a172c2d9904a90ef01d403988770d2a29c41ec816f02da03b459b487780461264007843d254e128c039801f0e0e13844ec80d925be27b45828a0d165e2ee45ef8bed0de602ec43b894493db4a9c00f800f13b2036496f801713c2251422c84530d42151c4f688e3163a2f3c5d389fb017643da4f6c01f001e03640118499087a27e45198ba3251202e487a49e18dea1bc457b49d98abe15743504945a54e01d4039801f001e036496f89450ab629c459b816e928b007c00780d916222dec4f880bb1f6d238e01180170a52115c24c800f087a4a9c00f84590d42157c06c92df11c6110c378905e91c72bdc5908ba913fa1bd405d8877884e43d2270c2a304e105e60bc82ef094612640118017001e21dc2708a59243a2dd441e8b6d0d3e1a542a885470d362d54228843716ca1c1c5ac8b5d16c2110c37884272399138643b817905de128c250849900e6008c010801f002e003c0a884e116da1a7c34a85510a8e1a6c5aa8451086e2d945ac8b5d14a62d842218b750b96109c2d991c689c321dc0bc82ef107a2dd43cc87c309c214fc5ae80170046153c2288b550aa627b42d18783101a20442518499003e003c8c1850d11c62f2437383ad01ad238e348861316ca1d842218eec89c31f0c3cc86610946128424c8023003e2d642708b5d09e203a447185af0b9a293418d8b0d0f0a204440683ad0dce0ae449ec6130ec1238e5ac84e116ba138c011801f094213c43b4878f0cc201d45328aaf0d221a5c3c28b6116aa2c34213831b0f4e26a4438893d09fa140c2c480af017a052451344e18ed21f0c3cc878f0cc215142a485c116aa27b44178aed14ca0c9c184864d0d221e9c29e8b61135213842138871127a13f42818589015e278243bc17905de1264011801f001e2aac5b6878f107a2dd43cc87c3243a296447187490ec61e0c3c2878116b22c3421e8b61063619dc3d389a710ee25144ec882f14ca0c1c32d843f14122d742a2854916aa27b406e8427017643c2504c0e909c614ca4ecc5af0b8228245ae48e3a43a29644a58b330f861e645558b6d13b20be419b882f13da173447191830d0627742a78b5493b3252c59987c30f322aac5b684a3093201d4011800f13b22d5434188e3105e2994180830717ce10e45e68b610b56168c5138b59020e109c88c48e38f1e01d42e6881106b62ba45138149075e02bc586831b11c52bfe966852e95d301d40838fce93b3153c2ae89ed13b217344ee918293b3153c011801f09421514278855d0f861e642518499105e299418083070ec2179c5e685ab13b12aae3cb8b7e82f30bbc2508023003e212455587990f86252c5748b7f16920f045c1854f0aba15145d88a05178a13c418f80e50f2a138c59b882f14ca0c1c1f383e514e22bfc0c08179050e1d243c2865b165210fc1ae92c10a652cde03a85cd13ba2cda0bcc79916fe28145d887c30946126400f800f105e299417c8301060e1d842f38bcd0b56290406c8178979b1f0c408908d10192e0e3cc8ae916fe2e0c0ee8bcca11b1b9c11f929f04112f9e01180170bce4abc3b0853708a12f365c18b9112962d243e187990046007c00b800f25ea29c45e6925f08a220bc576853f0a9214dc1808653176228143b081810f0a2ca406e80bb21192f3603a865b255e1d245eb8679179229040be810722112f26251849900ea16ac0a5880d172f0ec43734b8394ca17042e28b3a96ff0ce493e4b3b802e114c03a807317222f9c5e28a710cda110c8ab911f02a64322574c7c30f32128403a8023003e005c57487810d361a4434e8b9117ce114c53285cd0b8220345e2861308863bb43b084f10a1a2cde31e8b3a95d32ba42ad854f0aba1a5c5d88a650b9a277495e4a658f861e642518a6495d3128c250849900e6008c010801f002e294c34a8b9115d2497c3268aec95d3252c5a483c1056a2f5c24c800f004610e43e18ae90e921d2c3b187830f0a48545d88b2915fe109c1ae828716fe2cdc2d5880925ea29048a1817d14e12dfe3cc85c1105e0c2429e4b37862a2ec403a8bc509c6) (q (ReplayFast.packedGroup 6 0x20b2090c075024113c621084f08f6f1e5c3db4437883a10da418c799106102b615f80ac85cf0ae4173465b8f36196a887c79b2425197e3cd865e8caf1e6c32b51098eea481a557c79b241519663cd86588cbb1e6c32e4455883e1152228c41f08a117c621185f0886b107421a443d883a10f221dc41d087510e620e843883330af40cc407d80e601f229ec79d0a79299620e91088ea71d4c557498d883a299200bc835002d0bbe41a82ee92bf26344c7895ea21300fc25d85210c6210f2846c5792119441e20f847114c9441612f83109323258c4c851038c2a18943b050fd8976107428a843ca1f7206c37e50f784ce1c2287ac24b0df543be01d81c6a1af10bc868d25b0d9d21fe481887ea1931e0440741cd8fca165a0e2c1cd0026071203fc07300a209a403f50a18f02205284ac3290666035a847c163062142362bb876094e329c43694c0186660ca406e4b5596aa3f8a5fec8cb115123b617a890f11d9228e4db88a297f3009406e4bf58d521a9c2f3865e8a971a8c2a586a497db107425a843696bb01cc2c0816716b92f9e7ee8fc3025e40e25e6c42109492f261f887df1cbd2f1620e803f08712f068db87df23792ee6114900a957701d455d4bb1857648624a9c953131e245a5d6c7e319f52d765ae8120966f1f3441748c3966e230a5d4c82504d61c2a1aac2bb07be0d525d1cba3025a04ec7e54ba39fca2e4609a8fba970729fc560827f15692dfe15d835486a70aec1a94b7585820372450c8a1018226d44464977935a25da5b2c00d16c9139e2738760933b26743a14b7181da0f8c0b64b6d8036071a5b2c01b03852d7600c807c96b317348324b55825a3f225a8c01d094925fe4bf89b71269223e4db888e912326944484b3b91422cde4da8910965f1294594c6bb0d721d82040c07301012c960e48b2185ae0c4258ac4c7098a47ba588c02709492c36411870a960b1f241a94af788461d821c3c341070d23ee4db88fa95d30b5c06e4ae5a49a25f247fc98f11fd2086410870a915f263c457494f936e253a56ec13b0b2d2b5603a80a524e12aee052858102412abe181875d0cb125ee019860103e625ec21748a7931e229a3fec7f30ffa1d8254cc51d01b129e611c82a694e3294c4aa4a6d857e0af4015498592c626143684a65807a12ec291843694b3074c9004a5392c62612524c03f087528e63cc83e1255520be3cc882e94670e6c3e4880e945f0ce41074a278f761e4441c86f51039288e15c80cd065a0b9a50ec07506a30aec1a84a1997ea2ff2498c93109212846486893486a30f7c1a84a0d87b61032502c07310ed21f64d2887c94032804511836d143128061b78383157527f65088079143927e613681e50e0d27c64f88fda938b4be44e249f5936e25fa4f8c07313db02149294349856a041c1a449e7856a0d224eec07500e60bf417c816c93b306cc1224945938e2712489c79706721eda486c9b7122523be486890f138523764d688dc90e702ec2974871938e23ba31ec1b10481138603a82cd872e49ba0bcc1dd0cb5005e177807502f20b345b484e10aa21e0c2a985a30a7e2fc45008bc1064e20fc0728bf90f8648744088a6d06b6060400b83af164a1dac0a480af1629005e2a98a01059a2da490e8a6d0302252c5a285a30a9e2e3451e81070c7a1e0c2d187c3101a20443cc853f002e008c2a784510aa6128c24c8075003e003c286851d01ae0ae41d687610dce184c88244e182f20bbc1668b69093201d40398023003e003c5d684e10b12175c2e685ab02de28f4536817d10e202bc06c855f0aba15245f88437171a2dc45e0487180ea01cc0b78a6d175a12640118017001e4b9405c8a010aba152421b845126062e32270c07509c20524270817905de0b345b480af175a01d40a589dd06b60ebc2af855d0a922c945f88b8d17820c543bb852f0f1e20fc2718a2f11c22fe44388873243a251c4d4894114da28243d3845d0a0513860bc82ef059a2da425184a1093201d4011801f002e003c51e863d01b2037c2af855d0a920ae43c28bf1086e11445c684f1107e2fe43cc87c312964874408880d0ec22d1453683ad0dce184c083817d22090b9648383f2859b01d49538a3d059a13849378b45128a204c19884a30932007c007840f0c7a0c0406f878505c92516198807500e61734207841102de0f5c1528a6d15f62b4446dc107042605ec87e44e1975a4a9c51e807500e6007c00783a301be2c9405e863d0b9a05bc9728a6c859b4a9c51e801f001e154c2d189d90aa6168c3c192a7147a128c24c801f001e2044409875905ca236a0bcc2ef094612640398023003e005c0078179254e0b342a887830aa6168c2a7853f08a213844f3881110261d6417280d7128921de1eb8a9885cb0cc443b82e503621b9a4a2d2a7128a168c31e49e7a54e251400f800f13b30e8c46dc0d70c7913863cc87c307b620444068a9904e60e9c37387090d22077495742cd85de05e419892a700e6007c00782cd0f321f0c1ed921d24ca2a642e885cd081e0e8c06f863d143a28e450842cd85de05e419892a70946126403a8023003e005c00782cd1556138415c878507464b7c43b926f05ca03640d8855d0a921b9c2288411081e203c15181f906160f643aa865b221e20f459d44e1a54e251403a8073003e003c06f84e10b9a05bc46d883d13ea) (ReplayFast.packedGroup 6 0x23aa9c8d3911fb94ade04d92b6a723024c81b538f923a24cc26d538d8072230c922538b8b0205d2922c4b124894ce699c84a4a7131acc3854abb82ce2aea9b8c78926e1028e0518310a70f063c21788c3043547be8f788e8a70b4b040885383a60e16da9c0c72523054dfe3e48b7ea6fb147423f8436a6d701bc3578931115623349b5523ba476069a92bc3c924ad4c262669308a6f744140b4c16900f94dae9b5810ca6f300e43028432a6ef1abc47353759242249a9b9c53b08a14dc60de928ca6df1abc475534b8a3a4d2a9b6c6af04354d9e257936708594dae002821aa6d312bc27c92e526cf254c95753658fbe166a9b1c31b0f45435e2fe90d6a6c3230c217535f90ca21e44468069033a02fa9aec4b108594d6e496894ca6b311e44dd5357883e11e492f533381364cca3e7c7cf07c220b29aac3df02494b9601b92e4a6a726243f453518b0a160c30c533782ce160403e8081094a00641319337024d186630c862b0ec14d3e9238490a69b14549a5c471086d4d26453800aa4a715b4999922524a54d1e3c08634a68b1344473510580fa44149285343865a0b9a44bc89712ad4d062889310a67f020c99ec16902d60c42882c3e322094cee0a080a502494ce609293378fa20d4a28dc4370872185428d533586221ed435441af835e00aa999c1570ade0432574c10115d14cc6358821aa65f013c0288310a62f12f498b4b15899a2c52847c165211d4cb60528a750b5a15ce0928165127d15c62b885730a022504495532b84760712994c4e30a6214045618946a64f0f843e78352a64b147421b532380360722990c10101fe0c4298fc03b25194c7620f923ea637015c18845358a6a13c298cc6ad0de61b3a292c4bf100a14942d652338d6601d491953178c5e489a98ac1d904dd4c4e32686a488ab194422a53118d6e4c3e35a8760a61b1e24175530ba11a1d8435b84a4a6131ac4475530791d6256a982c41d097a129294ec4cd25394c0e29b84f0953300f454c50ef897a43ba980c025038d43be3178bc481c343bc17340db81c2004406d52fb8b061d82305c97512d6182a97cc4bf0dc62f3640287f58fea42345e68760a5ef0f7449f52278d66489a44ac8cb11294b9625792e4a5eb13e406052f18ff61d82976c4bf25d71ffc37152e98c0210ba972c4f908594b8e01f862f08794b561f087cf106524f630f893ca59f179c32c52c98a3a10f2960c8a709214af60ff82b0a56f15bc49888ab02194ace35b86b50a37142c28d8760a55f159c2c9529d8c02117494e52ab923a2442953c60108d610ba94ec42f0c82244448e8448a537188c37352978f062042948c91d10f12cee59d928e95cb18140c786d315ca086a947c09b02660432944c7d306a94a1604d810c96772cec901527f831e086a93ec75b0c7549ee326844e816302c40d252718d5e063c932c86f1261493e927821aa4a725342c9524f919a24c2925c47908a5487e419886293a7065c4e952198ace24c2909c195005548362b6810ea41723dc4e85207807a10f2318c61d0c621d82901c4f9086548062f38634a3df264437d51b7a44a15b48db810ca37b48942b68111236f001c4734b158c821122582c6fb1322248a53ac0a50241296625d803d0a4610f2504c26724a1275690282ae93a7185c32485f0938f099c04049bd80a6020a4ddc64d08a526de029807c936b0804158497b88d625ea4d6c76b14e92696336929a90431aec41049a38f2a28224d0c79314b1267e1129284843301c410c421f80e2087a4cec7932401191e3c986468c8b1e4c322442d883210b2110c07104410876038821c886310642184433883210ca215c419085510be20c842e86970ad41a545318f2a14c240fc795243d1e963c787a48f531e3c3d447a38f1e1e8a3d3c78f0f4d14ce3ca85328f231e4440f481d8f222072085c06f021504460378110821f01bc0874449883611224ccc66524190436037810c85970acc16542cf85660b3a03dc06d00f5111e20d844692cf0f04901493f85762c12487c4c316292216487888491ef243c47b48d7921e235a494c9ad1251222e4d6888a814326b40504903935a24fa437c90310dd24064818900919b240c46648bb920622ea455c9031155225e481889691d726dc4754867936e219a459c9b7116522264b388889293259c4a4494192ce25024b6c99912d9263e4de899c90d726f44354989937a26ea4b5c9bd12d523c64de88f0919f271c46748ad938e22b24b1c96313a925664c789d290d326944344921934a2482473c9b511cd21964da8864925f26d44c4492d936a25623a1c9a30e8524ae4d087429253267c3a14491925a1242493c92b092123ae494849091d324bc24848e7924e124217ac8eb05e9222e47482f4910f239c17a40a1910e0282444c8890141221644580a090d72214050400b90d6002a433c867001521be437800a90d321a4005486590ca002a8c9c07500e605ba8c1c41908d617f401990d78962435a513c3d1144d05e63cd817884e71e641394a9586722a52524c41d149145ee34692b6a2af1e6c95751438f32499288fc07524e144763cd924e84231e6c108412380ea048a08fc075023d049603a8124824f01d4093511788d6492a22bc41f08ad113e20f844e810701cc041482b8f3220aa1acc2bb06b10d5e15d835690671e64419482d8f32)))) (q (q (ReplayFast.packedGroup 6 0x2072584cb3316120dd45a64219a49a489410e8219091e001408854b5931226a29e8c76527a152ce1868274a9631f043c854af80ea0ebc2d5814aa95b0cac3c481b705d1012e23b89ba80930124025888aa9570f64207528ba5160feaa54c32f05cd529e197877f2519529611d86e8a947128c24c832b0362092494687890f0a1b8aa50d26d06ae0be43a3928ca93f0e2c95d549d90021ba2932c3dd24d9085e03a8146842b085410b9264a937202c3745499922a249a506c33510ae2832a4bc95f0b6952561d28410a92720243b0549180a600aa101c2d10406070aa47c165014a4ce2a08c41f282152360a88080a917014c4db845102a214a42db5489865a0b8a37fc05312721bfc4c8848f0df1503e255940ea37b01bc1a086b12379521e24e802aa90b099c9f153a1a742136a8a6c77f14454316862808522992db60068b6ca907006c31b8452a9031334a374b05899a2c14a3749938df623344c952918bce195a454d29100d1123629486f90c7e113a245c48b000e1234a4083411152232c10f5481868204d4088547f86560b8aa3ec2db038551ee02989baa8f304fc55d545b8d62516aa3bc62d0c361d8237fc9391266264449685b90b6a0544294808308ae092c31f86fea76b12549da5475898e12a49728a11278923b615a83cb11d92c4603a8585069e2c429c0c6af27012f1625a8bc48aeb1acc25f8575166e1292a39c06f0d5e08bc1a0849111d2229c4658111000a4ff2922c039248a24644658a530c0a12c40c7822d0d5e48f49fe86d305820cf43eb83ba821b15b4097810c839b04ec2b384b303994e960a893a4a7ff00cc23493fea8e311fc28a9444a8df011c224546d885a51ae4a98590a8d3188c3725467896a11bc21b5465815613c292fc41f08e2497aa31c91508554af620282a8a4af2004372473d880a4af2283d257043d13fe283873d09fd4f5618c93d4a8c303a440f545f86361e9222ac05708a94c6e02a931aa63f036c052877f065e4c7c06c545d87ce049aa2dc81b0df1004e012801301b92fe601d8bf9039551660fb9457a5ae1e9aa2ac4e30a01514e1ec817105fa103aa28c41f0949513e0298450a89b16cc0749328a8970ccc2074b1196220492991c00d2645238e19988e2a8930f7c1a954478076037401281c8a88b12ec21a54438ed21e92866c5a30f062032855c5c521530f9c41850a7a19a429c85485fd21554336a2186010c0a4332a21d0c50bfe430aa20c631285300fc21e4d9b86ee0df41b58e1098f3366c6ce8c7506ba31e26cecd9b06c20d9c6ce4d6da85235b43358d68a87f08ec9e74dbb9b7a36ec33b8dbe9b6712c425490689b3731dc6cd83731b45367ea1f8db31b3e0d746d7543fa87e368c1b48d9ca87f0d8c1ba8d9aa87339ac73786c71b6d3dc67b9845b1ee11b560748a4c8d9b0344a1c40eb81de03ac01544878d9a121c36a51c388da470aa1ec6050bfe4132a1dc4b10bfa119c217408fa08e023c7c540f381e600aa4bdc41912f550e63c582e8a86f40b47cb808f20d150d68008605210150ce83384a9209950c63dd93e10fd626244e4541990ea1d0a026c04d099e01ea8e1c46b08ca470aa0bd419282d4d8e3b59362a85f26ac4ca542d8ce633c2a15c871137150a6342866f1d11509e33686830d0e361aa12c79b0f321c1aa11c05508a5508601d80d6a83f17f42ff8f40a83b38b466881071a45506e3479156814700ec06d80d90572028aa0cd41928361a1c33c8d80a83750646c586811d59506634186890cfa35faa0bd417283239fc33f8e8ca83319ec3428e80a82f35ac6b686771acd505635684c711cd504e0a885290b755046029925ea81f159c26288eaa6df01c49b7540d8f920d52a05d2470b354cde0b39337003a01f2a04c125276e0482a03c81b0b71501619b820c888f0134223528f8ada4a3a2ccc9530b31500e2dc86b1260d500621689530b254ffe254842ca7fb1abc10f53fb808e111a376c7670f411b9637284970dd94fe60f28658a7ef1f0c2e09142a7eb16040914a6d805629b40ef8310a46f1d643a781e5246d1f163e287c709494fce1e8881ca7e319944ce53ef883a12ec25253ed8f86214440653eb8ed61e9a9f4c7c113cd2dfe1ea8b7ea7cf1dbc2c787eaa7cb0e8420753e380a649429f0c7bb10394f7e3b7831f06ea21ca8a3d1470fbe453296cc76901fa4b643d253dd90760f1c1fb53db878a0fda9ecc3af14454eb63b4883f275a1e929ebc78514454f5605d80fc86ab04541aa53d3a7a635b46b486651acd4f4e9e9867f0ce639f29e9ce890cd23a029e8c84506421e9497383f6a79f1acc37453cd8f8620ba9e5c5670b2d15d62ba84a4a73b106c9ce482390461c329e4c68b10da248a9e3c3e710654f1638e84daa78713c498753c189e24c429dfc8e7277b25f436841918322075410d53bb8d661b8a9dcc8c111bd4d569aa8a74a76f0f7c49f53b5893e1b9a9d9c6c5085d4ec60279260a75f1e8c9d6d2e707e94eae2bd8124a75312449238590a74f1e5c351530f8dda1b9c3e2930ea74b092c04053a38d6e1ad4290850f0ec14e864738932a73f08b425687230d5e17fc3679399117722ec4c3539d962a1ab49ba4b7590d6221a0d4c8b310ce06a404b8b74a65718bc995539b8c5e08ec21e92b30dcd4e660c781a6a72f024c7ee539594a624e426d53938ada) (ReplayFast.packedGroup 6 0x28d62328b14943b0e6c97b4a05879a1f041a3920b103927eea6192cd26c527e603783410d624e124eec0a5023d275e20f8057242526764188a3907b60ee24a5c7bf0fd51fce3b687bf0d861fa2366c7750a5d01263ba83650091138603a84c997462f9a068c78b01a24d0a10bc0cd042d0d660ea86f3133905de3b3867f00d70c943d1404983460b2a00bc07500922f6c00b835b24de2cfc0bb8acb06be01aa1a2c327288505de0bb806b80d62d8213ac3250d0a1ea20bbc04917b6005c1ad807524de2cfc1ae8b1d06c228d49eb89fb2946530200bc04917b6005c41a807300d62d84264817717be252c4278b3f17ae2f4c1a28321121224144d588710f4a1ea439c876b0d0a19ac58e8a9b179e0eb40ee8acb24422bcc1f292e082ef005c0248bdb099220043f9806b16c201d40bb8b3f296e13841ce8359146a0f7c533817d213d05de0358b61078e005c0248bdb0992200441a807500e60d143e0890510e225149f494b1103a16bc37786cd15e609d44eb8a6707c652cc0bb49d780922f6c0838157146a52bc84f42758d9a2bcc3e08017106a01ac5b083c709920d144828945103a1bbc43893e900922f6c03983b117a628d43788107179e299c0f283e304e91b363e08017106a01ac5b083c7068a24144a286cd1039226e377881c899301ac2648b608d9b1bd45e944c980ea01245ed926f167e005c2ec94da82e71464173406b80922f6c42f80168093005c024806b10b22d82035c04912962cfc1b18017106a2154264834517ae24243b289ab0f4901260248b6102e62bcc366835b06c601aa366c17315e62f7c0248b61078e1eec00b883500e6174c264919314ce0d144828945103a531437785b304e22ef413b853f0a8e2e9c9d68bd6868b005c2e9919314ce132441a82ef83064f6a0b9cbdf00922d8400b8173068a174c8c98a6709920bbc0c193dc89930c8418f8bd70abe27ea1a2c37915960d6c1ba94a3163905ce54d84c9146a01245b0827f063a2f7c1e38017106a05cc1ad8344899301245b0827f063a2f7c1e38017106a0dec1a2c3f505df24144a28a2717a505ce03a85d9029501260b9804915e505ce3eb83d7140a128c24c86e305920a840b942c9894601cc4fc827080932f7c3eb84a30932092c1e88bd30e161b8c37a8a27139a235402482c9297627c2164c017054a101c56592bb0d8e2cfc10991988093005c54d828303a227c412d840725762cfc1098ab71595005e024801717b60bbc1648bde85df0bbc4f894bb17a50bbe039804905de0d1443b8af312962cfc00b8bdb094612641528acb0dd62f4c363821320310d16024801717b62d844238bd2859320e45e9406ba4ca2cfa024c0731f36012404390308093538456580490472410ca708acb009208e413b807529c606c454d806b167e52dca4f926d06ae28745ed8b6105f20efc3a38a6706f60c741738a35015e03344fd80e303024a2a035d01d068201aa024d01d29c22b2c03a804906b60b245b0909d163a0d1403a94a0859353845658049203a01d41648345967e0d047ea4049a9c22b2c0248b61054a2a6c821823d16e10b261c692ba809301241e083c729a90126a708acb00922c741648a350756410a164c06b00922c7480e94e115960b2448489071136262482183ad07262f6c59f8345020e299c9f38ba70f1613249e88bd7065e15642a082e913f62ef4057831f29d113260c389dd0d990b2613b818907f101ae03a8fd4809301d47ea8277062a0fd44838989121226ac46e82b3203a538456589d700d601cc8218f9b1e1e401c11e804921120b2451a839907622cfc5ed83450ee21fac297945f096615b404d803517ae49c426494e720d90b2609482c90a5e517c05e80b717ae2e9c2ac89fa85930b04007801f0ed61ddc1648bd7174e3ee42ac80d6a9d3039407e54e7893253962ad84dea9c700840078b1d039242741528b60a9c3407411184a309321b9ca7054b98ed652e2a70d4e1200e4224010800f0446072c03a822f20863f5416d8fb929c62f6c1d78a3502563fbaa71c6c717a553861169088a13b0d7484e509f9596536484f46cd8d9a27eaa6fc7650d0a1e8aa6ec7710a5d536e03a814b146a0d845f348ef86421d941b187bf07ee23bc3f454d5967e252c5ef54c38ed60b2aa5ec32924f31e14946509f8042003c0e58fd6a13b0dd459f94b717b5425e0668146956f2a6c03a8021001e01cc5b881c9073e091c1508af3212e299c1ec8ab6a12f527c59f8079212e05fc0bd927913f5425e03a8073213a427c1a0909696e301d4039824504920a841c683ff074a2bcc59f8a3516e2299c7c1c07902f6041c84b4b7180ea01cc55bc16d01da01844fd4173953601d4010800f00e6071ca618b71156e05cc5334ab780ea01cc55b8fd71f06054c7de4ab795962adca6c817b24f328d4066927896e32b2ca5e800f0042071c94394c316c20a9ca6a8b7114ce060ca6ccfd929af08b47f54b7180ea01cc5b854d5801e00840e3807329a73f5c0428f82a9a302247c454cf8ed6517aa66c94527c1532e37a88410f824fca932c07524c9532680e9089045a401aa63c3e51061531641d87918f761e42a61c9fb2983018454d54bb85120a7414d94baa97f0f7438554bd84f60a4414694bb95e62d845028a9aa53f1de494f54b9a5ce517aa5bc075073649ba599c905128a)) (q (ReplayFast.packedGroup 6 0x2a12ae2c7df0b2d570e3d886a8aa4f0b6ca9355c1828215ec99655bf8f5a0b8428f878caa5f0504a9755bd8e26550aaddc141157515c62b68570ab730f541c8893eab6f003406e55b58be61a82574c03b15d153f626594fcab67423c4de55b18846065c01555af8cfe33a2ad6c57b024d5676263959cab5718fc94555a986520c42ad3c60115e5299e3918a66967715b459d523b80a6114c9f181e52475569626894fcab474d1480855a18a3e0b8406e559f8e0a1a8aacec6ad0df5554e3899552ab2f4b944a99596ab3705444db55998a522484a7f55978ada13e40998592ab2b0b5c06d559385a60ceaac8c8eb13154dde0389376ab1f1904345558d8f6a0c42ac5c4c509b556264298272ab0f0f5c2065585896210bcac1d25b0da556063568a9aaaff1ab426688e6aafb1ab426688eaa4e74b9493992f4930f08d43f28986aa47558ca91557b88f2522aab9c50d2ae52c8601d8b20aaf3206c748540ba5ca13e409c940b122d0d5e3e88356aaef055c2b785b8aaeb04b41a094faaae7029c29a55718f621a8aab7c3ad01b54d160389344aab301bcaac556d80a655ae29c8456aad30c94ab087a6aacf1ab4368556581be00940e5460b8bc6182c3225563812a024c7ed55619336269aaa8c6ad0e2a55429c6d38d2a8d557e0b389b6aabb01bc2b793070b6d556e1d581c8aab315b496c52b780de4adaaabc60515e52b963578ae4aaab0dd44fd55538c0a550aaa8c0390c0a08cc868554f85720af40e452e980724ba2086c8a3021955361e489e687730fa41dc554b827e0492aa4c0ed0621547e078951eaa8f1abc116927eaa8b423c56a52cda59a533aaa1c6ad21a151ce2b6813528e555063918713236154fe2b6952a885713cc215553d804a070a590c07302822b5405280df02c6059459052f5825e00cc07d809b25e953c60b394f1024d48ae114922aa50b04ac94253bf8d5e4e6445d86d2930f1ab438a93be920324044c351eb88be47aaa9dc0710d5e063c47388b1035554e616d83b4818325344a88a9b1122000c0605537814a04fc06c553597b654ce4a681ccaa630b0406240a98152049aa97c57b0b5949d63279274914303ec5d3812b013622822dbc1570ade16daa96c06f0ade4b045d3552b825a51caa94c8f1110d549609c9524aa4f029409f9420aa4b13e495753838ace4e0aa91cfe301224092a7ec06f29f9537e2c094dea47726dc91d93e2aa43092c9f1551f87be046c0b8551d88d2419c22e9054aa3724bc4be548f8af6523a99dc57b26755466131808107b20ab20d7c1c1035d545e0e292df05614c060089300aa2b07fc16b81c4aa27053ca6f814a82d3013c0b4551181060064093550f892a127c374550d80a24412a85c79b0f3a014c22b5509847a541e40586e4aa0b1e6c22b5503847a526a998c18f26614c2e25f930aaa03131c38c84daa9ff13349fd4573814a15cc53a54fd8ade239a9a2c5670d624d12a3ec04728f953860ff94e0a9f715bc0ab810e87770ae415d83baa9f30afc15d8124a9ef01f40b19104a9eb22f4467825ca9e7059c03e54f1803201f2a77c0a5027e00ec16d80dea5f7161497d548f80e62b540a0948ea9db11d426f54eb80a24942a73c6411609538e00a80290385538616881c4a9bf029409354db8f124a32a6ac7470eaa18e2a62c5090b59530e3ce80f5062153061da811507794e9e3cd93a6a97b058c90254bb85560ab4198820ca1f7134487d54b7942210baa2dc6410e2e206c75b54278f0218e2a0ac40505614f960769104a78b0b6c0e24af380722bca8dec1352379146e23f851a967700dc59d4ae5845a2b928dbc06f236d2676576899c91df21144774d9d89a2516a6cdcd9b1b394b662569414864f0c9c96c530980e24c229c0c4c727894a7601c929ca4a704bc9294447899e111a4fdc31b13f5122e42194de80130024245536984524e026b6d4271ad94a9e19493e4a53700c495342b784764a6a050c2b70141222615b8888910b0adc442486b856e21aa901c037240526b615989ac934b07544d245ef8bde4da25efc4b517bd52ce1ec944a86b3198c1ac54b18636530aa57c3cd29614df601e937ca6f312c49bc53eb86364faa9f4c3cd27d114d62be8534a69700f49a549a18cd22682868c4b121a210baa50c3a329794f663c293d893a71ae44e94a958ef62a52a4fc6b1043d526e25f949a81c303840e2547d88ba2c52a2fc47724514f7622f842ea7af03b40ba53ad90164a229cfc97d0da54e162b385b6a6d31f4435e534d925a16e2999c82f0e154c963c4863294c3298438352f7922210ba971c5e70d222aba970c03b28f94b2601e93248017224c0054ad582822b52945c4c308c651ba944c57b028616b2508ca1109b5499609c9368a4770f8c13752218c46071a909c9ab11e5482e22d9242a33312049145193818e00aa2cfc59f0949435e29c847924f5427e02993589643275c590509d80a64d5a57bc42115ed2e9e0959332965f00c45d3459d883a143c2ce8b2e9e1f014c92f4be788fa18a45e24bdf88de137a5edc41b0ace132c4734bd78e121c341f386bb17a717144174bcf88ca4e725dec5f308692e9e0f9939e96e300f49644b61897a4b8a59fc4bb26992c7608e928895e748ec217444788be111a565c123024e02940a74ab7896a11ec26f4a9b8ace4d12533c41921ad) (q (ReplayFast.packedGroup 6 0x3bd4778845f0072133420d85f30c0e17ecb0f8fc90682598446388cb122a23a42b8842c813b202c0a2823d097e541ca81950f0c26187c24e85ad0a224c2a005d0472cae002c8348fe3013a08f4023845f1f5a3bccb2290632c8e49cc94e8fc920ce16040b3951916ba05a4a788119240a0e3a1a1c7d70b2d02767f1903708be00e47d6906301f604dc16284f92bbe4b9204cc58102ce0482005d0472cae41a40058fe3101608f425f804708be00e420d8073202201c40c78fad1de603ec45490672a0e540ca8785f30c26187c24e930b013212141a1809d1f92026c095935e8687063c03880470072106c1a18fc9013621a445288c7250a4e949984343901612fc04ec50925110266023845f083610bc488891d10ca53fc04b85292c55002e7f19037008e117c01c84cd08364044038818f04563eb47788ef51de603ec09b82c51152419c005809b1f9215ec43e809d035622c445b924d123a224cb30933128de031419e833f0686094c32184fb0131027616280390c0e17ec214809d112a031243ed0111f5a106c01c8047206e01c40c780fb0016026c7e4857b1152419c1628ef31dea3bc4115845f099a48f42f986070bf60274463887d124201a4a3781eb0c7e304e352855b0d450276162822b2cc24cc419e833f0686094c04c400b8016599a04cc097013a0264093898f02c605944439205062607c41718103182552f615682ab01060f64a5e5677867a59960b394deacaf5994b2b8ffb08be59ec377900109021774a9785d1200e3ff47ff87110fbe206c7478aed1d21595eb3284cd2cae117c9218911123a51bc921891914a6181425885d72cee08b480996792ce959fe052954aacfb0d04b305657acca133422f924312222474a37965524862464529860509624c64b2b56659fee411c2eb9664a7934f24a374bcf808e13345e75665a0925994259841b0bba1744829904b2bc225f49a2900cabc312ccaf0567ba22e4aaca3e56798fbe5762b3bd2431232294c30280390962508c98c938d2ceb177480e55ed845a405a63ac5d920d92c56320870f08ca07cc2ff93c9290122a6232804703e622a458a4901abda24042434c0b9816522463a5673864a07dab38d3452bc959be47989e692cb25945d350f5932243d2b36c4ad208d25962db88ab12c959ae8db894c93271ac44c99330ab1f1184ac75669acca3fda55ccab903422b32b33c035026e0b1405f5665845a4032b31d543120257b2b30c18f293d505611e9414a73308b49cc565f80e6098c536410b845e042ab2ec341196d596e233845d1edd47d630091f4acb31abc80d5657a71a4042aa9c0392aa559561169010aca71d4431c4edf9dbe3b7418854278846124c24e86e9284e1b9ab28d00f045640d2b27d011045640dab26c8a312b616e29b0c03926c24cc2b25cfe70ace3f92b24c0391ff5591e7f18fad20ca49948315645895212bc831564397fa49fa9c3c0392a06542435585f3270d590626384c520f958fe81e812d1fd158f637486e50d6a18e2b1dc7b306760bac3a38785243d58e640584bf2c71586611e9618ac73153c9445619828a5862b1bd4db24f21b92b04c23d2c11524e4c886f88ff31fe4a49438f824e04841c7839905614a963a792a4ac6b092415556338f62512ab18ccd1199e19ac669556585b65592b17cd6d1d1a3a1c3398d6aaacb00ecab2538ba7160492b16c3ab01b958ae28484f0ac5307fc0fc8310aacb10bc21685f309e65592a8bc23b0402188ca8b9468ac4f443c35156258ef22042b09d30f014e4f0a10fc4bf047a051440595092a065864a8786b72c2651da088c111000a087ab11c23d0dca201c98756218fc64f2ab0fc4bf26762b541ef961ea137055c84d561faa120d4c49f86b70dc5587611e9256ac37127c2d6438585820e12b0cc80b2a12540ca8786b50a4a18e29e1d3b52785585e1cb80deac2b188c9e256138a2216b2b08d2e707f9583eb0382ab05620f5c930944aac1b0c4413082af2c070f6c385426184c2580ab05c79b0f2e1a9ab04c4070561581e15c82bd0385581620389b4ac07099418855f7809e0f64afb53e5a7ca01f2b00c42f085a17cc279803b04720b6c0a29564abff101484755fda40a0aaaafdc1f3273157de9d395f6aa9f33543618ccc964b00ecaa7801b009e2c92afcc405055d4cd69029334aa5f12dc94c53b795aa4cec9db952eabef0724ad4c2b92b5157d601d82db278a4b84012819724ce037aaf9c23902864c0488f55f18076494400d805103920b5c99e527580a249d2085c34127fa001408555ef880e0aa2af6c7e107de0e228f8c46b23e157ae35685fd0e1e4342606cc6500c23032aa1c7e12a85538611c94e0abd317cc9e255e783a651661929458abcb25349e555e38c0a56128f8c45f23e10b9695682e4abc31f7caa153138c9a4d6493d93130d4e14dc31387b51652298498d55df922e224c06255dd884e5762aedc75710190136125804cabb31ab438886caabaf1ab438786caabab1e6438655d38c0a17f48005567892a137a989c4792625550e3889566a8471c44aa153c584724f12906c341241926ee32689bb2846571c90255d18d5a1c4c36855cf8d5a1c4c36755cda5f6049aae5ca850f021aa2ae4c6270f0a07124ddc64d13761a9ca1180570f660c44ae3c265104a1c32542c6a90d4e179c31d45178a2e) (ReplayFast.packedGroup 6 0x43f247ec03f149213cc06282c111f9251e100823b0c4651a425f9507038a1b9c3c292df05ce1ad4154832f2c4d24ae23f95c2920321c4aa648ff807e12ec21c48fd8392006ca79468b89e654c226dc68b09b6024c22d84a9099a3fa438c938f28f922d6a70908f2be5136e049868b006602c422d84a9099a22d4a8b8feb0e26136c464c5f3296d22de7ee822f1fb1136e1008fd90e26116c25484cd0bb23fbc46484db1fba08bc45b44db96da1c4c3568ed71da6116c25484cd083653849bd8fe709b624ccad294f71f7523267f78713099a088c11c8fdd116f4e54aa148b59f3e1a2c22d84a9099a3f949728915126e22d47f5871309b522d6a8b80b081c3197432b863705f61d2407048b3815614d2345c09301623f7c231868b1fd20e24490893710d622567f584ad2a0121ae01f8ed71da61f6e25e939a8d173f7ca8b868b1fd5183e4cd89690c1d1a2e2568fd90d6201c4314820108c600fc266841b08fe069421d8fe509e6570c7f7887d27021f7c111893327522db4aac964b29e63eea0d2c62928e102c605a80b1084a0694284cef70015069604980b1034a53640d282230952011c94e8fe91dae3e7c769845b0072106c298868b097e3f64038822b1fba541c40595030be6187c988842f0a122444944886501363eea345c1a50952011c94e8fe904463e7c22d86ef1fca51d47f787b10fb658744009609080e52b41da88630aaf174c96a41a58952011c94e8fe91f3e116c01c84cd083610fc37795531fd614c43458fe51fb201c42ec8fef0e3a22547ee886b058a386445993ff1c3a24642ab88b9034a308a459ce191f3e136c49a855d10ce02cc6114895847a541c9c38dbd04961a74155468baaa63fac254803928ea13e49728fef1232245c45c88930d163f74162813d018a069603081a48d175874b0485f303d62bca298c18f1fb102c605880b59ff6024c7eb40b1858e02d42318093016214c47f486410e3207cc58a83891fd6248c490899110da24dc34585f311663fbc44a8fe51fb236742e68fe6916758743edcfdd04563f62298c093016210fc377853129b102c604984630062011c20d8f9f0fb63fa40f988a90712247c49288b31fb201c40c780b110dd225625593808fb7133421f86ef08fe14c47f58713095a1f6c7f7887d1fca51c42f993952b9d1f6e7cf87db1fba21ac1628e1890fb12b49c0897f2bc11f6e1ad866104ee20d43d884071d1a392c19096110f5114c676b8f9f1da614c43ed85151fba053c7f282c5027a21f230ac7b10d4102d605a8fe28713011c51a40b58062011c16384cd087e3bdc7798fad01f622a483382c320c60e243ed90692caa3bcc77b87db20d212cc09c80b520da57843ef897d1306493492395c5279615942b690651f92059c2189010816b3bcc77b87db20d212cc05a84f3110e04e420d92af2b46253205ac7b11de63bdc3ed906909661ab423f84cd083618542f980b5110f174c83240b5a022159c2598139099a106c03893452a7649c44a680b5255d18567798ef708761aa400681fd040a01f499e908f20ca54b47e44389ac9e3eb481b82c5029e418c09c90671816185483687e307de0e2447e88ff1122260c06295e109e614c483446159f5a40dc162814f20c604e483386ef04ee20d43d8886b1952329c30a90690e6e18844ca8ca50ddb26ac37646158d7e0922161c47f1f5a3bcc77b86ef09761454a388531086e17cc312861520d2004484685d920da1c4444390370b9a419440d88891f92050c9448125223e1fe4576834d07360e5c0b184f1240a1524161488982ae2e9c2b7964c910f04dc16282370fc22402435c2eb0f1221aa43ec47f0c4221ac65184d9194d21aea5382eb05c60cac351874905f6197a3edc4bd0c4214c428596228a6312f423f84fb8c4210d2244c9911b3910c60c7954727fa092c19e95108853024c7ef43439ec2002a163cfdf0126411a161cc1d182e06746124253a49a59820aac22b2cf9002e82396570016055483481ed202208f4b2290631fc6117c01c84cd083601c435882530ada04bc4738911129a10bc2f983430dc9094eb22906308be00e420d8fc9027e2aec8329345122210bc2f9961d0bbd07b681b90632c8a3f8c05784cd08364044b2780710d6206ac48881ed0ada0d0449888cd2cc107b622f8039085a13d421785fb0c0e063c35880711dea3bc4266841b1f9207b446389272cc215942b39065067a53c20f6c0710276011c20d892110d253fc073886b1112251c49585310fb659c20d5d0110d6201c4b27903720c6133420d924d268a239c8de966120ca15947e481a7867a059ca898aba82ab002c823965700e6027c0a29069047a202c1dd809d2c31027e8348fe308be027c83386010c8207cca3e892310da1a2c38b8c74813f40dc808818f2c9e094c24484851de63bd477884bf008e117c01c84cd083610a42f986130c3e42342728fc916aa0d04b3088c7119222d448a892110d2229c0d581a7086251bca7f809701ce027c08782c7058607b427986430a52055444384f1131e1ee43b044e58a324eda214d64f202240dcb0f8fc916aa0d04b3088c9114e53ec5ac4253815e40dc77a8ef1008e117c01c84cd08364044b2780710d62063c214842f26c22bcc48c891104aa094c0f888cb123a2194473966129fe042427280e716e910a63588071015e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c48f84cd089218fc58a906712fa22c4af0906d032700f428e847f0f6210ec35385f303d64e6204bc18f00e2106c462930910ce59842b2856d012e0cf4aa58fc882d301c40b4418d81be00949704169a08e41a40b49063096605ac8338bcf0ace15b483294791f9105ae1008629278905a616d8145131a148c2ae80da801702c4002800b01c200f481b86b120d23fec117816908b22634831851d0fca12cc21d81ab0be64e7a0b4cb1520ce40dc11780b1099a106c0b4906302761f9425996712a7e41947e481670b02537c2189327118e56642e541698162043e23f898c80170014058800b0076066c81b84cd08363bc477a904720d2418c259822f2a7e1f9409d8fc92ce241940b3858129be0cf499385cb0a52043c48f838929fe419c22c86290a3a10ea087c4b30d62106c4a789f5118a4c242cd86d10da64ff42b4856b0ee61c3c0c9860e801740dc21f86ef208e41a452c822f0c524a44833818d0c821c3c6ed4005812640440498005084a02c40878ef700163fea087c6b100e2043c0b4964502d608e4831803308be133420d90670712247c48688eb2aca15b409f8fc882d70804b0a41699b66418c83482390066117cb3d9067040258149e2906d0be610bc92d9678821f08e42128145021e202c1dd94691dee087a087c03308be36ccb008911123a51f40a282db047200ec833820125c20094965409f82d205aa002c0b1013e0014049810e83db08ac25486b100e200cc10d410f83da3fea002c093206e02c404f86b100e2133420d964520c604ec24384c109b641941c28fc9068215b4474849113f2232c4538005021e4e941104385a06e04ec019845f0836059c2c094df067a4c9c2e5852927f6247c47d890d11d610bc21685f309e6162c2e9854920da2fe41f7838489b7106c2b3967126121f5c48f946928fa419a260d0630276591401d86b10066117c21284cd08361bbc0399069098259ec11787e52a7e419cb3895851f92080483285f302ce16040e394df005217bc2524487a06e418c09d9645084a133420d8073047641a426087e52ce24194a9f93371f91027e049809e84370d04b3088c71196245447493ff043610ba0b5c03b2a2a071c5b69301032a597c99f409f82d610940588ef71ff6595c04f416ba06e05ac0588487094e13947e48b5506822d647798ef71b66129c22f842529f62294490947d29fe50cc294820128d2188cae485192c25121e81b80b1090e2d5424390370d6201c4266841b1f920d0410c8b5882d7024c0b542198ade4b04a7d416b82d641a411d8ffb084a14220b5c2230d7e0924049967b0962117c01980b1099a106c77b8ef3206e419c10084871f922d54a95856f20ca05a410c824b24a2020402895f102d60c442f9942320da102415742198682117cb3d906709621ac401984cd043a0864463897d12222484aa1842f28de41b42f9863f2ae1121e7798ef70076029456a814102c6146406f82d72a1a55121dcc5f32c390d0e255940f126a562a10dc6070bf615c2070c34322e502fe9558388816302c426d8fe31f5a03ec023802f017e419c2328389123e2494447890d10fe01a40f580e120c604e49729047077241a410d901087732d84345932a84371ac403884650c82011c26684b30e1e4e74582856d0ace092c7e4906502ce0202070c4db017e419c2328fad1fc603ec01780470712249443f806903d602c483384650c8210fc37780e12522086c834862f0906176483687171d0d086e833818d08ca1904356870f160a092c155418d8be60e2448f89f5044608ec11c9069206e1c3c24387e118e903868338465087e1bbc4bf8483208e59ec834823b0bb2071495a950901c24f4a05fc4db1f5a00bc0238fe301f63bcc77a8ef11dee02c4266843f0dde198447e894720d20694823845f1b66086c2f986170c4e10bc84689191222246c5298963123a21fca3794ff00d2190c29480bf025204dc0958189206e3f2411c960516ba256483690650ec21c4440d95d9109a14ac3dc87dd2ad102fe5ac80fb005e117c266842f12222474a3780bf29fe14a448b88af1dee3bcc84686ad083654b47e489590ec24044038884b2afe40dc2d881430ff20d3c1dc818c92b302acb15484b885e245c45789191196294c48886ad083601c4117957f2b0a4c642d8821d06c6063205fc42f122e224c48c88cb14a61ab411182392b0a4c6481b901126da08740028369017d086e26d80b111fa3eb47f18ef31dee086c09b812b206e3f2411c8b74843723f42e684db0162086c11c903704461bbc21f88fd128e06948238db320d23f8c83285d920da1c4440d83ef0fc2550c42589591305086e377843f016223f44a384db034a411c6d9845f1fc6173410081c505822db4377843f128e41a43568fad01f63bcc77b84cd08364194a968fc920222dd481b822f0436598c836421b805e55c431f9481123e223c46280bf000a086c12594bc96eb15ec1009301038a050c45a812504be0e2c1544a35a64e172a47ec0b10402136c7d68fe320c623f4823845f2c8e49cc7e4858116ba53cca78814f001a006c1ca8399038523f626d90630162545c8348fe31f5a11fc47e492ba9e63f2247ed0110c52080447e892b20d923f601f843b09e612cc3588071027200bc07d84cd08361f7cb38859b275241944a8856d112223f47e4497f807e) (ReplayFast.packedGroup 6 0x4194833870f0d5a11c4acd805308a618fca27852909a24e144b090f527c5069e07d81a5013e1bbc833870f20ce014c59f851508e200fca22944f08a63fec971853b259e07cc17d8103182906967d6809f083a1afc04e86ef00e641542398053289e114c32581a5025204e409590631f9212ec2bd93ef0d7a1f1429f85ac834b027c04e905500a603ec92f8ef3013a415404f8473289e26dc07a8ef727c6098c902824b00a6114c328863f0a521ab483281a520c6159c0d581ed20da206493081a6834b419426881a4834f014c23984530c961944a27853b0a6e15240d341ed89a2525c38041ab8ace134425986ad0e22206cae286f9125e25320d2c1a505863fea0d3c3110f661aa4431833b0c5218943fe82ea818318a447f409f8126027a058c1392091027e04e809f20aa02c482380331ff6419c23596552bd502c6029809f1f5a411c833802f08d6445caf58911122e088c44981a70162418c0d59646816340dc91285cd20ca3bcc029950b174e3f2439e94f6813f027482a80b100a606a43568fad208e3fec07d802f0c0a027c83192030182245c832889303574bd4495409f9ff6411c0d4860500a61ab4925909d0c7e419404f81ab2caa1b3a0d5c4d10d5a25f449786f9103631d2058c0b103521ab404e8fad208e415407d802f03da418c06081aa83db10640298ef31dee0804377924b08f24274328944f20ca14a429d84d12aba3f240f680f90a82150c1688405067507b6a85805308a6194410081430af653e445a86270c9608e484e85d9032626743fc876125120d3c24b87d4818313e409c8419018254920c6d3b9059502c604e9055206e063405881a9208e418c80884190fca59c40d5d09d20c902c605881a9896259b2058d0370162069e1179010832714dc4ac418d826e3eb2058d037013a415423c80b081f3423c1888263010502c602984530c7e404484e9065013e176483695432a36367204fc71118e9027604f809d000a02c47f18fe908c60e244908937112a3fa41c4892310da3f8c38c84bd10d62dc47eb85f303e6563a04fc0051fc6118c04e80b1099a106c7ec807101f23fac256809f02d6043c7eb8fe5034e00c4116887d26de4b647f7891f11624a2c31f819281f312f49be409f9fba118c2668713095a22dc04f8fe50fca4e54ae8409f916e3f747ec86b10a46296425d95c10be618a47dd86cf1fae0d04129897c813b0014058843f043602742418463087e1bbc7f48fdf0c821c64b3d84a912f63fac7eb803b04760634743409d8436001405881a9013a027c2318feb1fbe00cc0d380f91fb1069e7f2964b0ada51e47dd40f98d6201c425484cd08364c24473893512224e0421783b91fdd027e07c80051fba3f6410d80051fbe12a404e81a91fd63b5c76982230162106c1158fd70076188c10081c7043e00a4984809f2c9503e60028fd90352001405880af04363fac21f809d1fca06ac7eb85311fbe12a40198ed71da23b547698fdd08c6011c266841b070a4ffc217825503da13cc2f98fbb014a069c43d821f03d607f41028069211e58dc07c95b700f90e1648c8911119646f49a2949f1f7659dc7f342558352001405880af04363fac21f809d03563f5c2988fdf095200cc76b8ed11daa3b4c7ee8463099a106c21781ed0be63eec0d3821f03fa081414f908f0101069e20d88c52612527c2b281a72c95087e7ef84a908c6247c49a928b270218fcab88fee83571bbc01d823b0c4608040e38197032a197c609409d83520014058807303563b4c76b809d1fd506ae0d4821b000a02c4039843f0dde087c7ee8feb1fb206ac1158fd6843f118c05784cd083610fc3778fdd1daa3b447f58fdf1fb212fc0d58fd7043e07b47dd421fa6764edc19e84f32cc2230c9ff41a98436001405881a9043e118c12a84ad0e2613347ef8fd9006608b47eb820111924f1210fc8b7095a1ab42318fdd1fbe3f943f280332aa621f4ae895851fae3fbc4be85f304022474ad595708353086c23180050162087c12a81451fb208b40d48fd684ab1c4c3568fdf0066554c8688fd70be6088610093c4843f001445b800504363f7c7ee80b1015e3f6410f8fbb00e2118c38986ad006643442fc86031da23b54256841b0bb23fbcaa1897d130255fc48a857127fd087e2318fdf2aa63f5c7ee80a526760504add857b264e15cc01d84631fce176428c8fef01b21f8440d855d1d2d086e0028fe2842317cc21541ab897e00ec100823b056e188c9d394692c0e127424f86b5038e4c04ae4930b032a1444278865f0a9506a628c8096831b08449488637038d0016049800482d302940a540e1807a147423f843a814308ac93f4097807608e410082db0319002ea498922800b404400580050162025c07084bd007a01c4023841b1dee3bcc7fd8031031e02840b4906716e207cc1c488a90be6247c07c851d035105a625e803d0c4210f42899622814302c4002800b012e3fec07084bd2c9e2dc401885f30c42419c1c4922f2bf5025e823862f097a2dc2005c0050162002c0b480e120d23fec58a9067021e418c259822d006200f420d809708b2019428e843b0be64e649df88b10fbe4d14443906c812f011c018822d0966025c48f818f06b61ac403880af099a106ca7f81ab249a239c43293312cc215a42b5856d01ce028412a966e8357011c018822d0966)) (q (ReplayFast.packedGroup 6 0x40a40bc195102d464e0d794da83b7033c8c941d783b6075a925c98911e21d943df87e9045a0d1a91fc7bf079a4f8450289c904524d4a91ec7c110e225142b9824f27e548be1e4827b0426096c1a388d191e22342916c4b326c948ae36d88128e07127c2e5870307ca175441652038fbe4f2a8f4c60103e62bca8dec6b300fe099c161941b01021c2c90e86e288c340cc81b903d08c240d42618723095a28460198a11287511862308467236930560d88c1483af075c01545e98bd200aa8d4c7670cee1e8a8b9c7cb105545be20c84af2689234e4698258a2db01cc91f40f194720f9c0b78175166e03c4092516b8b560ea4409512b8ed64d8c9a989a8a21718142ff91d888fb11f426f51078dea305a5e7d03f0bfe45b4885916f22d612cc2b6806f179d43f68c68341223106662f481988eb71d6c3aa8586a1eb00c4afd4ff58072578a4c1c18f13053bd63a387550c753bc669b8d150dea34f2730c66f1b012d465a8925091f712cc47d4e599cb239846bf86651b09398633f86731d51305e60b87a29cb31a1433586771af938762ee88129c2b1a540bc4d9b8de2366a709cd9b1c231bbc8874dbd8f8236ce37a8d9b903a1cd4662c997139932b6821912b0682465a654c1e10bda0662652c681034240024ced26d06a602942c2899c916f1ac438d88b698f34e6445d922a822304444ab4c758e161c1c0f2865a91f7159c47f953289d7125c47d426b84d6020a274c4eb09d20492612c4b12aad26564bb8994982f50bc39a4c15865649e20b9c32f02e5304e15c832b06210ff60d894a687f3213c57642ed87fa0bb41fc437f86fe0db47084aff8ed62bfc9b14afb87ea4b9c9b14ab3907e21046c54a8195662bec540827d15452bee147827915f52ace5688a7d05062aca605c35f06f20dc470a486b90da49a44358e60979340fc7fa822d20152dd60f781f5200121b640c886c877700fc1dd41f986d207e230bc31f0c2d2dc6259967896db1074a1341fb83f649d2313c6272b7d2d6620d94fc967f1204ae14b3b80765682590c4af2b2d1cae3959540914300bc450473d84721cf2477c3c111dd2c5620d9308960b12bc59d4ad5814a4d52307c7770c1d15ce1e685728857101c21549598aee25620c9c583032529c6029924a93f308eca34448b864a122a4ddc4af240516762d0859c842b01c410a499d80ea4ce24c1c071249d1bfe26886fe92c713349ce49238d624dd41c44489871219042448922928f1f2c2524935a156531c040492b8a92172a492c7132b3923fe20d957e8c2711d4a08410d8c26043247ec42f12a6165a47dc6bb0a3523a623c89ba9193282402782672a3257f2463ca0900fe4ec2461c095206d22de320824f160922d63838a61166d22be3948bc8915301a491695fa909700f442548958a7e113a449c7df0fca410a447c88f23c247a439791a4911f223c8d187212351223e394872523c9221eaad81c690fb21ac934887b90d621ea436c87d24d221ac436487d907a210441c8e6290f7211c761486b909220fc435486d907a20dc72f486b908a3b02433c2a30662561a426d4350bfa1804801484b88f614745f64805895e549210fc585043d190e32192888fbb544c9fa47b3a9aa1b8a380d3a327dd1af60068057259e10e2345c1e10bda196a321c145014a585c99d4621908a555230bc18127b5183e18c80bb059d181e63c8d9b0c0e327c1af8ca08c0f0dc41b28cac8c0700ec16d81ca81df03b4077807c8bf340e47d381331f8517be92883e300f916de7f4907102723eca2b9c7c1068d15c62df84a48ad312fc3ff93ce822322ac46681108a97121c7af454387b615061ea87d48a63014c229452b801a282228cc4790c9a1a9a289c2bd057200ec0e442bf80e60af415f841f292110ae15d82b9047a10aa284c117029513ee181830105ee0c1476f82271dc9139636f863a89b70fac56044c186ea0d8c709448781263b4a1c2c14507090eee11d83ba885720041da43bb857a0ae431781ca877312f423984fa870b202c1dd434f8c7e0b0e13386b30e1109562b187b10bbd094e2c094f0843733141b48cac83f31dc44a541ed897e4c3c40286e4821b187c98540f980e24e0a04fc093013a415404f810d01f105ae029950b03f207fc10d410d807a014c20f86ad0dde01cc9a5910724be147423884a720c6419421d944f08a613442f985e70a5204347e480a50056520c0f0862902d63fec0f69036821b055caae85b7000e04344ad421f814a0d3caa541ed839a1f9411b8a7081f3027c82384190352014c35686bf0dde03e483391170bfa1c3c48c891114a6575c10f90630fca40dcad190650a72115c31f863712f63fec01d81ec843f173428c904708323bcca8586ef20ca56947e4933b16424b5420a85d920da206c75840f9a08e10640d48ef300a6542c3569357249611e48328651289e1344294853b2aba3f2407c821f020208143da906304a640dc202959284a7411c20c81a902761f94b389010843f146423c944f0a6e14ec029924b0c9619448238ef32a161afc0a08ad526765514590816502023fec06d85d90c0a0b4cad482d920da40dc31d876107de1f843e48e5884374cf403e41ed84720b6c97092e3039505ae0b58198835713cca7741a7847254e20d2c4730181027e0498fad013a415404f8053034e497c83181a5013e) (q (ReplayFast.packedGroup 6 0x20f46de444b889633a46598cef195b20f46564c4f865a4a3401082b90806313c1008d812c51313e0108c4f2c16360679b85dd01263dca627c403065a0b9c0638a23251a07a415c9261032a313c12f805103b6126c04181250ba605c2627c1e9065a0b9c0638a23148a360494680cf057249844eb802101a2313c0de82a11492570c2ee8d85191a314403c8f949b0b54748e4846323a1313e0ca82ab038e078c8c98a2d00ca285a0a9c153189d360619682b924c2100c17380c7144607a46c040218abe00826c0c4c92a1a44126b6ccd5195e0db463d4d579b0e58bc6b686710d123612667cccf1a8631a43358c6a9a871a14a164ccf98da33e43378cf2996b1ba4a8793c0948b0f646c04a0194022b645a6836b14892f8e5f186710d1231a25f1cc650ce6333a54fccaf0ce232d24f0cbed086e263424a89e093fb1e641ed95a88cfb32cc63f8c93179e084c8054021804227f433e82ab037a19e62ae94168043008433e89fd03d20cb415083d71baa39643c482e71446031c54f81e32b522f8c34286731c7e376c33c8cf097c72f8c3358c691a8619e46ab4be398d6356433c8d44953f2f8c54f866b15462a940d74a9f95422a7c8c94be38d0a19cc5f28be32325008633e80211baa36ec72c4dd587ae1e6c0f295a89b77008433e8661065a0ae46dd855d1b0d36ee3cd82612239361eb178d6d1d6619d46c540218cfa00841554d81a20a05b2697c3d913ba132246dccd318da19d4679444b9c7638146eb821311b5008633e802113fa198419682b9035a06f400b8bd9282e39643cd925b1682076c225865b0cba1ae4b064d23865a348a33ec02113fa07a419682a3054a06dc33e8e3b1c0a375c10988db1a47033408148db99d60dac805467d93fa06dc010832d0572236c1ec921b0cf9236e4fe832d020603340f481b705460a9401082b913ba348c90d83db1b0237546978e031c72236c6744d81865a040c06689dd015e0344341855d0a9233347348e731a423a14264876901d216cc2c493289a4727f40db80210cfb1574336467986d63b9a010c021054a07a4151832d0572040c066855d0be606d490d83d913ba19e433e86771b7638b4a0e8cd11a460dac6bec17b220119e62f98d810cf2378467c8d351c8638240bd8d7c9b0336ec6698df91c5e3494109836b02f644da4ccc70b093e4c0c59441b593324a2474486771d0d01660da855d087500866c080210be627f46c381ad054239643cd8e6124b6076c5a0844b2b5201641ec80809cc317cc9078e609b0f27f46c3803b24b5361e4fe85f3038e06546c3944b0616583a755c14f2b5a051a740cfd1025a3faa73ed033045e40326c3c5f3057249843cd8e589b0317cca0b4d7d84263f62472c8e51f3a04d47d748e582622392557d4d1206d1a0634093d2946f0b9c3a580ac804317cc4fe80d1001e008424c84a1042e35f40e3823b1cb228dc96f85ad09c128de3cd82170946128424c89fd0cc2034419682b905c213842d6885f2896203c18387552c1a19624fec32d29b6529c5578e5901a2528451b84992912033425085ad065a536c903801700e6198415182a52c6e429c6c0807500e613840b689fc9b0319849354aaf81a2528451b84992912033425085ad065a536c00b84a3251a1d24a53866105723604151921b2c062aba6c0c0cd09c235f6520867f142928de51b92748d0335f433386810cfa361a6becd7d0ce219d46c04d7d9afa1a24755466d9cfa19b475486831d5519b6338866d1d5939f67408e7d0cd639fa944c6790cfa3aca93ac32d0cc20834a44832d251a1d24a5394db0cc2396432d841f282e112c65481da946f0cb494687452912033406380cf2942529ca6d81e901a20ae451b81d716823962882d38b023d2f3e6768cb306da31fa5a0c1e124e928de183801d0926126c24e85ad024a4a2415182a524361b8c384910502da2f3c5a08acd146e0dac5e44bcf883a107c3308bcf214e2e8c5098079143d4a2672c81e5093a124c3719634a41f19fc33b8aa49cc32aa45f9867b17b107a619683d503d24a249464e599cb2483c7568e611d554abe19682b9083e4c6c0ed527583ce076a927c0851fbd47060428fe8933b023483341e987aa4aec196944b255e26741a992a503d200742e9924e9ad73fa46b4c09320cd11863f284609acf59cc3b292d6963b2c746c286671ad52c7633486811d0d205e40b8b1d0cde1a1c73e4b1d902e359c3368d7c902f198c33d86791ad107a696592bb065a0f541a992a508164abc4ce926d02361d1c17380cf13ae073c15c874f2c521f443aa9327127e2c7440b80d103b607a424985ad0e1649d4196840b057258a413b944b106a066c068870b0cae58cc96c91c1176e2ab45ff87692ce64b5e96b87a0a3834c248e08a42a6131d943d089a7135e2514460967315062a945138ab0a3832ecc6018ad717e62c042c786f50706470296cc2b92c5206f42ae86a8a5970cb41ea8353254a102c957899d2896097c2e98174a5833b5c783809f1e154abe9448a22933b0cb41ea835324da1d1c1738a75093612544ce52ab80a2097c0414b7f8f922dfa944c74706a54a1681080871f15023e0479020a4ff12cc82452758cc2195a938c0e9064a293211ad04f046a40ca934c6f30c15497e3f2813d09f2337a92dc32d0205493e1ea881702ea547c028802b0076) (ReplayFast.packedGroup 6 0x1db41df82b50dda340462d878f0c7a31c40e8832500d6269c95480e90a92339a376c6c30dea289c4e6899705121cca305ccbb1a06326c6768cfb19fe1f0437a881d0dda272a140c08f212e19b44ce89fd004207a45e785f3050236dc30584110dca20d43f98cbb190e33ec10986c5230d1fce3f986c920591fce6448c830dea289c3618cc50e65182e0f4899d0cda023c84b802113fa2f3c1408db704f62f3c0f4866d011e425c01089fd133a0a046db828919050a062f9901f0502182c6438c8918ee31cc6428837247a26e43f98c828c171b9480f8bb9207d0a0680f85f305022ee4372903e8503529c0cd832d01a2321c63e8c8918e61dbc1408c5d041e1a546408c830de20754361860a979f023c84b866d133a27f401081e9179e407c66494a718fe06dc6708dbd18e5332680f80d1065a332463fcc9304f631fa664d4db036e3324670cbb9207e188c81e4cc9990e31f46448c7718e6321462e876f106e48f44d3806a979f023c84b866d03d22f3c19694db036e00842088861004210440cd80d103d219b40479097199226746ca8db71ace33fc6378ce1190d359e41a8d671b7636f662e8283190536ee1b6827918c136de6458c9b06da31ca6cac7690ede33fa672c9c50f41338613c8db697c70c94a214a3d8d0a01aa51bccff18b231bc672927119bd28566708cd7084e33ba46dcbe311b5085e62b80791931023e50083d903d2023c24f8216811f28041ec81e9011e125410bcd230245023e691899d03d228041ec8123023e0064041832d13ba0b9c3c4877f0e920344055858506160ae4a4494410af64b7c4fe80210e161b8c208855d0a921774228865f0d4206d4a1b808f042e424c860925f219519b650083d9133a27f401081e9065a04a42088861142a277408f812305ce152400c849f0af61d243c4855d0e16114432f86a10b6e06d60da866c942b0084208885f133a27f4068832d02521324201870b142a4bb49b884bf0dd128561238a15147a28dc7df812d1fb128de1178d951fa628dc7e04d95845e04b47ed8a371fd928f680f8bb92016410451bc715049e365250ace81207d2806196802108152676010832d07ae102a31bc07d04d917b62f6863708f2197a472c3d902e1078e1eb81e32b5117e619680c7146d13866568843106e33f2225c9770c89085e4ce8fe882a723942fc4059818e040a010c55d00b2085c24c802103d20cb40a98a2b09be1384a51844a89c328f426c9037140249e40328a150402419a225c0651429054e02c82170942126403a802101a20cb4270844b0b5a054c93c4db783a251626b6c1d12ce60c943b4945694471f9c9f1893b01261f9c834809f20d524ee7f6809d1fc11f9e7c7867d811202147f144ff98de019466a4403892e586a1c1c06518b9016601081e901a20ae402c87450ec61e143bf87891446522405780cf019a10ec33e858926760e0c2018cf919a2336c6748cfb084e13fc56189a90f4220d441b944b07b633f2201c93b0fce0a942018d6d179e332421384d9208d332663e8cb106da337a3f3c5890d52100c3f384d920cd1f9e6328cd3195e3354aa7848b10861efca5a87e6927724ec15286a9207924ee372903f2a9e100c26c9036880712dcab385ac8707162422586a917920a8c15283d907b6100c37285d70b9a152449d8b55199213646db8dbb07060dbc6d54dbb9bc60dac7224db78dca40fc81d90431afa34dc2d98ea49afb20dc6f086c91d59332637284d91d823ac46f286c9070640fa5aacb55206d24ee6648d7d127639b4a1c8e6f1b0320dc8444d7d9d2e34a47198383020e35f249dc93b1bee39dc73c8e751c56084c41b83830dea281249dd45512762b0c93b89a91a5e349469388370f4134be2d99460999334246db8dc3289a36e2659c84d20992f2690286a88cfb01643c480d114465224067843b019a1dfc3c28745004209dc0f482b919921aa415182a5240a1b941df83db080634bc6c0867d196635b45e48c7a9993288c01080590f120344a4480cf087641345118021200201643c480d12912033c21d80cd018e1dfc3c287630e8a07a466483d7289656a42ee81df04be078c957910503b636142258a2c999303440f48021018e03346648d2f099256a4a759104999315246dd944b106a21642ee8d871996335c6698ccd199232bc66a879509c61eec3d085fb056a55826ddc277077e0f6c2019085195a313c6598ceb19d220f46774c4f99ae20dc6694a2380b20cb4170810280b30cb4946805902a7157c10086a90d4e06f4627405981a2288c02c832d0bae0b9c4c681e92676162406380af0042157c2a485d92966512c1ed844b02a6334c6658c5119ae33243b4944c82a73614a27844b148a054c6c3c46920cd054e88c91b92296430c87e8152989f3754155444bac7e3f3a02ccc4f00b2512c1eb832d251a112c2af86a9037a0aaa6b3cd8706da32e46458d6718c1361e62e8c73190a359e0e88d669b03204c8298cad178336045e0903e9b031f8c3f091da995b33ec67f883d1a05112e19687b728960f6c0f482e7144652cc4ee80211a5e42142258fcf207a0d0480b444b996e32e441e8cbc80b3512c1eb83db077e07a419682e7144652cc4ee928d004209dc06882a5036e080402c89131a5e41342258cb319a232bc6698cad19ad32ce2138cdd191e336c6708cb109b2)))) (q (q (ReplayFast.packedGroup 6 0x486c6838c6a8c7b00841ad83a1106a101c20082b9065a0e8c1c5839f0abe154c42c8a9f0c8e33e46418cfd19f61efc0ae89a70eca37544ce8c6b03b218f43d0499d9a8601aa0aec3cd0f1e0ad44388945133a4fa4a57881d192e04142d786ef11ca09bc62a81cf03b2057463583252551191e15c832d00420d6c1d1838b07420e7c2af8553106a100442c8a9f0c8e32146438c890eca1efc1e68c5d134e251440e8a270de231cc6ea8c8098bb321451e8c7718b9191e32382b9065a00841ad83a307160e841cf855f0aa620d42008859153e31a467f8cdf1a06365465889a719e631bc63bd21b0aba31da658c7c1079a21c44a2899d103a326c3788dd519e931a63df86c70fd236543b28cdc8c8f0ae4196802106b60e8c1c583a1073e157c2a988350802216454f89bf137227044d58871132e191c0f58c6919e61efc245899d193237546678cb099e7008441a85530abe0e841d18cff17c6337a658c28f09161b1c6798d010de21cca634cc850916321a323c9b9128a0ae4196802106b60e8c1c583a1073e157c2a988350802216454f8c690c8e322462e83cd27c2486c3788c8098d331bc681921b079a1f0440e86f119e9191e4dc894510e20ae4196802106b60e8c1c583a1073e157c2a988350802216454f8cb118e2191c1e693e11baa1bc46344cb19372251415c832d00420d6c1d1838b07420e7c2af8553106a100442c8a9f243615746588cf31a020f3437893e0996326fc4d5876518ef1e843419630953f31dc65b8cbb197a32c465c86c70f7636543f489bf1356122c630921b0aba2a7c3d0464798e2191c62f499d84260f241a34647842615ca0f3d5a903ce2674081425b851e1a145f189a7135e25cc46788c1132e096c6f78dd51c82074c37886470e6a118c2ae8e3084b71a1414786f503a20f4412d8733045a59ca686c02107460d6c1e687c106924fa4a57881d020a16bc4728ef11a6e37543788d329a0f0c943d24cef8f8221c44a2834927d252bc6778d2c99ef4fa4a578cef820a16bc4724ceda96a1e82662c76f198933962ec8021080e2a06540902699c30f6c4174a6d87ae078c5364cd9883a108c2498cb50c7531f61ed8857082502c67ef80b11f51314e66c8fcb1f5e04ac7f24bb98f9a48e2515cfc5209204cc7d442338aa608ca50ad0310fbe40b23b9c3d907b61004376466da3863612119c23318fe548a119d25b019e00842ae843b05b619b451582331fd63f7c21ec6051fad08ce2ee832d00420e8c1c583a1073e19b42ae925b05b6033c21d87731456314c67282b9018e10f42af823307fe56a45dc8a151792213250ac0851f1508ce20983db07ae28547fb8fc5209e414c810812f04661f7c6434a1599da28540978fd10c0a3ef250aca1519c231ec2138c7c99c3338413d86c91b023262676d02d0c0a3fca672c2b9065a00841c583a1019e031c21e83d9148a56a44728bb90baa104a629cf071db618147754a2ba4b6033c01083a10ee61574063866d07160e8c19682b90ba217745158c5311ca559cb3f4c5393ba314c7e88fd50fbe34c40bd8cec98a704bc6768c5302ae41ec3ef907e94573fac76b8fef087a1f7c4728fbb1a6233b40838e3c8ee7157492d80cf00420b6c06387730cda0e7c1d0838b065a0ae46728fe519d23bec515843d93ba59fc522908f093610f2515c43b20923f2c51585d111c928ae77d85d120de055c6868d211456019423590271a0e41c41ff920499d3418c673c0931fc933962ae925b019e10ec01082db0ee619b483990490c0a3ff2670c27b1c0237ec64d8d15084e05ec7ef4cd999b24b1c7cf4cd9827204bc7ce49f1a50e08cc4f84cc9934e21c42b94cc58bf24f9c3dd8db099271efc1a4942b0bf131fe010832d0206031c1ff83a107160ae43f38bb92b522f3e76b80931ded2ee695586e514892a060488fe4945b365c6ea8ddc945741cc1198ffc93e308a47f842c993e20b24540499d80420b7c06380cf073e0e2c1d182b90f363754ad481e1133a28043ea8af716822a044f84a018946521a4cec4a1093600aa4ccc6a924361a82495c02105b62d04ad483ff250d1fcea6b8fd68ee70ae419680210aba040c16d855f0bb2175c3b986a900420cb42ae81030abe175c15c82db0bb21dcca0b8d6a8ee729741ff921b0d4206d46b546799f9e19e483846ed9256177a372c30f2a1919e60978fe88cdb00841d1839f0dc910f60288307061e01cc5369250811f12f421e4021865a008404783070815182e24c849303ad0d261e583488bf30dbc4a541598dea1bcc67b408f82b2198404788612569023e0ac80210c7a023a068ca2b145a00aa047c159011e425c2fc866d14020c2c4ce80d1065a19e43c4860b29b519e633c81588c7b1984931460b8cc227f415c81b7199e455c2f389990cb1056601081e902b10d2e37a93f285033f6c04a8fe283d3217c2084159865a0a049b8808f212e19b450083d9077e26744fe802103d20344208883510c2182c0ac8c8f1896327464c8c930ee618f462f806b134e25143c885b30a9232420acc32d01a20efc9b8860b02b233bc66c8ce919d6289c6ca8ce482b30cb41df93710c161db43768cf9196e315467e81590c7a31aa0acc7bf056a1e3c0e8832500d6269c438894525521e449f0815902ba43fc127834a8ddb0cb41df93710c161fcc3768cbc8fe7) (q (ReplayFast.packedGroup 6 0x15240578c9109c6266c28185e1084a117c31d89a30d7e312c3f4827d106e32720f3c3a30742326c0e781d313fa325464e879b106e56a41ff903080b3075c2af802107420e2c1d1835b065a09ec0f38cff197231b41e482132506074447a88d504b201dc10b80591489079e0eb802107460e2c1d0855f0aa6096c1e5855d06b6079c31e8065134e3354657887125050f2e12d802107460e840eb839f02ba09ec6378c71106e0aac818425b80420e8c1d081d7065a0e2c0ae827b06b627f42a4827d039e157412d8c6f18c231241e48213250601e447a88d504b1096e3c7832500ca096a1c1cd950eca337a12dc27b195e314466582b50792084c03c80e911a5079e0f38cbb19be335468182131b2a332416441e7989e1d9441b8cbd0592484c94141d780420e841cf81d70706157463d41d780420e7c1d181d71a9215740328dc083af157c010839f03ae351c2af8021073e15740328dbe83af00841cf838b03ae34fc032855d1b49075e0f381d700420e7c6a287bf056a1e3c3b7858f00420e7c1ad832504b60f2c1a488f311ee26ac4e185f9106e0b2422a89fd0a92073c44580e90aba36e222ac021073e15746e142c9864a1a243d3425b8aa600841cf83a306b6115412d82c888ab0574010839f065a09f4032855d1a110b262ae80651b85096e3df883704b64f9a0f3c15d0aa6157c010839f07160e8c1ad8d411b96369c19287bf08aa373c41b82c903ce4fa40978fee83cf079c47944558aa600841c5839f1b4e0ad42af8dcb0f1e05741ad832d13fa152413e81cf1b8a342c1e5834901d254a2164c55300420e2c1cf8da70abe372c3b283a30bf2096e4df81e7935618f20ebc15d0aa6157c010839f07160d6c19681e703ae096c6a08dcb1b4e122c3b28843296a17e212dc32d00420d6c1c5839f0abe154c0ae81e703ae08cc3b7825b07b627f42a48413039e09dc13e82c91086115424583250d0a26bc4d488c1158626240fb85f9033636a494a80af28a9115669f8c931a090b263b7855f046600841cf838b06b60cb46d68dd1056a1efc3ca84e31a1e0d2447988f7120624a44e185e10fda1afc0818789015e0b6c28284250c7509f61ed85c5105e239410f810284b71dbc2af8021073e0e2c1ad825b1b5a37a441c83cd28621bd43788a2c84b7210c66289bf137226ac43889450916352c69f87bb19ee0d2468241e78aa6157c010839f07160e8c6a48de71b9a36bc19286850ed2079c6f5883d18ba269c3d141e780420e8c2a9839f1b9a157c6f387690d0a0c9456d8ad9065a1e644fe85491ba61e9c4d381030aba25cc06780c7168237045368ddf134a36620ebc58f1a82372c6d3848b10861efc4d38871128a0d2468583d9082633dc6e785c525420aaa0aec5530abe00841cf838b106a101c42c8ce502ba26740f3858f03ae096c3cd827d1a82373c6e58da71b8e122c1e686f1299a269a13ec58f073e0e2c1d1835b0d8e09f47958f51059204e4a878f212cfe3c62164c12f1fb509f6147827d1aee35ec6aa8d4d0eca375491f86f11ae5096e01084012b520e8c1cf8859080e075c1648ce502ba079c2c7899d0aa6157c1198789065a0ae4081855d0a92033c06382db19b229b45a0870d0d4e355c12d8d411b26373c14186f52361096e2c7902b051e09f46a641d799ca05740f3858f0042101c2a982330f120e7c1d1832d057206dca56855d019e031c103820b0a921774187860b08aa336465a843703ae2b1c5538b7a83cf0084203855304660e8c19681e7176a2edc12d8a051af1096e010835b0746154c41a815d03ce0e2c71b88591d4633bc4d3855f0c7a3a820f3c99d10b2008441a855f073e0e2c1d181e71b5e391c7248b4d04b6356a5a6c02107460e2c0f38b4f169a101c119832d140b06dca5680cf018e075c10341e7933a21640108401080e20d42af82330f120e8c19681e71d861da450295a90f3a1e6c3a88ea71d76138c33587a113522b0c92d80af05b6140c2128639040e1574b054a05865a040c187802107463014603839f1bd60cb406780c71682075c5368ebb1b221c3470786f3051e084c8c441e7933a0574672885900421004203883506b60f343e08c5d134e2f8c502881d139223c49f48349020a04bc0f38ed72b5231cc0ec870d1fd931ce01083a3073e101c2af832d02060b6c2ae85d30d4e355c4729001227e089468841e790b200842008407065a0ae43cd921b03cd2f8e2af802107461bd43788c7317c638346ea8eb898e700841cf83a3065a31cc7038d8903b256a46ef82951dc531ce15c8dd52436353a62ec871128a34324cec15d19ca216441a85530abe00841c583a306b631744ce89a710e22514639858f1d8234347224c739d3e38d43e093e9295e0d2408285af11ca34aa62ecebd0b1e3a6a4cec15d19ca21640108401106a154c1cf838b07460d6c19682b90c8e267462e8dd518ee163c74c855d18e639aa63bc647106a3ad42ae8e8f18e719c43d04c5d98e6163c6f18d8d1c163b04722921b0426317475a4c739b9235d46ff8e9f1c6a486c1098e9918bb1bdc502499d80420e8c2a988350c79191e3b487651d3918f6192855d0f4a1ea43b487650d1239ba0aec8590042100420388350aa6157c1cf83a107160e8c1ad832d05722a7c3238cf9190633ec67e87650f7e05744d3863d192e084c50286f719e2) (ReplayFast.packedGroup 6 0x4f52226c3af25850f4e2d983d31a5e1e444a489ce8807214c1d1840c879f0fa4431887d20850f2e3bf94a885d304541a840f78efe0cbc17440f381ee03ca1dac39d26fd0e0e3b7852f11c221d44a089c30a021d043f54347a2e62bb437443058cc21bbc41a871710362bb47488eb70ce219d475f89131b1d0b2607c8ee884b703e412d8ee8857f1b8c11d863884fb117ca3741d780e21ac4266893081f309f42e880f8837f1acc38340f983ae06fc769847501f23b843ae83030cb63c047828efd1dda3b741c182c30bba3c2478682bd8e2e12220dfc0f9037d075e07c8481037f48a478240f984fa12c420c81d71da606fc23b80f883cf17cc16441bf9dda075c13e952f03ae09f476e848103ce00cc0df827d0d5e01c477c84b10d7e1d643a685dd0ba23c344068efd0fbe2f6c6e08e8f12224eca0f3c1e708be3bb20f3c45903ae09f425884191da603e615e85d71df214a429c8efd010a3b1ca3d89b71e123b740f3815109a203e215ed44f0705075e3a6825b0d7e1d7431981bf04fa3c042fe81d70bae3b9435f87590e9a0aec15c8ef9102a1f946ec8e1f06ca38f20ebcf010bfa1d3412d86bf0eba18cc0df8ee10eb20c0417b82bb0572075c1da84070f6e3c343908eaf1afa1f7c7588ef90b9a20ba0ebd1171232294c2fe846b00663b4c0df84b104b61d3417b82bd0ebe0c143eb8edd0d5e5614365822d0e423b6478686031006040c7668ef90a4e03ec27c8c38837f0d1c12d875d0e9a1afc0eb863b037e3b4c22f8eed057e0e0a1a3cee104b61d743a686bf03ae18ec11c85f3044609f476e8ee500661abcac287e50fc23be42ed8f0c83af0d1c11184b104b60c0c18082f7060a0f2c0eb8ed91e0211ac0f98af3031e3b7a1e5c34704fa3b84019823904463b747728f010d5e11ac8c185fd0e42561478687e50bb63be21a3cee1068e080411c8513060a0bdc081827d0d7e1d643a6830105ee3b4c7728ecd01f62cfc786840f101e0fbc6174383810a3b1a1a3c27d0d7e0d1c23b9567070609861308ec68707096c1808305057626dca2782bf0492170c020967f02e10d1e13e8ed91dda1814a97827d0902117c2ee8ef90d7e1d643a6880d1e1a1f7c74142c98402071213ec4871de5096e2438ef308f6096a130c0851da5096e2438ef3096a137a12cc86d10fa399a119c6bf0489085e23a853083cf1abc3568f4883c724244d587a883bf066c12141d7aba6507c7b241998b920f9c07a882f0eae14f20b6c3cf01c64aa2084c10927f90576384882c819f033c6368cd30d0e33e2067c0cf18ca1a0c63540cf8d121a1466840c7a04208a480640598faa2bda010c1d704660164a5680c7019e0cb42ae81b702ba154c52e80210c1607f421b841480430cb402c82b9004208cc0db815d14ba0ffc90d82a3295a033c2a4838b0aba06640eb85530f1227f4ad4870d0ea218ec4f08bed258205b20ccd33b2cfe0664ab385de83af00841d183a1073e154c196815d035e543c0ef84b903ad077e01083a307420e7c2a9832d02ba06bca87855d09be075e3b98c7f082506662c0967e80b30cb4081855d00420b6c067805902ba154c2af82330f120e7c1d0838b07460cb40ef81d708260f641ed81e30bce066431d854913c10666119832d02ba00841d1838b07420e7c3c4855f0aa6016416d81df03ae104c1eb81e30bce0f6c1ec8307018e033c15c8217271206643748cb50cbe113450041df8f361d44b058d5703be18d20ebc02107160e84063827705720e8c1cf82330f12154c16d83ff0a92075c52280732b52336412c41d7819e075c0ae855303ce107421b89e109321e640f184bd1255079e01082db018e154c2af82330f120e7c1d182b903ce085c65a960b2c79085e010839f0746543c1d082330f12157c2a982db042e057424c849309721bb44fe82599682078a10bc403131a526c0f3ca850829078e02c81d70aa6157c010839f07420e2c1d1832d0d4e355c08182db2002077caf6908083bf543cb3f8679035f100ca4d40ad8f8248ba02cc1d702ba157c119802107420e2c1d1832d057201641eb8dd50826333c0f38cff1486290467c8217107234043cc89fd04fa4a840f1826103be4fd441681db0eae4a5405681ae842f00841d183a10abe33fc196815d19f21b1c1c58cb907ae104c13b855306b631a44e089970e6e13642ae8cd283cf157c01083a100b2375466781d70aa60e2c1d1835b0706079c6378c6118d6210c6768c6883cf00841d183a10abe154c1c1832d02ba01646ea8ccf03ae0e2c1ad81e7197633ec10b84e11a0601ac65889a6842f0f5c209854904fa4a842d78a3683cf0c9401083a30742157c2a98383065a05741eb841304ee37541cf838b06b60ae40f3879913fa152413e92a104c2073c2d7882d0f72085c4218cdb19c61b5462a4217864a09dc1ad806b135e26a4460898903ee1fa4116901c83cf0c941c184e100d62a7c4d789a9118226246348cfd19e20f340e9924b03ed01660eb80210742016462f81e70aba32320f3c02107460e8464d838b19161efc2af8c990eca05741ad832d0592269c4d488711312079c13b8413077e0f6c1a38c9d045220dc3f441e78aa600841d08c8f0abe32641d18c9b0eca0b244d48989158626bc46089a724ee1a24192878f0716322c3df82b502ba08cc3c4835b065a079c0fb819b0206))) (q (ReplayFast.packedGroup 6 0x26244d388710c420c8457f876b04460f043df928112ce0fdc89586af03060a14b218326806b3a540dd8e1b01d603340b080350d0a3a4201ace5107623a5c42292cd073238cc1d88e971ca200d473883c10aa64f440c58c36806b1dac7288321059614bc01a88450f7e0f04159878f10e630dc2a494cf1cf6269c4d489b310e2262428192bf250207e43f485f707ea16343928c7882c3033472881611d2906ee07580cd1ca23a541d581bb02c33a440b083ce837703ac1d580cd1d2a39441908e91079e212457993d91ae230dc14c81e30c2e0fd469483c1281a38ca075c0cd1d2a39440758e970376386c422876506421e94422876519ae0c844d489b313124afc2d98d2904ea30dc2a98e710b1e4f9c2fc87b91c660e4ca244275908a0c844d992bf1362227c0c382f107ee0bb473883c10a7e38cc73d839329d202bc55382971ae106ee74a80cd19ae03ac74b8e51108a0c840dd8e710b1e0e0a0ddc8450eca533c19089a9255a14bc05b8553186d03ae66b80cd1d2a394474881bb01d639c20ddc16110920c843b487a3135226cc95692bf137e386c5798d71053206b60c482ec82c319dc0b087811d09058633086850cee19ac6b88e851d1606cc36f920081d721241908553186e061c0758e1b15e635c413a829913664afc17640eb8aa614fc61b8e7b01ca27c2066ce511d2a033474b80eb19ae05842d18e710ed23a441b08e33143a37f41b98e1b15e635c413f83c30642212451e89af1366230495f8a4107f6061c61b4161819a3a5c1b08e33143a37f41b98e1b15e635c413f83c30f920d6c1908a6d02c23a4474291a9148a26bc0c388c1148230da075ce951ca2033474b835b0b5629b407593d91c360d747198a1d0f9250346fe8d29078605847428e91050e060c52241618dbe4282075ce951ca2033474b8c3701d638cc1ae8e1b15e6040e0308d7081d70d6c0668e9714da2874a068dfd1a52040c70d8af301d635c2081d4cf03020f0c19089b3257e0fec1438e90819b0d6c190884506f60dd41b18cd71c3638cc0668c3701d635c41958aa7036203549468e710e8e0d141aa89b11a52227c0b040eb86b60c840758e850f1206f417580d51ce20d144d889b3113e4afc0818dfd163234a40b0c0e303024ae2075c35b064205dc4d389b3115a4afc07582fb05f2040c6fe8b191a5249b41e280e3030204141fd816104ee01dc1364103878609fc1fd818105d234a2075c17713664afc4d8889f135e230433f835b064203ac6fe83c304fe1ef41fd819b03024a34694874706a903ae1ad832116320f74694835301c606043a382e6819b2e845ce832d019a23d40dd81ad01d6040a520c32d06b64dc4742832127b22bcc93c8cd71ae2066c1b0867f14812c6650e8ac71d2e0dec66b42e7a5720b9a13ac2751d210ed608a83df07692bce1d68c1495b34d8ca58866103360822563c39905d12b0e14283c307f52a9e0d8947e94bb29746b84a9f87860fd2536c8491d21299e194839f081529760308c3694930f5c1d382a10815291619083fb25ce46a2520c7bd132b38cc50e8dfc8e6b1bcc1ac89950e6928de1ea83d707b2370c6fe8e33042634a403c8081216128b6997808294230c64a6e45bf8b7e1412502cfa91fbe04ac7e249fd8f2627f2500c0b729b927f60ea816c93e31dac58c48ed81c623b24f0c329073e10324e7c70703ca1c2a4cfc13902763e9a345c68b0cb6108c015473ba3b6442c8ba460d8c1a1cec308424d849a09448c8495d93e240644cf90028893159c2628267089252342dc4449898a25744908449008628224e1c6b3097e509457b908d22d91286250916c8c63076427041af901606ba2bcca59014e18c2292c5790f8a16b20d7d49b0a4a06ba2f8c81b09a2002e320800b071114863ce879b089d114e25d85770af2440c21a8521093e423432585f10036114a4e0c2fd05f205d24dfc0bd0a5d26e636b86dd09492696b1680d88c8700f425d85230c8512862bb84a1021926762c1947693370ca419881c88d9f1abc11686ce931f0dd4593494b900e1ba2495c7ef0ff62bda494c55b16ad240e24e84930dd1201e3fb880715ed16462b387df0b2123f618382f9041d23de25786e90dce1f5c2f988fc91eb0334a4448f387b205d23dec1d104fe07da2f2c76d0f7a17943a1446788ce299a469c4ab0ace4e8223ec4b508f92256b1482ae911713cc5de487d8b72092c40c870a86931efc1a448158502024c81247f38fe63f62288c62908fe2922053c0a70a21200e789950b1e5d144601d814505b6144406f47ed8afa12923f5c4ed28ed1e462f7826e8ee711ec8774525893e14949a047718bde05c23aec4b924691956976857480af015c32a84528eaf206c38f8e908e83193444a46ed880e218a2cec5210b391a260b883e70e1a1a1e38585eb0cb518f6023929c8c6b12e426f826727c646f2305c26703f608045048081055e003400d95f68bcf1c8c50845e1a4a2013c15595192c51176e2ed829b052e33022edcc6b053a318a1c1c381017a0e0a2d3c3d510be0e44207459f8b4e167a2e4c84f2799170e42f85a3252d16ce0be93da864f1efc4f3928f12950bc60c380b9108a4f4417883268a270cd43db450587b62cda091c40f29560f5409145038ed2138c4c744e187c6552224cc77106ea0b2a244c4e30176140a22ac60f2562) (q (ReplayFast.packedGroup 6 0x15a401d81b9002a003c008861b0c5e1b5c36e87810fae12943e288110ab614d46678149022e0e74ae684fb1dd514d631780b118a6160ca3b84fb9df63b5c1a7cecf060b12bca0541378a8a115a081c0cf001a18bc31186d70dbe1e0413986170ba255ac24140cf8ad200ec0dc8015001e003431186d70dba17dc08180cf026e0bdc1818a911aae455c25285bd08a104de09b87f7037217dc0818631002251dc30b8d570aa214d209bc1b9007615a42fb80cf002a003c36e87810f8a2042081c1b90bee15a401d8305019f200442d814f019e038e08180e3027604dc7d7430589f617dc235834f09f617dc0a6861b0c5e188c36b872508ca0c148e34725801e1b5c36e956728a10c163c0846d0cae473c18291cc869f13ec1a785f70c5e11ac82344fb869e15a4016862f0fae13ec914904720c64194b2284f90bd3159ca3644fb8bee15a40a6803b005a18bc31186d70be63ebc7d48ecd095e10bc2f489111f5611b448e83891f6d11b64e791570e0d0d3e2fb81b90c3618bc31186df0f020d3c04480951f164084155826705624fe442f85131aad0d3e2fb846d0e4a12ac243803b005a1f5c2f9842f1222245448e89372a021d7c83e84fb011202549458f93069e40a23afc46d0956159ca36809309f23e7a392c56919cd17de00a800f0c461b5c36e87251e023c0c2fb47258ad200ec31786230fae17cc39245e9801e003436b86dd0bd25142392d0711f66413483c8567095e13e4a3589ba8e37024c7f446318f361e5c6ab44fb8c623bfc27d90588c63053436b86170e0d13ee00786d70dba13eca2887c728ed166625785991375188642e85128c2f1e6c2fcc015001e1b5c36e85f7894a1f142be94768bd30e6422845e58afe51da2d9d06701123e522cfc45f20b515c68d3824d218d15a600a800f0dae167a281c57b0b5650221fccfef07ef02147cd43cf9b5634fc14c8da2829b18bc31186d70dbe1e040a682739dd20f3c07c414d87f21f0c3cc81c1007606e400a800f001a186c31186d70dba1b7c3c0947707ee09cc2528583029a2cdc2828a61060e0f9c1f2826b28360aa423a925c829b20043ff8853029a054c5d883278c0e0ac42ed901e84e71f0c3cc803b002209cc57693c710664b5440087ff10a65734193814d02a6181c667903c87f321442b487c30f3207040dc861b0c461b5c36e86df0f0220bc18094770a060fe22b4c015001e1b5c36e857084e7213c54882f904e50fe63e18799007600440cd856907f22bb49e3883325aa20d440087ff10a65734193814d02a6355c2d9456989f615a22d9ccd30c0e27ec6514569802a003c2528851166e14be183865b14c1140e1f28307002a003c22c87ed068e13ec32d870889f7003c006845109da4c721fbc799177212921e7c2770ebe0bdc181820f2c0e00ec7808ecd1dd207d41e784fb293620042938ef91e1a13e43978d74879f3ba4766875f1a8a1c6c3978f091e1a15a42938ef909f235021ccc79d0f8e1faa1c9c4230bd10e0e06e89a5294d0d1631c823b0c650cde58e8e7f1afe19d47544327860e209432c4323866e18c2177c7c30ef2213c40742eb87a20a246d942e787b2102a143c31b235109fe05d8a1082fb26fc0be82e483f30c848d492e7153d040e0718f9f027a3f9207ecfa50272409a075cfd904523f6a071cfdd133e40e2066d463124d02de05b83730a5e2384956889f120e488c07e4049866a218402480cd1bfa0f5c07540cd8abe30dc0818049019a2184289855f186e0cd41528a950d2a3a4420884131d0a3a2c1c6839f07b21e4c0ea83591c66386c6948979063223b2024c0cd10c2144c33080e30abe30dc19a8dc304fe07e454a86951d223a1474581611bfa0d6414389751d2e4ab41d183911c3638cc18c804882c30f5c0b042878eda1b140ea835924d225d40d188f11c364a0c1c58e3284ff28dc20742758d8a40fa071c0e306b6157c61b833502fe34a443094aa81c721841ad855f186e0cd40668513082252ac207866104ee34a41eb80e31bfa09d470d83cb294e02bc0cd82011ae20c8c0e880fd113a07da13ac35b0abe30dc2088103019a144c33082a505462a5434a8e911b8637f47428e8b03461b143ba81d524d107e62af8a5c8377211c14c83f48303159c0b6d3070b7103363bf8e1b0efa39c43bc8e970f561ebc2af816d1ca203341ad83691c660f54207416d8efe386c2af8c370efa39c405d87ab0f5a0acc3bd8e850ef23a5c0c093df11b2238443a9277128206ea066c7ad019a37f43bf8e1b05661dec7428e970ede30dc05d83190a5e2364470887524ee25040b681bb8a8e30dc3b78b9b173e39ec3ca84e301ca207c29994550bca132c2b385b90b1a4c1a0b6d2770efe386c18c87ad05661d244fe8e8b0a8e39ec3ca89a302da10fc0e7865a830306ec0c081f90aa239c20fcd2b51c360c643bb845527aa2264956887327be0dc41ae8e971b8638cc3bc8aab146635c436f81a11d0906ee07180e9186e153473d40cda56a0f5c19a85130ef603346b881618546104a066ce8507ae386c0f581a1019a40040e280eb8542104a066c67b1d2100d674a8e51064203340dd8e1b006a03ac74b8a6d1d224d8c4d992bf053a259c54f899481d700d40dd8e1b01d6033474a8e51064221149b189b3257e0584719839905d20bbc6944161908a4d8c4d992bf1352) (ReplayFast.packedGroup 6 0x124c211841d083e4ad44d887b705f60ce43d7865b15ee270c38387c3057d270e2498423083a1084a718639261d1ede24e849315221edc3bd86e293630bdc3a687b687d71274a128927092610741f5863f0e1243dc3839327138619bc335866317b22aa45a5829f10ee4f3c56b89b116dd270e1f5863f124e1274383932721ee1c24a128493083a2fcc5a386650ce62f54552829f10ee4f3c5698b6b1363267c1af8f5487d71274a1289270ad202fc211841f07d62f940bc865b1cc20c0c4e143eb924e15a413b825b093a509405f8423083e0fac0bc865b1cc20bec18389cf13f626c45ec43eb893a5094249870707d64f3c4cf923493f702fc4218685153a267c55649f197261a1454949c385f60c1c4e78bd51363267c20780ee933f1274249842300462f343e192dc924f15a405f849d083a249c7b3899f284a3daa4cfc41d083e3d743cd899d8c821c5c5f2498f88864722493c277124d15a613b8569120e249e12d85f6920f10747754569817e127420e87250ad20bfc18587970f323d84a128f6b0e3a2fec5f9883f081e2daa2b4c41d0e4a411c24e8493056e02fc20e899d206615a43718907124e2fdc0778b6b294e263a483c41d093a1c74828899f01de1a3487b8906933f10744934569883a02fc4ce9033093a124c15b8ff704ee096c2118023179a1b7c4cf871d20a215a4493c94b120f02247c54569883a40cc7fb8223093a269448382c51f5215a43858a1d053e249c54781a116c515a624d8015004e1f0c99392970ad2037a4d2c0bf2586529c4d1c7c309b5241e05f8907161d267e11180bf17aa267c5b589a317e620fc5fd87c3264e4b0c4938b269347529c3bc8b2715ee1f24493499f854a528455281a1164d267613b825b093a124c15b84210dce1ba449e87c9132a26745698b4706be0d945b594a1164d267624e84930dd21084373893d0f860adc20e871d133a06fc34689751fee08ac806499d893a124c37486e7056e107420f917923224734115897508c61a645624995883a40ca4bac49d0926108437388ad0f8624f22a1c49d09360cd42a1840e81df03bc5fb8bf3108a2daa4a5c01d0542494249bca47147e210c5214927817e0d7455e8b47108221245a9929f1695241e420884916624a7c59548f18f8623b626d8bfb107e2fca456cadf15a620f456b44db89b621044248c02913f20f4583489d913a21044238c06913b2fec41d8bf68f7b019c5014569a43a544a26dcb77107a2dba19fc067141503be0778b7310862dba077c849108e2ffa05fc41d20a602fc33085690f7a03bc24e849308423fbc7868f112112117c37386e90c4624f440390070f721f243e19043203a08ac26d8ac515a62af456f82770d1e0cfc0498d9b159d02fe01990850ad242247888f0d083e47c43de80ef093a124c211842100461b9c3748b6d0be651dc5e687c320ee11b4257908b017e10ba44ccb6d0f8651da2b4cfef0fea007444c841d20a61afc20f85690e4a1e9244cc08514123e6a427c49d0926252a26dd03101de410c20884da87ef0cc40b040ef8f4a3fbc1fb8fef109e03bc249801d083e0244818823d14124a642b4485d8d221a543c6484f883a414a3fbc661084610744278aa10cf61a145e887f717d1213e211841d0cd619bc3318aa90fee2a723ffc66b0cde2aa21f5c49d0e122fa414f8685154103be7f787f507d6410c211801d083e213c3ff885d1f36494403e8a09221e42ac845818b031222643788a3b13fe2b1c0778b431a460d745914899803a01f45258a0f158e03bc5a98d2306ba2cc242ec0851fdd213e7f787f5093a126c249802305422d441fb47ff9fde1fd41f58423003a107c0428f9b24a201f4504910f211642ac5b386f116ed1fde3bd83448feb40c40488fee87d71fd481883eb1fdd1fd63d2849309be00741fc9251053e2a943f6c0610fd7157450147bd883e41823d5c1dd0cbd1e963af906c8f431e140e4475f81263fba392c493253118c65ea8a9d0d0a2f6230bc5450b950fae13b904308220fac5b545f981123e6a2fbc49d092608f44a545e98ed21e822b4d061210a422cb3d908887331e043194327845a4efa10dc21b06ba0dd465d4237a00208dc81e4273897614542388434838300b4a6a414da3823e52081c4b9294900b63118fe91ad2188c7f4802d00e6040a016c623005a1774842402d8c463fa40168103810a3e52016c623019e12e4016862f209a00cc7818f010c3618b42f981030dae053484187f520e2405c03886b120b6413401984af085e24445ed81b98ba241e20a6c6d70dbe188c781862f209a3c0430d862d08da1f0c57b9477138645b42c190710aca19e447b4103897200b43118fe90c5e413401984190be6175c83884af085e244448b92470ba241e480b934521064f3c11f903d02765882067c4b929d900b6311862f209a361c22f84b929da416a007c0cf02061e0436f86d70c4618bc2b48273005a20040e0803b0372003c00686dd28a20e6422b80e3029e1e6c193814d24dd033e311862f019e00b42dec5dd0905040e42f802d819e11642b4803b005a18bc31187d702063c048388f031f66413427c839d0bf241e227dd07528b6415a1cec4af0bd105363e3899c820715a408185df0f021b7c36b86230c5e033c139839d029a186c23a84fa8a6b12bca3644fb88da195a1cec0cf08b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b2508cf4f07da3d5a0dfc2b907d207ac20e83ad100e1e6c185830f0f323d3c0df828b04de2e0a481c20703d60704112890313f710742e088071e9e07bc7a14903840e070420e890303822f8c05f4571817e07043cb8207083a15c415c8807169a240e14b919a8ae3081c0f58225017e07043cb841d17c615c440385c19e9a07bc7a04571a33607bc8b442258052005431181c8840f070405f8a1113f615c411285c10aa2240c3cb8b19040e2a5c34f869516fa2eac22185471749240e3bc87970572201c57b87c312062ac44208aa492070ff45a842078f2e2c643da8779083a240c34f869516a2081c5dc8af70f8606fc5f191bb23361c7c5c78be50886151c5e14be3883a2d325dccf4d07da3d52103c1d9047e081a58cc41d083e3d6c4038bb892071e5c20e8015004e2a1c2af89df01ba02ec48183ed21c9240e20e90e91e36201a304c35d017643a22e0c2250ae227ec50885690d7e02fc24e84930846107c58c8903242a0f9437386a30d424f3457985af0c120c84424921d0b8229bc5e180e9149a2ef62a78bae8c1316bc5ec8be91656178c3ba8609243a17044b48a73178e49dc2a794611765240e112890311da02fa58cc225120602fc4768571142227ec20e84210f320f943e193cd163224f2112c571120628440e080bf093a124c20e8421151e2ef45a88ac1173e1e643e186e70c4624f47a08f4d044a3d125dec903151e284405f841d083e2dac5de84db16ee1a7c34a8b57037e2d9c3788547239a110c5af4bbd920615c45478af3161e1b7c5b1877513f615a435f8423083a107c3cc921507ca1f0c5b393cd0bc618244b589a927d62dbc3bc8af7163317442a545719206284405f8b190ae203ba41dcc0310762ffa5dcc41d083e46741f691b49633240c58c80be976b1e5c24e84930846008c3e48bcd2c492e7e26d8b6a973b20fc5fd4571893a124c34d86e2849b15c45ce824d04ae45fa5ced0b3049e42da5bdcae7053a2bf25b6d19b231608948b449fb838227ec20e9284969b0fb41f7913896831274483c4930dc5240e50881c1093a126c249842116820cc45a68903081a0c2c18083db07aa2db2481c90714222d045a68903071a0cc40e0849d0936124c210841306020f6c5b6c7d5127a1b8a5a6cb41066228440e080bf169a10341d38b51093a124c20e86e70c461a745b6880709be152a5b6c41d0f323d3c7a18f47044a22b25a8c49d09261a6c3734b4d83820c2c1808b4c96832d045588b510382107400e8aa516da0f5c1ec93891506020c37a857096db07042094b4196a22d040e0841d002a1e641ed840d100e0e9c7a68f452c0e3d041128a7e96a32d040e082ff05ee2d3640384109683070405f8aad154a210c41c8aa915620cd463e49c395fe270c5564b19954a2a3c4238aac95ff2a941988b6a959f089c8c64a118ad2249a4fdc01d24a1270e4218aa8933f0bec92c48998846107c5b38179151d219e5f4867717a115a605f85690e5e1eda427c49d0846107c29747b7883a070481045698cc215a40e08423083e2f940bc865b05f60c1c3db8e611132104c5b5467580c2280a2b4c67513862b3c05f8661133a19d44e187ff0c7e070424e841d10ce1cbc3358f4d0ad22dbc5ec8a610e120cc420681d9109e08260d9820890cf02fc330899d0cea270c3ff863f03822f545f98b6b0662267c4338303041d267e05f849d092610743748bf7036620dca6a820917f60c1c0ec815c933b1274a12899c90cf1b7c5698781093a107420f880715ee267c43387c908da2fec57e89fb168d1ffe3ff8a1117e5270e33087b715fe0cd45b5866f151d19d633080bf16321e5c95a89b10f6e2bfc3d789c3163a19d43378847153a1b7c5564675954a19d459fc55b171d2c76331866915492c6644c8acf8cca198c5f9489987d2070405f8acf11312bfe19c87b69133198420e842117e603bc5ec872f09b61b7c7a68f4f11312b3e1f48661017e1074210879f109220fc0778bd517f61b7c3cc87c316da51dc18084871ebe17444174aa78f321f0c57b4499862a126254fc0bb21c529b68199021046308c47fb4569883a107c8d3864123390d163bd8638857f120c54941c184ee15a415f825b083e108c32b849d0926070437386e3068a249c5368bd50cca19a45f98aab154929b633187f70cd62aac5ec4927883a41321a2c49d092609dc2b482bf04b6070437386e30846107c32b841d17ca2f4482687f70cee2aac5f441c1893a124c05f8569057e0d143748b6d133a249c2109477133e07024cec41f0846195c20e8f5d1ece26747b541c18ad202fc15f834516da0704339c029002a4ad41b5ca950385070624e8493017e15a415f83450dd21f2420f84230cae249c24d841d004e22b40e084db14ba19cc6018b530cd646e48f1836b06ca43f43798a4b1662049c58383e3254d19ce20e883d0ce62d2c15189fb160129765f4883d17dd19ce20e883d0de22aa433791e2838302fc2b482bf068a22b424e84930dd21f2420f84230cae10745f98be517f62d1c41f8b6b13f62bf41518aa50ce607024fdc2130dee46421a2c41f0846195c20e83450dbe1dec07789fb054a252c1f589fd14831fdc51bcbf317ca28463398aa493fb478c8c6825721850fae57e8b0110862c0a15fc569083a0afc1f5904c93f7127424986e9054203ba15fc49d284a) (ReplayFast.packedGroup 6 0x154406c41c1838206fc2498203073e18c41d0894b12e10e86569841d074208041d243a195a6107449e8ad309361074014802707160e840928a3f074a4b845024631873e06fc20e86310406252c0e08975892625c694c87e68f4300a400a87810f4125a61d19248873f02fc0df841d073e1c940e0493d874a0804a714927893a241e1eb9602873f0e7c101801d0e4f28243f3439f873e1c9c38891d4873f474c38e91e6871b068c8bb43498d862b32118c13f0282103ca5583d52a25080e05f849b083a00540138411040652541cf838d074e04941a48413066a0ccc1184349893a107400e83d707b60f643858083049a2bf458388391605080e0df80bf093a108c20e801d083e080c209830707ae0f6c1ec870b0106093432f8afd160e2be437891a70e52479a101c411038206fc05f8029002a0bfc17b833506660ca4101890712ba0d22483c95d0c3f2b6c306cad710862b4a1a4c423083a0054210802707521fe450d80d701610bbe92887e683830bbc05f849b084610742108027133a07041c883a9024a0d2451f8ee91f8a1fe4824812f1fbd0d260df80bf083a241c49341c1883a070449e904c838312741a482ef0c1a06fc05f8423083a007420f8bf717e6187c0e088370c66081c03e8bfb0e8e05e443b83db02b924f60df80bf083a241e390904e838302fc3068349037e108c20e8bf717e6187c41b863317f61d1c0e046cd8b8a28e230fc61f15a50e96b34904e86931834177835b037e02fc24d8423083a0054013839f074a0e341d38125126e1f5405780d701be0ccc9338349111e0a9413c904c869302fc5938bf717e62d1c5ea883706361b345fd88d907b621c4209834912964bcc53747d5883a28123dbc015004e035c2a980de8c1b0bbc0df80bf0936124c20e8015004e4ad4289833515221df430683a5071a16b409280df14561cb42e08a3e8c1b144c3bd8335152206fc05f860d083a1cb42e0861f97ee187c5ea472d8926539230fc41d0d92413a306c1bf017e124c20e8ad329ca1702177c41d209a02fc0df841d05de104400e87210e2e479c50490c485df107481984110e5a0a8415281bf017e107449382ef0c3e2fda177c49d0846107c3068be50cae1c2c3e182ef101e1e0413c472d837e1074318c56915a5187e3f0904e8c1b2c743ff8bd50ef6144a2e0c5c10e421c9c8e845c1a3c21cb48e945699cfa413a2a0caad17322f746528b2c87d72f543648bf684f339843184207884610740148015082a18cc16e81c283df108c20f82fb0662196c51b41c18b8a33820dfc569083a41340df81c1040e0cd40f78301082507be24e849303de1b8c30f8207037e1e5c37481c115ee09e4167c335093a126c5068541081909e619a849d09360e3463e87d4840f127424981ef0dc6187c31181bf0f6e070405f842104f2081c16783eb12790b3e1678410840f081c0e0841d0b810fae24e841d06160c3c7a394251ed609bc12783ea859f127424986e9071a126c3ea83db082509e624e84930dd206fc0e080bf083a005401382ff05ee0ccc1948af708220e94588823181ae281449b41ef840e07ac0e080bf083a07bc48382cf04620bfc17b880714da25d2118c1bf29421edc10381c1083a0a6c5698b2704f2067457e8f411e8608c2167c1ef040e07ac48387b7053606fc19a879729421edc10381c1083a2b4c5938279033a2bf47a08231900e561a0f7c1bf040e07ac0e0849d0846107c36f83a7133e07bc19a8a0d2b0e1c2c32f855b0d4907be0e081bf074e267c10381eb0dbe4e9c2b486bf017e127424984230046107c35181ef0cbe4e241eb958713c20bdc1898333179a0a0c1188be117aa090641e8bd88463107421081a10eea18344b8896b10ea26a416780af04620904398c7830a4d0a0e5938b2b107a2cc2120cbb3175e20f45dd423181761e9c50341ef840e07ac36f93a7037e0e9c3db81c1093a124c211841d002a008c013841f07b61f0c90a89e1081a089417b8333179a4a5c06e823105062f545938a0303de2eba118c015004e037420e8af515c2279457781ef83422a7a0dfc231048208fc10381c113f606fc3988231048208fc3db8207017e1274249841d083e1b8c2b88b1903de45c2398c231048208fc1038b750f6d09063db81bf040e0a3456042318f6e06fc10381eb038210741208ac10e62241c1188b6c920f00a400a92208e6306fc3db8241158215a420e8acf237109060e082410e6206f424e89070e621edc0df82070ad21afc05f8423083e1b7c5b18b6b05061c7c4d28ae7033618344b4897313422d9c0f292150cb62e7c3498b570abe2d42398c20703d60704014801525a606fc3db820703d615a405f841d16e62e9411291b916d61f8c39891d90bae47425d2c1c104812e0e2b88b5180ce27ba4d2c0bf093a108c01182b9294e03bc26d86df134a1e6497c4b4d820e44525a0c06113dd2ae655c819d033e2c7a58cc0bf083e03bc8bd8b671207110c2a38b5e8ae32d5c34c80ee837f15a40e080bf083a0fa40df85712346240c58c8a1101de211c34c8b989633107422c8b192452467a58cc41d083e118c8ce4a1181de1a645c74903837e2d0219fc33f173123b61f092ee8ae30a5c10341bf8ad2070405f841d037e3d9c7b291a3100e0fb48dc41bf840e070405f841d0ae2240c15c8785037e284457b87c307d2)) (q (ReplayFast.packedGroup 6 0x15cc2d580c701ee02cc2b981c1037e02fc211841d005200540cf836b039212243bd8847075d067e05f80b3018e067c07b8573037e10748a6855b0ad2081c244884714062a940338b8e840f2b6c4238ad2818f067c07b80b300be06fc10383fd256a0804a9780c6840f02fc0598207152a03dc0cd805f0b1215cc1b58489108e0e0a0cfc395016602fc2b982dd01ee067c1b58489108e07040df8423083a00a400a88870ef60ebe319855f1422280c1d5c06715490e5654a80b3017e15cc16e80f7033e0dac24488470336017c2c48383964e2f543ba84990b4a151c4708baf1786250427184fc86d700a400a836b0395067e2b9805f01ee02cc0e081bf256a0eaca9789b5018f10740638ad3053a205207bc05f0ae6067c1c194a7028a03da1c1c05f0ae6070405f85ab01dd0cfe1d28ad6833f070405f819f040e03ba16ec79700be108c20e8421042b1fe42a5952f1361067e103819f0be602cc0e080bf042a2cb42ad82dd0a82107420f8aad034217cc211889d17ee1a9414c9215055e458a16ec77501660c5402f85890ae602fc21184210b4a2edc44e85471796138c27e894310ea442456d854d0abe4a4c5058b4f06ba21ca10ac19f0eda02cc05f884700be16242b98b270a8e16945e18baf09c613f44a1887527be157c501419f8166017c2b981c1037e02fc2d580ef133a2f744238bd4816707040df80bf08461074059819f0c7626743c080ee833f07045b180b300be15cc0e081bf017e107420f8b6b0b562dcc07786c3239645dc10a8a8f0342067c5878383158108560e080bf16d606fc20e821505b902ce10381c101662d8c5b9876d0336017c2c48573017e2dac07786c30a8e16945af8b5b09c60cfc330861112de250427e433f837e02fc20e82dd8bae1702103c05f0b5615ca059c05f0ae616ac0e081bf017e108c20e80ef152a1dec2af8a8f170618ca02fc573038206fc05f8029002a081c02f8b7310260ebc1d880b30386072c3c08a95101a268c5b540b38382017c5b981bf10260ec43048ac080bf07040df80bf083a017c059841516c61cec3ef91e116d6198c33d88988167107405f81bf00be268449e8bc1038223c44ce8b63042a2a3c0d0819f0165085634a869f16ce240c5ab40b395820eac587405f817e1f5c0e080ef017e06fc49e841d17821f5c0e0841708422dac2a38b5f067e0eac16e839505b6157c5608527166a156c4f786c716b6463c5ab91db21e61114220805f0b1a162c0598214867f07045b581bf083a00a400a833f111e08e433981ca867f02fc0148015067e15c45ab869f03910cfe01480151632110c0e4869516cd081e2b981bf017e107419f8bc1040e0eac4788985047246841f89146930b107405f81bf134224f44238423083e26745ea8b270a8e2f0c0d08aa50ab6263c5c78179130926868bb87df22e9263e2ad8695171e26162218be4927b107420f91cb0fbe4712103c0bf108e06fc49e841d017e06fc5e088470fae07040148015130a221c1038a1101de2a942af87bc930b107405f81bf108e00a400a88f1152a072c95a8201018e2b4a478c0bf0fae1df60e080ee867f15cc0e081bf017e00a400a833f0efa204c1d783b1130a072c3c088f1101926160df8813076202fc20e83a515ae2124569477d867e15860e0855581de02fa1c6c0ed0b8a05d219fc573071a2614244833f07070eaca53433f8912107400a8027083e2cb419f854d12261a5434f8beb1732157c2a8854714160e0c5db8bcb0176110c875454d837e26745ee841d002a009c3be8bb70a9a282c4d08383017643cc2ff87ad21e11536211841d083e1eb42b0854d02f22e645e58beb0cce263a19fcb2d037e26745ee8aad0342157c4d08555067d2686505841d002a009c5db8383153d2676211841d133912260df8423083a122454a877b155a18cc34c855f067d12260cd8bdd13422cb43ba8551176e157c505860f11c225042a38489179526861d581b1229a2ab44cfc55b067d26161c681bf083a00a400a8adb130a267c5ee81cb038e4ad41008bf705261b148d2499f83362b6c05f84230842107c3398a9522f61dec3308aad17d6227418e828b03a61e4c94981f7169e22f415a83c10abe151c9548a0b01ca2f2a4cec77b0c7526161c68adb037e18221c6c573037e02fc409838d10820ebc1d88029002a1de443881cb127b2b4c304c41d07490e362b981bf10260ebc1d88029002a1de443881cb101a1f0c20e8adf166218245f086c5071921c6211841d0c6618ec34d94e28c131de40df880d0f862fea2b9c1c1145202fc2b9899f148d15ce2b98a21127a290c3bf8609038228a40df80bf27da292c4208a3e8ae724f45218609038228a40df80bf093a124c20e80150842009c1608315133a276c06b89a1148e204c3bc835b0a4e20349f68a3116221f245258777017621cc1d98a25108243cc87690d311b2088c259856d10e2165c2b989550d5e26124d0c1c1145202fc4cfc847147d267649e855f148524f60e08a29127a02fa4b8c18300f23e02304c1c1145202fc3048a43127b212451f4609838228a449e87790f2e108c20e80150842009c2d1855f01b228c44ed85d70a961fe457b83cb0f9228843048a24927b02fc24d8493148e16b44228551148518c64f5806115150e865f98bfb106e2fda1cfcf1b0ff1031e063904e8407) (q (ReplayFast.packedGroup 6 0x1241c583db037e0e541cf804917e602fc0b080d5093a124c00e9251075e1ba41fe43af854a0eba1fec60d0d8e0eaa1cfc04902c203541cf82a3075f0ebc55443cb803a0ccc9f243af80c2157450343ab9f2e0e860428fea873f012406a80bf033e0e2c1ed81bf072b104c1988333042a270a0b0c049072a0354249801d073e2aa41988160873f0e54024806517250e5605f8843171e0e540328aa4872b035405f81bf10862e3c1ca83330f7a2bfa1c5cc0310862fea16ec06100ca27ca024c55101aa0cd43cb819f00be01242a1840f06020f6c57b877b0407156c10140498ab60122033cab9153a2a1c0d18a7e8093154406a819f00be0b740248203152a157c5588067141d0b7624984df01aa0cd463e879700be09dc07c85f7073e108c00e841f05ba0a8490a838b0d4a144c3f3874726f6450a1c5c0d507b600a400a801d004e1dec438855f254e11141c589db00c603421cfc335072b124c00e816182c2137c177438382be3eea06ac3830aa902f620e842101aa169405e4383837e017c2a8855f0ab62d6c4f78b57084e2d8c54a83828717126c2498015004e15442af80d90b5a314a1c1c067151d0dae0318b56867f283c0308ab0842b0184503419f817e20640cf821507410bd619483d50716103a16ec01d05dd016624e849b06160f5402c4215907a20e45ff419f817e154410a82dd00be156c2af8b991416109c5ee8a95033d0b7605f8839056b154402f855b0abe2e3c50180f7152a0eaa10acbb710722eba103c2b30c0217d4a0c860e837f0fa405f80ef037e081c54a8aad0abe267a103c1bf00be2f742ad8b99084e15445db41bf837e154410380bf108e017c07b8b3e840f02fc42383e90846108420f8a950ef645ec2af889d175e2a945018be50a8e4a4c3b7831d0f26074c5e18b4709c6039415a83c106c64aa417a88d9129221cc2998b270886284495a420397422f842138bba8383283c0318ba0837f02fc1f480ee82e70f9c5e940f797aa109c5d740bd8f16149a059cbaf017a2c9a02fc0bf01ee070410180b30f2e108c20e8421042a02cc3bc817300be04a40df849b083a009c40787c9024a3ea481981311f89080e059877902e6017c09481bf093a124c20e8813101a2c445154173873e02cc02f8129037e126c20e802705ba081c092817314560054013855f040505ce16e80b30efe0ae43cb805f0252108c00a8421004e1fe41e581730abe036216ec0bf01ee070644e80f7038202fc5bb8b7310722daa07bc0f7016606fc3bc87c3154e203418085cd0b9103de02f8129002a03dc01380b305ba156406f8493093616b4222833e85bb017c09480b301ee005401380d705ba126c24985510b590b7602f841d016103de059805f0252126c2118421004e1dfc949812501ed067e0338aac81ef02cc02f8129002a009c2af855101b21f52059c1c1017e03bc07b805f08820b745a583610706009c094849b024a1074244921d14e6041c7918aa7033e1e1405942dd81ee0e0c2b083af05ba0ae43c28aa681ef070405f80ef03822dbc1c180f7037e02fc1b58aa70f021e145b183950cfe199444c43af875e0e7a1c1c02700be04a424d8441024a10741fe8383073e28aa1c1c1c10a960ff45878b6f017e2ddc41b8b7300be04a400a80270b46037c1c143fd817e07042a58b6f16ee20dc1fe8b728a9702fc0e084db173a02fc0e084db17e502ce094841d084202cc27ec7830f6e149a0cfc05f0252108c20e80150842009c0cf85a30ff22cac06f8bb3017a3c72244c05f025206fc20e8015004e204c0cf85a31656037c5d980bd21d1110602f8129038206fc05f8015004e122426d84fd08821f2410390cd01be0b745f944fd817e07045cf848980be04a422288ec81ef02fc07b877c888b126c01381250d9a0482220c83b108a20fc60340f78cc203dc1ca83fd875e009c02f8129093606fc10381250fa90ebe0df820700be070405f80270252126c092841d075e0ff41d682db074a2b021fec41d132a3f7c0968fc4875f0ae43c28aa7083a20fc5a9836120660ae43c28aa7083a0eb416d83a515bd0e561ca839f80be04a43db439580be07040df841d08420b74587831b0ed60e0c409835b27d626a495689bf0e622d6a1c1c1c100be10742d18b5b017a3ea21b5c41d1ed22dac394825a85bb02fc20e8421107e212416e87830b46149a16ec05f083a0b74058433f883a28aa16ec05f017e107416e833f21d20fbc86d433f8252126c20e8027067e48740908bb106d60e0c58580bd16790e0e1b08b4c86d7295405e8a6285bb126c0948423083a1084013880905ba0cfc3cc921d25261fe40908f2314de041c5a3433f977602f459842dd884610742108f1d073d03de02f81290382108c20e80150842009c5b780f70b462ecc0cf8b2b01be0dcc05e8f1d1e360cfa0cfc05f03822dbc2d18bb3037e108c20e84210572081c5a58361033e0b7450380b91e3a0cfe3fc90e885bb1e1415c8423083a10849a18eeb0ff1081e3c287c9072e203a0cfc41d16960d84819841d033d03de02f8129037e1074210881301ee1e0c29387b7033f0eb416d833e81ef06fc05f805f038204a424d841d002a009c5f984db27da48743c2812101be28aa059c129002a009c06f841d0252126c01381251455017e02f85730b5602cc2b040c78846107499240b380be) (ReplayFast.packedGroup 6 0x1a7c34b886307a61c2496a83490d862d8c57a8bd917a20c843798c168693012441a8b6b15fa2fcc5a383c306420d8c9d741bf893a2fdc5ee8b73160618140df83cb106a1c245f587350de6022485642ef82ba03bc0dd806b003a0a7c17740ef80d60afc24e849302ba1b8c00e834901de0a8c92887250b150d2620e904e81df122c15f849d0926057437180ef09be1a841a487b1037d03be2b0806b057e1274249815d0dc6107c34f80ef017e17744ba893b012641a22b0c49d09260574371801d14120eaa245c06b057e07f42498423003a107c32f869714120fae26f87e6879706fc41a8423083e03c432f869717fe1bbc5cc876707770c841bac4d9182d0d2620f8b6b16ae13648f542bf893a124c0ae86e3210201ac15f815d06922fdc5ea829f15fa107c2118179093a1c2400e9251083a27f41528b6b2ba606c411c8b2706ea40f21a4c49d083e108c0358179057e0a7c384815d06922f442b08af48693107c211806b02f21b0c5f5856116050afe0ae849d09261b8c84081bb83762b6c1a48ad283770fac36386c517b90576035849d0926108c20e841f037620d40df8049033e2dcc60382a505460f6c374815d02f218cc38487471059057624e841d04021a4477a815c837702fc00e82bf037649444ba41bb80d61274249829f0dd206ea15fc5dd1ad506ee03582a3083a080434d8ef510c625d41f285d304ce20ca035c3bb00d60afc1e581ba87a7108c20e87630eda1d9431d8bd8879709dc12d8049106a21642e9848b0aba15242a9960b079615cc0328ba117022df41e98a5e8917012442c849325321ec43308061009220d413b8423083e280c5038a0f0916269c4d78945132e289c4f282a113c61f9c36382670e66443c37889fe8ae703b4479437b8de62fba0ddc3bb009217740dd42f18f2e2eca0ddc3bb009201ac15782bf0846107c1788863242a1a9c3f682f100d60eec024841f08460abc43192150d4e0afc024801d0aba174c1bd806113de281c18e848b13664afc31883c106c606ea1bdc72725a90bc61dd80490f6201aa15fc3bb00d60afc1bd8a8f00922a94330883504ee124c17884d709be17542b98aa910c61d9419087a3182e26cc37792bf25aa2a2c1e0836307e915ce3308049106a21543498ab115421eec1e38d9a85e30eec024806b057e0dec15782b104ee1ec45478661009220d4211801d083e2aa44318765064248543d186a713664afc2ae854f13be1f9c54b818b05e201f41fd8a17158e0f0431844618f6201221bdc37b0bba01221bdc04910b22ac45528423003a107c3f3925104ce252c8878a7f15421b1c3789086857f124c1dd804900d6127437486e32c120adc35f8aa50cc220d413b8573151e0afc50b818906f611822b9c049106a09dc4a5840910c2216415093710fce2aa45588a83150e135c3b2831b220d0afe5528661009220d41f482bf13be062c230837506c62a1c54594a7264e218a230c2ed1216265c9cb8736857f012447a8a8706ea17749c8406b80d60eec02481e58bba031e20e841f0cda0afa035c3bb009220d413b849d0926108c20e841f018e066c23086bf03ca1b8c31c83450ec617743368483171e2e4c03589af132e1c6c39b4461818e066c1dd81e50092177420e819b082a107c3368483170a2e3c361884d23c1031e24e8493005200542b98461038e070c37480c688c30eec02485dd08c112667f287e51fb911862b983bb04ee108c20e801d083e11849288267129619b4241910f171e2d5c5c487f7063a074c0fb88bf255a25ac24c8b13037a2e143b686c32411118611d82390776012420e841f0bb24bfc230858b9f2e02248344573a00207961dd80490ae61274249841d03ca162c20a834514821ba22c5cbd50cde2f421a2c423083a0d120f2c3bb00921274211841f0cb6195c0f2870b10b20aba2b9c49d0846107c334867b1cc22f9432d865703ca1c2c42b82ae8ae319840fb81d300ca2fac3498b988ac31bcc84143bb955a01840328a0b0aba2e6213fc3bb04fd01661ed80588ab312cc2c845558eee26fa201c3db0805153611e949c85e30dec17841d78836075a2a5c465116d0dfe259920286f30de41bf4543908221ea299c4b115c907860f085ec8a0312c493f426990be45aa0fdc26903f5138e3bc8620891321642df444387b65622220c0f91e9901263eb804888630be4b1d43fd80e2248a10cc06f04310ebe1168430873f582c98943958aee53121c5c4af28010bd60288b2484ff00fc3ed4207ac162fd20f7c4b32b89058620d957c81cb039455640f18846107c70a40e580ca2e6205dc1a117c101260b0804901aa067c05f801d07160f6c1ca8843073e02ec59382f5254e2d1c49b84450aba280c8868a6f2156171450480f081770e540b080bf10861fac1ca8161017e067c024838b0a8a210c5e1839f0f32017c13b80f901aa0f6c0f7840f0bee0d6c3b2878f08461074072827f11b223849569277128226a49f586610a9e2ebc27180bb103e14042d787d919c2081c3a3863317a907be1ca8161017e067c024838b10860e7c06a8333065210140f78a03164e4fac4d492ad04fe0da49938b4684ff09fc5de439f817e210c06a819f00920e2c1ed81bf0822104c1ad831306660ca457f8a03164e07bc96893eb0c3e26a4a4a92ad140224da0f7c66103dd0e5606a80bf033e)))) (q (q (ReplayFast.packedGroup 6 0x108420e84410ec21ec416780d481a30394396835b00d610740148015003a009c20f81bb090619b45cc8b1324ba0e041b4807d01a20ba459c41bb80b201ac1128ff2833f016401480150392127424986e301ca0d6c035824300b200a400a81c9093a124c37181bb00ce400a072c0590926067ca7194e501c9067e24e8493033e039426f824d0dc608ca128c49d002a008c00e8027083e273c3458706849b1a641a2418d831a2a9414b8b6a831b0a6c14e8a8e81cb016424e8493031a1b8c1a2869908c203920c6c05900d6107420f899d031a120c33680c70a8209345c7418d933a11840c6424d970a2c4c14d81a10d8645920c6c059155a2fdc5968bdd05360c5c3ba81a1031a15c20cfc05900d6124c211841d005200540e4877b049a2ab45fb829b203e08fc3198699033d093602c8029002a07243bd806b0846107402484610c6608fc80f85dd118507e60bc81f882bb00740ae423380d609120fec7970f32218a0dfc1bf17e607e60df8be50cca2f520dfc8670cc619ac5ec419f89be548a02cc05902bf01aca91405980b217741fb80d480b301ac24e815f0e160d24077883500b206fc0cf8bf716062fac5ee8c0705121bd433187352362136434f8b98833f12742498059037e1b8c0af870b069201ac0458285033e2fec5f78b0703f22f820cfc15f093a1c2c1a48059037e022c14284930dc603bc41a806b083a1eec0fe823317ca2f540ea86f7033e178c8d391b3139617f4225423380d612740af870b069201640df84930dc6022c14281fd01de1bd48d986c3046617748d6423389b21cac34f8b8483fb2bf457c8af50de208ca045c86101dd01660af80ef093a1c2c1a4801d24a201ac249886300b21b8c0fe808b17f62fbc5838be1051207e63798232811720d400e925103f22bf457c8af50de21b0c86791b3011645820fcc7bb03f22f945e882890dea08ce36191b283f3075437b819f139625dc0fc8bf327e22f520fcc19f139625dc37b828906b242fc5ec866b03f20baa0fec0ef106a12743858bf716062fac5ee8c0705121bc4331873503f242fa02cc49d02be1c2c1a4801d24a201ac02c8bf716062fac1268bfe80b3057c41a849d0e160d2400e925100d608cc1808307077e01641ea840107b21e2412881fd17f62fbc1268c0283fb0d240fe8be514d60a2437a825780f242fa0fec7bb06621bdc0cf89c91396273495689ab11aa07f45f98b47164e0da456c41fd866207f4144824d2422407c88983411695094657e8b0716022be457086f127c219ac4e29362846720d4198849d0e160d241288afd160e2c0457c86f10f7619ac205835b205e0a5455a8a6703662b84119912a84a31274385834904a22f945f98bfb0eca1eec37b819f13922624198840b06b61fa435f902f04f62764569425186920a241c6828917de1bd4817424d8512124c379866b236242fc34e84df235a07e60469140837f1a6c0df415f84ae0f6c06a8855104e209441a83e1004e126c1f38127077e0074928806b050a057c0fc8ae715fa2c0c580827114a22b8c0c18a4511de2bd434e872a83f3107c4878349004e126c093841d082e093425481f900f242f485f90af2172426403886b108b6055c2b793a10de61c4c5f58b6717d223bc5a141f98692035441a8a7714b629bc52b8a6b14e6136433583630de6297c0fc91b10d3a29a20afc285003a49442ee9111235a42ec8d5815f04a22942138cafd09b22baa12bc27100922164177425184a242ec12790b484a3094412b438d8de640ba1a4c423083e1eaa177c28504e2012403585dd05de00749288093010a42ea12bc25723010bbe00e925105de3e02173c1dd0d2e196a142cb7b050a0a245b54271803a4944581827116e603545fb828900d625c453b82e71f021774177c08922750b9e0c5838d141509c642c833100d6104a0fec49b004e0b9c093419f8dee4fca0aec79104e103be024819f180d01ae0358423083e03bc330817902ba07f41a4866106aa0bbc3358b9307770afc5ff43558926107c1aa434983fa057420f842300d603bc3308179092606fc1a4835588b2137ca8e43498cc20bbc3318b85057e2f72177cbeb17120afe078804883fb107c211806b01de19840bc8bf717ca012415f8bf3037e2f5433381fc837f12742498423083a0d143bd81b3037d0afe5fb8049083e108c03580ef0cc205e45f2867103fb03c45c7415d80be107c211806b01de19840bc849d0926107407884df0cda2e3c5c4866b0cc62e4c5c2815d0ef60a7c0dfc6e90c6505765c48b8f0926137c24e841d003a49443848aeb0de60eec8ea40f1883a107c2de40ef80d609dc24e801d02ba0afc10081fd01de06ec152829f24a206fc02f883505de0f2c5fb8b6b15fa1db41e183d30e1220840788bf306920c843d189b3257e2b0c1fa818303120d6c5378355147d0f4e13b806b02ba0afc10081fd01de06ec152829f003a49440df82ef07962fdc3b6805f0846107c32f86150d3e218c5fb869f0aae0d221e5c05f106a127420e86c316e62c0c1e5870917d61cd437983bb8112431a177c05f106a127424986e317ba2f545b18af505de1bbc38480f10d2e0f4c5ec83bb17090bbe5ea8423083a107c32f8bd10de641420dfc01d00d6057407781bb053e494415282bf03fa080424e84930dc609dc0df804905de20d426b84df0baa) (q (ReplayFast.packedGroup 6 0xe4409281230ff2057c2a8855f14620374629415f94861edc6294123903212743cd8797284a29743788f0a81b303bc024812301b2204a091c0ad0042012424d85a3176628c419a872d0ab62df409184d916a9036613b805f01f20084024849d0926108c01180d90b460bc45e640d984ee017c07c8015015a0084024849b004e057c5d98a310abe2ed406c812502a5057e02f80ad00921274249841d084215443c185270a9e1edc5c994a1056e0d52077c05f015a0084024849d092610742108baf0b461e0c293854f0f6e2e3c1d194a101670d5415b8812815b012424d8015004e0ea405982770176017c07c85ab04d203bc056814b254e512c06e85c30f92153ca8992290bbe059c3f340bb90be0122059c049075207a2056c3a9093a126c249842300460c2c1ea83d9179a544a010c4f30092126c00a802710be00841d485ab01de052c6008230804313cc0248015004e02b496f819f01b20c2401040ad802a02ec05684f3004e037c05986750092217c47140b3802a13cc01380df009202ec05681eb093600a41c883a7024a070c0af819d18a602cc21184211e2a3c5c3fc419d817628fa0afcb27033a2b4a05dc0ad0176157c2ad82dc81df01241d485ab029d02ee0af8661015a0a6c024885f00be03e4279849b084600542108027017603bc0f28b2b062e084c0308a070666512c0e785a707521e6490e81270449073e056804910be057c330829b00be03e405d80ef03ca2cac0e78c03042a2c0418b821303d613cc24d8423005200542108027066648c4a258a49071e0ea40e18edb044b290c06f81f78ff2314a0e7cc03042a2c0418b829b00be03e405f822511be23040fb81cf03a6018452e8a070f360ccc27042258eee0b2c307835b2966281a10ac777062e0a6c0e883d10dea07dc45e88bf119e4ab412e82cb0c1e01e41ad8a07296629ca109c423083e0c1c1df83d7124e0f641ed8b010cbe29cc0e8822500f253d40fb41e581de02b4024819f0612008410a419f90be25a2077c049015a0a6c42f805f01f2057c33080bb017e0c9441e819f03ca1e145538d6d01de0f5c4b441e590be2cc41ed93cd243a4fdc2d781e4833f012442f80bf107a02b414d805f01f2057c33080bb03d612742498423083e067c3c087a10d46084c11186e704d208cc90a8a4b06fa26b2119c22305562572109c66110be07ac10983db08864f349fb959f0b5e1da49f58d6d28b2269c57882f324ee207a109c0bf15be4fac6b689a9042603ba0cfc85f017e20f43b4805f01f202ec55393eb1ada067c4d480ef15be084e95683d70542183c9188a0e833f2a9c41e8423084251644d681d306ca29745a9879b0f921d8205dc85f017e108c20e819b2942067c05d87810c762a9c36f8283033a22b20cfc19b0846107459581a1033a2f6456b878109c9057e056829b0092217c02f80f9017e07ac27180d102be066ca50819f0f0202ec59581a117b102ee0cd94a110be02fc192883d01760f6c9e6921d27ee16bc0f281a114d21b545df41e594aa1b5458d40bb81760a0a0cfc19b084610745538639050606841208be082bf012405681eb0536217c02f80f909c6034405f815f033d0346211842101a209e43cd80e50f024a8a0cfc04910be017c27180f9017e40043d08aa7180609440728a5d0de2420a0afc29b03d61a143b490010f422a9c07295e714b903c60788b8881cb108c20f82510cad0356211841f0f721f241758b4b16020f3470940ad893a124c211801d083e035441a80e5015a057c1518a090e1205e434b83ea82bf249c1988412815b20d40248443069202b40af819f01de089441a80ad02be1e7c0248443106a079445683a70821079613d902e82bf1e7c1a4804908860a9415188ad2b7203bc112901b04262d1c41e8b5281df227c57e40ad8692012422184f302be0a9415180ef2b7202b43cb8be918062c045a586f704263d2a056c2a50546017c13b80f90692110c05681e515fa2c045838af915561bc410081bb837641020f2c34908860794112c22506f62fea112c6f50dee2f92077c05f15ae2aac34f869b01dd079682081bb0402138c5a58213203506ee802822b203502b624d8423002a1084013835b07460ea43fc80df024a314c50f8a3f144a28ec52580ad1435057e0af819f87ae4c520afc04902be0e9c1c8835b0692110c0cf8bf317d2300c5808b4b15ae02b637881d50159067e00e9251033d057e1a4804908860cc400e9587081a49441ec815f033f1cb492e415f97e62fa46018b0114e61bc4144825681df2b342138ac481cb01240728ab107b6035441a93cd0ba2007402480e51562487403e87e681cb0354552883d1552157c4ef855b00c62a4a06ac04910be02fa045c92b048501260af80490bba0352035cb5b031228c202cc9f703162d6a024c04900d60ca402c83db10b2104a02cc15f0bba03ba024c49300924a640af404980b2022c0cf80e50091067e02c8aad05362fda072c49301e2137c0cf408b81160164035841d083e4084811902b08ba06ec4f880e5077506ee5fb82bf171d039602c89f10d0a0afc55640d18ffe2a845f2868517d1022e072835b01a20164035818d141a022a0cfc41d083e03c40f2866d05362e3a068c19f0ef61e5c0358423083a1084220876103765354319819b01a106ee03580e506b6067c3bd87970846) (ReplayFast.packedGroup 6 0x259a046c0ad0092216c0458b2b062a214460183c700ce2fcc378829d093a18fc38388350846108415d87c901de0e6c50e8b0103aa03543b08781037e2f6439a835912f24afc46b83fb011a0972077c7c905762cac18a83c7106a12742498423083a10840778ad707ea242448288dd128a442440e8bd90e721e04165876103363d4c7ac854d0c75022e024885110b6300c0338bf30de202b414e88350846108415c878501162d2c3e483970ec20356185835281170f1c3e0881d13a24afc0bb831d063e2aa45038af327b22b5c521835f0359019e056804910a2216c41a8423083e019c5f98c0317d20a741e380e50cc2048c3dc87c901aa2d2c26c80f117262cac34b8aa9063a022c0bbc3f507f60d840c58a4327b2281a091c04910b6019c5f4879b084610840918b2b05721e143b041238092216c0338be90f3602b45f9829d10a2300c41a842308420b040788b4b05761ff449587610f022f640918a1d01de09d456b412380ce012442d878117b202b45f9829d17d221446018021093a1c2c58083490dea1e841578aa90342459a078c3c70846107c4b387c1011724144a294cb103a38445804067815a012442888350846107c0338be517f603941e3866101e22c9c3b59363134e26a44d98945255a4afc0bb808b05760c0c5a3865f0f82226a045c049164e21443cd80ad106a127421184210ffa24ac3b0878117aa4424569819f168e048c50e870b0692022a0bbc0ad009221445fd83c7106a00843dc87c9103a2d1c377896706920632078c04910a2039433080ad17f60f1c3cd8321106a00842118421083e0ae43c287610f721f245a387a9134e26cc4a292bf103a02f4377910f050902f61fa83fb06c2062c51f93d91405019e056804910a220d407881f703be02f40f4821500ce2cc454383c7044a2c7c0bb8a45134e06240c18945144229540af83b50f822c2a112ca870d1e019458940678f3608540f480ad009220d4211842126c626cc95f896700ce1e04347825b0ec21f2459c80651515019e10a80bd03d2008401480150392089415880671fe508960f480ad106a4d8c4d992bf0ed60c8402488510846107c045910f143a1bbc06c8c1701260fea045c029002a07243cd80490042108c20e8421055e11043fe808a842b02f40f4879b015a01244288835093a108c21083490d2e1a44377870b04b61ff41128321042a1dac9b18c17135213649568b8522122b12112c0ad064220d40248a1d053e407c1098215963e2c4c3b3837484270c843b5835d182e136459c41e9853a02b205ec0ad0092008405e80ed831a2bcc05940bd80922144056879b0f0a108c21082b90ec21f2406c8321106a07944d389b3128a4afc1fd879b0f0a108c21082b90ec21f2406c87b9083e06240c58183017a4f64507834b103a38444f240bd8f72292c4ed8a1306960cb40769237143d01ae05e855313b50166010804900d64f6402c41e5815a078e19081e483bf03c405683210092214441a8bef053a0f1c0ef8b2303d2078c1fd41f781e202b4190804910a220d40728bef053a0f1c0ef8b2303ca26cc95f83fb03d306240c58a3b27b227fa0f2c8350f51077e190936315f626cc1b9835d257e28ec5a183fb076a060c53540f180922144330868301ca03c2056c04910b600845b58b6f015a19843358685113102b6010883500922dac4288b7703be216c5b781e5084610840f487610f922cd405689cb13561fc43fe849b004e4d8c58785e916b602f45148125099107a6010804910a22ddc42d8b6f16d620d43c187810f0a2d6c5b18b0f050e269c4d78973128a25b40568b3503d22d9c1ac8ae7143a2b040d1921683d320d4010804910b62dbc5b58785161e1e045b1828713524ab43c18b5b03be21445bb81e51256107407281e90f422a3cae581a10c1e15744f741e9809221440728021106a2dac5bb885b16de1e14587878116c60a1c4d38945015a2cd418d86770f062d6c3b181df03ca24ac21084230ffa127420e83490d2e1bbc3858b57143a13642138ac1046a305a0f2c2b905762c3c59a831b0ed602b44e589ab147a1e8c330866b113102b63e083cd0846107c1a5881d015a2b9a0efc021009221445bb8b6b093a1e6ca128b670de217740e7cf3b01263dd20cfc31506ba259c165827703bd057e0af8b2682bb07640ae419d86e60bb20afcb3102a7108c20f834b103a2b8437786f1221e2c8a091c02100920a1414e8a1d168d041e55e83b5149d03be595837115ad037e3b48b1681b30f1c1e08b5281772d0454740b385220a7456940ad8dde1bc48878b66804303bc05d83d907aa00742f78301061602cc05680210092108c20e842107460e9c3fc84fd020d02ee05980ad0092126c2118421004e03bc1c883a7024a02ec20982ff05ee037c06c87f918a6286a083c027093604945188a63167a2b247c1810715de3f0443b828d152d03be05981e90091037e00a8027212903661d383a305fe0cc440394e312b902ce024885f04ee017c07c8015015a008402484230842007401380d901662eec518879907b6110c9e68445033e282406f8b1703ee2dfc0a98b3d0b9e0d9c55740b381b209dc02f80f9015a012424e8493083a10842d187830a4e2a9c3db854f074652840598ba081b309dc02f80f9017e005405680210092126c2118421004e03bc41e80d90746))) (q (ReplayFast.packedGroup 6 0x18a4305408989ae0a043f3893b017a3b4476a80e50d7e022404a8fe1008e130c231841b1fbe03140768fd72416181448c89111172232c48e928b27f63f643f980710d5e063c9cc819110ca07c407380c681db03147ef84d705021f9c1338ed7090e03b47ee82390bc103b67ec86af04ce3b5c243822f08ce3fa4100860b055e17cc46395850fc21d7a072c0151fc2118c24384d701da0a043f38feb1fd23b5c49d8073058601fc13386b30c7e455c040938925160f9c48f890d01de3f5c32a826727122064161863f0d6601cc0728fe525d211247ef8fe70b8e4c12077c23b0bc103b67f08463090e135c14087e71fd63b5c49d80c30586099c4648fe50c7e4e24040823d251620640a88fd91fba247c22488a31fce059c7dd8ba3241903a63cd95d481871acc16194250c92030a072c4ab1fc9037e1ed88532799036699e8a2c81ab15dc287946481a308a47f540c7831e08b435785072a8d03160198fde818700543598073097e128497c40bf8fde4bc205ec6ef09ae24ea05dc1dd0d22455a059c78709cd02b625886af031e490c48c89111196239c0848864811b00cc219408b818a0004061406b802a2cdc4a3882e80cf505c8ab8d5680bf1164a27405982e228b2024c4b508de114435e844e805311d4a2740279d9e499477f4005927641ac00290548047596c7b84021895e59c200ec7bf0782279a00ac02100d62dac024802900ce01ac5f9808b0cc2016402f80bf00420054011801d004e107c41f8bfb154e0bdc18180f90d1609dc0c680b3041206fa045c6610846107c3a6878103f20342035c0670052198402c805f017e00840248423083e1cbc26d80f9154e03443c08179037d019e014866100b2017c02484930ef2156c4d8891309be2a9c1aa80c701ca2e3c3378b888053016402f8021011a00a45b180670aa22d6c213892880cf00840338029161e0acc0468b6300d6016402f80bf0092127426d8b6f0f8648743c7831b0116296c5ad842716ae15145af80e9149a16bc9f58aed105e269c1df83e5109e29849548ae70d2e07445474029811a01ac033805900be02fc0248849053a03e405687c3243a2a9c04587630ef22ecc5958bd914e6109c159831503060f145c98545178e1e5407480bb017a2fa406c8b0107ca00a406a81a315ae287414f8b4b06ba05f480f83b1148500a60ec8029002a072c14f801d0c6d0356024805900be03e4553877901aa44ba06cc1d50de64b6a06acbd900921f0c02c849307ca0a7c4168ad7246a1b1480140bd8846107c17340bb80d6016405f88490092019c04680ad243a017c14e80f9154e1de45398bd91656007403e80210846107c3d08aa903424004351921516020abc03c90a4815b016405f884100be008426d855104050236035805900be02fc01080490f02023407c8aa709b6157c54a80bb10820cfa046c0490f020084211841d031a0a7414a80ad158101ae02c80bf00420124211841d16d601ac5f9883f17f602343c08aa704b6063405980ad83661392046c02116d6012402c80bf00d62fcc41f8bfb243a29bc1e281830f86019c593831500be022c5d780f7171e15145e180e9149a4fac2d789b3147220bc95f8b4707ca0d7414283f281170164024849d0926107421087830b46149c8668811172e1eda035c0590569019e02c80bf0042012415c8785154e019c5b58bfb107e0ad45f9406780921e1415c8aa700b202fc01084db0abe156c03388410381019e2af802106d627ba02cc04910b6019c046878501da036415c80ad01160c8424e88510c7e1c1c41a8423084203541e380df07f606240c5806b00b21da43d189a7128a02f4378881d0f723c2c3b040bd87f602f407740ed8c7e108c20e86610ffe06fc0db863881bf24244d580ad03c6022a06cc08d015a012401080ec81ab0234056808b06420124428883517f60a7406a80d913664afc1fd81890316292c9ec8a0e81b3022c033804910a22fec33581e481ab01240468785057202b4428842308420f141e180d914f62c1c3e48397076a28743b08a4b15be0ddc773408d8116019c056804910a220d40468bfb166219ac14e936313664afc4b38b5301aa0f1453d83b5149606240ce40d5a6c626cc95f896716a60c8457d83fb06e6060c52583b514f50236024808d0042063413b849d10a2019c31f870702ba0a12046c0ad078e022c1908067009220d404680d501be272c4e889ab257e4d8c1fd866b01df03bc5a340df815a0f1c0458321009220d406f8b4701de52e41fd40ef8312060c51f83b514dd037e04580ad078e0c84024849d10a2019c31f8707106a1bc4335881d26c62bec39f89a713660dcc12d8973257e19141fd81d303aa062c0c180df13b6285c5098a1f1e160c8a06fc0ad06e2022c41a80670cd6012408380df042615744f540df876a287452840d5815a022c19080670092214441a8b27161619ac06a815f0e721e8c4d992bf07f606240c18a21076a295206ac321139627444d592bf0f460fec3b4818b162e154c4f4408d815a0f1c04580670c7e012442d88350f820354593808d02a503561908423083a0d744b38afb121219840df88dd0f0218e40cd94b0811b0c844e589d113564afc4b383fb164e062c33589e90f46154c06f408b80ce02b4024885110b620d45f98c03053a1bc41e3808b165602345a587c11666) (q (ReplayFast.packedGroup 6 0x2cc2bd8073011e008c13b825b097e3bdc00280f702a61adc0c981ed28ee043416241af9b6a322495385ab022a36846f583691b6102ce0478023206e41ac059823b1f923fec8088155aaea2ff40aa40b380462d54047903720d6134440d83ef097e20d41a38fc90ade055c2dc80b312b6514c4518cc71b6a53ec2d5836d1ccd02ce25f83471a26316c2d586e91a7a0d5c1b68d1c80475424a8186b50d6e08f413b825b05d6206c2688023013a02cc77b8fc9035e22247d640b383be58e40598517289e3dba011c835011e09dc12d82eb1036540c35a86b7097e08f41a382ed0cc21c5c14881df2c72145c748852100450a46148816f1a710bb617584d12a06128c11e827704b63bdc83381af05da3eb44448fc8861720d42ef42f58466411a179c2331fc50bc68b9882b0f9a03da119c2f108521f9c04984a9011e08cc7f642f1811e1c74177c0931fd908ce044823308d2562a119c0531036131449982330dfe24b4125863f137a504c22b42ed897e202ca848143072a0432091c6a50d52192c3d68122849f01c438f84d10d62093cac890fa8467014c38e84d1103624e449986ff132224b431f90fb08ae123c11942eb811e41aa162d0371ff63eb41629065011e41ac40d9047106a419c17586010e2e3ac49868e2285d745cc4158aed0f650a1e6af8ab31b1d09d623c8275050d0ba629b844e85cf392c746883f1d21084e67c821319810756b2281d5208d0b767468e91106e3a3a167c5f920d90906120926d00ea03da165d50b2b650a061ab8280842315ac10840c5895e03120c8c4b30321019e3308066801312cc004400b899a002a05bc187016d06be1c281ae858312a416042bf899a0afa079c01101e502ce3ce80b285670c0c15942c38652100a05bc319016d06be0a281ae858311ac2f342bf88360ff215dc479073d0ae62398452856b11ac8f442b3861a1b92152c07525f603da151c7490eaa204214ec2ff061e083a14dca3907ba1c3214bce5f19820dbc71240f389de03cc29e4295a56a144c126426d920e09b2148c15b2136428a146c57d0bc9015e02b82898a420a1e98d937306210a16008953c827b04f48214283998232dc1ae8ca685034c9ca5f926c8437086c64f8cab06c6328213dc3e700d509e628f80da84d7059413542758f3a5412138c0a525f604920dfc1bf25e2218a136c9cf04da1c2a134c3e707c61c2a12cc0330739095e6688cbf1092334a0f8c1f104ae1a14ad7425799f219ec675413d9f7204f483b424d849a367c1bc8e1706ca38a2128c86d04b221ac2a188431cc909361f48c0b1b3d032630080c8848704e406442418fa60d4a11ad327297e0d4a09bc053026e14c2118c3e72799023e11a8231011e415211ad523290a1f9a119c5290b6908c610a87e700a62824049828084534d6402a931b240a1ed428c42278ee201f2064c4af01910426b288ff8819326ec4a980c4818713e42cc408f8d661f9c047952304ee08ec133825b284a1782047d523044e1f9c03f8073018610fc359827704ce0b0c504825b284a02049c49157009e0f9c188808f0cda08a408480c8845308f420282ac819340dc7fd90672022418c82381f3031e08ac064408f81861f9c03f843f058628240069157097a10e42a7808e844f10fc10a422589f200dc1c5419f8e8a594a0c1d4d503de20bc23640c38186188c0c195228187548c21f82150fce099c040938907ce09dc12d807f01d228240278311240a0abc19983350652231c464823d264e003400c80c300e61acc112819f0a0a01ac09293050dc204a40a786a901ba11642799063208e4194b249366844b1714a29421581260222109c83f19f9067e13381670b024e249938aca8213067c084415b82b60e0a108c7d90b2d0826327958c840708fc16d8bf883f353540fc41ff8e1207640e441f98eb6161c3a5863883ef01d4052802a83931c24530826c82ef205c19b40cb80ea4d4407b40c9895e569a051c197007601cc17a95b1039205dc06480cb014505a601d80dd02d2028a0f8cc6b18ce19dc63641ef860e455c53041e99f0a3e1c1138f8883cb1fe41de41e3847257d20efc4bf275905f6291817d0af107760e9901c83b70294574419f897e067a0eac4a9095641220dbc6b7036d074e097856d03dd070630c8434837f1fbc43140a3ab2a028a0dbc57f01ed06b65e091de834751e4b32858102ce28d2072c20101c9068611f9256833f1acc975419d84ce03a20c8c7e515b904b60968386831b01bc9c941838c161f9a00ac015137105f600a852481e700540794177802a076a0afc01522d9057600a9232821b00540864153802a523a091c0152615042600a8574820f00543e240f7802a1292015c015005503c63d8863f2b6a10ba077c08101db013c1f38170815b00e405640e5a78a084404b40c589f2164a004c00928e5022624384d701ca1afc14087e71dae24ec03f826714120204006804f011203147eb8fd9165e3fa4464824901ce0c441ec83e7055e1c3438586910d2e125c21c40e7840a57e2062c08909ae0a043f3893b1412003400c8267010201fc0398ed701ca3f8426184630836121c7ec80bd1fd21c8c0628fe50976299406385152852187484693ef1652151427840c7897601cc2ce8436818b1abc0388ed7095a121c4698fe7267a059c0ff8fbb28e63f7411c92bc817b) (ReplayFast.packedGroup 6 0x53b47dd84590902060c590913c87770efc0198149011e12e4359807501ee15942c28085010e0dcc2ee94ed08b212041dd81830dc644f43eb84f90a690efe1df81488783174404743bf8bae023a0c1c6b303060efc1e0837a8293493c0a483a0851f12c4147842c87ef445c6b5420989021aa410486a4829305241f3c5d10cf905260a480851f3d052614c8149074e0f9c042856709a612c420c83f39fd20fcc88b4149874e05241fac085070905261f3808509a612c420c807707ea05bc0ad814918a63eec62a92b70d822c121fac27701f2159c258841905363f8422f92e507e724441f5d3771fb10f9e0428fe4874f175c33e4299810a3f9a13ed3770689013624b84cf09621064440891d26ee09f4223863f0b62013438442938d5e0e9a147c953245907be23681ef00d50a2e147828b14fa0a4c55140df81be09b2145c28f05320a2c5684035806a0b9c42083e3907a39320c1c6b3077e060c1bb823d054631d429793cc87c31d2caed40d594ca03543b043d98bfe07cc11688a887af1d2c93e43d38bfa56121e8c075070600521e7c7df0e421b2a1e6c0750af603da1e5c3c502950a3e5468b69051e2afa1e2c08f09721acc1bb83b10dc50f0e35983c1030608fc1be43c188da07bc9e643bf811e12e4359810303061b8a1ddc46d105e0bec1839156877341d40978fd2876b4d1c2d643a7845e1f84ac243a388ee1d021cfc5ff072f08b487a4395839a4e421c8d24703a50e3e75e8bf106c90e36018802f1f410e1e0978346870b021c7ed43838b061614a3b93b480f301e437e43818bfe00c40f98326815b08b40564265a1ae0992011c56d00450bee24f88b485670bec159435986b250fa1bec359279d0dee1ac922681e7160ca32401f803e03ca1bcc635011d0dde3ae808e82bf0d640af415d86b205721bad241011d0dce914808e815b01bc056436d8966261a066c4190199028e3a880a286d71ab4b2c40c7807e031a1b4c4b32a690d9eb3a834486cb041c406435f895e4a7218cc4bd06310d762cd84850b290d6625c808e85230bc4abc408981120a421abc08916a90d560448f2686a30224835434b811241a21a4c0891fc50d1e0448fc8868b022480843438112419219fc08921f10cde0448fac8653022486e43258112439a191c08921a90c7e044912485df022489342d781123c92160c08922450ad6044912084670224894421d8112446a10ac08920a9081e0448f6e83cb022484841a18c4606820f1c7b5040d065e09f81e283231abc806417d828a05f2062c8bb0d9d029e30192e325c102562b3824e8113025404440a1a6ee2532049d16f129a2012044d563018a028404480930b9a135c21280050bb23fba044c1910142029c0498088828f0afc80c41319222445a044c0891fd604c47f38fe9098a0b02098c469095252149f1964104963f9c7f686ad0e2629c431f86fb132224e4ac540a78126064406280a1006611a4254825b042a022476b8feb00a605aca4293e3136e4deca7982ef1fb23eec3568713014e3e7c39e8fdd06a2051c098965c814f3eec1258fd91dae0b5c053822304720a847ee835106820874712924d09824ef2053c2d70076070ca8a81970be643441178fdd028a029c20281e4842b0644050803308d202247f59485087a3fb43f995bc835f063c15a41118d5e0442062c0c501420644177809308d212a420c84c71fca06bc0448fe900a64f8c38c8fd9049601c435883431fce55b4a79863f1f7615b48f741af81263f94263841901123f6403886b1035e3f9c2b3940f12b655ea0d7c0890cc242747f4417d897605f2050c0a12ac506966118c2d06ba309a0a0c1af016702cc41c883d1bcd028606280a08247148c25d857b0282190c996410ba44a493408540a1885208540c880a119ce069412d823300e6542c091831e834b339c1198473034a0bbc298863f0d7e135c263809f0e263f5c3f98fd92a42264a088c12f0ada08bc08840a18142558a190c13b1721070625e86b7256607020d3c7d7034d0c662a6961d0c564c42050c4290632064410a84c70dde135c05084711e1e14c431f83210d7e027c5118fe70496159ca45895f12490c8612d8471289e14dc29d8f0f00a6542c04982271fd612f406596228143131c04993e3049611c478785310c7e3f747ec8fe70d62159ca45895b12c223144c880a1124a3f5c8778fea863f024c7f540cb897a18ac065424186a61f44120431d87120c6e0c6891e81974c44065431985de03160c8826701890c5e238944e8323135c3f341118222064214dd0d705350c56029853b0a72089a14dc26508f21482132c64d26b208a4474801904ca0a6c530870d093e5172088c341022100261178008861f1524a27430d8b021f72185c13504350bd660983b685e7204c10f880c85db1cc43c195da85bf0d041e7427985be09e2175c46527f50b1609c80c88573354c6ac835d1abd0a46259906284e714fca2740f3804a03ca119c47127c609cc88e853083db260448a911682a71e6c3cb86a082470ae438083b8818b4f8c10a40b39bc620dc6f04023825e031444b92f4800b001483280931fce0016a9182f304660c2c17a802304ee096c25f808f0fce01cc059857b03da08ec77b800501ee054c35b86b50db61b6416281370326145c23c9311024651fc42e41ed861608cc17982f50fce))))) (q (q (q (ReplayFast.packedGroup 6 0x8ca04ac4af08320252119c3f90dde1f9c2e88b8d05220fda10ec7e700061dcc1fe8007085212bc20182bf0ace01de2e883f680bb1acc15b40038fce000c55b83fc8073234412e40038fce000c2eb8428800712bc02e87e70072107c21280030842106ca69845f03ae0fdc265856700ee0eac921821192224ddc201407789724a6403b41d78ba21f9a01cc00708521f9c2ee85d10006108422f843307ee49942b383f91036534c2578047099a00e420d83f5087a08cc27a84f7080601c40c781d722de2c544378911129a247c4ad83f329fe0f14abb85fb0a5a05ec44282110e8505fe2ee83f880bb107404884328007534c0bf83fd000e10a4001814d0fce01741d584b90439096609f80da843b53b43f3405d895e4a6c48c88b90c020872001c433000e10a40bf83fd29a609641d5826f07f227b43ef84030fce1814257841900620984038818f0d5e08b419386d31fea0a6402e897d130213e443484390ba20fdc1148003083d09be2ee87e684b3517c3f34233895e10642168911268a100a115c12906fd08761cb8402800f175c3f340038966001c001958082ff2f7c3f340cd8ace0b12000c7e707ee499421c82610002132c210822913d900063f385dd07f2159c0008f7f00ea499421c858904c2105c066850d0a3e15442a98b2901ee12e41d582f30fbe15647498e8f186a253441e817f269903363f385dd07f2159c7358b79019a03dc25c83ab0fbe0962066c4af08321aac35980cd043a4ea2000c4af025e494c000838a843b1b0c1d541fb84560d1206cc26703f6080453c840507fe0362103d50b040d079609d8ce88257024c047834a821b117c10a4093870a548a01bc10d179209ba011d523066e00dc04e82c70046085404992652abe0d0a049c45928220d0c0498344806f0cdc01182c7006e0d443f3952304ce02040b382150686117c932403780460d44192808f0b160b1c27c8037027204ac2d9846b24ca0a3c1fb85d3059d04ae130829b24b9008e16381e5066e008c2c4812b25fa0c8c17782d706aa00dc27c808f063e548c221821d08be499414782c1056a08ca221d2fd064b5214a9141e5868e0b1c0f2833725ea2234912928f02a208544db87e683cb117c93981e5013a0c920f4c26714120204463804f02ca2252022c04503d111060228802887b01147644439808a3df2219c0451f010976022825c885301147c84423808a3e22210c0451f19107e0228f98883b01147c34417808a3b2a201c0451f090ff60228f8a83cb01140f243f7808a3e4a1fac0451d890f9e72d8e51084e3952194c139066d061e0c380b906510f7640d84d111110c960488324867f0f7404040d78032003406b42e988b219b4298911d25c657ba15ac07f04ce208ca4288c701022c342f582af267a081432d412b85d20ad4095833e8743310c41b8c40853312c4302958326f107b64af85ba81cb59ec7f040858b3e4132022c67d008a0214072402188320082005c6ad0e1e002a03cc57f0f9603da036c1ed07e9011614c84b3008a19f403683e70806135435680850bba3f9c7ef8fef0ace1064388881b11d6256c4c580790789015617e830900aa09d214cc3f7074101161fb83a1008a0ff433e85d10d5a135433e847b096a021414c8567082e17747f7871110361034496892f091a16d220bc299010a1ab4259867d08f612d40368fe117b60fec206c94d12fa2dc44458558881712cc2b6934f03a506be373901b044608ec0d7900487ef0fdc201c04507fb02147f643f78cfa174414c808507ed0fee2ee8fee87ef0fec7f083f707fa159c33e84b91fbe12bc15f8401a5323fa21fec67d08f648a21fdc0cf0cf90fde0428fd887eb17f4aeb43f3895e4f720a3cfd10ada051a1f5d4c30f6a2f221e5d35b078b159ca0343c389f226ec4a9835c8783142c45943bf8d5a1c3c2f843a7890247da1d1c3490696027c1a8438586a2027410a422b845602d2174c13905d10c8635793772779011633e8ab700890ba6097832283e30f2c0f8422988ea1484025864d24f608a400c800d05d2298459483a30f5a1524350878901b909a604784b90d660f0c1bb86e3078a55ba0c1c6bf048a408c8048ff308be4912022c045249d05d6a93855329dd01161f3804482b7147ca7788130c4d021e3c092c4809b1e04179404587ea01140268077811e175c04784b90bba53b40c1404da332023a022c087008a02147f583491fce01347f4807701cb175c7f24077a22e244426984b10832159c1f5404d870a3fac1a4952f09323f947ee8fe700ee01340b7815b0642052c70e8c58809b3fac1a4952f09323f942408fe709a612c47ee8ed3006601dc14d8fe108be177426f95671fde204c24b839d09e603940a88a75025258847ec804d1299039674785671a4e2704134817527ae52ac07a8e4f0ac6210498f85b90252256c4a7962080f70fdc1a54045810e0e9c33e80851fd63f9c7f2856701ca3f9c26984b108320fcc7f3815b0962011420c848109be125c7f384d31fb24dbc441895b10fa01ea072cfe70ace134c1c2813f09623b5c76984191fb24ddc48891171fd209947f0845f248603947eb43bb883212bc90c4149a05a445c8154087a49e05241e083bb0292023c25c8085010e0dcc2ee94ed0902175c0c190d8870708ec1c143bb8292023c25c83bf0776021404383730bba) (ReplayFast.packedGroup 6 0x3e40488f32805b40f481f9041206a59ec819401b87ca01aa00bd3c710660f940404013895e0afa007d14b22a24514a2d914e800f001c03083a11889001e6c78d8b106e3632001d573036e51dc98782e10389000621980130842106c000841f000e10a400783ab0966000c00b81d707ee159c01683fd08be00cc932801b08723dfc01f958111f6244421181ab085900fe0388402805b004c21080470002107c0038429001e0eac25980030fce2f9c5e2814d252219042328b8712c5006e00984210002107c00783ab2cf60534019845f002e10cc266841b0d5a001c21484b300de15b40c6840b11fe247c1fc891101e2520200bc0130842000420f800f07561f9c23d848107fa59ec0a640138002000c3f3801307fa00fca33853f002d004e3f38013029a000420f80070852003c1d584b300da1f7c0bf40138002107c00d853907ee134429484190026003c1d586ad000e10a4259800308664994aae84391efe05d421184030fca04ecb38401b80261f9c23b844f0c7e09bc03b800f0756001c21483f90fbe000420f87110066106435684b30006159c268881b073a1be427c898b087206344758f7f172a056c17940138fce1774009401797ce0122009c7e708b2005c227863f001e0eac000841f0d5a001c21484b307f21c443ef801b096a0ff40eb83f709a2206c37c80131315006e1fc87e708b2005c227863f00ee003c1d5800708521f7c000841f0e22116435684b309a2206c37c898b125e253c4fa840d0ab2576421383fc802f1f9c00b8003007e14fca3340178a7214a41fe83f70002107c00783ab000e10a43f3817f09a2159c25987df103616d44ad8013929e27d4aee855880031f9c2ee800f0756005c1fe8007085200040a685fd07f21c8400d87df08d63a3c0438e7e8003006c00b83fd0002004c2a3927b0059004e00087e7000e10a42e883f70ace006c00b83fd0866004c21c82430be61a84326802c802701140098661001e0eac003842907f21f7c21980030336017420e83f10e52397c208835b05b626b4710405d80021f9c00b83fd04c208a401640458026000400b83fd001e0eac003842907f21f7c00182611d7a1ca420e8201057600b622f84208027000c4e987e70ba20fdc00d83f90866003c1d58007085209844098013005a05d47bf816f025e055c69a8c570e520ea420e8d1f040208a453c88410d4e485469d402d801e001c40984290fce17441fb8567002e0ff421983ab08720bb427c824302723a6c66e86c50762372a009c00f000e204c1ad87e70cc210a42e883f7002e0ff42198003033626b4009843909f204e44028951112203ec0454013801e001c40987e70ba20fdc1fc84330852000c0ba82db1efe05bc0978157189a346c1d488491a2d00063f386610ba20fdc00d801707fa003c1d5800708520fe43ef84330006066c182843900260004409835b02ea0b6c7bf816f02ae34944d68d188003004c3f386610ba2006c00b83fd001e0eac003842907f21f7c219800303363a4c7478729107a212420e8e971c9e08041ed8b370d4e35bc00087051ada37ea009c01707fa003c1d5800708520fe43ef8433060a10e43f385d107ee006c20c800304c2105c3d685510a8e157c93d84210996004c5ca84030d5e0da4205842302ea3dfa009c3e110264fb459482db0e0e036c009917b0762180a00dc01707fa10640038429001e0eac25987e70902174423a814d07ee10842b391170996084200bc3f90fce000c5f3814d007e12d421980070852003c1d584b30ba211ec42583f7178a10dc21c85670be613cc09c859312aa294c1e786af0805003e21987e7005a107c001800f06f6105c130835904760f447bf8007085204bc2b6931707fa12e402e814d0d6600cc23588f6801f1f9c25c9299005a107c35987e70972000c0a680bb0806003c1bb823f084601147bf82810682006c07b8017151219ec5a2401b800600b420f800f06ee08fc02287e7097202ec14086b30dc6053420e80750ff6104400d4075805a107c35987e709721b8c3e3800306ee08fc211800708523dfc09a881110b607c2022c003005a107c0078377047e1acc3f384b90dc602ec0a6841d000e01d40ae810701be08d400d85dd1021006e001802d083e0ddc11f84230d661f9c25c86e30ff61e143bc83f90e5e0fb415c8e5d0cfe395a007c02d083e1acc3f384b90006098420b861b0c5a0a9400187e7097200b420f80bb0806053400384290d663dfc007837d047e06f421182810682006c07b804502960c2a022c48904d9006e5848a89168a09b43428a0d1691003e00187e7097200b420f80bb083a1acc00786df00360dd407b81c305160b0c136401b800e10a410e83fd1efe15b42f987d7018610e436f8003001e105c130802d083e02ec201841d0d661f1c146947701be13b400d82db059a108c02282de8037000c3f3802d083e02ec35981c3003606540e4915708ea114205dc02d083e1f9c35981ff000612e400394ed097206cc0bc80bb06ee08fc2ee82a2818704cc06141b38d660df40d986e2843b1f9c3b98002805b1f9c25c800304c2105c10e814d005a1204119820113f208ec35493012b92151c2a893c284671f9c2e883f7000e10a4001877307fa12bc20184190ace1074127817e843b1f9c001877307fa12e4235821d084211d42ee83f90e2e)) (q (ReplayFast.packedGroup 6 0x530400a811701be0eca013c0010cba423c10680c929de3bec0138eea80eb000409a919906f20acc25c94ed0cba48a42ad855d08f6153c2eb803f0092058c2e8800f00f208f402d801708b25054158908f01923c4403a87d7075225a406d8efb069e3baa03acf0b024e3c0a007c00100e6016c024816302a2174409a9199245212e41bc82b3007e53b42eb85450a9e11ec2ee855d0ab6197407982f1024205ac188800f066256a40a6808b0d564c4409c80cd2976092c03a40cd8db21b6c3c64075820601d40668e5925ba049c830804702dd04e6000807309720de417882b30cba04260ae904a811701cc00080490bae48a42a7855d056604d425c91990ba211ec2ee855b06f253b432e812102d6058c02d800f2b52053401f831106620bc40a88077022e333c83c815d00eb4214838903d21061f8c03a405b800212e42c2808a801f000403985d109720de42ee82f1233253b4914855b0aba11ec2a785d70092054402d82510fae4b0c0a6800f20f200041bc82b30cba420c000837920e204e403ac4d1095e0f2c9e5400f80e600042eb92290a9e15742ee855b0ba212e41bc82f100b60944961814d0fae04848cc82b329da197423d845900ea003c084915922ba455489984af0c79042608484af2796254448a92e9225a44c415e91348213454ca2d915a80eb01cc00085d72452153c2ae85dd0ab6174425c837905e2016c12892c3029a048423d94ed233201d4084414d8252036c071410980020de4081d059008e056a03ac073000248a42ad85d109720de42ee82f100b6175c12892c30242466415994ed0cba157423d854f009201d405280db01ba0574284800d00ee4944355922b04960334a2d8717103604246f240cd883241d482f901b200a06ec25785670996260a03ac00106f20acc32e922908b2053c0a68213008e1c5c82f405b800201240b182b3007e04d425c91990ba2175c914847b0bba156c1bc94ed0cba04840b583110aba153c83f80cd0fae4b0c96e833b00b601dc3738117053e036c92880e3008605bc09e405b8002048415985d70bba1f5c82185d120fe46641bc84b929da1974914855b0aba11ec03a922b0c0e04a409e810300b605be83b90612116414c1af9006827b47e48ff919700424792066c0010bba410c0248163056600fc09a84b9233217442eb922908f6156c1bc94ed0cba04840b583110a8a153c0798075027a4c440b7878918260b6472c80cd22bd05be3c686d9049904f600085dd20860acc09a84b92332174402485d7245211ec2ad837929da1974090816b0aba153c03a816300ee045c842816f1826086c06d813c82df333c83b813b1fdd05ae17f87450e9e067c207820d1022396407c8f78824348a42ad85dd0bae12e42e8813502d60bfc3a2874f081e2044090416b800208ec91485450a9e03cc01f804902c612e409a82b3070658a403b82b10d6e56a4a3b81c4824f1c5c00340c981923cfa081c1a50206198c33b8c3e8207306461083711855012600085d1026a466425c807d0032012403a811f024e127c2bd85850205048607c8f10820700041bc807d001a010c00c89b7245212e42a7847b0bba15742ad8eab01ba1134953810301f2414c8039077210a41841af908a801f003c8a440c988823cd479d945b1e6d01e6000837900f210acb048801080e07f4b144049800246641bc82b3136e197425c80c90f3a1e5c3cc8f031dde3c2c0248eff28b63c4440086ec819348a423d8073000201f4006804f0086006409a919906f20acc4db865d2452116425c82770bae0b242e885450a9e17742ae855b062203cca9b82f1080a1cf4b1180c900ee15940ad815d024241c482b907528b641da0aec13920a5048609084af1fda3f647f082bf1fd1056e83c906f20b2412c83e835f1ffd053609c812109f641c209cd04520a2516c8264121a4ca3eac7d98fb706be3e82066d07f200e41dc8429053019a3ee2064c49f0dae048407c812920fe401c83b908520a63ee42b380c8826b00041318165010104ce39d95d323ea45f208cc00104ce0aba024c0010b0201dc0b385cb009217543e7951081d703ac7f540998002094c5ae8119000202640a181670b02049c2d4807480e701cc000411d84d20a8a062c5ff018a0e7a07cc251143201aa078c4bd047e18bc5b092b30dd5037e1ef811d02e1035e23b923a81871774159826701022f5c2e286868177035c09f8248814f01bc20540958d72196a049d2612c520ac2045c6b700ed021e207825080f30acc400823d0a9a101cb0495190d6e083419c921e80ef01cc07b40758482059419f4003800217441038075069201dc001952280ef04a41c38abb0651000e029853908ae3c3c16384af0cc21d4c31f835100ee08ec0b585d30f4a1c5ca088f0f058e153c2ae8003066e03ec27c8c3a80075044029853908ae078403985890076068c0538003038e4e440a586dd175901de05a897b0e2e174c3d2407580021744049405d8fbe0c82024c073093e1c0c03c85ca808b4c1c2da403f8ba200fc12d85dd1e0207d418182f704ee083c3ac8301105e26c42098f0d0e5e0a1a01fc03f2a5e120412d87590e9a0dcc2ee880d1e0a0bdc13b830108263be476988af1e1900fe55b803f008a17747b680f901223cf2022c5d7008a096c7988f391e5a0254794404581220b2201fcab71ec6) (q (ReplayFast.packedGroup 6 0xcec16a8a84809b1624449881301b501062c480a5010a01345748893049201040dd94c90e22001a020c0791b8100ae00080450052152429f8017056600fc09a950b062252149f182170b121774010800f17be196488e87490eaa2034030802b014a02145748893049208dc6598dd88057000403085890bba003c0228217290a0acc32c87490eaa20349f1911d08ea520c5ef80290a9226dca858053004201042db802a80c300042c485dd001e011410b9485056619643a48755101a4f8c88e847529062f7c01485490a7e005c01f81352a160c444db805300420184235808d008202c4015408d88d6029457483a5010a224c124807980c6306a030c0010b1217740078045042e521415986590e921d544068bdf0052152429f8017007e04d4a85831108ea008403080a515d201e4042c2d304b101e62598893049203346e04061800216242ee800f008a085ca4282b30cb21d243aa880d27c6447423a948317be00a42a4853f136e542c0298021008200ac05885fd0166163c73440418b12224c06d402b800201cc00b82b3007e04d4188840529c20104015811302360bd40324045800201cc2c485dd0ba200840078135056601e4189808d004e20c432e80450ab615442af83350f5e0ce419780dd04b201840948085017202dc06487df01be12cc2fe806d07863eda05ccab720f2159c82682251f65021604680b9156e021205cc00100e601142a88079065e037419c87af066a156c04682b3026a16242ee85d1004e1974007846b08ca411405bc4b517da0d940068001001e01f4a608239156e10540bb406186b601942db806108d62adc058406184ee039c03081851aca35746a88d7101721ddc05b90e11036437a073cc31183e30a461b855503120f1c1724065981a018c0328c0881bb000403c8045065e1ebc2af85510ab604d42c485dd0ba2023401382ff0042003c15988931026036c052884b263e05a406e800d00fa045412482950059036e0a780e319aa018c608408b81b64112022c001011a0acc09a85890bba1744013865d106201e40108017001e2adc022808b022e42143ef8121024e0ac41288813075a1cf419d90010aba039c0328034824f10141998813187a01846c141218b12048420283331026001c388908282430944409873d1965045e00080210ba2177403c808d026a009c41882b30cba2adc0078017008a022c17f803f2c524004a1e8001004217442ee8079011a04d401388310566197455b800f002e011404582ff007e58a480081eb210a039e018802109661f7c19390168117032472c8721066204242fe92551cae20fc758404580022adc159865d10620bfc259803f082a1cf4b14889301ce355c04584590089039e2c48ab7082a1cf4409883101ce094484240e7800201cc2c48ab7082a1cf4409889305fe00fcb1485f310620accad4833301ce0a841428b65022e048459d803b072618ca073c0010e7a224c55b858924a20aac00c8223022e039c2798ae9024341e40a78cad0279039e073835c822f04a4a1085b681cf12cc4aa8a5306d61b4a046c00100f20bfc2ee8021096600fc00b8135056611f494c8481240a1ed424a849700ea1aa450482670e16046446485f30032020407386cd0666088c0cc8893024a158c09484f306ba25544a88a53122a1b4c046819080f3000401f8017001e04d415983110f361d143a88797022e11f4240960b00f21a8208bc0010b1217740078017026a0acc952803f06221d1440687970ea21e6c2e88021004e2adc3198f03019206d439087df09ba0e3c75a86651d5d040e265937681bf411482580db877e4142066c56900da06ea064d05320c259ec84540b388d617f4741408b8ad200b4036822f20350116084836b00660f4a010c5dd0002003c55b80210c2600a42eb948529da14a4253907b20e6159c80c90872112413c03886b11036134420c80448043000455b8021007e005c0078135056617442eb808b1412099c07480270032020418892052532120410489d502a21ed407384a7092a125c2f9870b29664c9c40c81990ac60494279812920e641ec2b38593129a254449689150b72023426591ca8117000455b803f05664204240807505fe1d143a887972c16266403cc2010c7501d6188920503c5008600781350042000433085d10bae17748f9919523fa009c8fd8717057a206c26891ed042e00a44db863f0a5205440f68d9c804f0004159948504ce02045eb865b0eaa1ae49994021801e3fac000803f002e003c159807500423c1c9304021800201e403a8ab7007e005c0078135056642247839019209e0c44ad4803308d6499420283331f6a40fc01380a502760e7401084f3210e14ac06e407580ea01e62e8800f20f501d62c4800f0bba01e4235926500ea1d143cb87991ef63c7c179825080f32adc007904e80eb00042359265095e005c159803f026a0c442ee8589001e422480c8fb5020201d439e813f043e0b4c8018279101a0ef40f9818f0446569a03ac0012032009c81f80750276099c010908680eb0abc15696290491016e20482050861012623294e6804f1f8c3ef903e802f0004027816300f900560598d4b00c23072007c00100e604d425c91990092058c2e8800f00f208f41bc805b002e48a422c82b3007e53b42eb85450a9e11ec0798075004e0bfc202832b2c46) (ReplayFast.packedGroup 6 0x21e41c88431d2900e6000807f04ce01e400684970e1628e400085a9275600ae00c8a08803b00040398277000e096c13380e900ca1bbc03c857b0cc20034082825114724cec042816502e609ec90287b9005616a42d08313003a00e46fa8e531cc6358c7148769010d00e618980391092191c7228d8d1c16021e3d383c903a2269c467825c8073391c7508cff030e0d846239391065a0eda00ec087108a211c6f68e091b16390c0e8836300720072043c08710861d943d38e25052e37c448089a6810f37cc6618e271ac20f241b781d10072279a042d511000101fe04c8079800201e40b389c700fd020e00680070f4901fe03c8001000e42741c24079801a001c2ef400f801e000203ac00104ce03a446480bd0491016e000827704b60be413182ca805700043e5827704b643dc414864f00cd008e0b289d4801b1764006401780021d84594864921ed003600383490002001c015800d00ea11e43d8801714e2194413b825b00aa4984325944f0a6e02fc01181bf00f2001c9c881e50002001c9c8808f25aa005c328827704b64984325805313f232a42a4805b03ee01fc06989b702ca423c902833a80ff4b544ee82710e8e4f1a02dc14f00b60b8c10d407980020034003808f005601d4538961d25c6582203ac007001a0004021c6bf0255008e0008007001a1afc015909d025500362e9800719d2001c1a4800104ee001c12d802b002e00ec13380650086022413287b106860854006815102ca48141a280010996106c2b3826704ee001c12d80710d5e0da49c1816d272214a440c84072bde1c34431864907361ff41d884e901e5003600080070056005c13b825b04ca0854265841b0ace099c03280891042020c028926100ea07349c8834500e21abc49888cd001a080490280b51752127c1d7400d8002020c0068019000e005c13b825b055229e41118023016901d6003801704ee096c13282150996106c13e894c8047063c1d793fd092a0cf428d811f027e008a032c00105fa0c240b18a2c8087000401d802b000e005c13b825b04ca04aa01dc001000e0e8a015c5d300e60004003802b058e00cc20c80170086075413b825b19d20d241a58d6b0686023c235835124ca027419b8215014a0d149a28911253610b405a84f30076019457489d705950196000823b04ee001c12d8383011e098c12f80650cb244743aa961d06a6024c00081630151019609b8000808700ac02185d30002001c35f827704b6005c163806502c60594b148ce906920d0c03d8023122e065c923839480cb0b1c0ea800108321afc67483a3068601ec1338567122226f41a281030429010e015800700860b1c88b80b5123222e41cf83448087001c6b5402b800e00ac032806b008635ac00384650429010e021800080d70004a42802a808701fc000806104ce001c00b827704b6019c204806b055e0004003808f065650145048043017604ac00383491ad602d419b838d01f60f641a2406b8002099ca5d40678002423c5164065800200ac003801704ee096c0f4406180020c1c5d480952b8d00ae000800700560e8a01fc007070900ae0008007002e09dc12d8385004f000425e8471062e14dc29f80cb086900861c28000802f0004103809d033a073a007c207013a073a003c5dd000200ac01f8017001e04d4159800700ca175c2e8802108fa41dc77d8311240a009c20281191269009e18892050f6a101439e95cb04a1008655b81350bae1744013802b00420184000802b00ca175c83b85d1026a009c4188007007e003c159821700520a2432c8547080a1d243aa880d04a101960158021026a0192020c04120ed0196240847b08ea17442eb802700c341dc83880418082013683a967b20ad010602691c4800f0004039802b004200fc00b800f026a0acc02084810ba2175c2ad855d09ba009c409907700d6018407c83110662001c3908711074d018e826904b0116414a026d1d7077e4772020c001001e175c409802b007e005c09a82b3009a018490280412896152408c802900e9018617f87970f32021c7bb4041800201340208135002e008401585d70ba2003c4098ab7007e0acc18892050f6a01845428ef507ae1e243c3882f0676158c29e93e3054241dc8098ffd045a0052030c02b0bae41dc02085f30042175c015800f10262adc03087e1207101860008135007e005c15983110042175c01580db014a2ba429f80292026415c824803308be0a4c81c404d8002010409a8017004200ac2eb85d1001e204c55b803f0566009c83b841510624b3c09b804d20721f8406d80a5167618cc3a883112c522ba42a88067000e1c448fb404d8abe3bec9909629029e038c27f88db00c1010609a80170056175c2e8800f102601340139077008220c4a25855f04a101863f091be809b000401f82b3008b054c99a40418056175c8388001026a003c00b803f004200ac2eb85d1156e010401382b3009a011400080a30cb21a042a892b5288d0136000802b0bae04d42e8800f102641dc013883105660134a0b8547005219740bb404d841a0ce41988250808b3becb1440419026053c07180db00ca06b402081330bfa3c0cb144041999a018c607402b80021744010803f002e003c09a82b30bba0114a85802908ea26dc9f19485062214fc2a48547298e00ac23e920507d6010402684050e7a)))) (q (q (ReplayFast.packedGroup 6 0x1c1a3800f06860d24001834b068a1abc002802104ce0854265841b179e09dc12d803d020203fc00f80230f4a029c674855d1319008e000806109d62ea200fc0590001005e001834b068a1abc0078343000e0d1c1a48157000a0854265856f083601bc00b8529003e008c19b8a99004e55d49c8814519d202249c1402788362294453892109220bac253937d1ad5008e265800712ca0d1a00bc001068a001401082670692085400783430996000c1a58007068e09dc12d802708b2005c19b8ba7114a2484a37863f14120204076870c802f01cc13b825b000e0d1c001834b000a003c0108345004e11fc6b583430692008c0ab8215179e00ac25d8a590bb21e940f78017093e1ae40be8145076900ae001834b0d5e0d241a184cb000e0d1c2b7841b00de33a40448039025e0da405388b1129a08649c887a5073e165c19e8407034e02d2013c3430692008c10a84cb008e106c2b180271ad611940158337007a4b244c6843b092e177c42a846c805700043578bcf005e03eca9683d90112031c05a402786860d24011806f0a22095405a810f0062063c19b8ba701364d22011c4f30a3a228419b400f8b9a003a00bc35727220fbc3f0822f025a042c47c400f800200140108bcf04ee096c00782b50f49003e00080050042000c1a5808919d2099c1a48007068e2f3c13b825b03a61f7c4aa8a53001e35ac39083450d5e0e0436880b504461782007cce90692000c1a58007068e074c4ab895514a61f7c00282150042003c1638089008e106c13b825b00ea0004001834b000e0d1c5e7827704b6036405a8031068a01bc357818f045a21bc369809b0be6038419b400f800233a41a480030696001c1a38bcf04ee096c22f8345001e1e940e98951022224549c8807b2486036405a400f80022f3c13b825b05690036000855d061d00160008003290a0e8a001c001011e0d44010809d00061e9400285d90002014c047800c800b0d140008277000a0d0c00187a5011e00841a48007068e2f3c1a8825b001e4e44b0e85f3002e02d40188023062e14dc18c402380021ac467484d1058e075420c916f2aba2444294805f085d005e000961d0be608f4400827719d22f3c047835104b6068407882e9058e0754019916f25ed003e04783510d620014674834309a20d24003834700de2f3c0aa9575016a22ac13f83bb058d001600185d90f49000e0478021000e0d1c0028001011e00840298351013a4d5c6b580030b9a33a2006d35719d2000c6b540058692023c1a88343000a0f7425e934b066d001e003800f011e00840158001000e003c00680270f49003e003800f058e00cc00b8d6b08d600343d2802327220d2c2fe82930689009e00781670009003e0118277000e096c007806b004e00fc01b897f0c3a00ec5e7800109760f3435d80c70a8a035201bc007006e0d2201fc4bb0a3a4eda01bc007066e005c003802f01f635ac1a58215016a0d14023846507b1009e000806b000e010a007c00d000e09dc12d8023004e023c00785df00e6000425e81670b020f0418680f70f9e185c0e04027800e0d2c0008007001a0d2404f85df02ce0204133835080470004013802304ce001c0478017001a09dc12d87a5179e35ac10a834906960d1402384650e421abc01b82c7006601ec8c1891b044621fc01f833701f601a40f582b3010257fc153403f8002001c011808f069600dc0d480171ad60b1c2fe83450d5e00343d2807b1232294c1e78ce9028615ec39080c5016a09dc12d8267179e019456a9629032d00de0008007001a1e9400b8d6b0046023c1a58721004e08542328047068a0d2401b80b5006203141ec808901f6048c19b40378002001c5e78239004609dc12d826700ca00dc028808102ca423cb1492bc807333a40448bda806f00045048022804f0004a428023800200dc0b381510046001c007800d04ee096c3d2835107460d0c40d84d1068a01c43588027058e106401c801d03bd00e667481d5030100de00089b7004500ae4db80008047001c010401d8002153c13940178002005c01f800127c601cc000847904ee001c12d8079032629c4328805300b609d43da8017001e015401b83a280334f8c00040178002427c000807904ce03a4006857b00fe005c00e870d04ee096c00c80850c9e423c01184050056140a011c00104ce03a413b825b00ca01e42bd80190046021200cc00104ce003403c857b00fe005c00e870b0d761c34324864f01d2001c047827704b656e428b8039008a019c404893f0a0600641354067800216ac35d8277000e096c13380e900ca023c0068b29101e02ac079834d223e15141f54045a1921e0431d869114f100e6a3886250d2228cc154401d947208c40424017800201fc13b825b04ce03a403280790af60034041801d002e125c38590f71472193c3468693010a059402240178106007403c83cd0d76000413380e900f209dc12d85470f5a256400b401d800201fc13380e900f2003413b825b003a00e41e686bb19c21c34327808b07aa0d4c202806681170004133800d00fe007403c8039079a1aec670870d0c9e1ae42bd83e904ee001c12d80e900ca023c0428165211e56a420293910a2e16b4094808b010e043416380c1049207ec0a0408b8002193c13380e904ee096c2a2941b12b21e3400b408785ba021c74b883d1d25) (q (ReplayFast.packedGroup 6 0x137c32d81690aca31d422c80e30212106400d806d044a12bc0178fb11f46093c7db401b80ce41fc00d813c8013005c026800900ba0942042c0a10071000e00180ea8003000c06b80008107085c000407780ee0002040c003030501fe001814880e701cc0f7407d80e60bc203dc003053901e60019522805300a4000407580062572038c00311f901be0018a1480db000c540406b82be0002033c003206101962f7800080c7000c91d800080c351ec000405f80e6041a02ec003145d016e001926280b3000c8d74055800640b2029c003204101460019026809f000c7e0404d80061042024c003048d011600191848087000c10540418102000201fc07d000100f692880008077000c81440398006402201bc003205d00be0018fa4805b000c811402b80062052013c0031fb50086001902a803f014c000401ba11641842a5901c802f000402881d924a1004e0019027203e04ec7ed400b80e6000413d801b0101002600187f4800f000c1224005800603f47ed4003800617440008003000a5214133802d004e002424b9298800b000c003800b000a12e40098fcd20fa40548cc94ed156e175c358907920b2412c837838908361334257831a8027174400140058016001400185d120f5002e0028003000e002c009802320b9004e0058017000648a4268800708ea177455b85d71f8e403c8308fe1208a415c037856f0d62206c0ab84190025005e00180070046417a005c0010b5e001400180070016421c7e984b9245215bc8cc8ab70bae153c80d8fed08b21574841905120ea0ee49328033095e3edc00b86ab035e23dc03b823b03f1005e01984cb08362d6410c8911068210bc94d90410be6080c802400b8996106c0028003000e002c00b84a7096e12e48398fd10ada01bc2ee8feb211240640ab881b2805005e94c800280170004265841b087e16bc00182b3000e19740058fcf00de15bc2ee8ab70bae24d480b8fe9210a057483886b102ae206c009c4af02d9002e0028003000e002c25384b70972051c839400b80061774039800100060acc21f865d001616bc00382f11faa15bc55b85d7203a05740099076801701cc32085af106a206c38b82f11d6d001600b8003000a002c00f81b900062adc003802300160dac00f85d70a0200ac02680070006008c55b800b00421f7c2ee80c88057001c82890451f8a4134824841b099a0c72010c003156e001400b800b003e175c28085d1209641f40369078803f001c0018023156e00142e885dd2a5e41bc7e68fe7209641f482c85010ada00842668b21005d002e0008267003e1744100800a803f000400380230055005e003800300462adc00285d1002e412c80a8021003d00ae06180268047000418a80288043117c2e89058802f17447ff400980120002005c001000e005a002c0010006001c2d7800500a626dc11380f5005100160008003000e002c01180050bba54bc94c8021092e0026133870a800b132c20d802b0006002c23e85dd2a5e002422f8fdf000a4122004c001000616bc005847d2a5e14042ee84cb083600ac2b7806f04ee0b240048fe51df6412483b901302ae1abc00f952b02da3ff481c881b0472232483a40098006002c2ee84cb083600ac23e80091fbe001682980052019002600185af001611f4a9785010bba132c20d802b0ade00cc590802f1fde3f647cf87df003e00249bb85351fae3f744a684f30456025a017c033083601bc01783f3248617cc01b86af0012102c8218fb90442401a01bc001203a3fc4053860b06d500be488891726ee491c0ee402b8006002c23e85af000e3eec7e38fc50836132c01984b108be54bc7e5856724ca3e747df80710d5e007c9bb83691f7a24447e182012bd20fca011c001000616bc01682670bba531a005c5af004e00ac40c800b005a092c011402d8002001c07792508017001c7e38fd300163f3a015c0030b5e009c0038ab700563f1c7e98fcf2cf63f12015c001000616bc55b85d70a020acc013865d0d7e001c2b780370046092c9288081009e05c4472951907be0abc93581b1047200b40a584c902b20a0a011c56f00de000c55b85d70a0216bc01380370d5a1344011905b208a1064a4c91168047000c2d78027156e175c280856f006e00bc011802a806f420c82f901b20a2106c2659377026100ae26886ad0ade01bc0018ab70a02001c20d802b11fe41341b390710cf22444019967126d61b241f940319fd23fb40728fde805f000400185af004e008c0a88081049600bc0ab83fa805f001c7e38fd31f9e1ab4015c70f0091009e00082b3000e099c5048081009e1a22011c003156e20d42d78003000e018c2eb80210046010488b83bf122e3f4c1c88fec804741e47f49083210a3f3c83886790d5a13440ab84b32cd60dfa010cfc71fc2415c82f8157025e12cc35684d1236e25341bf9060803f0004116818f000e4e34612824b03d6005e92882af0102013c472400f89660172002c6af014d000e0028215001e0d0c2658007068e15bc023841b00060d2c1a483450d5e005c16381a90066117c0568b592a5654b405a891127220cdc16d807b085e08e40f340178002000c1a583450d5e00140108349042a003c1a184cb000e0d1c023841b00de2f3c13b825b002e007c19b802f174e026ca9688a510d202240c780b50aba031a00fc001002e) (ReplayFast.packedGroup 4 0x4401282d10396266c01a4005807e11ac010400380ce00acab3803f084a021c409839900060494adc800504ad000e04383a907620b9c00d800307c60f9a001c18b1082000c6e1401b985230dc41f8c328027002c015847500c5002e026802f005600fc212804f006e004c00d84b90d660dcc2ee800b08da153c2ae8c75023a4eea00dc013009a014401f802d009e00ec2b384cb095e106402a807f00922442009c04d00a200fc016804f0076159c26584af08be00bc019802b0bba4664033806f00aa009c1ce84f300720dfc094801b002653bc0404039807e10640424037809a014401f802d009e00ec2b384cb095e117c0158419006e00e42ee91990902019c037804100aa206c3568b9b02da2f6c013817b2bc900e601b804d00a2013c01d8567007e12bc0168021057e00e2024d377007100be024802e809f1744015404980920144026c5d70055010685494c70081012601f804908be00b2024c02b0ba200ec01f80330ace00fc27c8589015e00141c5403f80a62adc015403d88ee018200dc051025e013a00bc5d10016175c026805f0dbe1b6c15192c3252e2044991807729da137c3bc803f007a31d42ae850927f2511c72c80e30bb60082004c0490ba2002c2eb8ab700f601c40d8801700b600243eb805f0db60a8c94b807729da))) (q (ReplayFast.packedGroup 3 0x17747f28fef0ace1ca40074005897210042ee866100d61acc25c85d11fce00047f084cb08be000c7f782fb00e61cbc31f8377277600143008fd7047e002400b40019fb200047f48007019e3faa005cfe900163f62002c0052791000601e80008017152c0014007a6d2000a002c1f50007000c0058019049600ac01f84250052020c23a801300c20dcc2ee870500861054033800700ea00342a38015282e1f5c80080590a660112001c00b0056033c001800b003e00ac02580008007002c00f802b00ca006401f842504b6004c2eb8029010611d402b86530e0a17742a48067003a151c01181db000a021c00188130732) (q (ReplayFast.packedGroup 2 0x1d5c7f74007800a3fb42e88fe700023f84265804708be00cc20c8003156e12c401887150d5a55447eb85d71fca159c2408b8b153605841b688791222247c7ee935d085e4b94a7f94810be63e7c296863f05b61a9470c81eb08aa01a2002cfd9000a3fac0038fe9000603442e88fe700023f8426584192a5e) (ReplayFast.packedGroup 1 0x601e40488ab71fbe001c7f580051fda00047f0845f0ba2000c00584b91fda3f9c24085dd00fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38054 : (runProg 6 (evenMask 217) (s38054,get4 s38054 0) p38054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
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
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38054 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,(R (R Z6955 u6 6) u70 70),(R u1 Z5 1)⟩,⟨Z1028,(R Z4106 u120 120),Z1028,Z1028⟩,⟨Z1636,Z4726,Z1636,Z1636⟩,⟨Z2557,Z5557,Z2557,Z2557⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3382,(R (R Z7031 u6 6) u70 70),(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1207 8),Z4258,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z1861 108),Z5097,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2663,Z5776,Z2663,Z2663⟩⟩,⟨⟨(R u108 Z607 108),Z3604,(R Z7296 u80 80),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),Z4412,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2140 u44 44),Z5191,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2832,(R (R Z6086 u6 6) u70 70),Z2832,Z2832⟩⟩,⟨⟨Z783,Z3813,(R Z7570 u85 85),Z783⟩,⟨Z1519,Z4560,Z1519,Z1519⟩,⟨(R u101 Z2317 101),Z5405,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z6886 u6 6) u70 70) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3239,(R (R Z6972 u6 6) u70 70),(R u65 Z29 65)⟩,⟨Z1068,Z4140,Z1068,Z1068⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4985,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2579,(R Z5648 u120 120),Z2579,Z2579⟩⟩,⟨⟨Z429,Z3441,(R Z7072 u80 80),Z429⟩,⟨Z1229,Z4296,Z1229,Z1229⟩,⟨(R u101 Z1902 101),Z5116,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2694 u120 120),Z5814,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z666,Z3645,Z7371,Z666⟩,⟨(R u27 Z1401 27),Z4450,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2160,Z5271,Z2160,Z2160⟩,⟨Z2870,Z6248,Z2870,Z2870⟩⟩,⟨⟨Z898,Z3840,Z7646,Z898⟩,⟨Z1538,Z4588,Z1538,Z1538⟩,⟨(R u112 Z2366 112),Z5442,(R u112 Z2366 112),(R u112 Z2366 112)⟩,⟨(R Z3073 u44 44),(R (R Z6903 u6 6) u70 70),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3273,(R (R Z6990 u6 6) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4178,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1770,(R Z5051 u120 120),Z1770,Z1770⟩,⟨Z2600,Z5700,Z2600,Z2600⟩⟩,⟨⟨Z481,Z3512,Z7124,Z481⟩,⟨Z1307,Z4328,Z1307,Z1307⟩,⟨(R Z1957 u70 70),(R Z5144 u120 120),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2754,(R Z5871 u120 120),Z2754,Z2754⟩⟩,⟨⟨Z704,Z3713,(R Z7432 u80 80),Z704⟩,⟨Z1455,Z4492,Z1455,Z1455⟩,⟨(R u108 Z2252 108),Z5318,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2924 57),Z6362,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z929,Z3877,Z7721,Z929⟩,⟨(R u27 Z1554 27),(R Z4634 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 Z2414 112),Z5471,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨(R u57 Z3118 57),(R (R Z6920 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R u112 Z3309 112),(R (R Z7008 u6 6) u70 70),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1181,Z4218,Z1181,Z1181⟩,⟨Z1824,Z5076,Z1824,Z1824⟩,⟨Z2647,(R Z5749 u120 120),Z2647,Z2647⟩⟩,⟨⟨Z511,Z3569,(R Z7200 u80 80),Z511⟩,⟨Z1353,Z4372,Z1353,Z1353⟩,⟨Z2064,Z5164,Z2064,Z2064⟩,⟨Z2798,(R (R Z6054 u6 6) u70 70),Z2798,Z2798⟩⟩,⟨⟨Z745,Z3755,(R Z7486 u80 80),Z745⟩,⟨Z1503,Z4530,Z1503,Z1503⟩,⟨(R u108 Z2269 108),Z5370,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2945 121),Z6540,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4062,Z7763,(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z4692,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,(R Z5503 u120 120),Z2488,Z2488⟩,⟨Z3173,(R (R (R Z6937 u6 6) u70 70) u80 80),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3203,(R (R (R Z6959 u6 6) u70 70) u85 85),(R u1 Z17 1)⟩,⟨Z1037,Z4114,Z1037,Z1037⟩,⟨Z1650,Z4905,Z1650,Z1650⟩,⟨Z2562,(R Z5581 u120 120),Z2562,Z2562⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3408,(R (R Z7035 u6 6) u70 70),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u8 Z1211 8),Z4266,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1877 37),Z5101,(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z2667,Z5780,Z2667,Z2667⟩⟩,⟨⟨Z637,Z3616,(R Z7303 u80 80),Z637⟩,⟨(R u91 Z1388 91),Z4422,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2144 108),Z5212,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6094 u6 6) u70 70),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z791 8),Z3818,(R Z7576 u85 85),(R u8 Z791 8)⟩,⟨Z1526,Z4572,Z1526,Z1526⟩,⟨Z2329,Z5410,Z2329,Z2329⟩,⟨(R u121 Z2981 121),(R (R Z6890 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3252,(R (R Z6977 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z1099,Z4148,Z1099,Z1099⟩,⟨Z1729,Z5002,Z1729,Z1729⟩,⟨Z2583,Z5661,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z443 65),Z3447,Z7091,(R u65 Z443 65)⟩,⟨(R Z1249 u120 120),Z4304,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z1906 37),Z5124,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2699 u120 120),(R Z5853 u120 120),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z671,Z3663,Z7376,Z671⟩,⟨(R u91 Z1421 91),Z4458,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2170,Z5276,Z2170,Z2170⟩,⟨Z2874,(R (R Z6298 u80 80) u85 85),Z2874,Z2874⟩⟩,⟨⟨Z907,Z3859,Z7651,Z907⟩,⟨Z1542,Z4602,Z1542,Z1542⟩,⟨(R u112 Z2370 112),Z5446,(R u112 Z2370 112),(R u112 Z2370 112)⟩,⟨(R Z3077 u44 44),(R (R Z6907 u6 6) u70 70),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3282,(R (R Z6995 u6 6) u70 70),(R u1 Z99 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4186,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1788,Z5057,Z1788,Z1788⟩,⟨Z2621,Z5707,Z2621,Z2621⟩⟩,⟨⟨Z491,Z3522,Z7141,Z491⟩,⟨Z1327,Z4336,Z1327,Z1327⟩,⟨(R u37 Z1962 37),Z5148,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2771,(R (R Z6031 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3722,(R Z7448 u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1470,Z4502,Z1470,Z1470⟩,⟨(R u112 (R u108 Z2256 108) 112),Z5325,(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨(R u121 Z2932 121),(R Z6442 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z933,Z3882,Z7737,Z933⟩,⟨(R u27 Z1564 27),Z4642,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,(R Z5477 u120 120),Z2427,Z2427⟩,⟨(R u121 Z3138 121),(R (R Z6924 u6 6) u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3321,(R (R Z7013 u6 6) u70 70),(R u4 Z165 4)⟩,⟨Z1193,Z4232,Z1193,Z1193⟩,⟨(R u4 Z1831 4),Z5083,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2651,Z5755,Z2651,Z2651⟩⟩,⟨⟨(R u27 Z531 27),Z3575,Z7238,(R u27 Z531 27)⟩,⟨Z1357,Z4382,Z1357,Z1357⟩,⟨(R u121 Z2096 121),(R Z5179 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2803 u120 120),(R (R Z6062 u6 6) u70 70),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z768,Z3775,Z7512,Z768⟩,⟨Z1507,(R Z4538 u120 120),Z1507,Z1507⟩,⟨(R u37 Z2281 37),Z5377,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2949 57),Z6558,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z985,Z4072,Z7767,Z985⟩,⟨Z1606,Z4700,Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z5507,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3180,(R (R (R Z6942 u6 6) u70 70) u80 80),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3207,(R (R (R Z6963 u6 6) u70 70) u85 85),(R u65 Z21 65)⟩,⟨(R Z1041 u68 68),Z4122,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1656 u80 80),Z4919,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2567,Z5587,Z2567,Z2567⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3415,Z7045,(R u8 (R u4 Z370 4) 8)⟩,⟨(R u8 Z1215 8),Z4274,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1888 37),Z5107,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2677,(R Z5785 u120 120),Z2677,Z2677⟩⟩,⟨⟨Z643,Z3632,Z7335,Z643⟩,⟨(R u91 Z1393 91),Z4430,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2150,Z5220,Z2150,Z2150⟩,⟨Z2861,(R (R Z6100 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨(R u1 Z842 1),Z3824,(R Z7595 u85 85),(R u1 Z842 1)⟩,⟨Z1530,Z4578,Z1530,Z1530⟩,⟨(R Z2350 u48 48),Z5417,(R Z2350 u48 48),(R Z2350 u48 48)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6895 u6 6) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3262,(R (R Z6981 u6 6) u70 70),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1106,Z4156,Z1106,Z1106⟩,⟨Z1736,Z5012,Z1736,Z1736⟩,⟨Z2587,Z5670,Z2587,Z2587⟩⟩,⟨⟨Z462,Z3488,(R Z7096 u85 85),Z462⟩,⟨(R (R Z1253 u72 72) u120 120),Z4312,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1911 37),Z5129,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 Z2716 37),(R Z5859 u120 120),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z677,Z3670,(R Z7402 u80 80),Z677⟩,⟨(R u91 Z1425 91),Z4468,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2193 u44 44),Z5301,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2879,(R Z6326 u80 80),Z2879,Z2879⟩⟩,⟨⟨Z920,Z3863,Z7683,Z920⟩,⟨Z1546,Z4610,Z1546,Z1546⟩,⟨Z2395,Z5453,Z2395,Z2395⟩,⟨(R u108 Z3095 108),(R (R Z6912 u6 6) u70 70),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z3293 112),(R (R Z6999 u6 6) u70 70),(R u65 Z126 65)⟩,⟨Z1158,Z4200,Z1158,Z1158⟩,⟨(R Z1813 u103 103),Z5063,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2630,Z5716,Z2630,Z2630⟩⟩,⟨⟨Z501,Z3538,(R Z7173 u80 80),Z501⟩,⟨Z1344,(R Z4354 u120 120),Z1344,Z1344⟩,⟨(R u37 Z1972 37),(R Z5153 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2777,(R (R (R Z6041 u6 6) u70 70) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z724,Z3745,(R Z7452 u80 80),Z724⟩,⟨(R Z1494 u85 85),Z4510,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u112 (R u108 Z2261 108) 112),Z5342,(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨(R u121 Z2936 121),Z6484,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z941 27),Z3886,Z7744,(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),Z4676,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 (R u108 Z2466 108) 112),Z5485,(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,⟨(R u121 Z3149 121),(R (R Z6929 u6 6) u70 70),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3331,(R (R Z7023 u6 6) u70 70),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1197 u85 85),Z4242,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z1846 108),Z5087,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2655,Z5760,Z2655,Z2655⟩⟩,⟨⟨(R u91 Z550 91),Z3591,Z7253,(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),Z4392,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2112,(R Z5183 u120 120),Z2112,Z2112⟩,⟨Z2811,(R (R Z6069 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨(R Z773 u80 80),Z3783,Z7522,(R Z773 u80 80)⟩,⟨Z1511,Z4546,Z1511,Z1511⟩,⟨(R u37 Z2294 37),Z5381,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2953 57),Z6588,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z1003 4),Z4082,Z7793,(R u4 Z1003 4)⟩,⟨Z1626,(R Z4710 u120 120),Z1626,Z1626⟩,⟨Z2537,(R Z5538 u120 120),Z2537,Z2537⟩,⟨Z3187,(R (R (R Z6946 u6 6) u70 70) u85 85),Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R (R (R Z6968 u6 6) u70 70) u85 85),(R u65 Z25 65)⟩,⟨Z1063,Z4130,Z1063,Z1063⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4960,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,(R Z5613 u120 120),Z2573,Z2573⟩⟩,⟨⟨(R u1 Z408 1),Z3433,Z7056,(R u1 Z408 1)⟩,⟨Z1219,Z4282,Z1219,Z1219⟩,⟨(R u101 Z1893 101),Z5112,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2687,(R Z5807 u120 120),Z2687,Z2687⟩⟩,⟨⟨Z650,Z3639,Z7358,Z650⟩,⟨(R u27 Z1397 27),Z4438,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2156 108),Z5237,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2865,Z6188,Z2865,Z2865⟩⟩,⟨⟨(R Z878 u85 85),Z3830,(R Z7630 u85 85),(R Z878 u85 85)⟩,⟨Z1534,Z4584,Z1534,Z1534⟩,⟨Z2354,Z5429,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6899 u6 6) u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3266,(R (R Z6986 u6 6) u70 70),(R u1 Z45 1)⟩,⟨Z1132,Z4170,Z1132,Z1132⟩,⟨Z1761,Z5023,Z1761,Z1761⟩,⟨Z2591,(R Z5694 u120 120),Z2591,Z2591⟩⟩,⟨⟨Z472,Z3495,Z7109,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1934 101),Z5135,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2738 101),Z5866,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z684,Z3694,(R Z7424 u80 80),Z684⟩,⟨(R u91 Z1429 91),Z4476,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2201 108),(R Z5309 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2915 57),(R Z6342 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z925,Z3873,Z7693,Z925⟩,⟨Z1550,Z4618,Z1550,Z1550⟩,⟨(R Z2406 u48 48),Z5465,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3105,(R (R Z6916 u6 6) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u112 Z3300 112),(R (R Z7004 u6 6) u70 70),(R Z139 u68 68)⟩,⟨Z1169,Z4210,Z1169,Z1169⟩,⟨Z1818,Z5071,Z1818,Z1818⟩,⟨Z2642,Z5741,Z2642,Z2642⟩⟩,⟨⟨Z507,Z3563,(R Z7190 u80 80),Z507⟩,⟨Z1349,Z4362,Z1349,Z1349⟩,⟨(R u8 Z2030 8),Z5159,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2786,(R (R Z6046 u6 6) u70 70),Z2786,Z2786⟩⟩,⟨⟨Z731,Z3750,(R Z7474 u80 80),Z731⟩,⟨(R Z1499 u85 85),Z4518,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2265 108),(R Z5359 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2941 121),Z6528,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4050,Z7755,(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z4684,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 (R u108 Z2473 108) 112),Z5497,(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,⟨Z3161,(R (R (R (R Z6933 u6 6) u70 70) u80 80) u85 85),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3351,(R (R Z7027 u6 6) u70 70),(R u8 Z308 8)⟩,⟨Z1202,Z4250,Z1202,Z1202⟩,⟨(R u108 Z1852 108),Z5091,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2659,Z5766,Z2659,Z2659⟩⟩,⟨⟨Z565,Z3598,Z7266,Z565⟩,⟨(R u91 Z1379 91),Z4404,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2135,(R Z5187 u120 120),Z2135,Z2135⟩,⟨Z2827,(R (R Z6078 u6 6) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z778,Z3792,Z7529,Z778⟩,⟨Z1515,Z4553,Z1515,Z1515⟩,⟨(R u101 Z2310 101),Z5388,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z6700,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z1016,Z4090,Z7839,Z1016⟩,⟨Z1630,(R Z4718 u120 120),Z1630,Z1630⟩,⟨Z2547,Z5548,Z2547,Z2547⟩,⟨Z3194,(R (R Z6950 u6 6) u70 70),Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3200,(R (R Z6956 u6 6) u70 70),(R u1 Z12 1)⟩,⟨Z1030,(R Z4108 u120 120),Z1030,Z1030⟩,⟨Z1641,Z4728,Z1641,Z1641⟩,⟨Z2558,(R Z5573 u120 120),Z2558,Z2558⟩⟩,⟨⟨(R Z352 u103 103),Z3384,(R (R Z7032 u6 6) u70 70),(R Z352 u103 103)⟩,⟨Z1208,Z4260,Z1208,Z1208⟩,⟨(R Z1867 u68 68),(R Z5098 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2664,Z5777,Z2664,Z2664⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3613,(R Z7297 u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1384 91),Z4416,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2141 u44 44),Z5192,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2847,(R (R Z6088 u6 6) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z785 8),Z3814,(R Z7573 u85 85),(R u8 Z785 8)⟩,⟨Z1520,Z4566,Z1520,Z1520⟩,⟨(R u101 Z2320 101),Z5406,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),(R (R Z6887 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3245,(R (R Z6973 u6 6) u70 70),(R u65 Z30 65)⟩,⟨Z1095,Z4142,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4987 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2580,(R Z5649 u120 120),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z434 65),Z3443,(R Z7074 u80 80),(R u65 Z434 65)⟩,⟨Z1232,(R Z4298 u120 120),Z1232,Z1232⟩,⟨(R u101 Z1903 101),Z5117,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2695 u120 120),Z5816,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z668,Z3649,Z7372,Z668⟩,⟨(R u27 Z1402 27),Z4452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2161,(R Z5273 u120 120),Z2161,Z2161⟩,⟨Z2871,Z6254,Z2871,Z2871⟩⟩,⟨⟨Z901,Z3841,Z7648,Z901⟩,⟨Z1539,Z4590,Z1539,Z1539⟩,⟨(R u112 Z2367 112),Z5443,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3074,(R (R (R Z6904 u6 6) u70 70) u85 85),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z88,Z3275,(R (R Z6991 u6 6) u70 70),Z88⟩,⟨(R Z1143 u85 85),Z4180,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1773,(R Z5052 u120 120),Z1773,Z1773⟩,⟨Z2606,(R Z5702 u120 120),Z2606,Z2606⟩⟩,⟨⟨Z482,Z3517,Z7133,Z482⟩,⟨Z1318,Z4330,Z1318,Z1318⟩,⟨(R u37 Z1959 37),Z5145,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2764,Z5872,Z2764,Z2764⟩⟩,⟨⟨Z707,Z3715,(R Z7434 u80 80),Z707⟩,⟨Z1456,Z4496,Z1456,Z1456⟩,⟨(R u108 Z2253 108),Z5322,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2929 57),Z6364,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z930,Z3879,Z7733,Z930⟩,⟨(R u27 Z1558 27),(R Z4636 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u112 Z2415 112),Z5472,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨(R u121 Z3132 121),(R (R Z6921 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z3312 u120 120),(R (R Z7010 u6 6) u70 70),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1182,Z4220,Z1182,Z1182⟩,⟨(R u4 Z1825 4),Z5077,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z5750,Z2648,Z2648⟩⟩,⟨⟨(R u27 Z518 27),Z3570,Z7205,(R u27 Z518 27)⟩,⟨Z1354,Z4376,Z1354,Z1354⟩,⟨(R u57 Z2067 57),(R Z5168 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2800 u120 120),(R (R Z6056 u6 6) u70 70),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z761,Z3756,Z7502,Z761⟩,⟨Z1504,Z4532,Z1504,Z1504⟩,⟨(R u108 Z2273 108),Z5371,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z6550,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z979 91),Z4064,Z7764,(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),(R Z4694 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R Z5504 u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3174,(R (R (R Z6938 u6 6) u70 70) u80 80),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3204,(R (R (R Z6960 u6 6) u70 70) u85 85),(R u1 Z18 1)⟩,⟨(R Z1038 u68 68),Z4116,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1653 u80 80),Z4906,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2563,(R Z5582 u120 120),Z2563,Z2563⟩⟩,⟨⟨(R u8 Z361 8),Z3410,(R (R Z7036 u6 6) u70 70),(R u8 Z361 8)⟩,⟨Z1212,Z4268,Z1212,Z1212⟩,⟨(R u37 Z1882 37),Z5103,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2670,Z5782,Z2670,Z2670⟩⟩,⟨⟨Z639,Z3617,Z7309,Z639⟩,⟨(R u91 Z1389 91),Z4424,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2145 108),Z5213,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6096 u6 6) u70 70),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3820,(R Z7578 u85 85),(R u8 Z794 8)⟩,⟨Z1527,(R Z4573 u120 120),Z1527,Z1527⟩,⟨Z2335,(R Z5412 u120 120),Z2335,Z2335⟩,⟨(R u121 Z2982 121),(R (R Z6891 u6 6) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3258,(R (R Z6978 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z1100,Z4150,Z1100,Z1100⟩,⟨Z1733,Z5006,Z1733,Z1733⟩,⟨Z2584,Z5664,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z450 65),Z3449,Z7092,(R u65 Z450 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4306,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1907 37),Z5125,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2700,Z5854,Z2700,Z2700⟩⟩,⟨⟨Z672,Z3665,Z7394,Z672⟩,⟨(R u91 Z1422 91),Z4460,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2181,(R Z5281 u120 120),Z2181,Z2181⟩,⟨Z2875,(R Z6304 u80 80),Z2875,Z2875⟩⟩,⟨⟨Z908,Z3860,Z7662,Z908⟩,⟨Z1543,Z4604,Z1543,Z1543⟩,⟨(R u112 Z2371 112),(R Z5450 u120 120),(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨(R u108 Z3090 108),(R (R Z6908 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3288 u48 48),(R (R Z6996 u6 6) u70 70),(R u1 Z100 1)⟩,⟨Z1148,Z4188,Z1148,Z1148⟩,⟨Z1801,Z5059,Z1801,Z1801⟩,⟨Z2623,(R Z5713 u120 120),Z2623,Z2623⟩⟩,⟨⟨Z495,Z3524,Z7159,Z495⟩,⟨Z1329,Z4346,Z1329,Z1329⟩,⟨(R u37 Z1969 37),Z5149,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2774,(R (R Z6032 u6 6) u70 70),Z2774,Z2774⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z3724,(R Z7449 u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1473,Z4504,Z1473,Z1473⟩,⟨(R u108 Z2257 108),Z5326,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2933 121),(R Z6444 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z934,Z3883,Z7738,Z934⟩,⟨(R u27 Z1565 27),Z4644,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2434 u103 103),Z5478,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3142 121),(R (R Z6926 u6 6) u70 70),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z194,Z3323,(R (R Z7014 u6 6) u70 70),Z194⟩,⟨Z1194,Z4236,Z1194,Z1194⟩,⟨(R u4 Z1834 4),(R Z5084 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2652,(R Z5757 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z541 91),Z3578,Z7248,(R u91 Z541 91)⟩,⟨Z1358,Z4384,Z1358,Z1358⟩,⟨(R u121 Z2100 121),Z5180,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2804,(R (R Z6064 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z770,Z3776,Z7513,Z770⟩,⟨Z1508,(R Z4540 u120 120),Z1508,Z1508⟩,⟨(R u37 Z2284 37),(R Z5378 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2950 57),Z6564,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z989,Z4076,Z7773,Z989⟩,⟨Z1620,Z4704,Z1620,Z1620⟩,⟨(R u121 Z2525 121),Z5508,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3181,(R (R (R Z6943 u6 6) u70 70) u80 80),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3208,(R (R (R Z6965 u6 6) u70 70) u85 85),(R u65 Z22 65)⟩,⟨Z1044,Z4124,Z1044,Z1044⟩,⟨(R Z1657 u80 80),Z4939,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2568,(R Z5594 u120 120),Z2568,Z2568⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3417,Z7049,(R u8 (R u4 Z371 4) 8)⟩,⟨Z1216,Z4276,Z1216,Z1216⟩,⟨(R u101 Z1890 101),Z5109,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2681,Z5786,Z2681,Z2681⟩⟩,⟨⟨Z645,Z3633,Z7341,Z645⟩,⟨Z1394,Z4432,Z1394,Z1394⟩,⟨Z2152,Z5221,Z2152,Z2152⟩,⟨Z2862,(R Z6112 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z849 1),Z3825,(R Z7597 u85 85),(R u1 Z849 1)⟩,⟨Z1531,Z4580,Z1531,Z1531⟩,⟨(R Z2351 u48 48),Z5422,(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6896 u6 6) u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3263,(R (R Z6982 u6 6) u70 70),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1108,Z4158,Z1108,Z1108⟩,⟨Z1737,Z5018,Z1737,Z1737⟩,⟨Z2588,Z5671,Z2588,Z2588⟩⟩,⟨⟨Z463,Z3489,(R Z7097 u85 85),Z463⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4314,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1913 37),Z5132,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2729 101),(R Z5863 u120 120),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z678,Z3689,(R Z7406 u80 80),Z678⟩,⟨(R u91 Z1426 91),Z4470,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2194 u44 44),Z5305,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2881,(R Z6330 u80 80),Z2881,Z2881⟩⟩,⟨⟨Z922,Z3864,Z7685,Z922⟩,⟨Z1547,Z4612,Z1547,Z1547⟩,⟨Z2401,Z5462,Z2401,Z2401⟩,⟨Z3096,(R (R Z6913 u6 6) u70 70),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3294,(R (R Z7000 u6 6) u70 70),(R u65 Z127 65)⟩,⟨Z1161,Z4202,Z1161,Z1161⟩,⟨(R Z1814 u103 103),Z5067,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2632,Z5723,Z2632,Z2632⟩⟩,⟨⟨Z502,Z3539,Z7178,Z502⟩,⟨Z1345,(R Z4356 u120 120),Z1345,Z1345⟩,⟨(R u37 Z1973 37),Z5154,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2778,(R (R (R Z6042 u6 6) u70 70) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z726,Z3746,(R Z7455 u80 80),Z726⟩,⟨(R Z1495 u85 85),Z4512,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R Z5348 u120 120),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨(R u121 Z2938 121),Z6488,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z945 27),Z3890,Z7745,(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),(R Z4678 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 (R u108 Z2467 108) 112),Z5486,(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,⟨(R u121 Z3150 121),(R (R Z6930 u6 6) u70 70),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3337,(R (R Z7024 u6 6) u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),Z4244,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1847,Z5088,Z1847,Z1847⟩,⟨Z2656,Z5762,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z554 91),Z3593,Z7254,(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),Z4398,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2117,Z5184,Z2117,Z2117⟩,⟨Z2813,(R (R Z6070 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨(R Z774 u80 80),Z3784,Z7523,(R Z774 u80 80)⟩,⟨Z1512,Z4548,Z1512,Z1512⟩,⟨(R u37 Z2296 37),Z5385,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2954 57),Z6616,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z1005 4),Z4084,Z7834,(R u4 Z1005 4)⟩,⟨Z1627,(R Z4712 u120 120),Z1627,Z1627⟩,⟨Z2541,Z5539,Z2541,Z2541⟩,⟨Z3188,(R (R Z6947 u6 6) u70 70),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3219,(R (R (R Z6969 u6 6) u70 70) u85 85),(R u65 Z26 65)⟩,⟨Z1065,Z4132,Z1065,Z1065⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4964,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,Z5616,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z411 1),Z3434,Z7060,(R u1 Z411 1)⟩,⟨(R u8 Z1220 8),Z4290,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1898 101),Z5113,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R Z5811 u120 120),Z2688,Z2688⟩⟩,⟨⟨Z656,Z3641,Z7362,Z656⟩,⟨(R u27 Z1398 27),Z4440,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2157 108),(R Z5243 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2866,Z6194,Z2866,Z2866⟩⟩,⟨⟨Z883,Z3833,Z7633,Z883⟩,⟨Z1535,Z4585,Z1535,Z1535⟩,⟨(R Z2355 u48 48),Z5431,(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6900 u6 6) u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3268,(R (R Z6987 u6 6) u70 70),(R u65 Z69 65)⟩,⟨Z1134,Z4172,Z1134,Z1134⟩,⟨Z1762,(R Z5025 u120 120),Z1762,Z1762⟩,⟨Z2592,Z5695,Z2592,Z2592⟩⟩,⟨⟨Z475,Z3496,Z7110,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4322,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1936 101),Z5136,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2740 101),Z5868,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z687,Z3707,(R Z7426 u80 80),Z687⟩,⟨Z1446,Z4478,Z1446,Z1446⟩,⟨(R u108 Z2205 108),Z5311,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2916 57),(R Z6344 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z926,Z3874,Z7695,Z926⟩,⟨Z1551,Z4620,Z1551,Z1551⟩,⟨(R Z2407 u48 48),Z5467,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u57 Z3106 57),(R (R (R Z6917 u6 6) u70 70) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),(R u112 Z3302 112),(R (R Z7005 u6 6) u70 70),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1170,Z4212,Z1170,Z1170⟩,⟨Z1819,Z5072,Z1819,Z1819⟩,⟨Z2644,Z5742,Z2644,Z2644⟩⟩,⟨⟨Z508,Z3564,(R Z7192 u80 80),Z508⟩,⟨Z1350,Z4364,Z1350,Z1350⟩,⟨(R Z2032 u48 48),(R Z5161 u120 120),(R Z2032 u48 48),(R Z2032 u48 48)⟩,⟨Z2788,(R (R Z6048 u6 6) u70 70),Z2788,Z2788⟩⟩,⟨⟨Z733,Z3752,(R Z7477 u80 80),Z733⟩,⟨Z1500,Z4520,Z1500,Z1500⟩,⟨(R u112 (R u108 Z2266 108) 112),Z5361,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨(R u121 Z2942 121),Z6534,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z970 91),Z4052,Z7756,(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z4686,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 Z2475 112),(R Z5499 u120 120),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3168,(R (R (R Z6934 u6 6) u70 70) u80 80),Z3168,Z3168⟩⟩⟩,⟨⟨⟨Z326,Z3352,(R (R Z7028 u6 6) u70 70),Z326⟩,⟨(R u8 Z1204 8),Z4252,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z1855 108),Z5092,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2660,Z5767,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z576 4),Z3599,Z7285,(R u4 Z576 4)⟩,⟨(R u91 Z1380 91),(R Z4406 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2137,(R Z5188 u120 120),Z2137,Z2137⟩,⟨Z2829,(R (R Z6080 u6 6) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u8 Z779 8),Z3799,Z7531,(R u8 Z779 8)⟩,⟨Z1516,Z4554,Z1516,Z1516⟩,⟨(R u101 Z2311 101),Z5389,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z6708,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z1019,Z4098,Z7840,Z1019⟩,⟨Z1631,(R Z4720 u120 120),Z1631,Z1631⟩,⟨Z2551,Z5549,Z2551,Z2551⟩,⟨Z3195,(R (R Z6951 u6 6) u70 70),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3201,(R (R Z6957 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z1033,Z4110,Z1033,Z1033⟩,⟨Z1643,Z4730,Z1643,Z1643⟩,⟨Z2560,Z5574,Z2560,Z2560⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3403,(R (R Z7033 u6 6) u70 70),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u8 Z1209 8),Z4262,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1875 37),Z5099,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2665,Z5778,Z2665,Z2665⟩⟩,⟨⟨Z618,Z3614,(R Z7298 u80 80),Z618⟩,⟨(R u91 Z1385 91),Z4418,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2142,Z5193,Z2142,Z2142⟩,⟨Z2850,(R (R Z6090 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z788 8),Z3816,(R Z7574 u85 85),(R u8 Z788 8)⟩,⟨Z1523,Z4568,Z1523,Z1523⟩,⟨(R u101 Z2322 101),(R Z5408 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R (R Z6974 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z1096,Z4144,Z1096,Z1096⟩,⟨Z1712,Z4990,Z1712,Z1712⟩,⟨Z2581,(R Z5659 u120 120),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z437 65),Z3445,Z7083,(R u65 Z437 65)⟩,⟨Z1238,(R Z4300 u120 120),Z1238,Z1238⟩,⟨(R (R u101 Z1904 101) u103 103),Z5121,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2696 u120 120),(R Z5833 u120 120),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z669,Z3651,Z7374,Z669⟩,⟨(R u27 Z1403 27),(R Z4454 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2162,Z5274,Z2162,Z2162⟩,⟨Z2872,Z6262,Z2872,Z2872⟩⟩,⟨⟨Z904,Z3854,Z7649,Z904⟩,⟨Z1540,Z4592,Z1540,Z1540⟩,⟨(R u112 Z2368 112),Z5444,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨(R Z3075 u44 44),(R (R Z6905 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3277,(R (R Z6992 u6 6) u70 70),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4182,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1774,(R Z5053 u120 120),Z1774,Z1774⟩,⟨Z2616,(R Z5703 u120 120),Z2616,Z2616⟩⟩,⟨⟨Z485,Z3519,Z7134,Z485⟩,⟨Z1324,Z4332,Z1324,Z1324⟩,⟨(R u37 Z1960 37),Z5146,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2766,(R (R Z6029 u6 6) u70 70),Z2766,Z2766⟩⟩,⟨⟨Z716,Z3716,(R Z7444 u80 80),Z716⟩,⟨Z1467,(R Z4498 u120 120),Z1467,Z1467⟩,⟨(R u112 (R u108 Z2254 108) 112),(R Z5323 u120 120),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R u121 Z2930 121),(R Z6410 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z931,Z3880,Z7735,Z931⟩,⟨(R u27 Z1559 27),Z4638,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u112 Z2418 112),Z5473,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨(R u121 Z3136 121),(R (R Z6922 u6 6) u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3317,(R (R Z7011 u6 6) u70 70),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1183,Z4222,Z1183,Z1183⟩,⟨(R u4 Z1828 4),Z5078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5751,Z2649,Z2649⟩⟩,⟨⟨(R u27 Z522 27),Z3572,Z7228,(R u27 Z522 27)⟩,⟨Z1355,Z4378,Z1355,Z1355⟩,⟨(R u57 Z2083 57),Z5170,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2801 u120 120),(R (R Z6058 u6 6) u70 70),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z764,Z3757,Z7509,Z764⟩,⟨Z1505,Z4534,Z1505,Z1505⟩,⟨Z2276,Z5373,Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z6554,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z980 91),Z4068,Z7765,(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),(R Z4696 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),(R Z5505 u120 120),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3178,(R (R (R Z6940 u6 6) u70 70) u80 80),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3205,(R (R (R Z6961 u6 6) u70 70) u85 85),(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),Z4118,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1654,Z4911,Z1654,Z1654⟩,⟨Z2564,Z5584,Z2564,Z2564⟩⟩,⟨⟨(R u8 Z362 8),Z3412,(R Z7038 u80 80),(R u8 Z362 8)⟩,⟨(R u8 Z1213 8),Z4270,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1883 37),Z5105,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2675,(R Z5783 u120 120),Z2675,Z2675⟩⟩,⟨⟨Z640,Z3619,(R Z7320 u85 85),Z640⟩,⟨(R u91 Z1390 91),Z4426,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2147 108),Z5216,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6098 u6 6) u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z800 u48 48),Z3822,(R Z7593 u85 85),(R Z800 u48 48)⟩,⟨Z1528,(R Z4574 u120 120),Z1528,Z1528⟩,⟨Z2346,(R Z5413 u120 120),Z2346,Z2346⟩,⟨Z2998,(R (R Z6892 u6 6) u70 70),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z35,Z3259,(R (R Z6979 u6 6) u70 70),Z35⟩,⟨Z1102,Z4152,Z1102,Z1102⟩,⟨Z1734,(R Z5008 u120 120),Z1734,Z1734⟩,⟨Z2585,(R Z5668 u120 120),Z2585,Z2585⟩⟩,⟨⟨Z455,Z3460,Z7093,Z455⟩,⟨(R (R Z1251 u72 72) u120 120),Z4308,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1908 37),Z5127,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2703 37),(R Z5857 u120 120),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z674,Z3666,(R (R Z7398 u80 80) u85 85),Z674⟩,⟨(R u91 Z1423 91),Z4464,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2188,Z5283,Z2188,Z2188⟩,⟨Z2876,(R Z6310 u80 80),Z2876,Z2876⟩⟩,⟨⟨Z914,Z3861,Z7665,Z914⟩,⟨Z1544,(R Z4606 u120 120),Z1544,Z1544⟩,⟨Z2380,Z5451,Z2380,Z2380⟩,⟨(R u108 Z3092 108),(R (R Z6909 u6 6) u70 70),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3289 u48 48),(R (R Z6997 u6 6) u70 70),(R u1 Z101 1)⟩,⟨Z1151,Z4190,Z1151,Z1151⟩,⟨Z1811,Z5060,Z1811,Z1811⟩,⟨Z2626,Z5714,Z2626,Z2626⟩⟩,⟨⟨Z497,Z3525,Z7167,Z497⟩,⟨Z1330,Z4348,Z1330,Z1330⟩,⟨(R u37 Z1970 37),Z5151,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2775,(R (R Z6034 u6 6) u70 70),Z2775,Z2775⟩⟩,⟨⟨(R Z722 u70 70),Z3742,(R Z7450 u80 80),(R Z722 u70 70)⟩,⟨Z1476,Z4506,Z1476,Z1476⟩,⟨(R u108 Z2259 108),Z5331,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2934 121),Z6454,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z935,Z3884,Z7739,Z935⟩,⟨(R u27 Z1566 27),Z4646,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 (R u108 Z2462 108) 112),Z5479,(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,⟨(R u121 Z3143 121),(R (R Z6927 u6 6) u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3326,(R (R Z7015 u6 6) u70 70),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1195 u85 85),(R Z4238 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u4 Z1837 4),Z5085,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2653,Z5758,Z2653,Z2653⟩⟩,⟨⟨(R u91 Z544 91),Z3579,Z7251,(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z4386,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2102 121),Z5181,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2805 u120 120),(R (R Z6066 u6 6) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z3780,Z7516,(R Z771 u80 80)⟩,⟨Z1509,Z4542,Z1509,Z1509⟩,⟨(R u37 Z2285 37),Z5379,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z6566,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z992 4),Z4078,Z7784,(R u4 Z992 4)⟩,⟨Z1621,Z4706,Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z5529,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3183,(R (R (R Z6944 u6 6) u70 70) u80 80),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R (R (R Z6966 u6 6) u70 70) u85 85),(R u65 Z23 65)⟩,⟨Z1047,Z4126,Z1047,Z1047⟩,⟨(R Z1658 u80 80),(R Z4948 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2570,Z5596,Z2570,Z2570⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3418,Z7051,(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1217 8),Z4278,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1891 101),Z5110,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2682,Z5787,Z2682,Z2682⟩⟩,⟨⟨Z647,Z3635,Z7343,Z647⟩,⟨(R u27 Z1395 27),Z4434,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2154 108),Z5233,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2863,Z6178,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z859 65),Z3828,(R Z7620 u85 85),(R u65 Z859 65)⟩,⟨Z1532,Z4581,Z1532,Z1532⟩,⟨(R Z2352 u48 48),(R Z5427 u120 120),(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6897 u6 6) u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3264,(R (R Z6983 u6 6) u70 70),(R u1 Z43 1)⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,⟨Z1759,Z5019,Z1759,Z1759⟩,⟨Z2589,(R Z5676 u120 120),Z2589,Z2589⟩⟩,⟨⟨Z469,Z3491,(R Z7099 u85 85),Z469⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4316,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1932 101),Z5133,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u101 Z2732 101),(R Z5864 u120 120),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z681,Z3690,(R Z7409 u80 80),Z681⟩,⟨(R u91 Z1427 91),Z4472,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2197 108),(R Z5307 u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2884,(R Z6332 u80 80),Z2884,Z2884⟩⟩,⟨⟨Z923,Z3866,Z7688,Z923⟩,⟨Z1548,Z4614,Z1548,Z1548⟩,⟨(R Z2403 u48 48),Z5463,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u108 Z3098 108),(R (R Z6914 u6 6) u70 70),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u112 Z3296 112),(R (R Z7001 u6 6) u70 70),(R u65 Z129 65)⟩,⟨Z1163,Z4204,Z1163,Z1163⟩,⟨Z1815,(R Z5069 u120 120),Z1815,Z1815⟩,⟨Z2639,Z5724,Z2639,Z2639⟩⟩,⟨⟨Z504,Z3540,Z7180,Z504⟩,⟨Z1346,Z4358,Z1346,Z1346⟩,⟨(R u37 Z1974 37),Z5155,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2779,(R (R (R Z6043 u6 6) u70 70) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z727,Z3747,(R Z7456 u80 80),Z727⟩,⟨Z1496,Z4514,Z1496,Z1496⟩,⟨(R u108 Z2263 108),Z5354,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2939 121),Z6494,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z954 27),Z3891,Z7746,(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),(R Z4680 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 Z2469 112),(R Z5495 u120 120),(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨Z3155,(R (R Z6931 u6 6) u70 70),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3339,(R (R Z7025 u6 6) u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),Z4246,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z1849 108),Z5089,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2657,(R Z5764 u120 120),Z2657,Z2657⟩⟩,⟨⟨(R u91 Z557 91),Z3594,Z7255,(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z4400,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2122,Z5185,Z2122,Z2122⟩,⟨Z2815,(R (R Z6071 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z775 u80 80),Z3786,Z7525,(R Z775 u80 80)⟩,⟨Z1513,Z4550,Z1513,Z1513⟩,⟨(R u101 Z2304 101),(R Z5386 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z6624,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z1008 4),Z4086,Z7837,(R u4 Z1008 4)⟩,⟨Z1628,(R Z4714 u120 120),Z1628,Z1628⟩,⟨Z2544,Z5540,Z2544,Z2544⟩,⟨Z3192,(R (R Z6948 u6 6) u70 70),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3233,(R (R (R Z6970 u6 6) u70 70) u85 85),(R u65 Z27 65)⟩,⟨Z1066,Z4134,Z1066,Z1066⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4965,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2577,(R Z5621 u120 120),Z2577,Z2577⟩⟩,⟨⟨(R u1 Z415 1),Z3436,(R (R Z7069 u80 80) u85 85),(R u1 Z415 1)⟩,⟨(R u8 Z1221 8),Z4292,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1899 101),Z5114,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2689,(R Z5812 u120 120),Z2689,Z2689⟩⟩,⟨⟨Z660,Z3642,Z7365,Z660⟩,⟨(R u27 Z1399 27),Z4446,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2158 108),Z5257,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2867,Z6196,Z2867,Z2867⟩⟩,⟨⟨Z894,Z3835,Z7643,Z894⟩,⟨Z1536,Z4586,Z1536,Z1536⟩,⟨(R u112 Z2356 112),Z5432,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6901 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3269,(R (R Z6988 u6 6) u70 70),(R u65 Z70 65)⟩,⟨Z1136,(R Z4174 u120 120),Z1136,Z1136⟩,⟨Z1763,Z5045,Z1763,Z1763⟩,⟨Z2593,Z5696,Z2593,Z2593⟩⟩,⟨⟨Z478,Z3508,Z7113,Z478⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4324,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1937 101),Z5137,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2748 u85 85),(R Z5869 u120 120),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z690,Z3708,(R Z7428 u80 80),Z690⟩,⟨Z1447,Z4480,Z1447,Z1447⟩,⟨Z2222,Z5312,Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R Z6346 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z927,Z3875,Z7696,Z927⟩,⟨Z1552,Z4626,Z1552,Z1552⟩,⟨(R u112 Z2409 112),(R Z5469 u120 120),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨(R u57 Z3110 57),(R (R Z6918 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3303,(R (R Z7006 u6 6) u70 70),(R u4 Z151 4)⟩,⟨Z1173,Z4214,Z1173,Z1173⟩,⟨Z1821,Z5073,Z1821,Z1821⟩,⟨Z2645,(R Z5747 u120 120),Z2645,Z2645⟩⟩,⟨⟨Z509,Z3566,(R Z7194 u80 80),Z509⟩,⟨Z1351,Z4366,Z1351,Z1351⟩,⟨(R u112 Z2048 112),Z5162,(R u112 Z2048 112),(R u112 Z2048 112)⟩,⟨Z2796,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z737,Z3753,(R Z7481 u80 80),Z737⟩,⟨Z1501,Z4522,Z1501,Z1501⟩,⟨(R u112 (R u108 Z2267 108) 112),Z5363,(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨(R u121 Z2943 121),Z6536,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4058,Z7757,(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z4688,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R u108 Z2478 108) 112),Z5500,(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,⟨Z3169,(R (R (R Z6935 u6 6) u70 70) u80 80),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3353,(R (R Z7029 u6 6) u70 70),(R (R Z348 u72 72) u103 103)⟩,⟨Z1205,Z4254,Z1205,Z1205⟩,⟨Z1856,Z5093,Z1856,Z1856⟩,⟨Z2661,Z5774,Z2661,Z2661⟩⟩,⟨⟨(R Z588 u44 44),Z3601,(R (R Z7294 u80 80) u85 85),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),(R Z4408 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2138 u44 44),(R Z5189 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2830,(R (R Z6082 u6 6) u70 70),Z2830,Z2830⟩⟩,⟨⟨Z780,Z3810,Z7554,Z780⟩,⟨Z1517,Z4556,Z1517,Z1517⟩,⟨(R u101 Z2313 101),Z5403,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R (R Z6884 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z1022,Z4102,Z7841,Z1022⟩,⟨Z1632,Z4722,Z1632,Z1632⟩,⟨Z2553,Z5550,Z2553,Z2553⟩,⟨Z3197,(R (R Z6953 u6 6) u70 70),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3202,(R (R Z6958 u6 6) u70 70),(R u1 Z16 1)⟩,⟨(R Z1036 u68 68),Z4112,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1647,Z4732,Z1647,Z1647⟩,⟨Z2561,Z5579,Z2561,Z2561⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3405,(R (R Z7034 u6 6) u70 70),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1210,Z4264,Z1210,Z1210⟩,⟨(R u37 Z1876 37),Z5100,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2666,(R Z5779 u120 120),Z2666,Z2666⟩⟩,⟨⟨Z621,Z3615,(R Z7299 u80 80),Z621⟩,⟨(R u91 Z1387 91),Z4420,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2143 u44 44),Z5202,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z6092 u6 6) u70 70),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z789,Z3817,(R Z7575 u85 85),Z789⟩,⟨Z1524,Z4569,Z1524,Z1524⟩,⟨Z2325,Z5409,Z2325,Z2325⟩,⟨(R u121 Z2980 121),(R (R Z6889 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,(R (R Z6976 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z1097,Z4146,Z1097,Z1097⟩,⟨Z1726,(R Z4998 u120 120),Z1726,Z1726⟩,⟨Z2582,Z5660,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z441 65),Z3446,Z7085,(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),Z4302,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1905,(R Z5123 u120 120),Z1905,Z1905⟩,⟨(R Z2698 u120 120),Z5837,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z670,Z3661,Z7375,Z670⟩,⟨(R u27 Z1404 27),(R Z4456 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2168,Z5275,Z2168,Z2168⟩,⟨Z2873,Z6264,Z2873,Z2873⟩⟩,⟨⟨Z906,Z3858,Z7650,Z906⟩,⟨Z1541,Z4598,Z1541,Z1541⟩,⟨(R u112 Z2369 112),Z5445,(R u112 Z2369 112),(R u112 Z2369 112)⟩,⟨(R Z3076 u44 44),(R (R Z6906 u6 6) u70 70),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3279,(R (R Z6993 u6 6) u70 70),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4184,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1787,Z5054,Z1787,Z1787⟩,⟨Z2619,Z5705,Z2619,Z2619⟩⟩,⟨⟨Z488,Z3521,Z7135,Z488⟩,⟨Z1325,Z4334,Z1325,Z1325⟩,⟨(R u37 Z1961 37),Z5147,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2768,(R (R Z6030 u6 6) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3718,(R Z7447 u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1469,(R Z4500 u120 120),Z1469,Z1469⟩,⟨(R u112 (R u108 Z2255 108) 112),Z5324,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R u121 Z2931 121),(R Z6412 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z932,Z3881,Z7736,Z932⟩,⟨(R u27 Z1560 27),Z4640,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,Z5476,Z2424,Z2424⟩,⟨(R u121 Z3137 121),(R (R Z6923 u6 6) u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3319,(R (R Z7012 u6 6) u70 70),(R u4 Z161 4)⟩,⟨Z1184,Z4230,Z1184,Z1184⟩,⟨Z1830,Z5082,Z1830,Z1830⟩,⟨Z2650,Z5752,Z2650,Z2650⟩⟩,⟨⟨(R u27 Z528 27),Z3574,Z7230,(R u27 Z528 27)⟩,⟨Z1356,Z4380,Z1356,Z1356⟩,⟨(R u121 Z2093 121),Z5171,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2802 u120 120),(R (R Z6060 u6 6) u70 70),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z765,Z3763,Z7510,Z765⟩,⟨Z1506,Z4536,Z1506,Z1506⟩,⟨(R u37 Z2278 37),Z5376,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2948 57),Z6556,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z982 91),Z4070,Z7766,(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),Z4698,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z5506,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3179,(R (R (R Z6941 u6 6) u70 70) u80 80),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3206,(R (R (R Z6962 u6 6) u70 70) u85 85),(R u65 Z20 65)⟩,⟨(R Z1040 u68 68),Z4120,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1655 u80 80),Z4915,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2565,Z5586,Z2565,Z2565⟩⟩,⟨⟨(R u8 Z363 8),Z3413,Z7043,(R u8 Z363 8)⟩,⟨Z1214,Z4272,Z1214,Z1214⟩,⟨(R u37 Z1885 37),Z5106,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R Z5784 u120 120),Z2676,Z2676⟩⟩,⟨⟨Z642,Z3620,(R Z7321 u85 85),Z642⟩,⟨(R u91 Z1391 91),Z4428,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2148,Z5219,Z2148,Z2148⟩,⟨Z2860,(R (R Z6099 u6 6) u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z836 1),Z3823,(R Z7594 u85 85),(R u1 Z836 1)⟩,⟨Z1529,(R Z4576 u120 120),Z1529,Z1529⟩,⟨Z2348,(R Z5414 u120 120),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6893 u6 6) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3260,(R (R Z6980 u6 6) u70 70),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1104,Z4154,Z1104,Z1104⟩,⟨Z1735,Z5010,Z1735,Z1735⟩,⟨Z2586,Z5669,Z2586,Z2586⟩⟩,⟨⟨Z459,Z3472,(R Z7095 u85 85),Z459⟩,⟨(R (R Z1252 u72 72) u120 120),Z4310,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1910 37),Z5128,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 Z2710 37),(R Z5858 u120 120),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z675,Z3668,(R Z7399 u80 80),Z675⟩,⟨(R u91 Z1424 91),Z4466,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2191 u44 44),(R Z5299 u120 120),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2877,(R Z6316 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z918,Z3862,Z7682,Z918⟩,⟨Z1545,(R Z4608 u120 120),Z1545,Z1545⟩,⟨Z2382,Z5452,Z2382,Z2382⟩,⟨(R u108 Z3094 108),(R (R Z6911 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3291,(R (R Z6998 u6 6) u70 70),(R u65 Z125 65)⟩,⟨Z1152,Z4196,Z1152,Z1152⟩,⟨(R Z1812 u103 103),Z5061,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2627,Z5715,Z2627,Z2627⟩⟩,⟨⟨Z499,Z3536,Z7170,Z499⟩,⟨Z1331,Z4352,Z1331,Z1331⟩,⟨(R u37 Z1971 37),Z5152,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2776,(R (R Z6036 u6 6) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z3743,(R Z7451 u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1483,Z4508,Z1483,Z1483⟩,⟨(R u112 (R u108 Z2260 108) 112),Z5338,(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨(R u121 Z2935 121),Z6456,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z936,Z3885,Z7740,Z936⟩,⟨(R u27 Z1570 27),Z4674,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2463 112),Z5480,(R u112 Z2463 112),(R u112 Z2463 112)⟩,⟨(R u121 Z3144 121),(R (R Z6928 u6 6) u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3327,(R (R Z7022 u6 6) u70 70),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1196 u85 85),(R Z4240 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1845,Z5086,Z1845,Z1845⟩,⟨Z2654,Z5759,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z546 91),Z3589,Z7252,(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),Z4388,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2106 121),Z5182,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,(R (R Z6068 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R Z772 u80 80),Z3782,Z7520,(R Z772 u80 80)⟩,⟨Z1510,Z4544,Z1510,Z1510⟩,⟨(R u37 Z2291 37),Z5380,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z6572,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z1001 4),Z4080,Z7789,(R u4 Z1001 4)⟩,⟨Z1622,Z4708,Z1622,Z1622⟩,⟨(R u121 Z2532 121),Z5530,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3186,(R (R (R Z6945 u6 6) u70 70) u80 80),Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3210,(R (R (R Z6967 u6 6) u70 70) u85 85),(R u65 Z24 65)⟩,⟨Z1051,Z4128,Z1051,Z1051⟩,⟨Z1659,Z4951,Z1659,Z1659⟩,⟨Z2571,Z5606,Z2571,Z2571⟩⟩,⟨⟨Z406,Z3420,(R Z7053 u80 80),Z406⟩,⟨(R u8 Z1218 8),Z4280,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1892 101),(R Z5111 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2683,Z5788,Z2683,Z2683⟩⟩,⟨⟨Z648,Z3637,Z7357,Z648⟩,⟨(R u27 Z1396 27),Z4436,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2155 108),Z5236,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2864,Z6180,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z866 65),Z3829,(R Z7629 u85 85),(R u65 Z866 65)⟩,⟨Z1533,Z4582,Z1533,Z1533⟩,⟨(R Z2353 u48 48),Z5428,(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6898 u6 6) u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3265,(R (R Z6984 u6 6) u70 70),(R u1 Z44 1)⟩,⟨Z1113,Z4168,Z1113,Z1113⟩,⟨Z1760,Z5020,Z1760,Z1760⟩,⟨Z2590,Z5678,Z2590,Z2590⟩⟩,⟨⟨Z471,Z3493,Z7108,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4318,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1933 101),(R Z5134 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2734 101),(R Z5865 u120 120),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z683,Z3691,(R (R Z7412 u80 80) u85 85),Z683⟩,⟨(R u91 Z1428 91),Z4474,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2198 108),(R Z5308 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2885,(R Z6336 u80 80),Z2885,Z2885⟩⟩,⟨⟨Z924,Z3868,Z7691,Z924⟩,⟨Z1549,Z4616,Z1549,Z1549⟩,⟨(R Z2404 u48 48),Z5464,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3100,(R (R Z6915 u6 6) u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3297,(R (R Z7003 u6 6) u70 70),(R u65 Z130 65)⟩,⟨Z1164,Z4208,Z1164,Z1164⟩,⟨(R Z1817 u103 103),Z5070,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2641,(R Z5739 u120 120),Z2641,Z2641⟩⟩,⟨⟨Z506,Z3543,Z7186,Z506⟩,⟨Z1347,Z4360,Z1347,Z1347⟩,⟨Z2011,Z5156,Z2011,Z2011⟩,⟨Z2784,(R (R (R Z6044 u6 6) u70 70) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z728,Z3749,(R Z7457 u80 80),Z728⟩,⟨(R Z1498 u85 85),Z4516,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2264 108),Z5358,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2940 121),Z6496,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z964 91),Z3951,Z7754,(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),Z4682,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 (R u108 Z2472 108) 112),Z5496,(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,⟨Z3158,(R (R (R Z6932 u6 6) u70 70) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z300,Z3341,(R (R Z7026 u6 6) u70 70),Z300⟩,⟨Z1201,Z4248,Z1201,Z1201⟩,⟨Z1850,Z5090,Z1850,Z1850⟩,⟨Z2658,Z5765,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z558 91),Z3596,Z7263,(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z4402,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2134,Z5186,Z2134,Z2134⟩,⟨Z2824,(R (R Z6072 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z776,Z3787,Z7528,Z776⟩,⟨Z1514,Z4552,Z1514,Z1514⟩,⟨(R u101 Z2307 101),Z5387,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),Z6672,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z1011,Z4088,Z7838,Z1011⟩,⟨Z1629,(R Z4716 u120 120),Z1629,Z1629⟩,⟨Z2545,Z5543,Z2545,Z2545⟩,⟨Z3193,(R (R Z6949 u6 6) u70 70),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3234,(R (R Z6971 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z1067,Z4136,Z1067,Z1067⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4981,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,Z5641,Z2578,Z2578⟩⟩,⟨⟨(R u1 Z424 1),Z3437,(R Z7071 u80 80),(R u1 Z424 1)⟩,⟨Z1228,Z4294,Z1228,Z1228⟩,⟨(R u101 Z1901 101),Z5115,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R Z5813 u120 120),Z2693,Z2693⟩⟩,⟨⟨Z665,Z3644,Z7366,Z665⟩,⟨(R u27 Z1400 27),Z4448,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2159 108),Z5265,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2868,Z6224,Z2868,Z2868⟩⟩,⟨⟨Z896,Z3837,Z7644,Z896⟩,⟨Z1537,Z4587,Z1537,Z1537⟩,⟨(R u112 Z2358 112),Z5441,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3052,(R (R (R Z6902 u6 6) u70 70) u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3271,(R (R Z6989 u6 6) u70 70),(R u65 Z71 65)⟩,⟨Z1139,(R Z4176 u120 120),Z1139,Z1139⟩,⟨Z1765,Z5048,Z1765,Z1765⟩,⟨Z2594,(R Z5698 u120 120),Z2594,Z2594⟩⟩,⟨⟨Z480,Z3509,Z7116,Z480⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4326,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1939 101),Z5138,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2753,(R Z5870 u120 120),Z2753,Z2753⟩⟩,⟨⟨Z703,Z3710,(R Z7430 u80 80),Z703⟩,⟨Z1449,Z4490,Z1449,Z1449⟩,⟨(R u112 (R u108 Z2250 108) 112),Z5315,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨(R u57 Z2923 57),(R Z6348 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z928,Z3876,Z7719,Z928⟩,⟨Z1553,Z4628,Z1553,Z1553⟩,⟨(R u112 Z2411 112),Z5470,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨(R u57 Z3112 57),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u112 Z3306 112),(R (R Z7007 u6 6) u70 70),(R u4 Z156 4)⟩,⟨Z1180,Z4216,Z1180,Z1180⟩,⟨(R u4 Z1822 4),Z5074,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,(R Z5748 u120 120),Z2646,Z2646⟩⟩,⟨⟨Z510,Z3568,(R Z7197 u80 80),Z510⟩,⟨Z1352,Z4368,Z1352,Z1352⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5163,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨Z2797,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z739,Z3754,(R Z7485 u80 80),Z739⟩,⟨Z1502,Z4524,Z1502,Z1502⟩,⟨(R u112 (R u108 Z2268 108) 112),(R Z5369 u120 120),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨(R u121 Z2944 121),Z6538,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4060,Z7758,(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),Z4690,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 (R Z2485 u80 80) 112),Z5501,(R u112 (R Z2485 u80 80) 112),(R u112 (R Z2485 u80 80) 112)⟩,⟨Z3172,(R (R (R Z6936 u6 6) u70 70) u80 80),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3359,(R (R Z7030 u6 6) u70 70),(R (R Z349 u72 72) u103 103)⟩,⟨Z1206,Z4256,Z1206,Z1206⟩,⟨(R u108 Z1858 108),Z5096,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2662,(R Z5775 u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u108 Z595 108),Z3602,(R Z7295 u80 80),(R u108 Z595 108)⟩,⟨(R u91 Z1382 91),Z4410,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2139 u44 44),Z5190,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2831,(R (R Z6084 u6 6) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z782 8),Z3811,(R Z7568 u85 85),(R u8 Z782 8)⟩,⟨Z1518,Z4558,Z1518,Z1518⟩,⟨(R u101 Z2316 101),(R Z5404 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z1026,Z4104,Z7851,Z1026⟩,⟨Z1634,Z4724,Z1634,Z1634⟩,⟨Z2554,(R Z5555 u120 120),Z2554,Z2554⟩,⟨Z3198,(R (R Z6954 u6 6) u70 70),Z3198,Z3198⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38054 ok38054)
