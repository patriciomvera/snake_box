import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s38772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751809) (lf 90165322743844) (lf 57349)) (node (lf 125905424130211) (lf 1135014320159031342) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 8855392020763685584954) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604687) (lf 3424565) (lf 999920069864292432) (lf 3288604687)) (node (lf 12819243183) (lf 1035951072684589152) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 8855464099248444571744) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413930598604) (lf 8781713105571002810380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148056213) (lf 7379562406379015110684) (lf 12148056213) (lf 12148056213)) (node (lf 6241869851) (lf 1112518859862933518) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282383) (lf 878294296783290396) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123805) (lf 9298113868637915480104) (lf 16980123805) (lf 16980123805)) (node (lf 53332690051153) (lf 990888681219186736) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768221) (lf 8117360110635189665818) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 106663500726406) (lf 3547567) (lf 96762392510512) (lf 106663500726406)) (node (lf 11745419427) (lf 963877535123947578) (lf 11745419427) (lf 11745419427)) (node (lf 876621) (lf 9372026958916594040896) (lf 876621) (lf 876621)) (node (lf 15369576617) (lf 7305631306099873546252) (lf 15369576617) (lf 15369576617))) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1135039060579942512) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 806222408020246540) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735727) (lf 7305604285601620901902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129505521691) (lf 3285391) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 8412724189696705167388) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 792718200235491354) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114357) (lf 720657309608706068) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214846493) (lf 878300893987373086) (lf 2214846493) (lf 2214846493)) (node (lf 4228243487) (lf 1144009971319816236) (lf 4228243487) (lf 4228243487)) (node (lf 6510223393) (lf 122057803939908) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 8707854079378573721626) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3227925) (lf 1153018270220681264) (lf 13355901063)) (node (lf 11879653543) (lf 1144021520621748288) (lf 11879653543) (lf 11879653543)) (node (lf 5436448837) (lf 9372062992111659581512) (lf 5436448837) (lf 5436448837)) (node (lf 8255299691) (lf 792710504794947596) (lf 8255299691) (lf 8255299691))) (node (node (lf 117110136348821) (lf 3260743) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 9371657643955939688476) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951430) (lf 891811141905858572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084186161) (lf 738668408778031118) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86322065875085) (lf 3539321) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705081) (lf 1008893184392396830) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 1112497970349654048) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 8707655917696434176020) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 900827139132686376) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238511067168) (lf 1144031961552699436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772459235) (lf 135805524607056) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 9445525687243228184608) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13691486349) (lf 3277089) (lf 129749620490308) (lf 13691486349)) (node (lf 15704998050) (lf 1035944475614822484) (lf 15704998050) (lf 15704998050)) (node (lf 6376005711) (lf 9298239993616737894484) (lf 6376005711) (lf 6376005711)) (node (lf 68727060930661) (lf 8117459182130410602508) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671546503) (lf 3227993) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 1035913683047645212) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 720654009127665678) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837104) (lf 78070694838286) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8117288054694580748428) (lf 117660831105035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414197357364863026) (lf 6862972514117985091624) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 105785658228184424395685918) (lf 1112485875990003748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816747) (lf 6051252716781923729434) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 123158389325868) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 9150539919346505515054) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 639588118269378572) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089857) (lf 8191345248612301635616) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 155655) (lf 141303956119745) (lf 891802891542118436) (lf 155655)) (node (lf 125355601207458) (lf 954870335466537012) (lf 125355601207458) (lf 125355601207458)) (node (lf 7896134315035445444742) (lf 9298194943326812946490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023721) (lf 6493947545257412608012) (lf 15504023721) (lf 15504023721))) (node (node (lf 5436088333) (lf 3359031) (lf 1062971565098647632) (lf 5436088333)) (node (lf 131403519221927) (lf 1144037459110920203) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 9298240000213807661152) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 6051198666989325418510) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85232590957989897410068490) (lf 3408231) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002839869819446395028) (lf 8265042150715703230492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586587) (lf 806232304161914900) (lf 6107586587) (lf 6107586587)) (node (lf 8121131109) (lf 9445732842930482954254) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 878304192388087836) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671697354908) (lf 9150548923247225389096) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8657838175) (lf 1112511165563125808) (lf 8657838175) (lf 8657838175)) (node (lf 16980599005) (lf 9445525683944693301274) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 1071953475719954480) (lf 2483200005)) (node (lf 15503515783) (lf 1116999922454822970) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 9371900862525073948744) (lf 1695949) (lf 1695949)) (node (lf 16711753897) (lf 8707583855704349605900) (lf 16711753897) (lf 16711753897))) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688749) (lf 1144052856904466556) (lf 62125695688749) (lf 62125695688749)) (node (lf 134155184283858) (lf 806229005090111500) (lf 134155184283858) (lf 134155184283858)) (node (lf 8855513644349823500462) (lf 9445426598155821203470) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888187405) (lf 3482023) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 9371954881531346681884) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 84667764465690) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 8781370836397368541204) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 1008913529518686238) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 1008916274136809516) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 130853897093188) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985951) (lf 738678305187987488) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 11275534470) (lf 3490073) (lf 9445723854422925869104) (lf 11275534470)) (node (lf 11879653541) (lf 1026930679290298440) (lf 11879653541) (lf 11879653541)) (node (lf 6241755205) (lf 8855401042256591503444) (lf 6241755205) (lf 6241755205)) (node (lf 16846266603) (lf 8191147079233580695564) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087519248530) (lf 3244363) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783081) (lf 7084306414808068325404) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 76973800554508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577380161132323012656) (lf 8191093037137563779086) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 121506572230797) (lf 3391869) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 8855392005370522796062) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 135800424103968) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018041) (lf 990873288056537108) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454623) (lf 1026927928699289640) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 1117018059967332396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 140746078945331) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 999887084515262496) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1171471) (lf 3375401) (lf 1153042459476590660) (lf 1171471)) (node (lf 59926672416781) (lf 1135023667417153620) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 9372081013107238862932) (lf 7449731143) (lf 7449731143)) (node (lf 110016824881924623630630988) (lf 990868890010124300) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1253401) (lf 3244381) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 1144000075715149852) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1112479277443743758) (lf 8120868889) (lf 8120868889)) (node (lf 111830139851395718072385586) (lf 1071934784022282254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165847) (lf 878304192119652376) (lf 52229017165847) (lf 52229017165847)) (node (lf 1532059) (lf 9150368779262130241576) (lf 1532059) (lf 1532059)) (node (lf 140202833862815) (lf 98417297195044) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 720660608143589402) (lf 2072701) (lf 2072701))) (node (node (lf 15235080355) (lf 136352529055788) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 9298194936729743179822) (lf 565315) (lf 565315)) (node (lf 1099008066820260004) (lf 8781289767206029213708) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510494949099438144) (lf 8707863089876363362336) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 548883) (lf 9482770506747171569856) (lf 1062939679261327396) (lf 548883)) (node (lf 1368103) (lf 1035935128759353396) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 8117261023746805940236) (lf 16711999689) (lf 16711999689))) (node (node (lf 1225023082331373582) (lf 3506487) (lf 1153051255569743952) (lf 1225023082331373582)) (node (lf 11745419407) (lf 1117018065000661092) (lf 11745419407) (lf 11745419407)) (node (lf 14295916691) (lf 9150666049822886068324) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324327) (lf 666610815545278478) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 837756402579759250) (lf 3178861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516135) (lf 8265096193911231774748) (lf 516135) (lf 516135)) (node (lf 16846135515) (lf 1112485874916261908) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 5903651739295679725588) (lf 8389566549) (lf 8389566549))) (node (node (lf 7010483411371519295630) (lf 1008913529384468508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 1112519961656279088) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653533) (lf 1153006175592677402) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 8191246178216592326704) (lf 4764852231)) (node (lf 10920724719606218145828) (lf 954870336271843392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695939) (lf 8855446071655795523656) (lf 1695939) (lf 1695939)) (node (lf 1117019166727536808) (lf 738667309266403340) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 83418980840616371656237074) (lf 3195205) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583703087) (lf 9371846792941266337816) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364884) (lf 806234502648332300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 7305631307199385174030) (lf 1974385) (lf 1974385))) (node (node (lf 10477894764999764770828) (lf 3473779) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361316282518) (lf 9150666010240467468316) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715726983196) (lf 806234503990509600) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 991351) (lf 8117306064141126238228) (lf 991351) (lf 991351))) (node (node (lf 2214830105) (lf 1116999920575774750) (lf 2214830105) (lf 2214830105)) (node (lf 12819325087) (lf 1008922871206674476) (lf 12819325087) (lf 12819325087)) (node (lf 123709958095008) (lf 135802974240838) (lf 123709958095008) (lf 123709958095008)) (node (lf 140203773386943) (lf 8781388857392947822624) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13423149208) (lf 3277083) (lf 8781713125362212110384) (lf 13423149208)) (node (lf 1384613) (lf 1135017070347386952) (lf 1384613) (lf 1384613)) (node (lf 6241755149) (lf 9150593983432754987092) (lf 6241755149) (lf 6241755149)) (node (lf 1958123) (lf 891789696731480076) (lf 1958123) (lf 1958123))) (node (node (lf 5838675991) (lf 3178833) (lf 5838675991) (lf 5838675991)) (node (lf 105564995961000) (lf 8855193845887406506012) (lf 105564995961000) (lf 105564995961000)) (node (lf 5839167513) (lf 999897532962947084) (lf 5839167513) (lf 5839167513)) (node (lf 132507192107185) (lf 7305703364793423233038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682645) (lf 3539325) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 9298194927933650157598) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 1112511164489383968) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 990873288056635412) (lf 8389615723) (lf 8389615723))) (node (node (lf 123708011454617) (lf 1135014319756378152) (lf 123708011454617) (lf 123708011454617)) (node (lf 17248559295) (lf 1144050653250650156) (lf 17248559295) (lf 17248559295)) (node (lf 13134604257418382426180) (lf 1112519964609069148) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70927023611969) (lf 8117459193125526880288) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 95668115988614) (lf 3522857) (lf 1071986461069115460) (lf 95668115988614)) (node (lf 26941189316623) (lf 1026938375871692886) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 9150593984532266614870) (lf 7449731087) (lf 7449731087)) (node (lf 110016824868412175078228012) (lf 1152998479011381260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805780631) (lf 3162463) (lf 10805780631) (lf 10805780631)) (node (lf 31339638464533) (lf 9297942725255005323292) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120770585) (lf 98415820701710) (lf 8120770585) (lf 8120770585)) (node (lf 2007251) (lf 8191246159524894654478) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550798358) (lf 1008913529116033048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542837) (lf 9297996775047603634216) (lf 12953542837) (lf 12953542837)) (node (lf 9371954918371161194702) (lf 98418102403120) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889558109) (lf 8781370839695903424538) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 55528894275619) (lf 878307492130979886) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728707) (lf 9371846808334429126708) (lf 1728707) (lf 1728707)) (node (lf 13208400242012121219110) (lf 6051198665889813790732) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304358969585) (lf 9445804910420125663264) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8707854084876131860516) (lf 1597575)) (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 8855446067257749012544) (lf 5436416069) (lf 5436416069)) (node (lf 16175112393) (lf 9445426597056309575692) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 16040452239) (lf 1117019164512288870) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 9372081028500401651824) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567638062) (lf 5903651735997144842254) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 9298113862040845713436) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 98416223453204) (lf 14967070875) (lf 14967070875)) (node (lf 7852433461) (lf 6051252713483388846100) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843072142) (lf 1116999920441557020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 954858784151683116) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 135802974158916) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980549869) (lf 1062934181703188506) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1630343) (lf 3326223) (lf 990888681219424304) (lf 1630343)) (node (lf 1333096279248805924) (lf 1035935129564659776) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925315) (lf 9371972920119112007752) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 8191093036038052151308) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3342661) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477613) (lf 8855464059666025971736) (lf 4362477613) (lf 4362477613)) (node (lf 6376054855) (lf 792710508217499660) (lf 6376054855) (lf 6376054855)) (node (lf 70926084202577) (lf 8707583856803861233678) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88521223397525) (lf 3408249) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825639449) (lf 9372062967922403770396) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 1112485875721568288) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 7305703368091958116372) (lf 2040055) (lf 2040055))) (node (node (lf 6509830169) (lf 878297596123529256) (lf 6509830169) (lf 6509830169)) (node (lf 17114325151) (lf 1117009263874179116) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 122052099571763) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 8117360113933724549152) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1155085) (lf 3490077) (lf 1062958370958917700) (lf 1155085)) (node (lf 1515689) (lf 963886881576763476) (lf 1515689) (lf 1515689)) (node (lf 15906480269) (lf 8855473099850629562452) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930667) (lf 1062926485121695756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268893319) (lf 3293521) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880040) (lf 837755296490553372) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885321) (lf 1071955127001006092) (lf 8120885321) (lf 8120885321)) (node (lf 17248952557) (lf 8707655914397899292686) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312397) (lf 3441023) (lf 10537312397) (lf 10537312397)) (node (lf 16711622825) (lf 954855485616783400) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1112519960582537248) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 1153002877057892372) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079196) (lf 107215269134380) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953526433) (lf 9371846805035894243374) (lf 12953526433) (lf 12953526433)) (node (lf 13134604257418382180388) (lf 6051171644292049518604) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 70926889525345) (lf 999887084515360800) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 927837191354310790) (lf 3457327) (lf 1062958370958999622) (lf 927837191354310790)) (node (lf 11142328850567662002214) (lf 1117010368419266646) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368016167116) (lf 9445723834631716569100) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416458905) (lf 3318163) (lf 12416458905) (lf 12416458905)) (node (lf 11363716796102272647188) (lf 8855274910680699322396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449651839000) (lf 78073312182286) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056419) (lf 999877188910710798) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 1116999920173121560) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980074677) (lf 8265096200508301541416) (lf 16980074677) (lf 16980074677)) (node (lf 9371954918370892693662) (lf 1112497971423395888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14020102025499227553884) (lf 738675006653104154) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 55528894341157) (lf 1026927929101942830) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 7822320309438543102010) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 666609716033650700) (lf 15504007335) (lf 15504007335)) (node (lf 141304358904001) (lf 8117360116132747804708) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 90117) (lf 141304224686305) (lf 990882084149559332) (lf 90117)) (node (lf 125906229436579) (lf 878304193998700596) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 9150539925943575281722) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175128805) (lf 9445399575458545303564) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436088335) (lf 3473717) (lf 1062970465587003472) (lf 5436088335)) (node (lf 11879702671) (lf 1080987068958376032) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 9298185957018279116896) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399366860) (lf 9445795892225754628108) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 85232590831888008332066826) (lf 3457381) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16443154597) (lf 7822284264148849655836) (lf 16443154597) (lf 16443154597)) (node (lf 6376087635) (lf 1071955127135223822) (lf 6376087635) (lf 6376087635)) (node (lf 9224480056518695862450) (lf 8707854072781503954958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326799) (lf 107212853051420) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980025501) (lf 9371900844932887904296) (lf 16980025501) (lf 16980025501)) (node (lf 70925010329693) (lf 990890336124108848) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050875) (lf 8191147086930162090010) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 990888681219326000) (lf 1409392645)) (node (lf 15503515811) (lf 1008913531397734458) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 8265096218100487585864) (lf 876623) (lf 876623)) (node (lf 16712081609) (lf 720652911562194956) (lf 16712081609) (lf 16712081609))) (node (node (lf 7748434236364146507923) (lf 3408193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 1144046259834699888) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 1112467182681440268) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 693632413309550606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15944730714125) (lf 3309935) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466535) (lf 8855446047466539712540) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 806241100657721370) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 8117288049742616723476) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 878307491057238046) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 954865381221548076) (lf 8523341871) (lf 8523341871)) (node (lf 8657838113) (lf 135804584968260) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 6493992592248802672672) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11342651527) (lf 3277077) (lf 8191345257408394657840) (lf 11342651527)) (node (lf 11879653543) (lf 954873085252239432) (lf 11879653543) (lf 11879653543)) (node (lf 6241787981) (lf 9372081006510169096264) (lf 6241787981) (lf 6241787981)) (node (lf 13355992209000642732130) (lf 7305703363693911605260) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 810733705035423890) (lf 3342663) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7583703081) (lf 756690502258327580) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951382) (lf 1112497969007476748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722499121) (lf 7305649321597894688782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (node (lf 3825541145) (lf 1144001175226777630) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 87966299349024) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034745) (lf 8781442893991406600212) (lf 8658034745) (lf 8658034745))) (node (node (lf 123705863954589) (lf 954870334661230632) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705568816) (lf 1080987063388209196) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369789603) (lf 130849266335795) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841377) (lf 891800691847757856) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1671309) (lf 3227941) (lf 130849266335812) (lf 1671309)) (node (lf 128655344124066) (lf 1080980466318344203) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449747535) (lf 9372026969911710318676) (lf 7449747535) (lf 7449747535)) (node (lf 62129722662957) (lf 8191246158425383026700) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429708439) (lf 3277145) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 1080949679992438812) (lf 417827) (lf 417827)) (node (lf 6510256153) (lf 806232303759261710) (lf 6510256153) (lf 6510256153)) (node (lf 1007733) (lf 990869989521653774) (lf 1007733) (lf 1007733))) (node (node (lf 1302559) (lf 878287699444989976) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 7822203205952626606120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025162959) (lf 98417297096740) (lf 123710025162959) (lf 123710025162959)) (node (lf 17114816731) (lf 6493974574551758274586) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351843) (lf 125357412614188) (lf 1351843) (lf 1351843)) (node (lf 141300197695649) (lf 9298113871936450363438) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676901) (lf 8117206980551277395980) (lf 15906676901) (lf 15906676901)) (node (lf 70926620958785) (lf 8707854082677108604960) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 141303419248833) (lf 8781541981979301953572) (lf 286727)) (node (lf 1026919682362613922) (lf 963877534721294388) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486430125394151096454) (lf 9298239979323086733370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081639) (lf 693631312992616460) (lf 16712081639) (lf 16712081639))) (node (node (lf 5436219405) (lf 3408183) (lf 1071978764487606352) (lf 5436219405)) (node (lf 105015240155279) (lf 1144037463741677664) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 9372026976508780085344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574823) (lf 6493920524759159963662) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 87421711769747) (lf 3457383) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 8855337961075482624028) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 1112477078823108628) (lf 8255135771) (lf 8255135771)) (node (lf 8121131093) (lf 8781713106670514438158) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076303) (lf 878307490923020316) (lf 122606218076303) (lf 122606218076303)) (node (lf 138551351525532) (lf 8855446054063609479208) (lf 138551351525532) (lf 138551351525532)) (node (lf 6510338081) (lf 1062947930162167856) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719085) (lf 84667764604954) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 1153018270220582960) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 8265105225299742343240) (lf 1679555) (lf 1679555)) (node (lf 1117024664420122824) (lf 8781370831999322030092) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 7822122132363240767512) (lf 35737416622121) (lf 35737416622121)) (node (lf 120960574963860) (lf 1112473779751305228) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762365821102) (lf 6051252710184853962766) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129505521685) (lf 3359091) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023615) (lf 9298185919634883772444) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 98416626106394) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 6493992585651732906004) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 1026927928028200990) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1026930672914726956) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 135805658841156) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887647) (lf 8117306070738196004896) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13423018118) (lf 3162395) (lf 8707863098672456384560) (lf 13423018118)) (node (lf 11879653541) (lf 1035937878545055816) (lf 11879653541) (lf 11879653541)) (node (lf 7315497029) (lf 9371909876321398472788) (lf 7315497029) (lf 7315497029)) (node (lf 1941739) (lf 8707655913298387664908) (lf 1941739) (lf 1941739))) (node (node (lf 954862087519273109) (lf 3260747) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030849705) (lf 7379454319987958022172) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272597) (lf 135799081926668) (lf 6510272597) (lf 6510272597)) (node (lf 13577380161132188794928) (lf 8781388847497343172622) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14832345243) (lf 3416479) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 9298113863140357341214) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 990890335050367008) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284664) (lf 1062930883168206868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677893785) (lf 1035935127954047016) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806492703664302850080) (lf 1135033558256893996) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 59930162520133) (lf 140749501890640) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 1062937480237973536) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2080497671) (lf 3408169) (lf 1062971565098647620) (lf 2080497671)) (node (lf 59926403915789) (lf 1144030866671910996) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 8412724221582542372950) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623630630956) (lf 999876089399083020) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2214797333) (lf 3277149) (lf 2214797333) (lf 2214797333)) (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 8120967241) (lf 792711603165724686) (lf 8120967241) (lf 8120967241)) (node (lf 2023669) (lf 1152999578522910734) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165839) (lf 878307490654584856) (lf 52229017165839) (lf 52229017165839)) (node (lf 2056379) (lf 9297942731852075089960) (lf 2056379) (lf 2056379)) (node (lf 140202699579599) (lf 90167940087844) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889607277) (lf 8117288053041151606810) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1859747) (lf 138551552344108) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 9298239972726016966702) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9445372553860781031436) (lf 1892455) (lf 1892455)) (node (lf 141304359002353) (lf 8781650066171335786528) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482770506746634698944) (lf 1071946878650286116) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 1080971125033140276) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999657) (lf 8191048000041778364428) (lf 16711999657) (lf 16711999657))) (node (node (lf 1204243) (lf 3522871) (lf 1153052355081388112) (lf 1204243)) (node (lf 16040452263) (lf 1135032463510175844) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9298240003512342544486) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 8117234003248553295886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981871590655615122) (lf 3195245) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516119) (lf 8412670146501176623132) (lf 516119) (lf 516119)) (node (lf 14832853147) (lf 98416223354900) (lf 14832853147) (lf 14832853147)) (node (lf 8389566517) (lf 693635711039127572) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191075032088930599054) (lf 1026927927893983260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 8855464068462118993960) (lf 4362592315) (lf 4362592315)) (node (lf 6510321745) (lf 1153019922709741616) (lf 6510321745) (lf 6510321745)) (node (lf 17249050861) (lf 891797393983979546) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1171591) (lf 3211535) (lf 8707755012281399296048) (lf 1171591)) (node (lf 1333091880732508196) (lf 963877535526600768) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1794255) (lf 9150593976835685220424) (lf 1794255) (lf 1794255)) (node (lf 1117024664419893416) (lf 7305649320498383061004) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 83418980840614172431630340) (lf 3227973) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605737) (lf 8412679151501408124952) (lf 35737416605737) (lf 35737416605737)) (node (lf 134155184283796) (lf 1112479277309526028) (lf 134155184283796) (lf 134155184283796)) (node (lf 70926084202605) (lf 720654011073822734) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10478164982626875818004) (lf 3539315) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 1112479278651703328) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1040503) (lf 8191093040436098662420) (lf 1040503) (lf 1040503))) (node (node (lf 35736342732825) (lf 1135014319085289502) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 1026937269984591916) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 120952453726259) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106334) (lf 792721499911225376) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106507) (lf 3293467) (lf 9445795912016963928112) (lf 106507)) (node (lf 12416589993) (lf 1144024264971190283) (lf 12416589993) (lf 12416589993)) (node (lf 7315496973) (lf 9298167936022699835476) (lf 7315496973) (lf 7315496973)) (node (lf 1925347) (lf 76971183210508) (lf 1925347) (lf 1925347))) (node (node (lf 5838725143) (lf 3211601) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880040) (lf 9297915703657241051164) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510272585) (lf 1112511163147206668) (lf 6510272585) (lf 6510272585)) (node (lf 17248952559) (lf 792711605111881742) (lf 17248952559) (lf 17248952559))) (node (node (lf 10805813389) (lf 3359103) (lf 10805813389) (lf 10805813389)) (node (lf 12953526425) (lf 9298239963929923944478) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1062947929088426016) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 999880487445594132) (lf 8389615707) (lf 8389615707))) (node (node (lf 864779649745649816) (lf 1144021519011135528) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 9150422825756193669166) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382426148) (lf 5460875833932270125068) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590897) (lf 8707755003485306273824) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 113260302033030) (lf 3457325) (lf 1153051255569743940) (lf 113260302033030)) (node (lf 61026184060943) (lf 1035945575126450262) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 9298167937122211463254) (lf 14966972615) (lf 14966972615)) (node (lf 110016824881924623227781164) (lf 8191345237617185357836) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10805780629) (lf 3211615) (lf 10805780629) (lf 10805780629)) (node (lf 11363716797751741530148) (lf 7822230220953321111580) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900407449786155080) (lf 135799216046094) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2007219) (lf 8707754993589701623822) (lf 2007219) (lf 2007219))) (node (node (lf 86441664369572614550765582) (lf 1026927927625547800) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953542813) (lf 8265006128515753967656) (lf 12953542813) (lf 12953542813)) (node (lf 8265145767599913156766) (lf 135801497747504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 9445453626350655242266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29140078370853) (lf 900827139535339566) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 8265096207105371308084) (lf 1859779) (lf 1859779)) (node (lf 13208400238163494748198) (lf 6493920523659648335884) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304358969569) (lf 792723698934480932) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 8781650068370359042084) (lf 1335443)) (node (lf 11745435815) (lf 878307492936286266) (lf 11745435815) (lf 11745435815)) (node (lf 1646791) (lf 9150593972437638709312) (lf 1646791) (lf 1646791)) (node (lf 16175112361) (lf 6051252709085342334988) (lf 16175112361) (lf 16175112361))) (node (node (lf 14161191059) (lf 3506491) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 1135033563021803622) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820741) (lf 9372081032898448162936) (lf 6241820741) (lf 6241820741)) (node (lf 110621361578709332299202606) (lf 6051225688587089690638) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 8265105201110486532124) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 135799618797588) (lf 14698569883) (lf 14698569883)) (node (lf 16980582645) (lf 6493974571253223391252) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 1008901980485435436) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 12013142084) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980549853) (lf 1071941381092147226) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10134610055) (lf 3440913) (lf 999895880608383024) (lf 10134610055)) (node (lf 97318121824421) (lf 1080971125838446656) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925339) (lf 9371981927318366765128) (lf 1925339) (lf 1925339)) (node (lf 7315742819) (lf 8707601870102859120652) (lf 7315742819) (lf 7315742819))) (node (node (lf 99516339658901) (lf 3162439) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 7822131141761518780444) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839052823) (lf 1112485874379390988) (lf 5839052823) (lf 5839052823)) (node (lf 70926084202545) (lf 8781370833098833657870) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639541) (lf 9372080982320913285148) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928845) (lf 98417028661280) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089207) (lf 792714903646765076) (lf 2089207) (lf 2089207))) (node (node (lf 6510092321) (lf 878300894658461736) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 1135023662652096556) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 122057803939920) (lf 7181475939) (lf 7181475939)) (node (lf 9408965512754617893054) (lf 8191147090228696973344) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 3020136461) (lf 3359007) (lf 1153030364848504900) (lf 3020136461)) (node (lf 12483674274) (lf 1008922871206674443) (lf 12483674274) (lf 12483674274)) (node (lf 129757137707148) (lf 9150621005030519259220) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792478821) (lf 1071933684510654476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429659287) (lf 3277139) (lf 14429659287) (lf 14429659287)) (node (lf 131954281685160) (lf 900805692213264412) (lf 131954281685160) (lf 131954281685160)) (node (lf 5839069209) (lf 1112519959240359948) (lf 5839069209) (lf 5839069209)) (node (lf 16175177905) (lf 8781442890692871716878) (lf 16175177905) (lf 16175177905))) (node (node (lf 121506572181645) (lf 3473791) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 1008898681950535720) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1153019921635999776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 8707854076080038838292) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 109964249595948) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953460897) (lf 8265096203806836424750) (lf 12953460897) (lf 12953460897)) (node (lf 15906676963) (lf 6493893502061884063756) (lf 15906676963) (lf 15906676963)) (node (lf 70926889525313) (lf 1062937480238071840) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2214715405) (lf 3178801) (lf 1071965570347958342) (lf 2214715405)) (node (lf 91277957943850287122137102) (lf 1135024766928781398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 9150666042126304673878) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399416036) (lf 8707863078881247084556) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 828750302635278484) (lf 3342687) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622757) (lf 9150422815860589019164) (lf 12416622757) (lf 12416622757)) (node (lf 1794139) (lf 135799216144398) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 1062927584633421838) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326811) (lf 1135014318682636312) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074653) (lf 8486457129393218813992) (lf 16980074653) (lf 16980074653)) (node (lf 9371950412022486253726) (lf 96762392371248) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088513050675347548) (lf 792718201376342042) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528357404677) (lf 1035935128356700206) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681079912863791333380) (lf 9298059835337991585850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 8117234002149041668108) (lf 16040911047) (lf 16040911047)) (node (lf 141304358772929) (lf 8191147092427720228900) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 155653) (lf 141303956250849) (lf 999889283538518052) (lf 155653)) (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9298113878533520130106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 5903651734897633214476) (lf 16711999717) (lf 16711999717))) (node (node (lf 5436219407) (lf 3506485) (lf 1071977664975962192) (lf 5436219407)) (node (lf 16040468655) (lf 1117015865977405536) (lf 16040468655) (lf 16040468655)) (node (lf 7584096337) (lf 8855473106447699329120) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 9445804899425009385484) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 3539301) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16443154581) (lf 8855301932278463594524) (lf 16443154581) (lf 16443154581)) (node (lf 8255168603) (lf 1153019920428040206) (lf 8255168603) (lf 8255168603)) (node (lf 2007157) (lf 9445723835731228196878) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 878297595318222876) (lf 122608365609119) (lf 122608365609119)) (node (lf 105565599989916) (lf 8265105207707556298792) (lf 105565599989916) (lf 105565599989916)) (node (lf 53332690051105) (lf 1112510066051481648) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180253) (lf 8707655920994969059354) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 999895880608284720) (lf 2483134469)) (node (lf 11745419399) (lf 1026927929907249210) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 8855392028460266979400) (lf 876635) (lf 876635)) (node (lf 16712081577) (lf 8117288045344570212364) (lf 16712081577) (lf 16712081577))) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 1135043458626453624) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 806225706555179020) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017742) (lf 8117261024846317568014) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129237069845) (lf 3441009) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466519) (lf 9150593952646429409308) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 1112485875318915098) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 8191075026037589147668) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 900827138461597726) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 1135009369000722476) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 129754385449028) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 738678304382681120) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13490135175) (lf 3326229) (lf 8707854091473201627184) (lf 13490135175)) (node (lf 1384615) (lf 963880284506996808) (lf 1384615) (lf 1384615)) (node (lf 7315529805) (lf 8265105231896812109908) (lf 7315529805) (lf 7315529805)) (node (lf 16040960235) (lf 792710505600253964) (lf 16040960235) (lf 16040960235))) (node (node (lf 954848893111279762) (lf 3162443) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7583834161) (lf 6420223628153316507676) (lf 7583834161) (lf 7583834161)) (node (lf 1108003719927611542) (lf 76971183071244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926083956785) (lf 738668409583337486) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121506572230805) (lf 3219847) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639529) (lf 9297942726354516951070) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 98417028759584) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 13872528070710259515448) (lf 9445525680646158417940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 106113677910169) (lf 963877533915988008) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705568800) (lf 1135030259721961516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15504007331) (lf 130853897093200) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 87966299488288) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13691486349) (lf 3309861) (lf 140746078945348) (lf 13691486349)) (node (lf 26941055082509) (lf 1080980471888609364) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 9298276022413756923988) (lf 5436465167) (lf 5436465167)) (node (lf 68727060930605) (lf 8781541968785162420236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429642887) (lf 3178845) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 1116978477548273692) (lf 417811) (lf 417811)) (node (lf 8120868937) (lf 1112477078420455438) (lf 8120868937) (lf 8120868937)) (node (lf 958563) (lf 999877188910612494) (lf 958563) (lf 958563))) (node (node (lf 18144022454287) (lf 878294296514854936) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564859) (lf 8264925063722461151272) (lf 1564859) (lf 1564859)) (node (lf 140202833862871) (lf 135800692441124) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 720660607338283034) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 126456924258348) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 8855446057362144362542) (lf 141300197630113) (lf 141300197630113)) (node (lf 16443547813) (lf 8190993956846249820172) (lf 16443547813) (lf 16443547813)) (node (lf 70926084087873) (lf 8781641058972081029152) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548871) (lf 9482770506747171700960) (lf 990882084149657636) (lf 548871)) (node (lf 125356406513826) (lf 1008913530995081268) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 9298276008120105762874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175128777) (lf 7305604284502109274124) (lf 16175128777) (lf 16175128777))) (node (node (lf 5436219425) (lf 3424567) (lf 1153043558988234832) (lf 5436219425)) (node (lf 131404458762415) (lf 1035953271707844708) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 9298276029010826690656) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 666610814739972110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 9298059818845317169180) (lf 466983) (lf 466983)) (node (lf 14967087323) (lf 792714901700608020) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 9445795893325266255886) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 954870333855924252) (lf 122606218043535) (lf 122606218043535)) (node (lf 138550948823196) (lf 9150593959243499175976) (lf 138550948823196) (lf 138550948823196)) (node (lf 70925010329681) (lf 1112518862144634928) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 990876586591420442) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 891809488611885104) (lf 4630814725)) (node (lf 1384489) (lf 1144021520219095098) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 8855401035659521736776) (lf 1794253) (lf 1794253)) (node (lf 1117024664420122792) (lf 9445453618654073847820) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 8855139800492854706200) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 806232303625043980) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762097385646) (lf 6493974567954688507918) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129505521677) (lf 3391859) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023591) (lf 9150620974244193681436) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983244) (lf 135800021450778) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443416757) (lf 738671707312914452) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362346527) (lf 1035935127282958366) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 1117002666804314156) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 108857020432435) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358756543) (lf 8191093047033168429088) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13423149190) (lf 3195163) (lf 8781650074967428808752) (lf 13423149190)) (node (lf 12416524453) (lf 1080973874818842696) (lf 12416524453) (lf 12416524453)) (node (lf 5167947789) (lf 8412724220483030745172) (lf 5167947789) (lf 5167947789)) (node (lf 16040943843) (lf 8781442889593360089100) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 7822176177757792567324) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167561) (lf 990890333708189708) (lf 5839167561) (lf 5839167561)) (node (lf 16175194349) (lf 9445471634152094990350) (lf 16175194349) (lf 16175194349))) (node (node (lf 88521223348365) (lf 3441021) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 8855446048566051340318) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 1112510064977739808) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056315) (lf 1153002877057794068) (lf 2056315) (lf 2056315))) (node (node (lf 123705863938201) (lf 1080971124227833896) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575601) (lf 1117024657037197356) (lf 12953575601) (lf 12953575601)) (node (lf 64328745918533) (lf 140754065293392) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023743073) (lf 1071944679626932256) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 3154370575) (lf 3424553) (lf 1071978764487606340) (lf 3154370575)) (node (lf 1351106279510409228) (lf 1008923970718318603) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 8486511197877514797142) (lf 7449862223) (lf 7449862223)) (node (lf 110016382146554406048989228) (lf 1062926485121794060) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330428900450345598996) (lf 3293533) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 8855220867485170778140) (lf 1466515) (lf 1466515)) (node (lf 6510157849) (lf 806241099852414990) (lf 6510157849) (lf 6510157849)) (node (lf 2056437) (lf 891790796914212878) (lf 2056437) (lf 2056437))) (node (node (lf 52228882915343) (lf 900827138058944536) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 9371729708147047514152) (lf 16845856923) (lf 16845856923)) (node (lf 122609976598687) (lf 135800692539428) (lf 122609976598687) (lf 122609976598687)) (node (lf 68727732019293) (lf 8191075029336124031002) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 139651063988268) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9372026949020989390894) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 5682263784414951669772) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 9445732852826087604256) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 1153011673150914596) (lf 1204359)) (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 4899528773) (lf 8855392024062220468288) (lf 4899528773) (lf 4899528773)) (node (lf 15503794345) (lf 8707556834106585333772) (lf 15503794345) (lf 15503794345))) (node (node (lf 1812111379) (lf 3359035) (lf 9445732885811436437596) (lf 1812111379)) (node (lf 12819226767) (lf 1144039662764933220) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 9298276032309361573990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567834702) (lf 8707529813608332689422) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 981886983952629915) (lf 3244397) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 319511) (lf 8855392004271011168284) (lf 319511) (lf 319511)) (node (lf 14967070931) (lf 135799618699284) (lf 14967070931) (lf 14967070931)) (node (lf 7852564565) (lf 693635711844433940) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104918) (lf 1035935127148740636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 9298194933431208296488) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 1153057306105086000) (lf 8657838173) (lf 8657838173)) (node (lf 17249050845) (lf 990876586591518746) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1237127) (lf 3244303) (lf 8781541988576371720240) (lf 1237127)) (node (lf 1333096278779019300) (lf 1008913531800387648) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925327) (lf 9298167929425630068808) (lf 1925327) (lf 1925327)) (node (lf 1117024664285675688) (lf 738667310071709708) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 83418980840616371454885892) (lf 3260741) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703017) (lf 8855401009271242670104) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 792710503654096908) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 8117288046444081840142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164982626875817996) (lf 3252619) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362543157) (lf 9372026939125384740892) (lf 4362543157) (lf 4362543157)) (node (lf 105181121517887267174711324) (lf 792721498770374688) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974951) (lf 8707601874500905631764) (lf 974951) (lf 974951))) (node (node (lf 4362346525) (lf 1144021518340046878) (lf 4362346525) (lf 4362346525)) (node (lf 12819226783) (lf 1035944469373550636) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668512) (lf 120958292295760) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099734106302) (lf 7305703374689027883040) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122891) (lf 3326235) (lf 108857020432452) (lf 122891)) (node (lf 12416589993) (lf 1144024264971190339) (lf 12416589993) (lf 12416589993)) (node (lf 15906611405) (lf 9371954912317672259668) (lf 15906611405) (lf 15906611405)) (node (lf 2056427) (lf 990868890010025996) (lf 2056427) (lf 2056427))) (node (node (lf 10268893331) (lf 3244369) (lf 10268893331) (lf 10268893331)) (node (lf 131953275027624) (lf 9371702679952213475356) (lf 131953275027624) (lf 131953275027624)) (node (lf 8120967255) (lf 1062947927746248716) (lf 8120967255) (lf 8120967255)) (node (lf 16175194289) (lf 8117360104038119899150) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506840682637) (lf 3383707) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 9372026940224896368670) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1112518861070893088) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 1062930883168305172) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008894837821505688) (lf 107214061027372) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 9297996778346138517550) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134568224772871192612) (lf 5682236762817187397644) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 70926889590881) (lf 8781541979780278698016) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 113261375774854) (lf 3359023) (lf 990900775847329862) (lf 113261375774854)) (node (lf 61026049777679) (lf 1080981565829988363) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 8855464093750886432854) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091627) (lf 8707854071681992327180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715631349909) (lf 3244383) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363716797751741530132) (lf 7379535384781250838556) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691792315561036808216) (lf 78070694699022) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2023651) (lf 8781541969884674048014) (lf 2023651) (lf 2023651))) (node (node (lf 88521357615255) (lf 1035935126880305176) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123835) (lf 9371846801737359360040) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918371161194654) (lf 891809487940640816) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025499227619436) (lf 6493992588950267789338) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 55528357437477) (lf 954870335063883822) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 9371954894725486215220) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 666609715228344332) (lf 16040911075) (lf 16040911075)) (node (lf 141304358969537) (lf 7305703376888051138596) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 9445732855025110859812) (lf 1597587)) (node (lf 11342766215) (lf 900827140340645946) (lf 11342766215) (lf 11342766215)) (node (lf 647245) (lf 9298167925027583557696) (lf 647245) (lf 647245)) (node (lf 16711983305) (lf 6493974566855176880140) (lf 16711983305) (lf 16711983305))) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 1144040762276560998) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820693) (lf 135799215906830) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735783) (lf 6493947546356924235790) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18143888236565) (lf 3162479) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515671) (lf 8855401011470265925660) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 990890334245060628) (lf 16846119067) (lf 16846119067)) (node (lf 16712114405) (lf 720657308803399700) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1144021518205829148) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 1116988373152940076) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 16576544836) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980484317) (lf 1153006175592775706) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 1062946276331094064) (lf 11208351879)) (node (lf 11342766245) (lf 1116999922857476160) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398220994) (lf 9298239987019668127816) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8255283307) (lf 8781388846397831544844) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108525703317) (lf 3211591) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 7895918118056491204636) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 98415686483980) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856716849) (lf 9445453619753585475598) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 4362543145) (lf 6420223629252828135454) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 135800424005664) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 8117360107336654782484) (lf 2023655) (lf 2023655))) (node (node (lf 87046201075363972919820312) (lf 878304193193394216) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862534689) (lf 1144030862041055276) (lf 70922862534689) (lf 70922862534689)) (node (lf 7181492323) (lf 135804584968272) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 8707655924293503942688) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81000834017453136196747268) (lf 3473695) (lf 120952453726276) (lf 81000834017453136196747268)) (node (lf 15704899746) (lf 1008922877850550356) (lf 15704899746) (lf 15704899746)) (node (lf 1695823) (lf 9298194957620464107604) (lf 1695823) (lf 1695823)) (node (lf 59930565189677) (lf 1152998479011282956) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546515) (lf 3178841) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 954848888547016732) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 1153019920293822476) (lf 8120885273) (lf 8120885273)) (node (lf 141303419347121) (lf 9445525677347623534606) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (node (lf 9150449853405299277976) (lf 1116985074618040360) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 792723697793630244) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 9445723839029763080212) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453062808) (lf 116561319460908) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17248559281) (lf 8412670156396781273134) (lf 17248559281) (lf 17248559281)) (node (lf 15369789605) (lf 639588117464072204) (lf 15369789605) (lf 15369789605)) (node (lf 70926889394241) (lf 1071944679627030560) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 3288457229) (lf 3375413) (lf 1153030364848586822) (lf 3288457229)) (node (lf 11142328850567594819598) (lf 1144031966183538774) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 9372026971011221946454) (lf 16040714383) (lf 16040714383)) (node (lf 1080994218402152652) (lf 8781650055176219508748) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 9297996768450533867548) (lf 12416622741) (lf 12416622741)) (node (lf 6376104027) (lf 1112511163281424398) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 1071934784022380558) (lf 2056371) (lf 2056371))) (node (node (lf 88521357582479) (lf 1144021517937393688) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953493661) (lf 8855392010868080934952) (lf 12953493661) (lf 12953493661)) (node (lf 1843297) (lf 98418102501424) (lf 1843297) (lf 1843297)) (node (lf 14020102025498824900700) (lf 7305703371390492999706) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 88255274378863047984037892) (lf 1080971124630487086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 9371846811632964010042) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 8191020978444014092300) (lf 16040911015) (lf 16040911015)) (node (lf 141304224751857) (lf 8707655926492527198244) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 90119) (lf 141303956250817) (lf 1062939679261229092) (lf 90119)) (node (lf 98967322140834) (lf 900827139937992756) (lf 98967322140834) (lf 98967322140834)) (node (lf 98531217785703672605851654) (lf 8855446063959214129210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 6051225687487578062860) (lf 15504023753) (lf 15504023753))) (node (node (lf 3288604685) (lf 3522869) (lf 1153042459476590672) (lf 3288604685)) (node (lf 97318524477583) (lf 1135030264486920288) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298487368) (lf 9150666047623862812768) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856929895) (lf 5903624714399380570126) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590957988797898440714) (lf 3359079) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702322458773) (lf 7822320292945868685340) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 1153057303823384590) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 8781650056275731136526) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 878300893853155356) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551351525556) (lf 8855401018067335692328) (lf 138551351525556) (lf 138551351525556)) (node (lf 6510338129) (lf 999895880608145456) (lf 6510338129) (lf 6510338129)) (node (lf 16980599021) (lf 8781442897289941483546) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 1062946276330995760) (lf 4630618117)) (node (lf 15503581351) (lf 1080971125435793466) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855844362) (lf 9298113886230101524552) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16174882985) (lf 8191075021639542636556) (lf 16174882985) (lf 16174882985))) (node (node (lf 29139004497941) (lf 3473729) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 1144050657881211000) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206549) (lf 1112470481216372748) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762366017710) (lf 8707556835206096961550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129237069837) (lf 3457393) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 9298167905236374257692) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 98416626008090) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 8707583860102396117012) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846489) (lf 954870333990141982) (lf 2214846489) (lf 2214846489)) (node (lf 12953575611) (lf 954873077803057196) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 135805524607044) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 7305649331493499338784) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13490266265) (lf 3408153) (lf 8781641067768174051376) (lf 13490266265)) (node (lf 101716705222821) (lf 1008916280780783688) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436448781) (lf 8412679184486756958292) (lf 5436448781) (lf 5436448781)) (node (lf 15906726115) (lf 8117360102938608271372) (lf 15906726115) (lf 15906726115))) (node (node (lf 954862087250813074) (lf 3195211) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 91882494649641645491191848) (lf 6862945485923151052828) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108007568553853078) (lf 98415686582284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13577380161132323242032) (lf 8117306060842591354894) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10537361549) (lf 3375485) (lf 10537361549) (lf 10537361549)) (node (lf 8120639513) (lf 9371846796239801221150) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 87968916832288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249018101) (lf 81369229721620) (lf 17249018101) (lf 17249018101))) (node (node (lf 123705863954585) (lf 1008913530189774888) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705503264) (lf 1144037459110920236) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 8634112179769926238370) (lf 135805658841168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 990879885126303776) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13691486349) (lf 3326245) (lf 1062970465587003460) (lf 13691486349)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 9372062998708729348180) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 9445624755439914237964) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 1134992876326191132) (lf 1482931) (lf 1482931)) (node (lf 5704851481) (lf 806234502782550030) (lf 5704851481) (lf 5704851481)) (node (lf 1007715) (lf 1062927584633323534) (lf 1007715) (lf 1007715))) (node (node (lf 52229017165851) (lf 878300893584719896) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 8412499016312405999656) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162911) (lf 90165322604580) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 7305631313796454940698) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368227) (lf 131954482479148) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 9298167915131978907694) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134706081079461) (lf 8707502790911056789516) (lf 134706081079461) (lf 134706081079461)) (node (lf 116061638510497148122693696) (lf 9445723845626832846880) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 286731) (lf 9482770506747171700928) (lf 999889283538616356) (lf 286731)) (node (lf 125356406538405) (lf 1026927929504596020) (lf 125356406538405) (lf 125356406538405)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128745) (lf 693631313797922828) (lf 16175128745) (lf 16175128745))) (node (node (lf 1225005489071439884) (lf 3473719) (lf 1071986461069115472) (lf 1225005489071439884)) (node (lf 131403519221903) (lf 1080989267981631588) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 9372081019704308629600) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574767) (lf 7305577264003856629774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008776339) (lf 3441003) (lf 102815008776339) (lf 102815008776339)) (node (lf 466967) (lf 9371846795140289593372) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 806241100255068180) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 9445804900524521013262) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 963877533110681628) (lf 122608365592719) (lf 122608365592719)) (node (lf 138551351476380) (lf 9298167911833444024360) (lf 138551351476380) (lf 138551351476380)) (node (lf 53332689952801) (lf 1071955129416925232) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249050869) (lf 1062934181703090202) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1105927) (lf 3326221) (lf 8117459201921619902512) (lf 1105927)) (node (lf 10920724719606218145828) (lf 900827140743299136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925325) (lf 9371909869724328706120) (lf 1925325) (lf 1925325)) (node (lf 1080990369708572840) (lf 6493992581253686394892) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 6420178589958019465240) (lf 4362477615) (lf 4362477615)) (node (lf 134154714497172) (lf 1112477078286237708) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372022478413690945710) (lf 720654010268516366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237020685) (lf 3424627) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023575) (lf 9298194926834138529820) (lf 2023575) (lf 2023575)) (node (lf 105180088500219139439820828) (lf 1112511164086730778) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9298276040562678857908) (lf 738671708118220820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509830175) (lf 1080971123556745246) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 1144024264971190316) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668572) (lf 108863664291910) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578824415) (lf 8707601881097975398432) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 109962438312070) (lf 3244315) (lf 9445732861622180626480) (lf 109962438312070)) (node (lf 12416524453) (lf 1117002671837872200) (lf 12416524453) (lf 12416524453)) (node (lf 7315628109) (lf 8855446078252865290324) (lf 7315628109) (lf 7315628109)) (node (lf 16846282987) (lf 9445525676248111906828) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 8264898035527627112476) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885333) (lf 1112510063635562508) (lf 8120885333) (lf 8120885333)) (node (lf 141303419363565) (lf 792711604306575374) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (node (lf 16711622837) (lf 9371954882630858309662) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 999897534305124384) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849851) (lf 891794095449096212) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454621) (lf 1116999921246863400) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575585) (lf 1144046255204073516) (lf 12953575585) (lf 12953575585)) (node (lf 59930162274341) (lf 1112518865097424988) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023743041) (lf 891800692518862880) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 81605370723245044522893318) (lf 3457321) (lf 1153043558988234820) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 8855446079352376918102) (lf 6375989263) (lf 6375989263)) (node (lf 110016824881924623630434348) (lf 1071933684510752780) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893333) (lf 3342685) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 9150368772665060474908) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 1112485874513608718) (lf 8120967193) (lf 8120967193)) (node (lf 2007267) (lf 8117459183229922230286) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431771) (lf 954870333587488792) (lf 52231030431771) (lf 52231030431771)) (node (lf 16845856923) (lf 7822257249148155150376) (lf 16845856923) (lf 16845856923)) (node (lf 140202699579551) (lf 1112510065246175268) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889558125) (lf 8707583863400931000346) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 55528357404707) (lf 878300895061114926) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630403) (lf 9298276001523035996206) (lf 1630403) (lf 1630403)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002305) (lf 8781713116566119088160) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 8191345250811324891172) (lf 1335431)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 5436416071) (lf 8855401031261475225664) (lf 5436416071) (lf 5436416071)) (node (lf 16712081637) (lf 8781343810401557757964) (lf 16712081637) (lf 16712081637))) (node (node (lf 10134659219) (lf 3391803) (lf 9445804943405474496604) (lf 10134659219)) (node (lf 16040583343) (lf 1080990367493259366) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 9445399576558056931342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981886983818403986) (lf 3260781) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 9150539909450900865052) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 81369229582356) (lf 16846151899) (lf 16846151899)) (node (lf 7852564533) (lf 8117261028144852451348) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843104910) (lf 1080971123422527516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 9298239969427482083368) (lf 4362592287) (lf 4362592287)) (node (lf 6510321697) (lf 108863664209988) (lf 6510321697) (lf 6510321697)) (node (lf 139104664527069) (lf 999883785980477466) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3293455) (lf 9445624775231123537968) (lf 1368199)) (node (lf 1333096279248805926) (lf 1026927930309902400) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794243) (lf 9371954905720602493000) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 8117306059743079727116) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3293509) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62125695672361) (lf 8855446045267516456984) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151175) (lf 806241099718197260) (lf 5839151175) (lf 5839151175)) (node (lf 62129856946225) (lf 8191075022739054264334) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164982626875768844) (lf 3375481) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 3825639465) (lf 9298275991627431346204) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715324264476) (lf 806241101060374560) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 974935) (lf 792714902841458708) (lf 974935) (lf 974935))) (node (node (lf 4362346521) (lf 107213658357800) (lf 4362346521) (lf 4362346521)) (node (lf 17114325167) (lf 1080980466318344236) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652128) (lf 135804450734160) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445881521099733975230) (lf 792721500716531744) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 221195) (lf 3391773) (lf 990900775847247940) (lf 221195)) (node (lf 1450153) (lf 1144024269602144328) (lf 1450153) (lf 1450153)) (node (lf 14832738445) (lf 9298185950421209350228) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 999876089398984716) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3260753) (lf 10671562903) (lf 10671562903)) (node (lf 131954281685166) (lf 783712100156801052) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510272537) (lf 1112518859728715788) (lf 6510272537) (lf 6510272537)) (node (lf 141303419363505) (lf 8191147080333092323342) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 1071955128343183392) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 1071938082557263892) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671624773784) (lf 107214463729708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953526449) (lf 8265006131814288850990) (lf 12953526449) (lf 12953526449)) (node (lf 13134604253569890156580) (lf 5903597691702104670220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926889590849) (lf 990879885126402080) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 113261375897743) (lf 3440943) (lf 999907975236288582) (lf 113261375897743)) (node (lf 61027123585039) (lf 1080981571400237142) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 9150611998930776129622) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 8781641047976964751372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12416393365) (lf 3277151) (lf 12416393365) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 7822257242551085383708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900401952093700120) (lf 98415820800014) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2023635) (lf 990869989521752078) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615247) (lf 1080971123154092056) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550840477) (lf 7896161319033439420456) (lf 12550840477) (lf 12550840477)) (node (lf 9371954918371161129118) (lf 891811144321777712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020102025499227619420) (lf 738675005847797786) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 55528894308389) (lf 1008913530592428078) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943860034904130) (lf 8855464075059188760628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504007367) (lf 7305577262904345001996) (lf 15504007367) (lf 15504007367)) (node (lf 141304358904033) (lf 792723699739787300) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 891809487940780080) (lf 1597603)) (node (lf 15503532199) (lf 954870335869190202) (lf 15503532199) (lf 15503532199)) (node (lf 745549) (lf 9371954901322555981888) (lf 745549) (lf 745549)) (node (lf 16711983273) (lf 720652910756888588) (lf 16711983273) (lf 16711983273))) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 1117024662070427760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704818709) (lf 16576544819) (lf 5704818709) (lf 5704818709)) (node (lf 132507192058031) (lf 693632412504244238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 3211631) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 9371909845535072895004) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 806232304564568090) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 7305631310497920057364) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022470681) (lf 878294296917508126) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 1135002771930857516) (lf 8523341883) (lf 8523341883)) (node (lf 8657838161) (lf 120958292295748) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 8191345245313766752282) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 1071953475720052784) (lf 13355835527)) (node (lf 11342766245) (lf 1135014321366990912) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 7449960547) (lf 9445471633052583362572) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 8264852999531353325596) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 135799081828364) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084186193) (lf 6493992582353198022670) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506840682651) (lf 3473785) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 963857187447603230) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 891811143248035872) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 8191147083631627206676) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631641) (lf 878307491728326696) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862469153) (lf 1008923970718318636) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 129754385449040) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8781442900588476366880) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1278093) (lf 3490079) (lf 122052099571780) (lf 1278093)) (node (lf 15704998062) (lf 1026937276360065108) (lf 15704998062) (lf 15704998062)) (node (lf 5436465223) (lf 9150666041026793046100) (lf 5436465223) (lf 5436465223)) (node (lf 68726792478765) (lf 891789697402585100) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429642899) (lf 3211609) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 1008892084880769052) (lf 434227) (lf 434227)) (node (lf 6510256201) (lf 1153057303689166860) (lf 6510256201) (lf 6510256201)) (node (lf 17248952497) (lf 891790796243107854) (lf 17248952497) (lf 17248952497))) (node (node (lf 14832345229) (lf 3309953) (lf 14832345229) (lf 14832345229)) (node (lf 1531963) (lf 1134999473395957800) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 806241101328810020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 9445732846229017837588) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 117660831105068) (lf 1335331) (lf 1335331)) (node (lf 17248559265) (lf 8855392014166615818286) (lf 17248559265) (lf 17248559265)) (node (lf 130307497681061) (lf 7305550241306580729868) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089889) (lf 1153009474127659040) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 5435940877) (lf 3391797) (lf 8781650087062056714310) (lf 5435940877)) (node (lf 11879702695) (lf 1026943873429831776) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998018190) (lf 9372081014206750490710) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135039063399416012) (lf 9445732841830971326476) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 9371783744745506291740) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255152219) (lf 1062947927880466446) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 1152999578523009038) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326807) (lf 878288799225069596) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123829) (lf 9150539916047970631720) (lf 16980123829) (lf 16980123829)) (node (lf 6510338141) (lf 135801497845808) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 792718202181648410) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414894044026257412) (lf 1116999921649516590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8707529812508821061644) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751841) (lf 8781442902787499622436) (lf 141304224751841) (lf 141304224751841)))))))
set_option maxRecDepth 524288 in
private def p38772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc463c48f7924223da8a2c053024602548a2805c81eb0cc407a921385fe030a908c5f70e0547be28891eea41f078c010520d8972109c20288c7128a22f2905c4290866151a904c2870661248e47c8922a40f1e8c34c518188fa46028fec0f323f90f861f09203806a480a1e9c3d3051a0b62902c24922ed480e01b8330a3fb47f406252018c721a628ffc4790a1a16a42b951fd802a012287ed0fd046147ee459866ca3f3095c02851f78ca247d6142825ca17b0c5c37490bd1115093e1278330a3e700f414d8074a3e3061c19851ef8a1e1c0a8dad1b508ce11a484551ed82c6463a8f5c2590661224e18b88ad112521364a2884ca3a30a648e851ad8ca646b28f4c6350c6616fc30051e78e8e205a8f2c251041d477e28c818b23bd209e4a28826a3c70fc421e51e1946a29043e48a3c91d723ac49088b4a3bf473408951dd82ee464a3b1c7630f6d476e14a8330a3b300cc02450a5853242928ebc1e304c1131639f84c4a3ab16a40ec51d3849a03dc024492d925a1ba28e8c6510d55473e00b8208a39b0054039485f91fa217a8e5c0871cdd47266f080871d65471e2cb852ea2cf035c8b351c58a5e239c469518d831646328e1c0e903b5450639f9140a3831cfc07184c4908324d4420484b9096250c45751bf83c6082a8dec6552377194c38151598a1a45628dcc033009944fe39f913ea36f45d41988749102d46d683f907b08da41da83fc46308c241fa8d9ce5f00fa3bb28d8c01d087946be28c8114a35b07ac13151798b5645e28d5c7ab0d5546a61f98702a34f194421e51a38276468c03051a5806601d28d1c42d02254686079804aa33f078c103482f913e20ba8cec03323370a6403a486192422182473c94511cd466628687ab0b4e15da8cbc299232b194487a5193813243aa8c8c65104c5463e0198072a31b026428c8112a1cb115c872518b8e7e1cec2bd5189885a10a48c3c73f0e7615c28c2c42f0522079c12e518382ae07728c0c28f00e945fe177820aa2fb024c0624851924221428bdc6d70d5545e63d585768f071e0c3c78702a2ef078c104517587aa0f8c1985173885645c617682eb0041218e431866ea2df164c2d08fe0a2db205c3508810a2d745ac8b685870b2642528b6d16b210e15fc846516b8b12167c2ca9080a2d3096407b804ea1a711548695167809a012c1ab80faa2cb05f40c08330a2c7085484c491988a6008c02e88630cd915e647c89188aeb15e42198574a2c310d421d8572a2bf037c26151138e760ecc88947b78e761eda8aec74f0e661f0434787a4a2b738740938fb8a2b316a42a548cf919e109a8abc8b111a51d2e39c874a9227251448950c78e72431a88ad11505e945561ad90c6a2a70eb43fc83e686c70b8407f8362a2a30b841b1495392aa254a8a7cddb01123b4a8a6c6252297188c02651498a0e05b4081514786520f9a458c945116145160819143a15a20928a0c0e3227f1234262513d905e227c45c513b80fe4102455c8ab115a2542440c93d110144e605582f4912b255444a51379d163cec03f8df2a26b3abc899c07f1f893c4e0938f12a2633c746fa811f1e2544be2ed8702a25b065c17a512b8e7615943db8329099144a639186770f3d449e30d820ca24b0e541e050b5862e42d443448878e4e0c22410c821110d0bd616f82f4a2471cec3ac87b2a243388470f84131c45447e88c823690df24a4437511d914a24ee49e893aa23701b413d511990de24a449f419790fe24e20c9c1930652065a88bc1251c0924ae41088aa921724a44854823904624ac3745115914621fe4a5887ea2271d943db48899046222418b5111878208dc452886d927a21b2483c955120d249e4948926a21f04b4788510d8bfa0cc2885c72b0611442645083c0a20f0a24198510581ce0cc2424c127023e3c8a40fc81f1091440e174873b0eca1c0a184c2e7061144061cd90ff8eaa0d8287ec90712aa21a287dc7590f6943e632590f4a1ef05440ee50f583c60972879d0ef015d43c60f0822aa1df22d4421c921108543b624684aea1d7144c08950e98936127c74950e78132044a872c15500c1438e3fd83ad0f6d2e360a6806091bf116403148b3922a21de49a88b282b7115c0ad8060896722c44a288de84f709ec18b8877127a2232205c3ef081512ae25586f109652e2637686fb095121e6494887896ff02fc2574b7796ee2e245c684cb16fd2dde5bb8b85099e2de25bbc4d509c22dda870c07300ea013402580e3076a0d5c85350df87d2209445783f9092e017408d854ca1bb0a1435450db8a66436641590d7924223aa86ac3e90896173c01683faa1a7192c21e50d18c8a10f2867c0f30185433645b886591f22192865c5150e05432628c843ca18f1c6c3a550c5850601d2861c0172183095c02650bf86a60f9a85ec94b125922ee4a188baa177005c02650b98d6e19b285bc31710fa42d64aa8888a167092402650b184a20132854c3b90eb242a2418c943106142be0788330a15b250c42550ab909a25144194863923223e44164313926a218a187c30f06260f121b0c2e106c142a639d85690fda1eda853c73d043e0cc2852c47d00f11a8e39d86a32147089c30050a18b72174a84fc335213b0b7c0fc82f284ab036c261424384aa090c1984c798e6a1cdc63c4bd387260e545e9509b866a0f0a84cc5b90be1) (ReplayFast.packedGroup 6 0x128493f931591d649a2989c7730b3a14da988c33b0e894c3e04a802b25864b8c41f841f215a040a986c44b07f14c2e2a585470e4a1d6c38152cf812a4b3a984c765260f0ecc3da53058762045a93fc02b24fd4c0e466855ca60311ec0c5918ea5ff23fc3ba52fda1ae109a41bc923106d4a1e4269286a2cf459c02544df89be132c20252fb917e213a97cc0f70189471e24d91c6a5ef173c85c52ed8066482412192eca5eb115433e52f3831e01da978c82f00b94bbe19892ed81ee4762975c0e3098d42e631c90b8a5d300cc86244b387f212cc27a51eb848a47aa91bc501259e16148569236a5cf0a0c46552e588da223a47ac11f0a0e059c2ae88f311ea213445f810300121012904c073241201d2971c49f258643bc1fc52a9a5520172970c84511dd4b7e2528648a3b70a448ed5209876a482296ec03321654b6e24984c4a5b3058c03952698b0a49a296bc1450132045a96ac09b097a1252969c20300414b460b3846d0ab94b3e0b392cd8a0e040a8f8c18923e14b2e324843ca1fb085487e8932a59303dc90152c783ce0cc2962c88910d208da95fc49d257d4b0e24f92bea583025405752bf81d602ba3cbc4550f2e129c2a652bd83d6171a95dc25d04c2086c1d7829ea0ff11d483f52b988b2019295bc841109d4ad613f90ae83e307c405a52938e424a4a959c27f04b94ac6061872d01894abe0c1847b231d4ab623e91f322ca463a955c5ad0a954aa689e83fa8c9319243238702a54f07cc56652a5812a048c49a52a38dba4a863c8867ea53f0bbc059529d917e23a294dc4b908094a668f787030c9210f294bc29904c54a5646288f286df14741b78116a5270d3c3a5529181361252947c01b04114a36325825ca517242447c85d2a3c7115433c87970f0a47bc8f18702a51305dc916524f8246493a93fc44924fd4a1e479855c928b102c4a28408a50b11dc03a48cb84ae1b6c16a46439196190a941c49f07f1466e23e919aa5031e2c381527f89420fe293ec3b30eca1eea897c5e1225d23262e98903119149ee21484350cf949e6039803b066149de24684c2a4eb1914368867ca4e722d442180b4a4e32144213526f8b9219f2936c6450d9a19f2935c501020d0f8685783e0a4d313f429750af81f242ba923c4fd248d499e1fc9265917622ba931c55d24c323dc460524da49a495a92fc03924bb09440245233805648ca92dc7ab0ae1496623e919ca4af02540928102a4ab0cc4929c0dd01c20082928c41b0099493e04a81028cbf113c3b986c10ce51976250802b089e197c32e853511d64872926c84b2439492e00a804aa49322bc280888ea19311e486452478afe14ba922c0390041490e0ef924186be098291fc25d04be077c1af881b109e041a91ec8bb080948ee0ed80e9015d48e62148060a46f23942975235a4060122919c66d11664872918c43b0d4948be14282d88bbb07942ee522d8272439a915c281066148a6208804ca44f095c16c522589360fe236bc28507ca1b5c16c52238b5e075244ec89d12b94886097802300b9487e24b80c4a1bf04e486f493d8a3224f290ec4a107f9486e3d58812a43303c4121521792461a5a008d0ad0a020044081521589fa223a8efc49d0a5d0046008888ea3bb14048e8c095020d46d61248048a3331ba444e8360a2f303cc02451638a0e250a8a4c27f06610f861f08048a28b11f48c745dd8bba17d42e341f183e22062870c477007e01e286fc0990189426e19885fd8bfa08aa84cc63904e61a6283fc5fb08152dfe20d805092bf11dc01f807292ab092c16d494b80720fbc9074949889a437a4a2c03321c1246602989189287008c8a2493d88f245e249ac057229124ce39a91629093048c42449318e5a2dfa497c735213117ce39a85f28be31cd42f843f987d20fe21fec3e907f90fde1f483f687f70fa41fd47458e621d123d3c7330f4d1e9639987a48213015c084410780ae041a082c0570209100e1f58402880f0fac203410380ae040a17cc2df05f10bce16f82f285ef0b7c17b406f80aa01ba202c3eb080924b61c9909a80bb014c02e492982724772490c8fd2369247623e91d0920311ec8ef48fd88be41fa456c47923312276456889c90e322b443848cb927a232a445c93d1115227e49e89008027227c0094867913e219a42ac89f10a9211644f88449073227c41c48c5928a231242cc8fd10b120f647e883c920724a44814873925221ca487c94b125923fe4a5894891f3252c47f48979296225a42bc94b10ad21d64aa887490b7255442d48f191f2257a245c9210915238e49088e2903724d440d48e1926a238245fc935117d223e4a1888e9033250c40c48db92862472466c94311e11ba649986e8919724bc37448c992621ba2321c90f0c85122e46d848a884f232c21348c79192109a462c8c7084d22464668426911f2314213431791220c5a446c88f062d222e4468316903b222c18b4013903a004a40dc81b0025206640c8012a2ab1ce48aa515d874645728afc49322bd43ee39d90faa1c71cec871440f87de103a3d9c73b0f651eee39d87ba8f6b1cec3da449587e212523dcc73b0f71028e17680a2a1471cf485146018e7a180284fc717213d10361f7840c88130fbc20445c787e6171a12ac73f04a9130639f84c089931cfc26444c38e7e130a263c73f098d47ce23e91f298f3)) (q (ReplayFast.packedGroup 6 0x118c232845f20e23b9c14790589857127427a4b85885e0982129d06104a601fc77345ef88720082129d06104a602247e5428f851e4a12129c24104a600cc9cb81c723b1094e83092af20d6161c12985ef048247622f7c033230241c4957906b04820a846d28da701e203e4904847720b2131c25c86190c4618346358c71170a31b438483450bde17b411b93550ba1094e83082411b4a369ca3282531f964d0c72c807f1dce014407c92af28ce00cc078906b241211dc82c84c718554d0e120906104a63f2ca32805101e643947a584ab20ce164c24e8c22a0e74d0c2434253810646e4773415591c2235203bd06100ee41ac2c6825320e6419c1f2815503b901de0c1935908f60b3403b5467a55e161c8355465a0c2090402891b91dce020c03f8fcb1cb2073402f522d813248b428d90eb28c34ac425480c4a8b700e42054241a0c2516c7e582cb1b4a369c1208ee728c201fc72c546384b6006c08b5461a8b64e847e5545f9f9643942c99066a8bb03a42be81daa8b74184165808301123b9c72c9459a34a515e214806284a7160483042418066094c120916500e1460e1ed9182a8ab00240815453813a05d408954518602081a8c6c1432319513e0a783df071d513611e81e1040d512e04b80ef018d512632594388bbf179c2ef87028d3711dc46c88d1124623342af855b02c612d403c840f04de17ac34d506d88c611848365357885a4d5aa23c463088249fc8ab935ea88b0854a2140f58602082c00d82eb03c203d2a21c5b90be551061b4825ea36314741b691b0a653018c2149328a87f14040908102a87b1134a1dc02707f14f1e25a93c6a873078c1b482608ceb115421d86750a991076211841d04d619b2a1bc1e304b550d61fc88eb0a5950ce45b85790cd150c62f1867aa85f03a40ee542d814212529e2d3c500b950ae20d8944a8531434869539382364e4aa13c4690809509698282f6a17b16e485e5423807e11dc204542181b61312a0fc287051642ba8d8d1b1022d507624f80b6a837006c10553af88d64ebaa0cc15d0195505e29e87250f3d50562b483b90f714cee262933b0985504e3988347019e222aa08c44b088239b28a1c0950046041c8a1805ca8070ba41739402a7a34f4472151e78f1a479aa07c15707154fb605f93eca81b4dac857427b842e09ea339c0d901aa0082335c66b084219caa05d20300415026a048ca3010a332aa04c07d011633eaa03c293052e0cc2a02c1570f2a1522a01c15707be1e541c453fba7f24feaa00c297215d1b3e3679368a7ff055c9ce53fd9096040a9fdcd7d19da01fc65b53f9a7f201f40458cf6a7f3331c0428ca0a7ef394c0428ddca7eb176c8f753f39baa02546e953f181be00829f7c2eb03d647ba615c4b918554fb63968308a7d7374c0428df8a7d34f9c7258de7010a39b29f3d3e7207a01fc76c53e7811601f477d53e589ba135c61953e3806211ac03753e180fa3b829efc4610b0e121a9eec02b27194c463869310a7b71c4c17a877d10422542492c93b12494f6644a8946a7af119476853d5887610cc9e9c73d0e761a92020c04108154f4625c8e48a79f18e4231888ea2f71eac8bd53cd827a4e229e5c163096a15829e4c2690d6e19ba9e3c1630ae54f1686c852ea787234c458927ea783098412e83af05260cc2462c4fd08c223122a7c031080d15262a4842d0a9d038607080d700954efe86b8536a77b1e8c2af53bb88ae018a9dcc8cd115d218e229886300b94ede1ed82d6a76b06140bf8242a76704fc87553b189724ebe0188404a75b14640bd8572a7570b2c12e52578a02495a9d4c64b04c14e9e24e9246a74b054c03053a391d614d29d0c15300bd4e7e0a6805ea73b0f7c0ee539b90aa23ba9ccc82500b94e5e1418070a72b0fe4475852ea727115c03053918236017a9c7c177231d4e3622083f8a71703dc17e80c2a71310bc216938786d2045c9c2c01b04c148e691c91a4a70702649c0c369022d4dfe0199180a6fb085411a46838f721ecc18d86ed0e9519ee33d842f0d051d762b290e2844300848b8822106611d6e3ad875d08794dee1d187a4a6f30a740c08076a0ff106c01c907ea6ef1d643f6879ea6eb1d5c8a85285807e4a129b9c74f0f494dc6388833f22711fae3f583b70d4243ea9b7c6ed0de2159426183290f6d4db634e87b8a6d71bac37b84aea6d3191433f53678eb21eda9b2c50d08f210f29b1c581090d4d863af8260a6bf166435c84868a43121c2908668a6bb1254324530590de220a873d30521cd4d6e11893550ba54d660c181daa6af10ec33e535591f221aa9a9c5a724b711e492d5351884e4d3e86b852ca69b04e40bd90e6a6971ce431644df880a137c26b80aea69311ec0c18072a68f1e442d6854b087619e28bfd17f01654d161f282daa687223c468486790ce246a9a0c8bf11a94cfe28088c4a67b17fc198533b88e6102a99cc5190331432632890c8a52f194494b5217a42e224299bc26f0d514cd694a855ca667126c98a533184ce18e499392f6a19b43340fe532fa38e23ac1fc532da4124cae0c68072a6530a0c0318075085e005c12e45178a2e195421e53278af22242992c47b00e54c8e01685cf07f94c863d586a4a63f463c1da91a4a63b11ec0c7918ea6370944105531588924c541fc494588ee00e44a2531988ae052403053178892) (q (ReplayFast.packedGroup 6 0x1e7422a851302ee24a4a748113231e0284a928729095d0b8e64e8d3505c6022c6a18d809b67078c0aa91da9b030b7422680271b66327c69494f3024e213c4288841105653c402e8d1704ca03cc6b391d9049a08f4a8781e306ca548a6a1cd35103704f40bb94fc85c70b94171802707d2014c6c08d431a4253cc093884f215a206c472802f269252546c34d439af605dc4af8d7501fa104ca76918f086654b269acd350116021c6a14d35993a34d40448d7aaa6b00cc8d054fd8c9653f2a99c30123c954c6216952f88761a02a96cd2125123432a95c01f040d54a62d781d8aa4f13142bd5525885210d43405523866249e401d80970862008293cd16524f1548639f80e306614d2e1c3810d071d4b9e39e934a99c30dd41304c9daa0a4b9c67a950525ce022464e8ce0aa3f11543ce815722b1327664e82dd0db6095c1f0c8cb05b609fc14083e0aa3b0a149db520788da481aa8dc3d705b5546624f93dcaa2f03bc8ec551587b60b42a89c0d701f5535e180820ea19b00b4866522d827248b2926c02b24994b8e01592e291eb119c47a5233889e48ca008c057002152ae89194aaa9431c3ca5048ab8fae22aa9e4c4532791450e0919142a79f11149e7534788aa4d1a9afc46326bd4b0e01592c2a46f048491b530f823a4c3a32ec4250cb9426635b9098a987112ca6b54958892530a0cbc33b032d4276387909ca8bf16aca2f53e58fa652529d8c46b27614bde26d93e48917112c97b43ed87da122a90ec02b2439523e19d948e8f4f0e643d3454f88d6153aa3cc39f28f150462269410a80b16b4a02532388964c8a9bac39f26e94de623e9378a4431144910493d82f624f28eec12523b947ee22591fb07f5543e32591d6a7db1ffc8aa52bd8ca64af289fc34d27d9193606d913e8bbb19342ee515f8e7e457aa82d50f2a09544621a867eaa1f01ec03f86db04ae542c6a1550d82960da4a2082cd071551be22a946eaa170f6c16d550580fe01f46bd5251807249420f2c45504ae1b6c2f1820f24ea08240f081e50cf61e44a8580172a09542e20d8601252618b2a82d505009d54262e48680aa0f144c09f854aaa0b455431a550387520a7aa80c79d29d153fe27e855ca9fb0da49c28110a9f700e48d054f1894253c2a76c027025e49fc87794eca9e7049ca7954f989361054a1e54f7850a0b5aa7ac2852881437e07990dea9e70b94170926aa9e30b9416f8023025e02d2a77c50d0b52151aa76c2e505be128405a5193828a464aa75c11b00c14bde13392f6a9d3144c0a5854ca9cf455c243531782564c5a90cd4e70096486402654e7806e00d4857824300a153961ba837b03a553860bd94e0a9c70d94140825aa9c3146409e8112a9bf192c1b2825ea9bb162c25c84670ab9536e45d800b08095366927849f109e21dca1e54d7893e4c8aa6ac25103c6534e2f18208a9a30d6c3a554cf830247aaa66c501238f11248e354cb8066018491c8429299351a48c754c788264352a62c43300e5485e2369216a987126c92354c1805e4a6aa5fc0b900414bd632592f4a97b208c4a38776a3530fc48d452cf823a4b3aa5dc823128d52e6328825ea583047496054b78ca21b5486e54b587d613f4233888e8c9f1aa435383b90c9e52ce2b487b6a69b14649a650cda19a0feaa58c48d09814b9627e92e48d5b0e7c3ab8361113a1e92353c6ad086a1a9a0cbd48f032e4c42a57c09902214a6e233929aa95b036c07d54ab8f72444c1d6838aa9530a148ca54a78eaa1ddaa52c71705e9528e09181251ce9526e387949aa943199c3ba549f8e1252761a28744a937199c3aa8774a9331a143d25497912a21f2a4ac7070e89524e1098230a9231c4c17a48ab86821c1c3aa83c511561dd2a47c70d05e552364008355218d522e2a085b6a913055ca3d548784920822a42c95326e5520e34787cf0eae4deaa40c75522a151fe1db87b88f4f1f143a787a6a8fb22844a987a492ab1b7c4aa53b5a76a0122a3dc7950a9551e63ab87a6a8ef1b449b4547586961cac1028308a8e7025405a54718dba1e4c33f546f8f3a19faa36c45300b9231e43b88c6a8d70fbc1f89420a34705dc09d91a300c200542148072a8d30ed4025804d01c2459c07b821b0661519e02680e123d55196113829ea8bf1eb40c28576a15720e447d506b82da24d485593e2851f42bca0f415585f609341034077a0c201dc8138155051e41aa0aad06100ee409c0aa906b810a3b9a0aad05900ee409c35880330116023472c8fcb255e4394a0f906b20ce03a407984430b023d2c24e841709724f7c0aa84f4a83f012c3138048a72f144c9c053898f361c0a9aac51302964d529c1c33123b60d9412d535982864e0a9aac369022901960a3938900c931c621c86ae8d3711dc01f895f0812058c25a855c851f106c1474695811a3f2a147cda51289090601f88d90d36248c212869480ef01dc20890610482013401c841720b1094e0418fca80ef41841298e59051e234c473807718e23b9c0418fcb21ca419c221805f023604ec0a68f8f1e9614048ef48c58886231203bd06100ee16847e54077a6aa01dc773535584a63964830808328bd0a3e83082531cb20a3c3588c711dce020c7e590e520ce4d0e2218593090d31c612993291cb101de1298e591b4a369c2be8077283e00cc91c81bf00e131b62d08486851f) (ReplayFast.packedGroup 6 0x1d12abbc02d0b9e099c8fd557581ee02ec05c806108560882ab9c2e72ae30bac105556f8bd2173c524556d88be11848185569890e4254ab2c59b208548f698f8195231d3fbe8b9806283630624aa184410066003c0d88fd308be48f47f4858709725594074925d1f5e00b49dd8fe309fa126c1fc88af10ee22ec46688d5080615742ad848702c61a2c8a28feeaacb12e4ab58f2702b63f8c46ec49b096613d400088dd266722ec94d523d9aa600cc23d9301263a00ec8c791a51ede47ac0b1804901d248f47f18dc3053a3c9a91ec45702b60184793811b0056546424f809521e506c6007954303121104ab2808d2066412c22f858f247a09447fe802d097255a40d880eb1e82056c9999044aad355acab484b2a47b00cc02480e9097255ac7a0815b208a126c27a84b311ba000491e556b8056127c25955699e82126c0ad9044a3a700cc8e9814122e60182ab2c03308f64c0498e803b231e46940b1808d1b163e148f58049261e0a747a05557a8ae463a9c9d393020553c623d931d007608faa0cc15900bd35de2158062831306246bb4c6d81de025c062429b81ee0bf4a0c4189aa86110400794f11c86387422f81891c5e435443b88d524b2393435a8c6c83130624128954329e2390c22f8e1d196e1104019800f24ba03a42d0829b1c9a1ad424388d3116254646f99517053b03dc8ed429b9c3a32dc019847d05360a74039954b02c637cc015849f261e12cc704818b27a10626128954329e2390c22f8e1d196e1104019800f07d2497403a807101ae11ec23e8e4927a239342c786b50c72121c46988d1116222ec6909519080638246f985eb031203dcaab54f18066003c36194f1011a386c01685cf04ce47ec31c919b1c55558e0a18116a9e31b0c2208033001e09440468cad2ac6559492e94f108f600ec0f1829125e6559e1a68206aacb0944ab25563811a09443618033001e558cab2c8d311625464aae8deeaac71104a78847b00e9552e0c691d32a955586a8c8e00aabf035c198555d83c65142aadc021012e476aaacc0ef012e039aaabd0f10661043e03a8431086a11ec010826300e203740875555a2ae4352aa9c63923f5554646988b12a9f546486a8df0aa9b55149ef554baa2e0652aa4d15727bd45be2c7916eaa8f125c1fb533d883645a499e840aaa8b234c4589518a12b11842c78486831b00cc0c69094a3a700cc8e991f0aa87106caa0c3ef221e251217fc24d05fd36ce01d8db2aa7f078c0aa54f1a7be53c2a9ec301283142568e983309af311dc84a400f801e1cf439f8411006610346bc953b882a36c2a9cc579091649646e34d798e7e1cf42088033081a104c6a0808d1af1542620a9078a9d3105472f54cb8a02532a6bbce29011a392a007c00f1aee00cc8b883ef082a36ba6bbc41329d235dc0468d3ea9d300cc1f79170a9970484297533181ae0274875400f883254242088415001d49c6809900f1ef23ea49388f2ea42b0fa4998486783c654e2007c3e9205a397c83c91b9299651a4225822d04a2117423d847d201241dc83d8267091618e44338911001e348490a94e8849f4f3c468423f847e093a938c63924e1219e01685cf0916219c0fe553986d2096a17fc2ff040d54de0b385070ab954b68068f7900ae059c99a527180ae141c93892ce86270c4c00781fcaa47225c40e5269825649a2a88c0990286030a934c4a124d14cd627e858526694bce19891db25e55426208847728d1348602b8d20aa0b0da41c554f38b9e099c33654f1811a389aa76c03f08ee10248af894aa9d33e4c0a49074821f0ec40878194a8d300cc8c7946923494cb646d8910a5af144c96b52159242485483b532b893e3cba976c49f1ead443e0199170909321248878129025e3daa887c849221e3c5a94cc20f06fe0b6a299c44d004e049c29991cda1b2017201dc03b265514ce28081270a654566216843b0cfd425639e873f007e103a7f8c177022919d622a867b0cea1a027f6c4630d72167c2434dc980ba44f41fc4dc3a4fe212c92b4d1d8936127c68e4db981e647626d6d27f227a48826c3c64b0cf93606231845f1fa935ee7f8858d1fd50a2e2c085991fd90a1e12b928505160a1c4af847707de00cca8b91d922e203dc97695211aeb1cf42074d4388aa4a6269ac4292a2134a62308d218a0e223a68bc6db2861343628084fd1f2d33ae23d80332659327e325828304bd327632582832881252617382e90719214617682e9022d213e06e80d7018512062c785a52129109e0b187a10abd0b960c58072820f54140838cf5193a5414083808b19d50b8e09f8177239a43aa16ec24d0091041e1718d35020e022c6a1879d08aa055c8ac844d004e36e4694850705ba257c8c78dad08ba10cc23e95250a9a152c6e185c9092e15f42d683fd1b9222bc3d184b9119a156a16ecd3505c61e7422a815722b2041c0458db91a8634a42838033193e0b9416e82e1089a009c0b1817d02122144415842700ba09946b38db321f1109e4278877215a1154226802700a6016c0918d17234210444a483fb08765422083cc9d1a6a0b8c3ce845502ae45646c382e505c2113401380531af600cc6a18d210a0e109c084810702c6048c8c78d0d086a54948d0861928dd109e23083e9109e21444268877084e23cc31b86810b920fec208841309021a6c6ba4d4382ae)))) (q (q (ReplayFast.packedGroup 6 0x58c86a88af215a4eec81c925700be056479d418981c2003c1f481890896063c92c80dd230a515c8c791a505ca058c148841b1b6624848dc86390d6e0a74abb900d0b6240248078585097254b499a8187098e29b28dcc921230a404c83d908b21aa162c25c88af119a54dc0328f9a9b674c7c2258033260200ec8dc86391b6635a47bc833123d606c402480f71e5d46e66e28f9b066247ac0d8804901ee3d5a8c2cfdd1fde3ea214ec44b07d2056c98c927121aa55dc4578639215a3e6c7ab92cf2115037601981e300c64614214842b263e463c8d2802101ba0a727f7c6391b671adcabb429d9b660a747f7804885cb00cca3486f30dfe45c4ab78d68831f06240708033001e063c71a90d5116e15e4245919b1cdd063e07081890066003c17284771296063c8af916f883610220c7ccc71c4645bc6fc895f1296025c0c7823f250a0a44aa5516f889606c47078f298316257a172c18901c2388c225800f1cbe09441728e6b0b1612e446e955d1bf12ae602b8ab89aaf03dc90942e5801e03840c48251198e388c019847b05ca37e46ab8291052a552c0394d5788f64692172c47b089600cc0d882e51c1d2ae628392952a6d2376075956a8363025408e92e2831b0014856943e831303840078e6d1b7e50ac7ed9079031240440169259211e11a40c690890b1612e40d890830892126c27e931507f212cc0cf9303115d06c60ad93191eaa3e640b3930e831b11ec980918f1f32058c9878f5502b6420c224849b0a0204849974189a0f23f6c019925d01d20624844858b09724eec841844911b906266df847b007653c48d28fef23b503860079543031206c40c680e11571353e28093ce98ef2fcc7dd4ab980be018c2148457028e05648c78fb91ec63c6c0b18dc281c3063422083e90d86038492c8d81157203a48b78d571e523e9c7d68fb118ee353c25c858727be18e498c80ef11a616c47d584c714da2312794c6c308824354abb88770c7223549ef8fea9aaf03a4361844107d211ec980803b231e058c794815b01ee46e4abb86391aae476a8dccfb11ec23eac02b85930a02093e12784869e531b0c8dc90d52aee22bc2128639215a3dc47948dc3012a4e4c7f251b99ec23c640159519093e370c04a88b51f56210c22b94eb015d45be3618d81088200cc1f49239234a01c408d847b01ae45bc07d815b028231dc86a9577116a18e486b8feb292a3f928b7c0d701d21b0c220831b01ee065498c8d4f21aa55dc45a863921ae3fac7f293a71e51353e2208fa71f5a2fcc78c4ab9831a1b0c07092591b02110401983e90092012ca0f86210c520964a2c916f1a9e515c8c780e3030e31dc2e78ab91922137463a519d8c7255da6a7d1db098e34fc8b88d4f097229da8b7c03300960124314941f08f600ecabd870122e213148b3c977153e433626e8a7698ef3eb47d88f610c72311e6908ab391a24f7a070c03324ba311c63b80e1008e3fbc0f18ab300c6082410380d508564b4a63bc03308f600ec63b80f715652fce2c38bf2a12b22dc2bc866a98d7173c8664ab3852a459a4b0d4e721a90a7610d824d1b6506362208033011a2acc074829d0d7e1ad40c68961212a056c07b80ef22de31ac8ce8fff209a40d4823802d0972126c259519d88fa45148f991f1247942560c6829d0d6a2acc074808d0882496484a496181d211040f680e1008e25840ad80ef22de46748269035208e12e446e519d88fa45148f991d324792586074844112c2425682690351e8616845f9c4b92ad5258623e9145263e035c0ca84c701f64c64199834d06b645bc2d884ab16ee08e4438894112c2127c24d8f3c92c331449888bf2831b0a7435a86bf0d622acc046803308f600ec8d2818d12c2056c07b91db18d71c0437986ff22e2357c6c184a90bd2173c24d8a5e92c311ec8c78163260231ac7c3930f1e85063623d91a5007631dc07b818d1b1e476a0c6c251237211ec8c7931d006647ccaa5818d22e2364c3039320853b2acc046844100660fa414e956d233a55f492c93bb2ad2555c46988d101ee22c486a8ffb1fea42547fc8fff0282026427e80ef097248e411093cf098e2582aabc4412ae255a28ced19d01ae555a8cec251188e0a547f7803322cd3fbe1a6919e988f469421a90f4853b0234559803308f64c0401d918f234a058c8ce8fef053a311aabac5cf2aa5311e22085a1188e117c243957191a622c486a95191e55467623d91a500764c740198c7701ee459e1488db39fde0cc263bc47b007603ec18c847b1b664692635c47b2339311e7be930f1e71063623d91a5231e00ec98e8033031a55d4ab840e1a8ae46e411e8033263e463c070819523a6459a559c08d00660124025925d283e1854abf86bf0d6a560c55994570d6a463c8d28163030e311c86a88af119a0a6482690351f0e141ca6e4c4785323ffa559c03300960124314862124ba131cac2842908fa01848268fff206a168425c85cf18ee2acc63584e90b6214fc6235585a63e46948f582991b1d560e019847b2af645c46c98d8f264310e4990557f8066012c0248621283e4974abc957b2afa47acabf9556ab030274010557faada11040c3909521aa173c43b8ab911aa06e42435095aada3fec7fa8f750b1e425425c88d1119a54daabed457263d55ee23d931d007647aaabcd1711abe173c5475119a232) (ReplayFast.packedGroup 6 0x15e449194db111e14149e481770a0601c4137920729790b1e80986b7255e403c6b68d6904d200cc226802707d236e4079822d04b209148b2922d00e2536c137882510f60b1c02e83bb0236074a938c03305ba4abc1f78d79221e49c2ac6d19d0b9255840239176aafb55ac27b80090b12065c0594641aa72003c32080872af9561e83f9008aafb3f6c92c95868c831904a9c800f010e562a905c429086611ec905957d0a99562e7ed95898b9e3ea2320d539001e49643209583010e561e13480271a8a3f7431c86b723f6104420a89451f9d56168ed810eab070944abfc5c922ed1906a9c8640a47b00cc91e441d8b9e107296bc36925ad55f63ca85b4aaf74b94a2c903912523dfaabacdad2072046caba8123085210cc7bf854b02ee04541ba81d8aaeb36b4091903905c63dfaab8c1510a913fc609f85131fe1218e097877310c555be2338d20aad342247aa90111f3209948b15561806642c2a6dd01329b63de2aabd08b0916403aaa8cd691ada47aa320c00f010e3f6a282c6410a0a223aaa7c7230bd1552e0bb93beaa930d24198554581123ef2a9cc08b001d54b60b1894286071054816400f801e4e8418154f1882a3e4a926c5012499485e02b8507242d53ae95b80b4a8af125c99142fd85fa032a181d4570606331c2088415128a397aa2bc00f27424964a2b8303001e39b47228e0f1cde05dc31c86b72aee4efc71a5457801e4e84a2b54db8c7251662368d20a8af0c0c7228e6d2822003c92c8e6f0c721adcabb8e3528b2257c72f9457255e39aaa2bc4690c720fa4a2b5459860639b472292591cde18e435b95771c6a504400783e9030639ac23694579a4222bc94192391bf14a0e01592829fdf40348428fef207150fe0198070a77f50e41b4813d087604529c9d31f2736495a99ac6b52ae92ace230844107d24cd469086b515654d8e231845f20694cd61f48f871ffe348445790d4a65f49fc475931ea643058c4af531f8a021284092852e8607003c9d08302a63b455c9c65303a15e4a2e8f58048a1f71cfc39d85749a3b47cc9bc847d05ce0d2493c4cd18852463a1aec2fd06b90c0e20c8302999b11dc205895f0bfe06040be8bf3a3d642bc02843038606392c0078033255e39245f98e4700061ad48cd8e4c97e70c0c00792af1c921184725844124b2393435a863927be2fcc4698e2f116248e4a8c8df297e7392c1f490d5115e3484704818f82ee4d52001c49b0b2611041f493df11a622c40c7938d000623125ebc46126c52dce3f790fa91fb05dc9d943038882003c1f48033255e2dcc361830311fa33345f98cd11b724684079930304b20914956916517ae48b49ef88d311a222c486a8e371c0e1abc71e4cd18882553caa4931c91fb0c0c5b986c3001e4abc01982dd233a03a407980f1251612ac128804d0836131c47e92ad221e334468e8cc10972296247ec44107d223f498e93df11a6234445888bb2ac2546431c8dfb1bee2314003929aa63b11047398dfd0b264a7ea73927e86072dcc361800f255e00cc18181511b724684079919d26064a7c17682e701854c0e39f86eb0dea35e46618cd3196617a425c85cf0c4e31d294fc00f060603cc01991a11b7205449578259048a106c8b2807103a60ea48f59559296231b2181cb73001e4abc019830323361b0c2208bd72aa24f7a5f9c6c308461184abb8e388607003c8ce80e9255e00cc2208251009a106c1818cd1194a2fcc6604303801e00cc957919d01d24a2c07882dd0606384e8ed80708607003c957919d01d24a2c01982dd255a09440268b730d8606040bb81c522ca071c0f08e130606161c5c582bf18310c0e31186190dc2082ca028795060612bc40886fb0f75384e6fe8e130056546424f8095116a210c94ad29f28994a2e2208d791986329c5f98cd2a4e30fbc23b928512be06048b28221044e457c207519d8066497216ec0f905b933362208cb119a2333486a858108c2539a8b6d4db115d2f5e71c919d1cf92dce00792af0066110473d92711c7600b45b98e7509364e3443b88d527be1af48cd8e8096e749c471d800f005a4abc73d8cd519ae11040ab8b7311a622c4a8c938d1bfe125c6dc80f318da096412291eb22ca0f3c0e94b738b0e4f7c36286bd05620b141618e831d020f7c2d6879517ae30445b9862922d949c60079271255e39ec220923927be55146ff527199aa335c01986bd1d0248f69bc91f3215e497291cc03301e64972909c4970965474e24f8f4ea373006c06151a58c7211a44475185893e4b026d9c3ad0f71356624d8ff891bb12e446e4d55a4fe128409593bf1169353e0b1855e8fcf476c12e46af80ae353a2f8c3bf0f461f9a172c6390cdd063e21288b111ce0fdc32d852c831317241fb410b8b724a2c2f840e180ae34a206ec90f121224ca007c00f01ba03846658dc11afe042c6b690d52a7222da085c6f7065e00cc08540e181ba003c0c480e100c610a48c78163031d0a762be8486831f4eec6c2805f02b2051c6888dc31a49038637b832f0066063c36180e1011a356431c95771a66042e0f1805f00c610a4215918f0042042c0ac80a2831f02346aa418981ba32bc0468cba81c311f439d873d0532194435740dd801e0fa407081891c8a40f42259259207e18e406e8ff721aa22bc0c7903b08da34840328f7e831f11ec980918f1efe)) (q (ReplayFast.packedGroup 6 0x15f42d48921090e3bb494d8ef8aaaf555c12b80f300920054079916d004e1134ab488b9105e017408d80c501864ac425482e70dee0f6c0ee81d30b5e0614abad38b240555a698690d509363b1aaabc25701e601248fc95530c32473aaa9c2572a15552e2cf95458d7e121a172c6b305c954e62e795118d66554aa76d2650a9d536e31c94a91df950ae2088249009a00e469448158e721cec40a5399a2e242ba41dc2491b6a36dc0f1828104fe055441d536382f604f41b491aea5e74bcc0ee510787a6441a979c0d703b14b8e24b9404a56b37146e392b4a42f42146d68f56a2db0f9436f90f784ae0b6a829c7690f42204a825c45f083211342c994e729f13fee1f286df29ed19c602988b7115e22e42bc888f105e19c4291805c9f0b18e435a866e9eeb173c6b0c6390d6a19b2694c419082a3bb263bc4290ae52ace07990f6907742bc91a45cd8d6a121a23ac6350c6616fc2f442c788ea17eca5b40b38bd652da048c3012a21003e1638091001e4964828400f81221734007883b058e113481e80b31e821064a8c80891f7a21dc46a88b521ae127c7f6905307be016c957904b248e41140ab85ad128b50143ca81dd227e0e3a41dc091058e003c226903d01663d0420c9519117220bc0448fbd004e36b402e90450246063c7c240b3816600cc8d0841b01220b1c05992af1b7200cc6c58d8d1ad5173605982c7012240f420c800f089a4abc8ce9239209603a40788f410b0e55ac93884b9206502ce1638091207a55140074091858e003c2268091083202cc2e6883b04d63caca8c887711aa02247d18033255e466c7fd8d291ffd20ee019919b10764abc20c844d004e2514a8c8dad117221dc41788d500ba046c0918ab3208e063c7c34ab388c63dd24a2cf2b266a3d0a2e6c0b301220b1c007894518ee113401392af233a2acc07888af116a21dc93888bb108623548cb85cd01d2106422680271ac2127c02d80af001202548b69035253641328b6c6b51eea4f7c0df93bf1f0531de92c8c769eeb1ad47f693df090e413c7c1857d07be05dc0ec4c77928a4abc00782c7012202cc20c844d004e31dc45c8877105e235402e8d6102463dd4aa58f869eeb1064ac188fc9ac33d0c79f8d298d6a4f7a63bc091001e11340138ab2928b003c16380910166251420c80270112016c78d80332a32127c0f1925d116a03a44218251016e0bbc1034ab38832560c1fd4945928a022469b942a928b1064226802701123c6c7da80332a32497445c80e9105e017408d81231ec6240463b40b381221064163800f089a014c1f480b3128a2acc1358033255e466c7fd8fff0d6a18e49ef800311a23fe469489291ee92ace00782c7012202cc4a280332342106c00782c7012202cc4a28db9045a03cc01991a1089a009c310941f04b209148cd92af2ada10645598fff209a40d486a8c6b097245b2559c0f3255e00cc20c86b50c7223f4abc85cf1ac23fec8b2922d15663dd24a2c83b04d602247d1483b883200cc01380891f46173c41d88fd8d6a554a41dd19b1f7d19060f195848b9b465c9b140b384a25572048c2c7001e113401380911fee09ac0598f3b298622e4417805d244204a409190391f6e063c7bf40b3858e02446be8641058e3fdc019800f089a014c1f490d5115e466c81f863901663edc957957b207502ce7fb826b004e113486a88b9105e017408f812d1efe4b5c81c4091858e00cc6bf8d7d001e173479d809103c6465c0aa903f0c7202cc2088415205a11dc204840b129653b42ff80df25e502ce8cb903f006611341f49283115e016c0598fb7255e552c81d94591efd02ce0f181b125c63dfc04985ef2871024679d8d7d0c82127c0f6844d004e01a49418dad116a22e481c884311c620bc02e812902463edc0488f7f233a55d441d88fd01d215f4440809309f2523c05945cd858e1732320c411082a251481645cd9afe35f491c803303c6043c17f91db01de497207ac14f01e90b1e00782c72a7219042e692af089a485c7aa9399082a41e44af816302ee55a29ccc00f058e54e432085cd202209942268027250636b445c9083105e0174091818f1f31485e9578dc11b7e3fbe01991a11b72106c6b5c259048a459403891db2ab221ee260848d029e31b22e6d2af211237046df844d004e07b48ce85cb247a48e407480f1211e3d54938846d093e4a0c83c88af116a12e445d884311c655f42024503824651649cc42c78c8200cc0079539058e466c2818269255e00cc22685cd082210548d0887b1acf11dc6bc928512be10241da829102fa130c3808bf290f7402483d8f4f217222cca6145cd8a0609a4226802707f622dc45c8579105e42e402e85cd1eae36b40918fef031e3e6a2e6c3fb116e15e485c9013255e555c45788bb006646846dc822d18d6002c94d841b20f5140e019919d01e6172c8cd85028b971044ab0450384d2113401383fb116e22e42bc882f217201747ab81232a963e6a163c641255e00cca9c800f089a0fa42e782c708221054ab090092b0e403c23b928512be102c809826f02ee17ac31c86b7242e3de2163c5cf001e09a432092af2a721134ac68d691ada403c163847d255a463c12c816302ee36e47bc91631e5d0b1e95785cf201e35ac6b385cb0b9a09a4019844d00a60fa480986390d6e11b4163932b1e5e50f46d688b7115e) (q (ReplayFast.packedGroup 6 0x3f7a6b0ceb31ac23aeaacdc6f30e95565e39e87390c654bc604483fb1d2222e409492f0ab17095ca0e80272b16563403d80892b1e173c77e86392a2247ecacd8efeab17095ca0e83d30cae009cac795971fba562c31c951123f63f7cacdc6b12b330f7416d5597804e01fc75593351d75565617382eb040d25561ee8954a5bb092496e92050c3244f2a0ed41d00660f4cac9d2e9050610d423d80712882097c1b2819501ae095c024559185020f341685587a9c6480a86ec65121b95076ac395912b260924226802700b601ec0448cfb19ee50747485593ab22561c12483d3089a009c02d959300fe35246a2941d1e41564e1248e8719ca338ca0ed20503c617240aa94e3040e0fec91a82ef116a03a4421941cab23555cac3428d851a0cc2ac7c6d5050a0b52ac3c26b2b0e563603d80891d89561e13583d31f5201fc755539782964e5aac2d0c70e961c7c2a6554985ce55228c8c285232155ee36f957aaaff1ffc949557b87ba0b4aab4c6df07ba0b5aa9cc3e50dbe489aa15c13d03a54ad617482eb04c548ce36f82daa27b0a0c16a51078f46315283bc419082a41da80acfed22ae4a0a6d7c58d090d0f4e1e9891b84ae0f6c14182d091b71134910913d2439221e857824326a11a5e2e792328bfb0e2c4438384883b11bc44742e58ee60b921e9d5690d2e107420886d520fe47e4861825707a603c407c84151b5e36c41989203220e17f234bc41d0d2e236c48d9553082a41ea48dc8db0d2e10748b692b50d66009c22690150c72107434b88db12361724336891510ee0ff420895531d9610548e952b5aaa6105483e491ba40a1a5a46dd42b0d2d20de45a8843016d1a5e20e8411106e55a434b825723f2430c1ed94e3256a0b4234bc5cf202a10742088657004e113431c95390cda244448a891b10ee20bc02e811b2af611c446d841107b62c0412b91f921860b44a71826f04fe1a5c85785eb0dd61bd439c957d8bd218c2abdd4c31d963a4241bc837083955e600b804aa02b341c80a556988321072a9dd0d70a6948661379206a02b40540f194e30496107420895692aa6081c173953b243155a680a942b883a01fca1555538496494284ac0390819405620e826b106f554c1ed916d0832404c80a86b304ae0b4441b9094aaaf092caae555388323b12a7ac26f27c54926924927ea9b703a405b535184fe0b42976c6390d6619a290bc4fd0a593dd675181231d213bd632894f490770c04a6d441d9eea10748b6883b04d6095c77a83db2a160b4436a807f212b0f6c226805307d235b480a8d69201a404c24d85950ee609fc140863908e24d44857850109fa3de4807813d02f6074a77ac25704d60f6ca8582d10d621b5403f883784de055c1ed8d6d202a35a4809827f050218e485791f92306074c20d85a902c6402480793e3106e481a580c2e705d20e1241dc24b083a45b441d91770496542c30c90b100a2430c01b820705ce01fc6e694e3215d20ee125841d089a485caa986b107b642541688b011dea18e4ab488b70af201fc41d87732afe19a277ac44d1dea22d486b807f10763d5c97687730b2a04bc29b4ef5804e4c3403f92ec9603092c7ba841d2aa61ac41ed82d104de42549289217004e11340ab91770b9218641fd88b70af2248c03f8ef50c7211c490086690f8a016c580521784961b54a854f759eea10748b68027242e341c03f90152126173c31c91fb2a731ac4aa9550d8d62542a90bcd07004e10747ba916d04ae0f6c90b80f3029e074c0ee804923fa005401b8035092e4e2c06192b1261a0b9c45788312a1a16bc25481850dee0cc2a86c0f304ae0124017814f07b6074c0b1925103ba16a4490806f04de0b4290bc44d004e01fc99588b70af2543490b86b30c72544433785cf0ee64032a86c027089a22e4417805d00fe554c35895390b9e3414a8891fb0ed23d5c31b81232a1a3e6aa9cc11b116e15e41ed8f2f2026048c31c8f790cde1da4a82532ba61a435499554dba37251427bac027083a554c358807f0daa092c8b68f75212618e4abf91fa9eeb009c20e955300fe1b541258f75212a485cabf9510a12b092ca6b80f30c3247e27bac24b24a2009c20e955300fe1b541ed815705a209bc8bb85c90c32544402880f31deb41ec976930d115e20c445d93e32762058c8ea908a9d9b05448fe4d0787b6341a765c0f323f1341e36a94f69a0b173c84a90d4883b45b422682572aae10741358d051d8a3b34abc950b10ee1b5446a8fed1d95341612b916d24a2542c35886d51a0a341c226956922ae3bd2683c25719ee33ec7874d0584ae34146838f0f83c645dca71861924311076a6d955722da009c2269579116e21dc2bc88d52aa61ac436a841d1dfe3b14a9c8efc883b11347878fed0b3e3b2c20e84869e1f3b347ba8f0eaaf343549418e88a9b7555c12b925107b6542c16886d504de542c358916d004e1134ab488b7117221dc491882f11aa0174abd8ef529b63bf474891fb240e048c2e48ef92af23a8a77ac59f1fda121c22f8ef4aaf7009c2268eff1d2e3c3c9ef812311fa3c2475485c92af34a3ca705569804e1134abf83faaaaf095c0798049002a005caab826b2ad2339c674814f2716538c91a5569802e095ca28555784ae03cc024802f002a4944013844d2aae05440628497261a22bc43b88bb11aa554c35886d52306) (ReplayFast.packedGroup 6 0x1da43b98d5b07ba0e1a9d4c2eb05d24ea2ae7c2492b2957363ce8948a48b10640d841498292214269bc3ef05d60bb49224ced9a6e33b404495cd196d529e38994a690a3144c42855cd9ae2572e46f800e99db33b40418d36aac71144226905c9a8717846a1400d800e00349e7436d81320db4ab147ad902e204c3a487ad0661572684385852119571e0958e54ab8b4c1417955a78896569aaa3c5c92a8d340646988b11a014fd62f093f4850f104c14355c38dbe3092ae0c11f1f1956f612583012b7956fe219854cab7b032400d945091bb113446e55bb888623144698bd6ab7300bc20255b7906e0fe2ac6d58d105107be0f78818a6bf110c9af559382ce4b3c2839592ab6b058cad455b38132558a172c44f05c956c63b992ecaa6f0d1411850898a26052c84449198b922462943d537259d493e2839287249d56be23d9428ab5b04bc91090d9274d4ba621892e8ab5705dc0398433023156a623487a30b1212e42b055a788a6111472955a588061a1c9ef5537aa6e23ee42a88faab47004447252a3886a10a495155a193ae07dc4f1559f81b6131aacec5b5191500ee23d803aa66b00b499a4ca9995632a41984c7d8f4631f2ac9c84d11e6157a660c4131981563643b83fcab17166c2c08e2691bb11042248e688b17162c46e558988c6118473e5517824e4e5227ac0e909e9246e48d9588a4e305f4938542b82ee50aa977d51725dd56260199592a7131b74acc47898f124e22998c14b266155f639c873d0dd61bd4abe44818b361202a84c59d210154160968f50a9eb34d403954db88325422947c4a50136031211dc23b251d4ce699c8116848f127c24d8f5a841f210c12491cf041e46d417794da8477091c11d8330a2fb125c8be5473802e538aa2ec13d29f94a6609e9504a3ab49fc45a90d7108612846e18095263e058ca2e80ae9de704f40bd94fc98a3192c9054acba5364994941490185de51ca33ac3fb07f2172424b867487af055c1ed879d071e4bd4a3a950a86bb095c56586db06ba11344808ef323aa01fc03d94631fae04bc93f84a1116a0b6c86b83d707ba4a642f08fdf1fae12ac2db874b0b2a14dc62887d3189d518e03f807b1e413bce9bf8aca92032b2c1ae91d526fe3bcca3189011b5a022475a5463a6fe095c36d8ef309560b6c1ee8d170b6e1134941805b116a210c013958f28c60224ac68eff01d6127c2d180b703e62de2a31ceb31d6a3af4a238ebaa5331b6c12b82d504fe192c16d867b06ea523431a862d0836563c13081eb0c01475689e8aca8143028408b4ef39d2202247434d178db6092c2f192991a2d2b2e1ae8ef315960a1c8ea807b1fb547561ae807f1de542261b4946295970d747798287089a009ca7a8acb1b5a01fc8419283117220bc02e81231f320f6c6e08dbf23752b2e779825700fe542c02d844d050e4a0c45a90d7108622bc45d8831116e248c24f8257004e1ac436a86df211e424423883db15960b4484184ab04de1654997852f0a6e3e64212813d0d321f145814acb84ae0f6c0ab82d104de422483c841b2aa647e4565901101d207cc05b5089a7c64ec40b191d5211153d6143807f1ea93bce1438e95050e3bcc77d4f0d86d20462779c2871de6022475c4ef3850e3bec2268287250621dc46a82571de6542c35886df090e167c78651bb8a26055c1b4940f022e1e243cd801b014246ec130541d82c653d2323c6db0cf619f493a82db05aa191ca4690a30c594ef68aa948d03b94dfe12b86db2a15340668083faa6af059c7514f0b88761532779c46308be3c2c83f8ef2a6570264978c139018534062e48d8686bb340403d835d1a01452614094de86bb095c143807f06ba1b6ca858d451a92232c8a482daa5bb03bc91a435d9fb636fc6e0835c9a03340412b828701123bec67d8cf70db60b6c8a482d49a030a1c12b8d010db6542c16d82d519ca338c8a4c3cd07ae48d407791489a03095c67f8eb91a020d76ac88ecb01e60f6ca8592350c460d72964d3570a3644ba909c77f0e05482e3ce84550d01482637b84a8a27b1b6c7d8c64b28dd3eb632580cb06f2098400d80c49af711c4283816d277935863ce867499d70134964805092033a446d68ef691eb01fc75d445da5261d2c38e820a851b095c928428985120a32143cd6125ba240422e8d61283a1134013828707f622e4417805d0252047c096825726fe33ac47a8f5699d7095c9bf88f5210a4b5c7cd48f58c7247ec358913c850f173c143890108ba507422680271af50a1e480845d04ae358401983d3089a009c143951723b2402407480f71ad235b49048ceb201e162c25c88f509663de424b849b0286482c8064d7b9e5e04a402e882910ee4caa480c08908bb358496e8d61283a0f4c013845d2b12095c9bf8fdd2a223f7c141957a88bb095c6b0803326fe50741e9844d004e24041fd88fd10ee235414180752af60b5422e847b0d6235ec24349019ac24dfca0e83d30b9e3ec435a92131e3211340139519117221dc41788d500ba4f7c08d81231f5a24047b052139ac24dfc1e98fb10d6a34cc69882570066113401382872a2e47647d380e901ee412c67592091f563eb40ae85870972484c9054d619ac201ec6b0958b049250742268027240a55742e492f09ac3562ca0e83d3089a009ca5492050b920fec45b857912aa358403f8fdd2a22))))) (q (q (q (ReplayFast.packedGroup 6 0x40da0a0c1411a423b720a0cd93209244ec81b92851c9e354c7e082e31e8a11dc8c7939b2a82058c08d8141082240ac0c68f88a50b44ec81b8477007e364c82490410b0213f4044954100e63f04208817720563e2424d80272a2d365607980390836012a6c9d04127b2393c8158d93001e58926c9c2e31e8a44ec81b94ff1f824f647278d931b2a589422a815101e64a3c01c83ef1b7211dc94295dd00e6086c93c961106a2032c55984a70a724b2aa7fd0412c5a4f6617193d8a73f4104220902aa2770b8c7a2913b1c9e53fc9cf8fc0a9ff44ec727904101063b741718f4502b24e6e95c939a9aa70b8c7a28d532737003c815513ba08258941ff855105c63d146c98d95227600cc6b5cd6b1b71384ea8c8e12a51705b492748fba4ae23eca7f513b81123f02171c2e320553fc604a802b024643cca1e4d2181064102171c2e32c563f04820939b2092491498c8f8885c74104220939b209200ac6c98d951a423e24289813f28a644ec76e92af00660b8c7f88177209e11dc0389037075e104c24f84b90b0e12cc074928aa2774e6c82490e52276393a690d39b20924394727904108820fa49f288af00fe3b74957800f209e11846908b9b0c6e1ac4a375633882a4ec29cdd041083249fc45a90d72736164c98f80651f1158c604a84df265d4e6e72780592c564e6c957913b1db958be135958ca737413c27e8e4f025e1284226802b2c5e15fc9ca51d1a3a24e6c98f562f88324102b16c0891c9d58ae7e08e4f01124102b14c0eb2581589e957962580fe3b72af8c07f0106393c9d08fc0abb7058c92b4c6b889631aa9ecc15b1e89249649286c8a25b1d543ba93d922a12f0610982ad046d2efe10d95f08ef31de4371877c87970b9c1a58330878f0f2c18583c696871c34896931096830f0c88e9310967f2cfc5df8b410ab22f1a59fcbc1167e154c5a14bc18aaa155c5e0539388924e4aa1dc44128755636226958ca5571154955524588824912ad8c44f2b6156b622895ac973710645cd556f87d655ba98fc449263d3e162228f84a65f11249974bd788862f5a145c59b051522ae1c988aaa49b1124926509988e2426269dc1531a75439e04c90e6a41f1c649075563873e576a96ac51525a955662239562aa3300d4aac53e58832546296dc34527c94876224921ca4ef038c93b40df81be4b6a6a2cca11a8936fe66a8dbea47f015c91f41f1805207c2120c46d04814c2e21d930aa38f05940c6c5970936112428091c7272a063447254c58132439c6ab53b988ce4ee2987c165261d477e221859323bd4a260b685070b0e498a92dc03302ee531494452318f56496c23c9230985715fc61556238822102299ec03926795886466869aa34b0fac8d2517b88f245eab0fc25124a1587601c90b0ac3700cc0be9302ac33213492b561782ca2afa6a1c5db1a854c9e31c932721714f2631c93c8ac2b10d433c543b882650ea93bc56724ed584e01591d4ac230b9c1a59164ac1f03cc0a781d2a1b704bc86d9220970f305c15f8b86ac1b01f4746560ba526030a9e3c42d08524f8c9e393aeac1314042bf816d24c5581e45788bb275d58161b98260ac071a841db87b4ac030cdcaa655ff802a0132afec07d1e7957ee24d859517614066132826920313c06780904300fa39caafcd5ef00ed57deafa8e55093a37d2afac49f093637eaaf9c3b5053d57c61da952089870c9438084c28bfb0c6c1e783af0bf95636013958d00b957be13582691fe557b603b8e4104ce38c2934c44924d157ae22484150afe4cbaaf4c1cd0095579e28981450a8d4ee625c857f29f24ee4a7f436d8a3a0db2a6ed29b24c25372af2d34127614aae3c892aaa76745642a5521b8b9219ea464c17b27651b3e2d5921a8cb71e4c36745bb8b76196c3a888c8aab7078caad55e392360d72931c46f0972498c9d7487b90f6131aaf0c2230041577e1aa871d10121d2aaa6c2f3260a08d2907c33901560bda06ec7350b7203728a0cd350d55355e25580991aae48248a08b892406483c05f80ef066208fc0f0820b00421ca48d4520f89560264904914117124ac48d4920ea4131bac90451418e021bcc2544b9b888255325b2c3010419036606b80d900e52d6e5cd8b5b054e2d925cdc2ad056a2e6a456c50d24b6450445655dd80ea0ed403955db8eae0d82aecc49d1e95124e24980df0145575e38f874a9b1732846cd4cff99aa32841e991e499ab335403f8d8b275233fa6c5ccd50116246c9d48d8a99ab56ac9d48cd4ab574e8465051ab82b605348d552f185ce0bb407992f0a56b4ea46d25297997a479603f8cf0a3571bcc38082e705da12a40644d5b88f246aa6a9c4591719352e0a992b890a304fc4284d3f9236003a69dc2e905ce34ea09dc13b00c134ee1ed83849a63192c95a4d1f85d20bb4ad54d0985d60ba494b4ced80860082671c5e323c9328665082a1011a021469d8ce32752003a656c32306420bac174825b04c2194414f4ca1abae32840418d3b2bae32840418ced00fe32b446f8d53088a34dc69f95cf1a62119402a94c7082622d486b93bb2832352c02f8d090942356c08d8d1f084a14d2aebc91b19d9347e1f493bb028e352c9248d1e99430bac1748ce3011232845c2cb8500c55756209835caba710641ae519185d60ba48c855cd82ba5732ae8c419082e365a6adc2e905ce) (ReplayFast.packedGroup 6 0x14a45b54b69a1c62d6c59e8b6716bf2d7c1568b9e96cf1f543e18bd0967b3c1403e8e78963f0a842e2851106fa0dc41bf834d07ce011c022839107560eb41d4805f00e22cf458f4b61a0324b9a59ec2a7056a2db45b18b3d158a2dac5b38b6116d21c543df86671f3d2c7e58f85b721c72b7c8718b5a963f598c712807d1d6917162888371069a0f7c07d80b9008e01142e28b1f231658f2973ce7504ce38da58fc37d00be0f441ee83df06e20dfc40686b1163e55248c5c1e70bdf17bc1304acfacb22b3a697cadf1a5e438e2948d3d8a4e2eea697cb5b13c2088258fc41b163e33f66a68d85010e333a58fd0050bf2352469e904b1a8117e604380891afd17161a683df01f60f443fd880b0bf1088e18280b906e20dfc173873d2a92088c2e285ef0ece46a458f45f9860a02e41b8837f05ce18b497395490bf2088c2e285ef2c7e51ac58f45c5886e0082288c37d06e20dfc1a682e719fa0744a828f0b231610dc28785110a1a0954871940d01720c14b22952f10160f4431a8047008a18b497380210b8a34ba31ac635214e18aaa97ccfd03a2462c28685b4a81b33f40e89636a31733f40e88371069a462cad980faa3170dfc1be8cfd03a2541462b952f069a169ca06918b01f602e42a6842b1e160dc4173964d079a480c110825eac6b0d74b1a56579dd201ec7e6564d86fe0df478581d106e20d346b083e6a81b0eaca068190ab8338d4a98c0831bb154be1bf8cfd03a254141be8c571e160d3407d85b50ff6202c1e888092a4a1cf497380470c55549618280b906e20dfc1a682e703d24cf4acf963ea81b246c1f34d618752097a0f4c3f305ce552490181e9004134be8f7963e99fb0df41bf8549227e33f411ec23d2c9933f61be837f0a9202fc1738cfd079e503267ec37d06fe54142a4403d85ce0dfc1be803d2c7a33f433d8d2f101654146b085b6aa0b0d3405f80faa39f0c0407d4d8982da4e4a697c37d05ce0d341bf803d2c7a33f469783a929bd35468e7804c9a5f0df495c963d06fe54c4a92867b06e2552437591871a5e0654ad9950f061134be39f81150db640146978abd1b1235440468dbc9a5f1cfc02d8b3f1a5e047c6a85005995e32ec0468cca99fb54940e883db038a0f3c8578d4b231e4014a828cd31b1201f467e55058e7e2af459f805b281232ea01ec37f0cf61b6c01e501dab823f1a80dce251cd2020c6f15017aa0a3c827cfc0ff22593cce6fd8f5101163cf2780cfe11ce6047c7cf4c73885610e434042198112022c03f8eac807b0df495c834d06fe19ec1938b2b04320cb4a9282e70db21b341f381c52c9a44fc6b0803d2406013420d80f30822188c18486f10dda50843da900518e63c04b2f8b3f00b6596a639d16b188a2b7c5898abd159e07d47994c45acb231cc2958bb1188a0ad402d93d0807b00f40395005aa4a595ca9785769e67407480d9017200a3ccca23900eacc7021c0408de2843308641b8821b04b52cae0e8880b07cd2c4e5958b130a4a2c821b1c39d06c559864c9802098e310c4638537b8d1e4deab2fc5512b3e2af2586c4e515a6011c5864af58e161c4459b4ac789ca2b1c0238af4ab7f16142c08fb699073f647dd80851d6d315e21495be989b3134293852918ad3136626852b190559767dc8fd7010a3ad2b2dd6111cd131ce6298c8d099e31cab2ccb790a562e3ab2bc429085a15dab2ac1c507560652b29c3a9044a5522b28d06f2a9158e60e29638a0df09fc0f385ef04c53d7e73f8f5f1b5a41bab27cde9010638aab26c1e10411592e85d825a9e1710bc7855649848618d2b23c24319d559163a5948d10121522b21c7390e762032584cb07161a1494584535d8cfe45649ae5639875658e2b20c54d0b6d58fe24a87670e0558f639d83ad2a91544e0e29512ac770ea439e82272a9158e699c8190ac6f0d3407d5635a2663abc0448ee0a26701ec899562f9c3e394cb16c0831bb958ae71496279cda020c6f35339a672044258fc223163d5896295852914b92c7e11494be821f079c01e810e958329ec2678aa4957f016c59f4abd957a2afc58d855916512afe2ab8555163d2af655f8abd0aa62b02b09d3eb1be5584672380851bc557f6afe8e92a7ef58449f0d3f701164f82b08ce41204201fc76755f1ab9640a435a9020ab971b0c35b9062a5ff113c2298e5495bf2b7c573852515b9087610e92feaa2f2254ab154ff882a525494e929a849f111412754b989fa1604a5c54b581e648b232cc4fd0b021124250927f115e22d443b94b521ae2354296865917ad4c4e2279312a97304bc2238023082612849ca53d9889a0fea9cfc449206d22464489073111e15e445786690a4a0fda9cdc28529714bfe10c8020a5971c243a25285a3ae10bc03147618ec21eca932c15d1ac113ce25c858909e5484e2e7962e8f171b643c5513b84360a7a868c0651d39413e83f8edaa08311f48685037824a584a815c70d26223f0697f89389e8b192c12f478b9e8a19243c585e10cf53d1633e867f0bc2176c9094edda762499486a45678ace4baa5abc6ed0df217a25a2cb53168a1a3c5ab4d9381ae354e2b48194924b24943a246c98d92348634290a292b71a3c364c7a50d92249c4ad42e382b24ae20a0d04120560504af895cb1db905067278141209e410404496271f8105069cf82e31e8a05047e0913b1b2a)) (q (ReplayFast.packedGroup 6 0xdfc1b8837d158a0744a8287bd10161fec5638875128e254c173834d06fe0dc41be8ac503a254143de83d110161fec56390a706162cb459c839f0d164dca185c755128e22544a6893b0e0e1d141858360958f2b6457c8afd15fe2bdc57d86650e9e2bd43ba894d12764b6c5634875aac62b52114c39b06c1088eaa48229044603ea13cc2b7068a2d8449b893f10ea21bc13c8bd52c7630245a8c215046d09e615b868f04260e8c13c4b4586fe0e7c3ab836326ea51e43d280fd0aa259545a28b532c761a2c5a84b618e1652725a5c757112a254c1b1937528f22d2c07e85512ca92d7e0e8834d01f60df402f8b5f01720f441ee81d106e2089467e954896bf0c043fd880b07a20744a82803d0e560df41bf8f0b0b4e51bc5af86f50bd12d7e1bf837d18ae3c2c05c803d0e560d3417381e923de5492567d46b159d2d6e0b1943e958b00f430e8ac4964f0b8c2f44b09875a1eda575c3a92ca60882567c3f308564d742f44837875a1fd41f346f78056487425088368c6b19148a045c596b6387cae38df48a2321245678e111bf6047471244959c1639540928df4847b393c3b98e4a807b00f489f823d017e1cb428885c5092a55222fcc5f91a72022c6a445c5807a02fc1a683cf01f5125637b84ac886b0484b0b407195d62c2201ec071092a0c042e2803d06fa0b9c02f8b27086a18d45af8d3f2c4e173cae04b5f9ca6023472083cd2c8d2c9e5af849506fa017c18085c5007a2c9c21a4b5f81e61252593ce291c3e173c70d463599ae32cc2e78cbe886b0dfc1be8b270c6a10d2593c4950b8a144401e837d00be39540798d3f203512561a6849501f52b3e56791171bdd2b3e09581211bd9125624a85c506fa0dc41bf834d03a20f6c0e283cf164e2b7c21a866700be2d7c13382b5054e2b3c5b08cbf1c62552410d943696c30f3c1738b61194e08fc6f84b61879e0df41bf84a116322f8c092821b2a9232a49df8cb296bf39046f985cf094238bc58c93bf024a3822593c3db0b8a144401e837d06e20d341738b2700be391c6678b61286e476cb2d4b2787be07442e280710a224e8472a92932bea2c9c5d344958b8a144401e837d06fe58dc0e8849515be4e8473a4495879e0f6c1be837f00be1252575caeb0a56149c61a4aeb984e14a4611449599ae39d472c8dff1c96552425082b5054e2b3c10d849515d52d762508adc96b72d6c7a481291f8d2d6e096812f1e392c7e1d583a9287d2c4e09792128b8b171431ac1d1163e01c4288834d05ce16dc1e8880b0c6917162e28b1f00e22c4c5d58bb309ca2f22589c5c5163e01c45898ba9174e13845d64b1386fa0dfc2e28adf163e144459383f516260f6c7e3808920b92c4e2888b12964f2ec42758bb89627408c045905c8b8b2c7c038803d06fa0dfc17385c5086a016c5848b1307ea016c584843516b6199c59384eb166d2d6e03b8da716b60f34b244b5ba04e2cf6045906096272c442758b168b8b01c4288803d0b8a09941358dcf208a0f6c1e68fe32a9201ec13f810f1e05171602c8511007a0dc41a682e7167a2cfc58980870b8a09a47f18d51079e08fa589cd851626475ca1b86510752086c8ed829e967f2d847fc4b3d8a220f6c48d8b3d1f5601ec7634b3d84923542590cf5b29463e8258fc071158b1c8439c834d05ce1d2c1ef83d101f655241228cea80e30dc41a680710e721c843a583df07a203ecaa486f1817208922e2cdcf04d2333a24ac49517ce149c5f144958a5614a45ed4111801e4fa2051c00f204d01c605185c50a220df41bf807102222b7a038c04501462b142e28511007a0d3424a86f1163e07440384b1fa08a36148248045069a01c481c859f00fe1afc76a8bc31a3a1b82038c3e71f720eac1d4807b00e23b52378c411158a011424a851107b6246c1ae91331dc512561be805f0a220dc41a68ccf1c8e0f6c1e680fb2a9202e483740a3958a1714288803d06fa0dfc1a684950146011c02286f100be2c7c73c8e471cea0f6c33380fb1c4a0c042d18e3703ea2e3a58fc511007a0dc41a68b1307b60f3407d80b906022c7c1358dcf2ca12c7e6b7965096272c4c82246f18b8a2b1424a80a30a2200f41be804700be1bc48228e47162709ac8bb8ff88de30df428885c5092a028c1ed891b00be406c1a6837d0a22171424a80a307b60f3407d80b906e2246c99c841106ba1bc4834905d0b3e2c82378c35d20391256288811183a216da051c37d06e20dfc1a682e7014603ec05c8301060a011c022805f159e04441e6891b086a07d4b288d33196601ec6744435989a2c4a088c3e706560eac1d683a904be46b421a843b0caa15dc38184950836567a051c1c506fa0dc4023917701460454088843b2709028e07983cf06e20d3417383090dd61bc485780a3044b462c0f3822504b52b7e56f8b1f1a7a2f1258fc52b0a522ec2562c04722ee2c7c9d080f3008a011c1e781c503a21714288803d06fa0dc41bf834d06121bac37886ed158a58ec59e8b61056a2b3e59f8acf0a5214945664b3f97022e3c2938ad2967b03cc02280470542104459e8d2f15be028c08a91af086609543b18b3f081e3d7c6228b671a792cf61508b3d1caa003cb2d4b3d854201f40458ef7001e4172562c071158a2da43db91af014634bc5ad8b3d16ba1f545af4b5d96ba0ab45ce4ac596c20a9c15a8b5b158a) (q (ReplayFast.packedGroup 6 0x46bc24942b7807a0d3405c80f322164e841ef83db00860df41bf82e705860ad456f85c31cf2333cb2d8e69255a167c15b45c386fa010c1bf80b907be0b0c15a8adf069a00f4079910b07b60b9c03e808b1b6e3bdc95792ad22d60ade15b8bc281730d348e780b8861717e4802425b9f7656fc7dc40b986160f441ee8043158a00f4395837106fe089405c8017006e00ccb1e880d0da60a7c12d422587e610e42f486d9055102e601e834d221602e4010804306162b141b8837f0b862034112963c8bdf020c6ed45c38c36186485d430b869a473c18545c187e210ac2a584b08b7f246c58f83e6886b10d46f794631d0d10d621a8dd3010637e221ad46301123a42185c435007a0c2c30c90bb086a0d3410e837104b511d63b391a8886b0d3401e910b017244fc1858ac50e560dfc1738475079a10d431995972a922b3c90195e0886b0dc4173834d06fe0df401e872b158a010c185910b227e02e423a83cd12364ce4b1c8411008a017c16a85ef0a92007c57590fb22d658d46678cab195e10d4651447587ce0cac1d683a9159e0c9c19585bf008a00842e184748b7f18cc2df85e90c6a49448f4430b807a1cac1a6820504ae0f9c1d4830b08eb537c2f4430b807a0dc42e08d6083d3095c1f34043807a0df41b8837f069a0744a8281e9061651d402380b908ea010cb20842f1ac210ac01090c307cd11d623a803d061651d405c82050e5610dc2f485c319d911d61bf837d03a2541401e81e90616186c353430b869a074418580fb03d20744a82803d0e560df41bf830108ea011435385e907e6170ca5f46a7a2b2590422a85b688eb0c040f481d12a0a2b1401e872b06fa0dfc2db8f0b28de11d2196c6db0bd10c2e01e8619069a07440f4821d06e2592a15bc5e30dc10aa6215867f0bd109e6785946e84533bfc6f580891d7908761d482cd07cd07a60e89505158a0dc43de83dd10161fec5af8229061607a4295821d04f21cf41548b59177a2ee45d18bb525b60e7c3459485126d0aa6295837106fe19941548d391b1a0adc09591591a4a56cc6884279843a2d7c11481e90a560c2c3fd83d107ba1ef40e89505158a0dc4aa48211065a199415482b704f22dbc60192db068a447a13cc6a70e0e319c13c937518b6225cb1d895722ba2f82353c7550eea44b44a6839f1276319c96d8b82856f048409381251c3a3ef41718f1a85530adc1548b8316de2d8cb1d86ad0d162dea196cb59177a2ee45d192db068a1d3c383839f126e24fc49c895310de23fc3d282370d6e1dd210ec03d28ea02e41a683d105ce429c5af822903d214ac18583dd03a254141be805f065a29845da821d057a016c65d9548865b0df401e94750172011c10283d105ce2d7c11481e906161fec40587bd03a25414562872b06e20dfc1969549159e0872196c05f0a561cfc111832d04f22ffc5fc84d918050cb66338c4b09b230a213cc39f0d164dd444e9372844704840938cae83d30c2c3fd83d10f7a0744a82837106fe0d3417381e9180a31a41118b81214e317434586ac84470dfc0e895050f7a08a40f48371180a1fec6348b4b10d22b146328bbb06160f4415b8345046e084410a95490e7a31720f4c30b0ff61ef4562837106fe07a45d28c0d181e088c13c8b7084470dfc1b881e9158a303402384e517f507a63fd83d103a22b141bf81e91936088caa4873f099e31fa111c34d01f60dc437841e9861608a45af87fb10160f441ee87bd03a200f41cf875710ea24dc4a787a512ae225c9ba8121024e0494111832d03d25522196c72b0dea342c6578301164d07a60e8834d065a03ec18080b90ff6202c1e881d12a0a00f4395837f069a0b9c0f48acf164e2bac3538e2a84471fec1e881d1069a1cf4111494f958a0dfc347868b129e2d845f7963b1929253e1be837f069a253c5f48b95043655245e582bd00b6017c65d494f85ce58ec8538b6a90eb22544a98b44861708a45af87fb10161ef40e89505158a0dc41bf8875061624dc44a8953129e14ac64c8b451815253e6318c010eae4dd4a3c836301fa1544b2a8b4890eb325c2958c5e861708a45af87fb10160f443de81d12a0a0dc41bf834d05ce0c2c43a894f0a562df4023821b184a552439f84d91891253e4058c61172e011c2728c3c90eb253c2958b9717d6326460590a710ea324a4a7cb7d17be318c60090a718b221d634986ac86170dfc0e8950510160c2c3de949c86171c2c3838c6084530df43de880b06fe0dc456281d12a0a1fec563822916622cd45999517126e1c1c58a949d15a2011c2728b0a84530dfc1b8837d158a0744a8287bd10161fec563822915ca2b745738ae90e0e1d541cf830b126e254c3d2915d0d162b5cb1d8ae086172b94a4e8ac3008e139456d422986160dfc1b8837d158a0744a8287bd10161fec5638875166e2c6459d8229126e2b5458642298eae0e7c44a895304521e94578868b2c762cba43ac7550cca1dd457a8707162d0c2e1bf837106fa2b140e895050f7a202c3fd8ac7129a251c4a7893b112a249c185887515aa1d5496d822915de58ec5694ad58f7a0744a828ac506fa0dfc59b8b6116312b4e15b92db0cca2cb459c868b0d8d21d657292db15cd0c2e4a3895305ce0d341bf837106fa2b140e895050f7a0f4440587fb158e0c2c5698b3b214e0e7c3ab87a50d162cba185c947112a) (ReplayFast.packedGroup 6 0x211a44bc4fd089e197c3b98583269e245a43ac6571eca14847b18f69001e021474c45219ed2246c74c88751ed23d9422083e904ae22747b0891b1d32015446f8f6f24a2173c7b38413298e22dc45788770af2235446b806300be115c08d88972b1e3dac7888f710cba148246bc25724a23d9c7b28f690826246c74c889d1ec2237c7b794c7115e22ec2a785eb266a3dc436a96331eda11e486e489d92363a647b488751eca018c22b8f6b28323c44250805f1ed2237c7b784450236164c9f288b521ae14dc3b989551ee5148623186b50a424f3a44bcf6912363a64a0c887580fe3812423c08b1c091d8e2c984470832126ca1e88b510ee435c46a823b0ece1d8c0458fbb1ec613f492393df0a5a04bc35887691e361ede8ac93588ecf003c10c4763888e164c20c849b0476022c7b19301043108ee01381270a024e5204ec09d0475107602a841c8ec31d8416182bf16091d8656882c515911c0616f8397216e1bd21d8c3b101ae15a40e3927d23e6066237fc3b524a91bf61da955e8deb1c4c17946f18e3e5342187c33f108e228c18780ec8d4f1c841a7830881cb03949f846979206220a348c71f21d918d638b81f7284a08d2319c761224619fa0afc15f0f3a4eca210c425084215fc24d852c8bf312e421284210846105c2c385f911ee156c344869127be4d0420145f9882e12e421084231182235cad245c38b8600dc01a8bf28b87012c0268245215d152623284631bd10c8629e84a885d718e423888ce82930bac1748b85069a4ea40a48dbf12360c841e9854886430d34ae793a904ae0c846df8cc70d6a052405c86ff0de60b9c2f48cb10b9e170c5fb81f3172505261a685f902910c86190834d232236a2190c321275236fa190c34d23220d346e28ca107a60c822fcc34d123647946cd45499942351403d8cf689871e8cac942b7839201ca05cc2b701720d369d484c31ae102e69d4834d056e02e46df8267195a003c6b144c3801e32b21a6c2512b290ade9d48dbf2b9e02e417582e9056e35a41358b85198d0ade36f8ca107b60d320a4c2b7197902e60a4891b01710d3637e86f305d20b9c1c3838502ae1e7a05cc0b9069a331c17582e917090d3605c8cf7275236fc0a4807b1a8a0f4c6cd40b9869a33546508149098602e42a483d32aa632c205cc34d01724a5c2e1ccd508324cd2261c34d01723354650814909864a5c1e98cc12669130e1a6814909861526ae78d6289873354650814907a6573c658434d994234ec0a440b98172371466a86571942052415085c319fe0c8669d8cd8837f0854aa6419190e22504a4e414981721bcc19183210e0205240df8dc51afa064414f8cf727f609cc0408d4521ca36d430d82511ad2366c8d58d19096212845ee85cf11be36fa0c8c191037f1ac405c814919aa195c3708627098633541a6854927f6195c10181be8a93029466a863904a2195c65086f30e02439469b84b10bf2152400780331b3e45c4ae8849d148517e66af8d710d2e360a2a4cd3704a257443b144c399aa195c65084c327f646ac37a8d0e8987003ca9a8d12869b36a46c78cd50cae18ca0a4c0b90d621a9c2a4814919aa195c31a834d098633543788763005617e447e476399aa1bc499a808519cd1bc60428cf08987118c66a8657088a32840078033255e368468f8d2727be161c02b850711a246944668d9708361a6a1a6cca108220d3495795d10986508a1a6c085083233c20a4c14919ee06469d4834c829302e43538dc50a920c8c1908069053e1bc46da827300d202941908319064a1d8c87281491a8a03ec695819101d60594557476380d24fea378c323064202e4034829f1b8a1a9c1398549014a1bcc380851f1b3612c42508b988a931a9c05c832306421bc468c87631b6a1d9c14f8cf70a92366a3b3cdb506420c641a68db900661b646a283e722e2372c1df859d0b6e28d22a4cd190ece55cc6b485490b9e34c46df45499a3202e46e28d310a911d9e05c8dc504e61bf419085c90c2e152436c86770f6a372c5ce8ba10f7e2e7a2a4c47100aa11241f48dbf0c7242e4488888f0a0234ac97885488ec7056c66393fb010e36e46a246f18172335432b86e10d4e1bc437ac6f519420ba417383df07091bd6650808b02a63292378cca1029e3284356c2e705da433a353c0b91afa335432b86e11afa3284a0183df1b062c0408d8153027a053c65b8d231a1e1404910882b21ae477a31acda90c67003c0428d028bf31724ab945c3923606fa101d3f90406022c1a64549994235140408cf7069b34fc6cd42b79a76362a0dfcd3f1ae102e636686d501720adc69f8033228a362c8b9941f037e018215bc2b7069a56ac67b434d81024e846a242b7ab5635f211ec417090d080e69f8cbc81731b5468493fa808715bc1dc80e30f6e1bec264403d808600f41be837f069a0b9c05c83cf01e6442c1018549047a4dac901423d8a921cac25783f109224b4a101c0b901e612ac173834d06e20df405c81c5079e03cc01e910b04062b1402183db07be4e842e1837f0bf20adc0a0823d1c8e3cf431a86330b3e40e231ac1231f0246bc08a8763157e410a11ec14115be1654319805b1be6127462985e3047918ce5888b1b099e2c922fcc2e7069a0dc41be80b9038a0f3c079803d2216080c56280430b8651d45bb45c38e7e51ac901802122be)))) (q (q (ReplayFast.packedGroup 6 0x7ec6208baf1672304c0ce8687187209b40e681c315622d1c1cb834107822294440909f17e21b2c2748c290e5a12b2365c0c1168509b63658c1303f631041a08baf167205240ce8b0f00be016c13683c707821f843eb8391072a0e5c1c98c3f18862f645a38bfd0596071c65d8ab106f22fc40538df3109e08fa136c1ed114e21cc13646cb83f631043438c390e122ebc59c8c13033a1b2c5f887530e5a1c9c6148c430fae199c1e388a311fe13a43be8ab10a562d123a9c6cb17e20d2c0fd8c41175e2ce4609819d061202940a78b0f00b61d4c5fe837918861f5c1e388a310ae227c09b852b18511d4e5d786cb17e20d2c184814f161e016c05281fb1882304c1a08b39033a0e4c1e088a310ae227c0988a5318511b2e3438c39182607ec6208341175e2ce40ce909f03f221fc45183c707821f841ca8397187e2f645a382cb03862c3c02d805f1c5d1a1e60981fb18820d0459c86cb114a22043a98bf10e1a0bd40528687039a2ac489c8c290e5212b629f84ac8d0f304c3a98bf103f63104386834116722ebc36588a511020bd458780ad185202944518857033a0e3c34384aa8ea707ec6208c13175e2ce436588a511021d4c4518857033a51d4052814f161e016c09b8131113e30a42958c4306f22ff4529c0ff168e071c2748ab0913f44fc5a58ab0849f118c127475383da0814a478bf08d0f147c2a0853d161e30a402d870b026e0c6c34346cb833a0f1c3f0861b187d1a1e5f880a528e907ee59c8c1316be2d645d78b6118860d640ce8a5314aa1c3c3338b491852575c3de88050c260f1c61f8c3b114a229c45185b9113e249c47f85d30ba21b1c3658779294207ec22484630d0e4e343a988c696932ebc5b08c430cce06743128c3f0fb60f1c45288a3110223fc5a4949b0ef22fc45fe852b16a52d861ac87ff218d2d7e5d786250c3e30e461f8663186e121460987e5167206741e388a7124e1b2a5acc61f18712d4e1bb8b0e96931c4c19a937116912d2e0e9927709ba30ba5a4c31b15622d160e68b0e968713a46144b3b8e2e0bca59ccc13166f0ae45d74b319712505a597c2af072a0f22596cab109de30da256c4dd095a1234617494d8f7a20244038801186e30fc6218713175e19945968b0f06e62ff43aa894d0ee92cb638985290ef225364a68881213a0bcc61c81f30c3e2dd2593c39507852b16441886f047119be1a083c9223a4b2a2f9c61f0cf50a8e151949288d30cf42dc821503ee1c5c179887d1106241c481886f126617cc2eb85d304622b1431c846908960acc900932d0cdd04cea40813310b2226a592cf170246384209ac133024604d20b8c0ff02e12c7e0fb81be96370ce4a484b198a563c5a58bc0ad0152259a4c9c981130e07dc4c94b05a262048c5828e1e961b1c5c585c1f72a992c1608e8e0a844f1cf411383308dcb1a9411386aa8bb30e54109833d258917562ea86e50bb12bf657390408f2f086c37e42798f3a51bc3cb827895df0c04a2744c7990e32243eb8c18825316b4a3d412395de048c57e8d2d1a562bdc09485210236131c7ce8f8b16162bee95586d915f5131e577812315fa3dfc0948521098e4abc58044c795de048c7c5812315ee2bbc57e8b051efe2c2c22a84c70d621aec9b48f9a898f048c5778af715fa3dfc7cb8b0b089a34b469581290a42029403e8f75162e4a0c45b88af1246233458686cd20fe4ab47c9831d07b2096425c84c7170d2c362c48d2d1a563e6c23687a3161a3e4c25c95a90ab6058c2129219287d2c5e6968d2b29e22c361f7847715e12c167bf879d160a3e2a585cf7f160b003c580c07d1d452bf65778129024614847c583d326fe3e62577c12315fa01fc48d8aee95ff1ac45cd4afd95fa048c03f808b1d3a34fc7bd4afd95ee04a409185210236195c66a807f01163a7469292af1f063dec5cd86b124b23e1c35c8f8925562bee9fa934695f305f4a674af7825e048c7ca808b1f02246c03f8ea495eb10549414af18c96434c573920a95df574c74f4aeb8f261b6433d431b815a0bd20cac1cd2915043618d831d038604340ca4ae78a1e10cc6a14ae582b2019a570c3a70752098a56fc439085619fa56dc43908561e1c33f4ad980320132567cacf1aee375a569c78718e52b3e5698eaf159e0d7256bc33b16852b5600f931a95a7086475947998f0e1e62568c72509512b3e75783ef1d62104c75947998db619fa3c3c7870f3246a2564c1e705224a32563c2170d2624ba0b8c39d22a205c442fc85f11352b1610982ab04612b0e2869488957f12841f4852f11ca23a444788770c6e49bc90e4aaf81d613e2448c3e9088622424abc2572b1d253e95190d2922f1fd43da49118eaa0d8a47ed14f1d59235e0428eb890974774425921c82ab09a40aa808b1fb52126aae8097047d0bee32a836b23ad055613282fb10924ea43258059054243d40f1950f0bce0c2c045807d1d6605541b5803323b6177c8d488d691ef33946bc8d4091af027c01042fb85f60994424c08b1f510bee0f1820d18a254cca2485212a1e192c87a83af10924ea417782fb06f231cca87835f03c6022c7eb8f211f8a235c0118095094253aa46bd1dd24d6342c049940a8f2f10ec3cb92de8b771c3c2dd489dabba065243ac443238a121a2aec45f0972161c2ae48478db24a82290c8751ede3da42908f6311be) (q (ReplayFast.packedGroup 6 0x8a65a9822912360504046808b1c592d4e03f80831c592d266bb813b1ce23f7c043807b0282246c1144b478a7e02f425547998bc62b4a09dc799027635dc72e413b827605043cc891b1dd601fc83247998f322d4c09d814902822d1c1ae8b4911be1b6c66f8ada969335dc5a44b5f868a12b25a4cb49027605043cc8b53168e0d74741801f07e2006412b9487009238fc07985cf1c06278c4e4849f03e6297c5078b598e5a12ba5a4cb47027605043cc8b5306ba0fcc00c8b4904ae17a4024804d0e521c7407986191c060b6c24f81d116712d2600c824b21661864a854b4782764ba40a04acb8062105456547999aee39c409d814107a642446e68149087210ac3cc413b88562d645a38b5908562d4c5af845f169239748728b8d00c204ec8348f4d02363e4425585010b26127443a8a5d058a073c5184b4988562d245b090e5171a3d742c98b63010a4abc74b4b63893616bc2558a5c96c32d245ac8b5f08720fcc1f8801908620fbc66f8cdd1c0603cc8d08049283e18845b08e7f0982161c25c8a7714de1b0c2d791e31d052d865ac8b6296932d645a48b611cfe2d8e95780851bd52d865ac8b4919ba337c00c8431010a37ac03995dd2c3647cc74286bd17352d7e21583ef274a399a5acc3ef0116419483e84150116372c6e69065003210c403e8eff271e01cc9a495dd02fa3e740b1908d23d6141c6dc94d91eb12d4e1f78419082e416a5a5c07d1dfd2d2621593a4968f4e947384b45a1b214d25a1c411206d2ce652e8a6709df0fc41f784ef09aa25bca108a58966f4a9497d93b0965b0fc400e80f328c12c3e2a9899c8bab17546f74b0ba822569c03b4af7863a451a562c03922dd2ac67348e252036023448d8e4694ab57949ef4a539c1e37e40928e6892b7140409291de929b16a455948aba56e4b0a453c44909fa160ca1a489f88c236ba439caf71e263d22427c449286920062248d548f2f11249d1921c8efb127c7a84779852e19441b282628ea738cc20b8e348e430d5c3cb43a387460ac44ad46e781562c6a34bc351059e454a343c1f50cce1c3ca4f893f1272240c47f85d30dce528233dcfb90b263eda2eace1f1c5a388c80a8e2a8aab28043eb89fe8a4b093402890bb2acd12b688c8238891f00d4ac043d1891e12a21a1c0db01ae15ea18ac3390e2e07dc17b8635110a0c5417cc81f01d90bc688a83c68547033c1cb888883d30d0c11a9305241d03561d482c907cd01c61aa80d500e21d2a0d2c71303e60bcc98282a281ab202461b8807187e200462187bd01aa2ac41aa873907a206945f8837d06e22c3c5d78bfd0a5219943bc8947112a24448808b4717b20b9c27184d7185230bc24680e3044e594c99d41a581aa2ac419c894c81ab0d5403880d507be1d2a06ac071095a30dc0f48bf106fa2c3c01e80d7168e069406d8c2f0aaa15d406a948d1886132c2948c291fc202fc87593bb1e4a048c71341e983d22dd419b894d05e107a60f482f180e20d543a541e983d2200462187130c4a30fc30f8613187230ec330875321421a5c17c41e980e212b461b8355014a07a437894ad2a26201c6178b470aea30fc2aa852516ea09444a6848505e2403a292c1e90de20cdc4a641e9a91a30a40568b0f0e3201c42568c4303d20cdc5ba8c43185230dc292835506e62ebc5fe87550c3e30e4333877b128e22548808bd907520b241f38807187e19ec24282bd207907a661480ad161e07a461c85d50c3e2dd40f98bae8bab01c430b8c3f095a30dc3ec8c290a4a1c64179882112a2529c1b98bfc895b2024a6841e998521c640f48b750c4a184c61f8c3b0cc21d4c17ac2f30d2e42820f4c71903ee2c2c10a8c3b0c160bcc61f88831042198448189510ba6175437384a10ef501c6390871d17e230e40f48b7500e2182c61d8215066e2c32038c72117e207a45ba83370d0e304c256871d18721c7c614871b188630fc33082f5039607445878071186e02b43ec93da85eb30fc0f48b750e0a1c845f8871d187212b41ad871b058607dc19b871f05ea2b1417b42f59872310c61f86611852029407d8035216219ec24f900683d31c7c614872117e207a458780ad0e3a30e438282f505f21d4e0fc8bae83d31c6c621872117e212b43438c1306b61c7461c871f18521c140e58baf03f21d4c17a82f9014a03ec06d8c2f03d220242658c3683d30d6c0f4475386520ea41d380fb17b22ff40529101292e0be2343c71d18721c845f8871b18860cd417a86f503ee1a1c5ba46cb8fb60b041e146878e8e1c6c621862504ae30fc3ed82c5028112b63908bf115621c7c61480ab0e36310c58d82f59106208448189510e3a30e43908bf10e3e30a438d8c430e0a2ebc33381f90ba61754373849b0ef509b60da83c683f7310417a8bf1186e12b461b84e1185209b42708c29017e13540fd8c2e85eb310461b8c130fc60bd434341fb86ae036c0fd80fa8d0f4c4462042f5982630dc4a0892b18821f8c59b81bb078d09b626a8c2f009a00e432641fb9672304c0ce8baf03f631041a0826d186e1f8c17a8bf10d0e07741e388a512761384614913f040a4b2c61c42f58fc60d0438683c7114a220484f82f509c230e40528c2909aa1ca48768c2e8d0f07ec6208c13175e067434383830176310ca3a8c390cce0ddc4558bfc8d0f07ec620826d165912b62778ab084db) (ReplayFast.packedGroup 6 0x2a7c55187bf1541170621b871f0b810c7e3ec8990838317141ed8019086235dc0e08baf0b8a00748678439003e338418f436b9a261e2218fcbaf0b8a35dc18f83db047204ec1b589eb0fb22cf44f0436b92920e341b58ba30d8219947208f3713360da40914ba3803e369c8138e592352099480385e504190c7e2e283db063e10e400f8d7717462b4c5fd4ba3803210c40e0c1c117452fee1ed8d7717fa00740618bfa97fb006421881c517452fee21c801f19c235dc1ed838d06d2265c21b842b092a2cf42a54bf78276007406180c903a21bc45bb45c5863e17145fb8439003e279c12e826105920dc41b989cd1aee2fec509899703e6016c7184b53803e1c8c5a94bf7827608e45fb84390b8a007c8fa4bfb849654aa5fcc01900912fde5fb86bf0d66418a5fbd0610d7241c2582c66113c52b8621580608b8b10e400f85c515c20f9a2e2c31f02760d541a9834916fa35dc21c801f003a09841b9836916090e064f5837f93d21f4c4f3431f9aee0dfc5d0821d06920d4c18f823917ee2fe405c813b17e627a41c089eb0f7e27b435086e087030fcc1f8801d07021e244c180c30b892fe600c8431059a0b3c03a8019009a1044b1a962e97ef00648a6437f86fe1ce431180b9079e170a1bfc239017235dc5d983db17e62cf41bf4bf38872007c43991d706e2449c103437f879e35dc11c813b07e60fc400e89e913c2260c3e487d513da27ac39d93670eb20dfc3c494e10f3e125439280c897e343949fb4be18d42098a5d9c439003e58125c0c56922252cf615b93f690e757e4af64787967a39622e8ca8f0cce2a8224ac873092908e62e882391aee4f822e8c5d10f0e2f8405c8bb3170204ec1f983f116de0e9c63985e122062ee415b83e7063e0dac8974bb997722fc454587bf150d2fc63e487d515512ee65528aa70f862a1215bc01908620ada5d7c439003e2b4e1b882608ba32f8405c8bb30ba208b433b8ad306fe2fac5dc478797c202e439c8787175e2f8621c842b17c219fa582c0c3160a2dea5f0c5d1045a2b4c5d9837f0472174416189e7142607cc6b18bb8976708e45d985d1056a2762569c01f29a51a7e1f983ef0d3e428a186d4d10c3a013a11ccb8117c22b4a119c239061a08ca5f5d5a103e607d45074be1970235cc6b88439003e0fc4897936117d62f825f7ca3f02760fc41f78b69147618143ec87c1147228d45208401173228ca5f5cb8117d52f862f0813b08720fcc00f83f117c22b7c30b8bd917292f8621c842b0c3219fa5e8ca2f17c618745b44bb3970204ec1dd8bb317a22f845f58be317ce2da43ed861d14a12fae81083ef17d3105c80f4be797c62da430e8a4c97c7186430b8b8297c32e045e88ad39ae635c45694bdd8116387a5edcbdb15521f445434bdb8fba1f145454ba997522a943f18a8697a30afc2e84bb58872007c1bc8260976717445c08bb3057e35ca5b8c4cf14dd17465e885d10e72431c18c87868ba32f445d0843908562dc42e887eb0cf92eb61908a648ba304ec32b8bb516e22eb45e883f317420fbc36690a30ba2273c3138a4f153202e43c383ef0e7e36642008a788ba30fc43e589d3152a27b454e86270e1216e452b85d1120a208484f84f1143225f4272893114d52eb621c842b0cf92dc65da8bd1175a04ec33b8b710bc210e41f9801f07e22f668818260976b2f445d08bad027610e421583f1137e2ed45ec873b0fd61d6433e93a9225d2f6651e83f107de2dac51d8627145e13c44b5942117b10c86392832097a32eec5e84bd989b228ca5eacaa70f8a2a925e8cba1175a04ec4df89d1170e2e743ed87dd139a271c36686232c0651fc4e086ed0aca53444e284db12c92f2e54f8a4d09ca29925e4c13b17521f5c3e29415154d2f1609d8a3f147a1efc3ea8a41282a28d25dec9f1058a27f25d6cbad16fa2eee21c842b0cfe186c6394bb5887210ac312861f0cf92eb600f8bad176a02e433b89b7139208241bf89bb03f22ee66b28786976b2ed44e98bad027627343e3948d139d2ed65d6873b17674ea43c34bad970204ec4e88bad0d9a2ecc4e787bf0faa274c4e383ad0f6a1ee4a0a874d0eca15442b2899f137a27140698bb506a613744b24bb5a2a606740e7817113012ece09d8bad175f10e421586170d012eb64e884390856273433c87d30fb2273caef89c6973f2eb45cf89d0975b27341a88a3a9757133c5184ba98fae1f745424ba792f21f5c4b54ba5899e28ca5d1c07327ed2e8621c801f04b92e7e3e989ce973b27443e289d2973315942604b978e761d648d446f5866a1bd25caca4f14a21efc52b45558aaa27c25c3cb8713a12e4e30f8206971f27f44ff87d314012e165c28a9a970f26fc3eb89ce970b2a643eb8a38970728bc52787d714a12e06150813b0db62e040a48ada970310e4215867f0e721cec5be8b6b15462a7c3e58a3a96fb0dd45b74b6996d22a8454f87d714752dde5bb8a85150e1f4c5414b7b9336265c3e9899896ef2ddc55087df15492dde3ec87d5153d2dd65238a510fb229325b8cb6b15461f2c54f4b6f8872007c1304b6b96d61f3c3f08aa696db2db43e787db15512db655187c515412dae52087c714792da65b48a3f0fa628f25b4c7e10fb62a925b3c7e115092d8ea0a807296c30d4406a4b498032012a10fc21f0c0104ee6bb813b04522d225a9c7270415))) (q (ReplayFast.packedGroup 6 0x2a9a317cc3b0c5d310e4e387d113a530fe55187d1150530ee39c863107e60fc43c48319218d300e1f983f10f1118be5f78989038204ec6018a17066a1c5c61d8c3f13a207dc317860b153616e42eb890518832084179462f87de27440fb85c907e62db4550862f05821a8c16c8ff2987f30ec52889890c62261409d8c3f0a7e29a43128b6d1732133453d4c3f82762a1c3f28625154130ee61d862913a130ee4c48335047204ec0fb90070c4618445508a9b05821acc87e4c0397de262431889850276300c61d822d0032452a61ec22d15b130ee3ed8a1303ee1bd40ab88831f4a21bc1df82329807262409d87dd0fb618c44c28c0316da2a0c4e68c39973214fc3148a7714ca13345264c03931204ec3ee8631130a18944e38b9d0a7e188c5cc89c3138213344e24bef931218c44c281c1047204ec6018bef186a139c54989c90fb618945474c3596d22e1c30d8a930fae2a42601c3f30a82300caa78a7f0fc62a42601c3f307e21ce42738a7f0fca2ff45474bef931204ec5f78a930fb61f5c5478a910c4629241168bff803248a25f7c22d038208e409d801909ce2da45e8c619009926260e0823902760fcc4c48bef0bd2139c391872917a228f42728a3097df18c44c281c1146e2fbc5ff8a3f0a82150c51a8a31180626fc3128be69807070451b8bff147e08e45f7807701722624318898507e60fc4601878917d635925ffc23917de01dc0e08c3497df26243188985038208e409d83ef14762fbc51f8b690cc241648038c3b038230e409d4bef88720fcc00f83f10a8228d43e687df148228f438d8bd89313261400f898917fe2fbc1c1820c97ff26144c481c1146e08e403b8c03140a1c5c5ff8c271479300e1c18c35147d2ffe51b81ed003e2814105948f0c1e220c51c890317f52fbe0e08989146e28fc11c813b07de28ec5b487d90f82198451a8a4120b22e64519929317dd2f9e2708a3c931326140e0843913122f9c1bb91d697cf28fc09d8439003e081c30f8a3d16d21efc5208c1321e9262621c837b23ad18c64c28989087207043188c29147d18c609d823917fe300c5f381c10c62139c51b8c39187726fc0fa89d8987318943098629147628e451787d90f82100451a8a41186f2e645194631827608e45ff8be70ed207045b480770c62186c61a8a368c63070409d8a3d0faa28d43df8a4104721da45b48077186a28dc5e886030c6228e261ac66713b118c620881c104720fc41f785eb080218c45198b5722552ffe09d823917ce1da40e0801f07e22ffc51e8b690f7e1f545208a3504a208245e8860314721004519856504aa13c44b54bff97fe309e00f86170c4a08225ffc13b04722f9c3b481c114761f643e08a3514822e64519929303822fbe09d801f17de2f44517862904152fbe00f8bef0802082c3098a38931326144c48bfe9807401c3b9900297cf0fbc82c877320ad2e661f883ef1731262609d87db04722f9c6138c030c4a139c4f38a8f180a199c4c48a12980708e42738c03139a279c547866703ea401a601c23909ce04ec03b87732006300c602866717d62722601d0030472139c4db929317d52f9e09d87db0ed2070400f8019180608249148be6980710e400f8c270c3e300c1064c2782761f5c3b481c10872007c5b48c2717a92ffe21c8bff130a30a600f837b04c12ffe5ff813b154a1f2c55481c116d210e400f8c2798260972611c3f303e607d450b8a930e5617a2609c439003e580c3b28260981f0064218807300ea1a84a0a4c0d8e3e29a41f883ef284218a453d84cd14a1302e48386b31265302638f84a889cf0fcc604430d8032139c30f871d0619139e00f8a932526285c10583592bae18a45348a511816139c4bd4c0b8c52294438b833503da04ec1f883ef0c4a092c309942115422a6c53d82f508021b0480f4bff932608e400f89eb17fe302c54982090c4a092c55082bb0cc6409a605c01f0c3e4a4c1034bff930a08e41f98c0517fe302638e85e8980b10e400f8c0386ee09825ffc993152627ac11c8439003e285c38b909f03f2220c80389030cc62a8412e869f15362fee2dc85d6932708e421c801f0e364d843cf498980ee401c0fc89e6930b070411c813b13162fec4c2899913121f743e8899b133a1c6c3ac879e931326144cc89892526261a4c4c991130a26645fd81c1131608e41f8801d05de0cd44c9896301862ffc4cd871b09621e7c9bb898d0ebe267438c91391312545c43e4bff85de26144cc8bfb0382262c11c813b07e60fc43b487db0f8a265c4ce838900ee440c3b9871f1e9202ac4c64993930a26645fd81c1131608e409d801f27da53444cd871d0fb6265c03b86250ee6082c4c99002930b2fec0e0898b047204ec21b801f003210c400e83410fae1f8c3e587e1133626444ce899726ee1fac854875900ee44a4392872700f22614089897f2cc203244c38bff180306b40368ace97ff0e54215819d00c24bfc157806d0782377474f8ee31d1a22942808881213e436a5fdc1c1131604ec1f983f117462fec4cc87cb0fc226744cb873b17f92fee0e0898b174604ec1f983f10e722fec4c887e5132e2ff605c878897f707044c58ba327da258c29e898d086e10ac1f883ef2b0a0c7426284d1131d2e8e09d843708560fc400e899b0a9a1f5c4cc86f125261c7c59ec0c3095d25262688a768b8b) (q (ReplayFast.packedGroup 6 0x52ca106c20d11261e6409d87d7095608e41b58a148473046c09d8ba90f9226241dd8b690fae0fc41f782df066a524443e8bb5174e193453c84af0e6e1bb43949603152215541ca8239170e183c1ab8b8506b6085c4444bb5866a5244442881f02761f5c5d487c907e206cc257936f14f203440764799823604ec5d487c913121cec1dd8b6901721f5c098843708561534533852b15c237ec2888bb51e621e647ad83d31e7a01f46078e92976b37ec09d83bb16d21f5c5da8f5b0db63cca5dac1ed02761f241dd8b690262195c1e985cf1e7a2a4461a82ab16ae580c2aa4b9d826204ec3f28a5d0c2e2c7e1fa8a7e962f04c430f8625128f2a3c1fa8a6491274a4c08d83bb071d0836106929302761f5c098836b1126127c533489387e218c639684b086d7046c21b842b07e20daa106c11b02761f5c1dd8131086e10ac1f883ef041a147c2a5854d17c62da43e48a1513120b7c19a8713014e2e9c3268a79095e1cdc37687292c062a442aa839504722e1c3078357170a085c1ad8889112621f44a3890d0dea173c3bd892f0eaa1a149838a2886b7033406980fb038e26c211cc3950e6e0cd416f81f704260aac37a887d10fe222445180cd01a60f044d8819d0772354a106c13b0fb608342558239037d0c6650680ad14b908e60e0813129a21c1438e86250c16127c52f8a091386298419a8b1e841b1f5c50a80ad0956299a0e0cb171412029c4b741bf94ca02b45094131827608e40df811b041a2f545da8bef06322f8c0e08b6d00ee04c455487731e9212ac2a04131841a04ec5ea831903822db430b81bf02362fbc5f18bb5086e00743e28399142e2a4c19a835b12f606cc0538f1d294a221443f8859114618c41e080fd022605dcb06813086b7083409d8bd5063207045b6861715262ed450b8bef037e007c1ad86f129a229a4606845d015a2e740fb8f2c838306fc08d820d06322fbc5f18bb517aa070411c813b148228fc50287c1147601dc3b98f49014e02b44b586f114612fee5ed8a41147e1f0c51a4993861a29043e68a3a8633264c1068739037e046c21b842b07e60fc4ac283190f11264e4c9820c97df2ed410681bf0236007406486f101852f565ea820d037e046c11c843708561c6c3ac8b970f3e0c64ac24be3886e10ac1f8854d17c31c7c2574bd5837e2ed408d81c1071d1f965ea8aa10fca2a1a5eac7db0fba2a0a5dad29304192b468c081928c5f31148f0420d838204ec21c801f041a2da43178a3d147e1efc5208ad116b31d94b01825c95a306fc08d81c10c5e04ec1068a3f147a1f5451a87bf1482262411c8b6900ee1dcc3b58439003e2b444d18be117892b4650d811b086e10ac1f880ff06c63e3444d83890a9a216409a819f126225aa317c1bf023610ac03081bf023608340e0838f037e046c09d820d17521f244c481c10c5e0e2c182c3f307e20c148814989886e007408b8b8102251f265ea87d70f962aa2317c11b086e10ac1f8849506d72d642a6420d841a2ed40df811b038204ec00e83ef06d6032406187250c9a18bc29e87c90fc61f846228a83130b1cec3ac80b923511f2651984d5146918be0df811b003a03242ebc72507e212a21b5c1c10bae28141b584ab146213a4267896b28d628ca1b5c13b047207040df89850c5e29043e48a350a7a28c4056836a930b02e46d28a3b120b1b040a4462f8e76300a2ebc13b07e21f2c3f085d70e4a12ba2ebc62f037e046c21585d7037e046c3cdc437003a4e02318c11b0856175a317c1bf086e10ac08d854707e60fc400e879b06d6150439d90a922061e2408980b91a4e26bc07f8a268a8329ac0568a1886d70fcc1f8836a841b06fc08d81c102760fcc1f8801d147a1504106853d14ce2ed450a80c9015a0dae68a836a841b0fc45688239027606fc0e08a3d0a82046c21b842b003a083454f8b6b26ee42a439381130192175a106c439003e4d845338239037e046c00f801d0f3e44a43938a91142a0324056820d13d207e479645d780c212522a0c11b086e10ac00e8c45150a1cec3ac8c59017246a439287270a8e03245338a150a4e02b47a441bf838204ec1f983f1130a18c44c4862f037e2fbc2eb8541188a1cec4828a8517fa3162482c13b0382261431889890c5e06fc5f785d70a8231143ac873b0a861f8c3f08a8314ba02e48d48b530c4e139452345d783da007c5b48ba90a7e175c5c3820b067a2f8c3018b85042a2fec50a8a67154a1c44aa645d796d2186c313860f17062e142eb890510422fec50a86f515492fee3eb84e514d1175e5fd87d714d22a4c2dc870b0bad2fee5488aa50e1e2fea186cc3f0fca1f3c54541bf931204ec61d81bf180a18945b641bf931204ec61d862f25260c343ed81ed003e082438e860529a2309c4bb8a13139a2a5c19f8713037d30163178c27131204ec4c28c3b0c5e0c343ee87db0c6230e45414b93803e2e4c106462f8c5e2fbe60289848c5f070411c813b17de18bc6298b6900ee316c552866713d1316e3178bef0b92314c4c28631027626245d4853f0e5e07041f983f10fae1f2c5549103070d314e31789890c62261409d854118a62d9e62c8b67150531663f287e3153d314e09d89890c5e26143188541188a313639d83f307e22ff2625ca5d150a13a4267897128d629ba1d9c3b304c531166228a8b0f962a12622c7e30fa2) (ReplayFast.packedGroup 6 0x188c18242ab8c4604ec3e1823106aa0aac160834f2bae29721a7c23106aa1e8400f83ef03664a4c504830503a20874312946b08ba182c63889f513862964530869303ee100480543058032189402742c1948e06cc52142ab82761f0c118873302620fc41f783f5148e182c3128a4b138208549498a0705be0cdc0fb82ab148a1314a358567019a25b44d2920f074a42da155c1f7066e04c41fa870f0e9e122462085b90e661ba416f82e1140e0dc450e42318f4201e4098813b147e2fec3e081b3147628c40d4c6170c4628dc1fa8a2e80f304c409d83bb00f21e843e28bfb0f922db431181b30c2e294453483f5152501e603c8aa9027606a45d483bb154a0d041188a9305562e0c5cc8a7b16d20fc426e84cf12f629a4306862712622e145c381a3142d0aae552813107ea29a411cc3ef09e20a8c4bd4231877606a403c8231154a04ec5c183ef0472139453482a38c9a136453d4239954a04ec5c184f112f508c60d4813b077618645b441a980f22aa409d83f307e206a430f871d0c0a185c4e8910315361f94550833d05820854515873517325344170839314f625ec06892c4835301e4098813b152606a43f28aa1036629a438a83f514a218a430889d125262a6c19e82c1042a285c2dc81f704624d6c605886883670fc400e86f10e3e575c1b0834f167906a603c860b15362a4c09886250c46274452883f514d21bc44bd833f03464a4c50b41a3842a2c3206ec71f035101e609d83f307de1f740d181b300f203744c88bdb0fca1a8cb01861715021bb453f8625138e0cf410a8623148e2e745868a0d03530d3c0608c270611037603c81a3036604c418280dd0352188c34f82a51732580c376874d0eca53443128239054625bc26d8a5885470fd44b984d114e108e64e08a43149225b45228a1d14960cf410a871101a21cdc24482e1072642f20d4c0dd02761f6c09883f307de2db45328a8f128e2e643518711149a29dc54b86290e6e12242dc89cd2526284c16f81f70dea21f4441882312061dac2e940dd82761f6c38e94d10c2e2db453289771732252203cc1a3036604ec3ed813100f20a8c182839501ba2db431186170549037609d87db026210e42188b991702505411c86ed0e9a53440d480dd0c0a185c35441a98862188c308864e81bb1a140d48a4d1382290c5248a45143a1a74388848905c2037452541a9928e1a7415583f513f22724546897314e206a451242ab93ea270c530896f14b2287c0d4c2ab0e6a03440d443958c52189458b8a4c854b295c54a83f514d50a8e09d87dd07de2f6c3f289f7008629bc312813b0fca271c19e82130556182c30b8623150229fc523840128862434438823680f3068c0d9813b0fba01e43f289f7135218944e382ab02761f945ed83f307e2182c3118a81148e1cd45ce86f10e3e25c488180cf144606a617085d880f3068c0d981a90c4a068c0d98305035201e430b86230262182c15189f913920cf40d29293141d0a8e387866705460fd4152430587e21c7c1b08ba309510a8e4e089f30546292a152c9f513862984151c2a5067a084c0fa85b926b506a60d9813b0fb60fcc1f8899716da27f44d7836117320e545328a770e6e034c1828a8f0c3e1c744e694d122060cf410982ab12ee289c0d482e105464422182c13b0fb604c41fa8a4d0c522734949833d0426284c0fb870080f3068c4c181a30366188c182807886c30fc429f8c0880f300641b0804d003210c403c81310c3e0d64aeb836b18021e664fc83f513e90dae4d583f5134d0d8600c843100f227cc60089a4860b068c0d98623003257a20d9c13b0fae0eec4cc8b690f9206cc51482718eca580c5d041b3836604ec1dd87d704e22e9c09d830502761f241dd8c1316d10c165d481cd13620eec00c84310aaa01e460042718eaa0b841dd813b0fae2ea43e48305036626c41cb8b69067e06a4067827111160d5e18b869d0d422e1410b8554862f084409d8b6907e60fbc3008b85042e08542aa8b87076e51fc1658551053e01a40b9885f06c10c1609d8b6907e60fbc39a8737170a29e434e86010aca0c9c3dc427182761f5c0d989b1072e226487f41b382761f245d483bb16d21f5c1f783b903862f245c0856900864db43508a2914f22e1463c855517a60b8410b81b312f20cfc068888b1132520407e820d981e064a0d9c13b07762da45d487c90ad20ee406b8c0f0331068e09d87d70776007408d820d014a0d5c5b48ba90f92068c06189792562031418281b314520e4c13889b1077215a49b6831684e30fc407f81330a3e12a20d1c11b02760d5c5d487c913120eec5b480a50fae0fbc1ad89b103461e641cb80bf0c9a28541b58a7905be0cd4a488a290e6e034c43e887f0eca444c444885b1146580c2a88173078209c42aa47998346029408d801d0192299c182852b14520e4c07f813286af046c00e83570de24a4c064435782360074b054317970a0d5c39a811b02762ea43e4898907762da405287d707e60fc428f84a7220628a4170839306d602fc4bc833f036604cc07f89b1179249dc3508a790aaa034410b82f9062d0dae052811b003a28540618335292221f444a891113620d6e1dc81c71b250d5e39a813b0f922ea41dd8b690fae0fc42548b890e5a4dbcb018a1514f2155416f833529220e5410b887d1112034c4d882398772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c5cc8a33022606cc51881cd01d9044e067807900ce06cc518803d14822e645198131086e10ac00c8431003a262c2a6852b02264a4ca6881c7140a032438e807300c202b451b8e931bf60fd403e835d1e79044e51880ed89a225aa067c067086e10ac00e835501da06cc0e781d1056e153406283db0226566c0674113885601840d984370a9a00f49498a6b133a286429580ad0395033e1ed83cf039e00740d981d103920adc1aa873900322e640738331042205c40899293019d044e0d9811282e310e400f93c12611044e4b48a1f09a22882067c01d018a10dc08980cf1342259c4c38a0901fe02a458c40cf85c20074062842b00c207140e081cb0a5625bc4d38a590672033c58d839d02e1072eafe8dfa838b0b844c6897f12c6263c1ce8339019e1b9c0b8c737216d03b60b880ec82e710dc21581570a9505c603383db1aee185c639803d087210dc215801f04c20dc41b982711726152c4ce8a8b13da286454a852903f22cfa076c439086e10ac00f826106e6152c076413393c21f644f340ed80ce4a4c21c842b0cfe35dc09d803d014e019c00e838d17262fdc88984e70b82538407687d913ce265c54796250cce2c82076ca8313220c6453f96250cc23d6a053caa30fb22a2a033c0a707b6029c09d807916d2019c36a8bc480cf01e4033813b0faa28d4076896b0266286c3aa82e1068e00f452080a705421cc40ce89a3019e0e740b88317073a033c170834716d20a843989413111a22644378173137e0b2c880855482e70d1c11b417196d21a14350869d0aaa2e14036827a826700f403c8a412226159409940ed8276019c3ea8079146a00f452080a7033a10e400f81c7039a03448fa9308814f04ec03387d5033a00f403c80a716d2290451a80ed0eca444c9848b812c0615442b286850d3a268c2aa8a33170a0e84069821700da05cc42e887904f903b609d80670faa01e40538a35007a29041f780ed0086071c519813589ba25aa076c079014e04ec03387d5146a067406881cd12d604ec3ea8079146a00f40768a408267137451940ed89ba30da068c01d086e046403c89a314361d544c5836301fe226444d888110b204d428f852b146203444b582a3140a12ac19d80a5292103461ce82e1007a01e4520813b16d2033c1ab9412814f04ec03387d50872007c0538261007a04ec06881cf133a09c45bd40d186e62642053c13b00ce00f45b780a7177209c45bb40a783a20dc40e48ba102761f4c0ce80a701da26d2053c1d1023600741b880c3056e10ac030813b01a20dfc509897700b6029cb0940ed92fa0d1c067897d04722862068c3ad056e074400c86a1053e086c024406780f210e400f8a3d15a601e451e8a1505ee019c06889791636029c5d9899881a304ec5bb8a8500f228f401e8aa7033a10dc215801d038a072c4d881131332152c030852904e228a41ce80ff164a02940994067827601e451e803d154e285417b8b770872007c43e889500ce25e40e281cb136226644888b591451019e01e8aa707de019c06780d11362010c53c4067910a207c50a8339033a03b405280ab014e299c4cc8157095500f603c813b0f4207a45dc82310b8a00f43df8a3d02e2285403382f7833a07240e881cf136225e44cc80cf067208e6053949105f22212033c13b0f7e285411c874f00ce2dba11cc71305420b3416789e913fe273c109833703e608be179888310de08ba033c3a7142a1c4c215801f003a0f9c1b9835106a627a40338999139e081c4bc80c3047207cc05388211e563c646f88951025a09a43bd423986660d4417981f3139d05c60f48079027600f43df8a3d0f4208c42e28bb90872007c1a48171043a0dc4131417182761efc0ce81c903a2073c4d889791332033c0b88371145105c63a783f107de05c42a88559098229e201ec13b03d21e845dc8079147e2a9411c82f714d200f4274897a807b10dc21881d1007a0d0c2da42f782761e840f48239054608c42e282ab8032507a151c3f1126108e60f48aa502761e8411885c5055629a4151862704710a8e4e882ab14d207a45528a170e1a0cec03c8a3f02761e8411885c505462a4c0fb82f70c1a2a6c2dc937d10d221ac48388f9158e24cc2e98a010d0a195c16686e085ef2a9411cc23917290b064378bc085470aac53481e9154a04ec3d082310b8a2ee41f8801d07de18643948b95095e12a429f82a301850aae0f4813b0f4208c42e2813100320aac3078bd115260fd43068a50855704ec0f487a10462171409882ab05822a4c1fa862714a10b060f48aa502761e8411885c50c3213945ca42ab827607a43d082310b8a04c41558619172a07a42728aa485572a6c4e88215154a285c19d8a93093e18d2118c7c70f822a920f4c131027608c415582c103660bdc949834f142e1c64aef8a9307ea07a4528434f82760aac16081b305ee1c443e082310262577c4a38a4d03d318a430881e885ef29a43e08a6483d304c409d81e915262a8450b89d115360cdc0fb868b1266242424f887f05ed07a639987c10e9e284c54789cd152e0b7c19b81f70b7208540f4946b14ee1224411887d05e507a650981e912ed0b0616087c10f862a0a160caa10f9a2a1a155c6230c2e0aac549823106aa04c452883f52bae29a2155c61702761f0c1558a7f0366188c52f8a49058251ac2668a708583) (ReplayFast.packedGroup 6 0xd4c595420384060522087c291021d029e20c80a6809f03ac0274231804e4f6210ec3532a2508361d68b7280871da402141e9902a1eb20e6c12523a9072e2278670838f112492441c5808a4e620d4c0230a05069601595b6834711249ca41a190a246ea0cfc02310c506361289550826b112c90a4133885e4c2a089d59723d103fe09091c681db04840c640d582564afa063c5a71159029e220901480e311b42824067889653ca001c4190005013e01591848087010c09d8071009e019c5bb80a706a6007c10e843904b9029e0218067027601c40278b7717721a5c5fc404f818e010c03380ff06a6087402783ef008e006400f860d045635dc2df85b70b6a18641f894210172104401e8131027610dc215820918e6044c39d83ad22a615a419886d506ba4cc4a8c87b50dda12bc184854d014e03b42e780d482272a544f6866701aa4fa207fc2ab018f04ec06387d3007a01c4089813512ee2e6453b80670266133c5328b4713120d6c4d78b7b07e610c41f7891b03422b3c290806d01fe2e3c51386a321ba4c2209ac0c7027600f4038811317321f4c866413382761f4c021803d00e2044c1d6806707ce0d4c26e8976818f04ec03880c7171e04cc21c842b0cfe10ac031804f082204c400c80c7086201d40388a9f0276019c06a86650701031e0388a9f027600f4089804f0822019c098842b003210c40638adf06fe018c33280d523022d8a06ac35d2c55031e0388043027600f408983ad00ce0f9c1a48a150e260fbc1f986a3153201e41a88b9f042a0cccaa681f30701013e038804300ce00f409d8019018e044c1d680d507ce0d441a9804e826701c4021813b007a044c1d6806707ce0d2450a807906a22e7c19981a50701035603880d5187a095c4e740d5818e0064026804300ce04ec3e98a4d026610e400f80d504b904ce1a984f112ed044e55387d31545031e038804300ce00f409d843707e210c41f78ad906a20b3c34b8af707ce2a9c5ca83ab2a4e132426c8a7c80e3010c033803d0262006403881b3018e185c31181350549031e021835500ce00f421c801f018e18a4308861d25261d2c38286ed01ae0eb441b91f5122d042e5f589c9137607e44db40ed9c76386c703844b0ee606c471b815d1be1035e55189d3153a2a5450c8661066e07dc17a40c780e206cc021803d0262031caef82a4818f019c0218355106e095c56c40a793f227244f1810b141d01c609d8071007a029c06383f107e61c7c8818b6e818f04ec03880c716ea019c0218355007a029c41b87390542052456d84370856007c2a280d709ce187ca288b930e3a10dc1f983f1003a440c1be811715c2144418f899681af04c409d89470fb22c7c52e40c780ce010c1aa813b007a01c40538837054205241d68739087210dc1f8843107de031ca10874b0c221bb458487b50ae61aa406b8288818f010c1aa95d7027601c400f801d018e03b41be86290c3a031410486a681db28343ec8a12818f0bbc033804306aa04ec01e8071014e20dc39c82a102922b6c21b842b003a151406380ed14ba25c454180ab02261dcc0998b9309ce3cd40fc8a7e82273d6c330861d14fd03b63ec8a6509c625da038c04300ce00f407681130c4601c2089c0190d2e452a076c04300ce006420880ed022604d634b804c8227185c05c8739008600f40988439086e0a9450c871f06e211d2076c41100860d54033821d0c2e00f409880ed092e0fd415289f90d2e272408589e281db1044021835500ce087430b803d026203b437882a513ea1a5c4e189dd02170cdc0d240ed88220c12060c213042a27ea021c0790276010c50280c101da28d43ec8a3b0c2e182c0e08a37147225ac19c8625034626fa076c0c100f2010c50287130276037451d80ed145e18a430e8611137e28dc51c833703ee085433085b926b61aec08540ed80f200f45208b99146606cc2668a3081bb06cc51881a90261030609d807900ce28f43ea8a35018216d2068c16d0a41030603c813b147a1f5451a8043140a0cec16f803d148215942b48a331346034450d80c1026903460698079147a1cc409d8b69007a29041f983f10eca440c98496030d0a1a742aa8b850742085c446890b125e133c51b87291461030603c803d148204ec51e87d5146a1594519856901822d1c5d540c186be01e44d18a3d01da262a021c03d00f2290409d83f307e24a4c51e87d5146a03044c580dd2206010c51981130ad2268c068819f12d605c61518baa822701e401e8a4100ce4a4c51e813b0faa28d4060898916d2044c10689a282270fc41f9803d00f2290406e9103252628f409d87d5146a03044c5816301db0684068404387e20fcc01e8079148203748819293147a04ec3ea8a350182262c1f78565008609544d180d1033e25aa06ec07900ce4a4c51e813b0faa28d4060843708561cb4b2040c180f200f452080c1146228f4067cb99174903061f880c10a7e18c2033c079027610dc215819d00ce033c0768a350fb228ec0e080dd0a964a4c08940dd80f2033c033813b01da28d43ec8a3b0c2e28dc09881c501ba05c20e2c07900ce033c09d80ed146a1f6451d81c1033a055c08941c18c2e28dc09886f102e328c41fa8623145d044e502813b0fb228ec4b5811309c628c2089c617146e0fc438f84b10c4a029418a89be81db00f403c80cf1482)) (q (ReplayFast.packedGroup 6 0x10e400c84310e72184c3fa86290d4a540c10194c8808f070c01e80470c3e0b32023c2050386195c19c8043174200f41f983ef101e205c35183b701560ba419286f3071217a431580471732054c6c58ca1031a173c1a3415382a6080a055c339008600f440b82050386006405582cd071e1884af440ab84b22e8401e83390086203c1db83ef07e61a8c0e18357040a086c066842b07e20cc4184910300c60b341c782a90e5202ac5a4944b28d62f2c33289e513b627744ef93f7090610048e94309840a0e1a154c339008600f440b82050c420ccc29f872e81570ce4021803d102e0d5c10281c3174200642188073299203641848621066614fc8b38661015508160e1803d08720fcc16682050e560aa2199c33900862e8401e880f102e0edc19985b0838700f421c842b0cfe10ac031836106aa0d2c1c7803d0672010c1ac8817019a006421893e900e6003c0e1834886ab2e8410d80cd06a90d865d0821b019a0d445dd83559aee0d549f443578e721cec4074355801e369c6df8019086201cc00791650693409c34a9060815728dc16280aa868f2a444b984dd14e10ce601e8aa106920d1c01e8aa1019a10e4215801908620ce435286150c12294433c8a9309060c548588ff68673033401e8aa107de0d545288483067240b21aac3ef07e62e843518a9b019a052401e843108720d1c9e98685154210ac31086290cf22a4c55283550f7a0d5c51f87fb150e1214166903c86af0d049658937120e24bc188866f036e06b44bd872113650d561db813b16ee2e6410d8019003a01e45b0835103a207248824347807a2a845d080cd087210ac1f983ef21462a6c1a3868b15520edc89d83550cf20d5c1adc00f2be2409a1abcaa1019a1af435b800f20c10d5601e8aa1069210c400c80cd17420fcc1f790a3153600f455083470d162aa41db913b00e61cec1aa862114a10d560a480190822519a1a3c03d154203341a383550c422944241903e86ab00f41a7c34915410d1e01e8aa1068e0d2615e89ea868f00f45498439085619e4066902920a2173c1288ffe8687020403e8e22867f391403d8fb6843f0fcc1f7821e86671cec00c801d066647ac02385690aca039a19cc41520410cce01e8629102d0ac65de82af056228ea17ac2f5152d0cb61ef8fb71aee01ec722431f96720c7c27484e315090c7e4b8827d12f1038e21b83f108620fbc26084c501c615da182c3f107de038c26442f98e261c1c50a41b98436540a03ac075036e06e451a407592d606ec4b8403d85f200f403a80430ff21894553862714ae202c182407585f200f402186d316de0e9c066807522762e8203ac03d00861b6417c8b6f06a202e4066842b003210c403a8073001e2efc0318043101610dc21887f90ae21b6421583df17e60dcc1b489df13c2260c2a585530a523c0201ec2f90c4e18945288aa5007a202c18f403d85f22dbc1d3862706a202e4066803d07ce2aa439d85c2863f13ac543431b950a28344c88ad7014a1442182c4eb15150be630d86250c4e183c05c80cd087210ac00f80790f7a1b64369825100c60c6c4f189e513d2276438483410e8a250449582f9060a098217cc42b00c60064218807513aa4fdc9f485cf05f10c164ed80cd003210c41d7913b001e01cc18483050802277a18dc439003e21cc00792ba86332a949658a92862f086caf94315a042173c81e430987e20fbc8e0430580320fbc6cc946685f30abc5978ff701063afa17bc439003e4eaa03cc079008628fa178c043007a2aa2055c0430f7a25cc52f8a37141e1c440db833f01560bc217ac4851501033612b80cc859f24ac1e142cd859a27ac58289e6859b1744332866315250b2e342937285832a9c53e84cf14d50ade3a38702819b033402186df05b603341ee804285472734021843908621fd430e861113a627244e586a50d161984847426389fa05ac93140cd8546098c54980cd154a274421c842b003210c44f580630d0207d456c84110c462a8433190071c7643141ae42a3a2ee098e0668aa50427006430e804c819b033436f89d1019a1ef41318345054210e421583f313d619fc10982a305521c1425642a3819a274421584390cfe27ac10987bd068a0a84a9582a314d21c2c25642a380320a8c8da40cd84c627443a082a107e60fc400c83ef027601e401e8149147e2aa439d80cd059a1a8c5bb8adf13d62a6c10a82132a6e21a444a82b72a561cac1be87032206266c4c4874d14560d8c4d981c90ad22b44a0a42b788720fcc5ab82a90eba1ca453d84cf14d1084e0f68c22819b01e451f803d15520eb439d826313a20d1439882a107e6007c00c8a012b1e084c98487b514561bb4170839b056e0cb430181ed2a5608acaa480cd216a54da15bca01007a2aa4ac7930914560e6c1708079147e0eb43dc89d1042604ec1a287310e822ddca0a8565136629ec06982c11119098e21c801f056e0b2cac7803d15524c2413142cb93a20adc500821305962a4a15bc9d115261d0415083f307de0adc3de949f127e249c1678211042a2a6c300869f0d0a2a84363866313d50b3e54989d10e820adc165c7bd293e24fc4378345054208da15bc3f307de01e401e8a3f15520b34351862c855710542c5429f8afa264a148c7f7181d09f627084ee84f7192c9c3412982ae04a2138c719063509562d38ac28473) (q (ReplayFast.packedGroup 6 0x3afc3a7876d01062a9c7fc8fa30fee05ca089c03d014a273c086c2b513d103060528047007a0064026860d0c462a62052c047007a006402680430c1a0124a3580790f7a1c1c05280c1021a044c1a28215032208da089ca8109aa29ca086c0a5007a0064024946b02190306052803d00320124a3580c1021b271426a89c68183029415a89e100861ef403c8707293a24fc437803d0032013402386190c1a01241a282ad018208540868234818303044fd410da8d60fc426a827d14e224c40fb8a0a8177135451940a580f21c1c01e8019009251ac02187bd009a011c40587f70c32183405280bb068a527449f886f057e28cc51b8a3926fa07dc0b88a04817700f408689be814b01e438380430f7a00f405289bf13a627241a0874f0e8a24e447f94a1136d029603c870700861ef41a2949d127e21bc11b8215151a1a1c4f2407980861ef401e8019009a011c4e88079100a202c5528a3f0c320d1415f860d05520c6203cc03d003201241f88a8700f203cca358a7b09aa132c5528be114d101e6543803d00860064024804700f21fc4552946b09aa29ea03cca8700f228fc0dd803d13a20afc066843708622aa405280e30ae23eea03cc043008e1fe440380bb1549010e01e80190092013402380cd008601e417883ad06a608e43119153150e2a940798173095609f2086c2b9136d0306023869f13c902ee54384d501c629ea052c5510aae154c4d9830514f5011e0528047007a033421583f100320124102893101822b7c813903d0156110403080e905de046c05d8f41093e0692060c03d00320304a3580488183030403c804708720fcc00f83f10226203c086872b17b1044e01e821305990436086811302a619845604153953e133c53b411394d21984532410d87e22a445388347099e24c452f40c1975e011a055c111204d029601e80a5139a0af44db40a5856a0b0c4f34047807a02941a780470156035c06089bb0586284a060c0430f7a2b5c0cb81ed16de0dcc085822502a61ca405681bf057a2772055c9cf05862a7a052c0ab008e00f406089d11376273c17c810d007a274402189cd0b9203340a483f11aee0f7c0528fb31a723874089874d225e06bc7de41138fa62b5c19d8745127223fc3bb902b0cca236a052c03d139a27443e98ad7014a010c08987fb13a61d3c81581af8cca26da089c03d0032271c0d78049043a267a086c03d008e03044e789cd13a21f4c4dd833b05f21d144a0892b008605241ab880f102e26fc5a083c7164e24b41cb81b5036e26e44de899f130225941d88569021a1bf2060c1c3008e030450a81f313d103661e381b51331030601e8019018203a402440c1819a011c055822f06120be4a4e8941125624fc4378345007a006411b8311042a0304026860714721b2c54b40c1868a033402380ab040a08bc18482f9293a24fc437823704220c9417a893712a604ec0a4803d087210c43fd81d106a6044c30386a5018235dca81830b01b2476a089c31104220fbc52b82cb02250c96066804701560814117830905f2527449f886f068a25b43038b5112e90c6e0078eda85eb033402380ab045e0c2417c813b007a006440b880d0e760eb4024949d127e21bc1a280cd029200f400c843106a608dc108833101b20bd4303804c85eb0854108834501820bd454b89250d0a540a184c0cd008e02ac102822f068a285c52893110c0e0aa649f8a9b10de2d42117c7bd16d22ddc02182f1075a2e6453d822f09ba25ea117c1d1217d070e0558047007a070c4e88a17154a0814528860715360854a9b886b10fe523a0e1c047007a010c17c87bd0386010c3de8047007a08bc0cb89ce845f010c3de804705f202ac1028b5f066e293c3038a99042a08ba151c00f1c81086e35a8e4c840b00f45ff41c393762d7c50a418d804e4aa20b0d4ed21a902ae066803d003e082c21c842b0cf202aa0a9c9810586265a055c2cd02163ff2023c0470155035e06b89cd057e28ea06bc2c3058a26fa055c03d087210ac00c804d0c3a02ac308867902a6035c02182c3058a26fc40482a3090a271a06bc03d0032013430e80ab0c22035c0a9c9cd151e284c54b81f70e1e0854b0040d7807a006402683ef0c3a02ac02187470e720fcc1f880cd02921c0c3a687bd087210ac33c8611009251ac06b89bb139627144e482df0e261cd42dc866120661dd425b94ba81af00f400c804d0c3a02ac02187470e720fcc1f880cd02921c0c21c842b0cf21844024946b0862058424281531422283c506870f0cc21fcc06b86a50d1641420a9c1530e260cdc0218a8d14fe08543f98809046e035c51b886d073222943654161819a010c21c842b0cf200f41f7903d204240b4330800f141e29c45468ed3066e1c4c25c8215065a08dc81d8a3710d21ea44a987a701ad054e0fb86611ff902ae01e89d11542285c54982c3066e1c5c0fb95c50465011e01e801f0426082a01ec04703da08140e1833900861ef401e82cd0c3e02ac3328a13032e2a7a055c0430f7a275c0cb89e8808f070c32b8d770406011c5d08d770672010c1ef821b019a02ac1d482050386195c3de803d087210dc21583f3003210c400e81530bd2182431087290dd6012ca3394c923d603bca8186a50ff6151478681610a220c6c13e899882a7070c01e82cc8157070c32b833900862e8410d803d019a) (ReplayFast.packedGroup 6 0x1ffc0568a990e7a01d44018a9f058a1fb455387bd07e60fc40718a2905d21e0a071c39907e60fbc4968757017722844a994830f4a34844ff40ad80ea007401e87ed10061ef41f983ef015a2a5c55183990176284c9888937127225044a9887f1256038c08682e90646289c30087572931043601e801d1006284c39e807507e60fc43818723151e427c4f340e380ea007401e87ed10062a8c1cc87bd008e1d343af87a5144e1a14496821f01ad02ee01e801d10061fb403a8aa307321cf41a087bd008e0fcc1f883ef05ce1c9c381874d0f0202ec49b894112a624ac3d283c30d0a428c15840bb8e8a1c2c5c48a64815b02b405d873d007a0fcc1f8820481770b1403a40ad80ea0d0400e803d0fda1ef454e82c5073202a450880ad0792229449d87450e16044c53040ad836a0e0c4ca40a986822d0203ac03d003a200c3f680470f7a28ec52087ff147a01d405682e705d2281450d833b0e1a02a44ac893b0e8902a63ab839f07e60fbc9bd87a5021a27c203ac047003a00f43f68a41100628ec21c84310e7a4f4c51c868b1b5601d46e88047007a126c2eb8a3080eb011c00e803d0e7e28cc3ff8a3d0a7a2eaa00ec047007a01d4054813b003a1ff405d8a3c803b00f400e80a902761e043c681bb008e01d451a83f307e228ec40a84850e06366c0a482a10406003c8728cf70102351205dc04700ea02a409d803d003a1e043c68a3507e60fc405c87030e7e02ea054c04700ea00f407180b9035e18bc51e8b970e4a02a20d7c0e30f7a06ba071c1bb00ea011c51d80e3120a36fa0d7c04700ea18940d741bb803a1e7401e40758422011c00e803d037e150c0e18075077e06ec0a4821d01c5070e0df8211008e070c00e803d07e60fc43c4801d02ae35120dfc2110f7a011c01e820b042602e46a293bd037d084e01e801d086e10ac2a38725008e08443de8019172e038c31786250de20122108c01d007a1e5409d420b836a06ec4c8401d8856018c00e40bd8416284a00ec01d007a084405e82230e36084c1168047007a18bc3f582d0844702f4116821101720074023803d00322e5c36f813b229618ba05ec21101720074023803d017a2e5c17b89bf1886084e36f813a817b02f401e871b0e4a084400e82f7139e13844e140bd8422011c01e8a35042601d40da8991017a087601e8c4b0ffa4552109c211003a00f41098a0d043a1c9438d8c4a843b011c51a833501720a8401e8b9715160e641e088a511021b7c09d862f0c4a185c4e38a7f03ee2cea109c211017200f43938b97008e007400f83ef0dbe04ec31783830c2e18944c889e114fe271c104862300b607d43a98a46842300741508047007a0fcc1f8814901c604ec40a8782841728640b9c3f307de4dec3d289ef0d0a1a2c8518a1081c7011c01e80e302e606fa102c1490f0507461cc8393145907061f986770bd106fe5b38a35147a1f7c51d41af8032070402440e3853e0c3451a401d803a038c01e411785720b144f3410d8d0a1a2c8518a3881c710e461440a9863e2ce4a3584e116e1007601e81af003a1c9438d831e803b02a402381af00ea07746a2803d172e00744b180e309ae263a00ec01d008e06bc03a81dd1a8a00f40568d4d04461e6c29040ad87e60fc43c140a9803a011c0d78075037d007602381af00ea07746a2803d086e0fcc1f8801d0276070c0548a35132202b40e88b970e060c343af8625022e271c29082bf22b502b601e87250e361c9c10240a98276011c0d781dd00ea00f400e80a9021a0314105871b0e4e02b4317420b8fa2011c0e18d45007a2e5c108899d14d615041054211887210ac1f983f108620b9c5cb8703236214444ce40a9808e06bc0ee8075007a175c4b5898b003a0314518852701523c8a105c5271e4506be023803d035e1c943c7871b0e4e04ec3178205015a2f9c51840ad803a032462c87e30fd6299c4cc8a1513fe149c05682af1e790816023862f007a28d44c88a5d150a28340da83410fc209c4541887f0fd6228c4fb82af224906be023803d035e28d44c881b5037e04ec8aa81d1808e28d401e862f150a2e5c3f080b9150506fe0238a35007a0fcc1f887bd0f26080c3c18b970e7e1ce440a8a8b14de2a141cc8341078a229449d92cb14fe186426c8a46835f00f41f983f1037e06bc023803d027607443178a3d172e1f7c05c8a3a83a3455401e41bf807a06fc09d9155008e00f462c89850c5d070e39c873b0c5d06fe01e83f307e206be3c982030f062e5c21b8431230e011c18581d9008605dc195832f0e7e2cb469f81af1b462c3c4c741af833634fc24a4191801e394a0b9c71b172d05c601e811387e20c82086c5d70079042e1f88bac817b02f439283f10a8612c2066c22d003e081c1f9810b0e4617a433b8a1303e6279a060d20f110621bc11940a589d225f4267946b14f901e61f983ef0e9a1d7c1d18a2913fe0e7c364404796fa00f2021d40919de32ec03f8d7e807b00f400c804d008e188c023803d0032013430c80a5007a0064024946b14f2273c06080790086011c00f83f1152203340f6820b126204345338233099621a4542890712a6202c3fb9445147a2a9c25c87a6819b03042dc803d014a273c03c870f00320124a358a790e6a011c02186d9019a044c0b881f513d105c61f78ffd04663fd46ae8ff310e212dc69f8ff70dd2)))) (q (q (ReplayFast.packedGroup 6 0x6d475a41b7836e03747da80851d6106de06e81b703764eec0db80851f66104c02a965d28323c6c93f8659115e3eec41888bb00ca018c290818b1b8615f403693c68377021446f8fbc836f4eec75784132cba06d6032805f0a42046c0ac85011d0e00ac09841b3a9ae551cade41af8d621ae433f87910281065620b92888317104c99740b5a5c202d20b9c4a10a5d054e28a912e81bb4ca492c80dd0cae003c6c08fc31f9a054c9dd8fc682a70fac0a9817180ca14820a9c639088a015c28088cf10aa018c02f842902b2463caed8f1c81bb237c06e413b84de2d6a098c49b0b26068a08bc8410009044e00c95ae821b562c712410b812a48fa071c50d26a503760078fca81b3110c2228fe281af0064322847d08aa2bf48f140d382c6062c92b8520819f1dfc94040cd8032026401040c18032253a05ed025001e3b5a05bc0b72046127c79e40b78936127479b40b18832121a002c0b7000a02c205dc0bb017a022c03e8fc5001e3aca05ec0bb1f6e1d9c7d940bb80f602240438ed31a7e4082056ce231c3e38740428d3f1bad02a6011812300b902961f584fd241901e601b822a80eb00cc8cd9028809701fc768404987be205a023d08b1e0e020c7f5403d828e4ae200fc70706823f043a2401da64622cc03340198092007400f803d0c4600649f6804a803f02ec0238075026204ec00f80a9014a0a943e5807914cd029601e80a5189a0122054c0bb003e012401e80190151029605d801f009201d4098803d00320294533807901531c8c85881c0814b02ec023807502761f2c05480a514d502a605d801f009202e403a801d007a1d6485487eb05222e5c9b79129015202ec03a813107de0dac056806d1a5102b605d80750f3204c2054ca43099e291200fc01d009201d401e8019283e0654a35860d0c4e011c09d801f05821f2c55389cf153226641cc833d057e08540da9110803f02a400f803d009202e45cb8727003a42a43d0860d0c4e186402386b10ed226b44d5899f08d22682054c03d009202e45cb87270fd61e8430686270c32011c358876913de27ec4fc84691371007e023803d0092007431380b90c1a006400f87eb04560a4439d941f087230041d990ae80f3293c1fa8a90808f011c0248075003a037451e803d0032507ca358a33099e044c518404980f201d4098801d008e00f402480bd140a28dc05481b327da28c44b583f5145e18a406b80ad137d02a602380bd015201d409d801d16d628f405d80cf146102f602480a900f201d4098813b003a00f43f082c5029202f48548b9701761c6c5338a15152226c41fa82df066a06b41cb8a4f173229e439b80d30182185454c80e313fe2b5406681f913d1033601e8075026205245cb871b15220fd42188019003a42a403980cd06ba0362071c2170d1a446a06cca91007a1d6403a842b076e1ed403189e924ea198c71d40cd807a00748548075026205245cb871b136210c400c80731d7e3e8c03689ff076e4d9c2d48d58818302a403a813b0fc200f400e8079009202f485482c502922e5c38d89b115222854218801900e6011c1f983ef16a6273c0fb862d0d4627fc16c806d1d7d02f6162807502761f3c098801d008e00f45b58a95143206cc9f68a6b054a25f431480ad13a50126054807502760074023803d00321c8c05e8149172e2dac9f6861f009102f602382c5057a2762054c0471476007403a813b01522a7c3e58aa3017629945cc8152817705c400e40a980f2284c03a8131003a011c01e81b327da29944bb80a9151e251c526862901ae2734056c1f7018102a601e801d27da25dc03a81b314ca01e450980470c3e035c4e680cd018101e603a813b003a011c01e82e70e4e2e5c03c8a3b15461f2cabf8a9e80f300f439382e7172e01d409d801d008e55fc5b54075817601d405683410f7a02a41cc83c31142254c452893b00ea0e64056834100f200f400e88030f7a1d14371870b0f4a1a2c08540bb80ea00f400e8803022d02a60548075015a0d0400e803d0fda200c3de8aa3058a02ec05e894112560f240da8383133902f6056801d007a1fb403a83410f7a1d14385811314d502ee01e80a900ea00743f6837903a102a60568075003a00f43f688030f7a02a45518a19058a4c444a0892b125a28b41bd826d133902a601e801d100601d408b8075073202a405d80ad00ea0e641a087bd168102ee03a80ad0682007401e87ed10061ef450180bb017a1b8c3a2894112560f240da837b130d02ee1a0895912ba24ec495874507921c2c0da81b71412261c5a38966815301d41cc80ad003a00f440187bd0eae02a4509817306820b3c4ae40ad80f201d400e803d0fda1ffc40187bd153e2a9c162868b073202b450a80bb14521d5ca3e892c817701d400e803d0ffe02b43f68aa700f2200c54f868b058a10c421c85eb0d4a1d7c1748a15066a0e643de843908560fcc1f889e907862294450888112a6427c3d28a910dc61c8c179870303da3644a3885e8815b007401e87ed0ffe2a9c03c8803153e1a2c03a82c50f7a02b41bc8a28815b0e643ab87a512ba24ac1c180d880f301d400e803d0fda1ffc40187bd07e60fbc0568a9f154e2a64162839901c61d343af80791452120c5278615139e0cf405d83c281c7007401e87ff015a2a6439e83f307e2038c50a82e70e4e1c0a071c01d007a) (q (ReplayFast.packedGroup 6 0x1a49fb86450d9a51bc46e93fb008600c41f58e690216294c707826f052e0a4c04a90af20d639ac1ac957900a209848f5835f02fe212ca72921a86b3104481b932f07be1654738426d870e01a49fb93fb0d9a191433e85e10bb609b41cc807d02460d6481c43999cd2294c1ac43979fee02047d443599a1a0d621cad1331ca50e4e034838d882a0d7219fc343067d07c642081f0870f37e403e8f3a870712847484381a15e47e21a5c597069509c6322919b002e09c214fc213053d03460b580d086ff178c1b8c34900362d921b5d03b06c74d347bf43618bc640021acc4a10d9a4da493687690b921e5a1aac35324da146c28e912e86a704f413d434f8b0639c2085cdf91cd251047078a530a02042a1a5c49b0345091e12395d886930c040a780c2868f053c5b2830101e646e2048c0f301210d1622a95008683129c96f41b382ba06ca073c6c51bd5039618081e30ca2475ca9f90f5289a0d94a0382252406212411180e501cd0cf62218581242d0cee180814f0186032c00d849703122d9219cc59f1cf10cde22084431ca90cd60538dfc8667127455743218c96537c0a7825d0036005c0f3938b06410cbe3259440865b37749578e568657246c6f443258b3237aa191c6b50d723a0a142c28511950c868579104863f246c764431992363b1a188c3db12990666117819885070a0c9db41bf837e4bd2186c49b1da90c260a780f6860b17e407042f382ee0bca17fd4b10982143c2a242fda6c6382a17cc29505ef0604a1f40d78cae335406b42f5a80e480c84d42f384de50fa051c0a31db10bc6328820a85d3166c00942e782c6157216fc6df26890b6648d8e88859f1944142917a859b062c81b859907be0502165c4b70b750b169ce8140849710b421487b1030a15ea0d9c24b036500660f1953f10ce00648ed42c1801e41c206bc47d0c8a1b349e980d6837f4fd40df42bf9c12464c6f942b18a26052c13d42af8a1a11ec0db421b8d86086a154c91b26024092152cec112363fca14fd1eb25dd0a7674d8d3f1eed0a66773891b204d09b6328847903a209b2148c47927aa461a108c479042209b2143c0292c5109f622c8d8681ef31b419880f705f909c614c825c84db11e49e990cb036d08e602b933e846b009c0da4013802600ec7108235123601fc7584237a14a109c48e4235802600ec710808b1f69006600c848e84670064578422f8032494a112c0190dfd039600c80e48447006433941c580320712110c019221d087e00c9428843b00648d3421580324322109c01922e1084600c875a841700649b24205803208820e8c0190a2d06fe00c90d2836f006421e40218032008206ec365052a097a01dc03b01ba06dc14381be836f195c05d40dd8076004c89080dd036e52a406e81b712aa03740db8445049255742ea41b781ba06dc70f41c387ba48ba0dbce1b298e21dc46a845f04ae054c71681af87ba48ca0a9c4452a95037632b80ac8077054c06e81bf0075054e06e81d1007504361458fe681bb00ec05d801301b200cc8cd801300760374023808b01b20c2c7df810d08aa192c0d7410d803204341028f1a821b009c2098447194205743ce867504f221dc36c88d51fda050201dc0131c5253540098e1f0076043422a879d28ee38ac0e18e1a821b00ec0098e1f2242043468b8e1a821b004c712810d1c561b44016891b1bae32bc650825727120b542db826f09364e34457883111764f8c9d793b102c612d4713857508f24f1c3d7857302a649d2086c02d08be095c9c48e2d0d7206d201dc013224206dc70d8caf194200ec06c80190066078c17d953f0c961904010920b013e177a01dce1f01b200cc7128caf194254fca2481f70c8214846f7803b021a062a0dbc1b724b203620dbc0191c3e00b470e84411c561af406c81b708aa1e7432595af241619fc71385c90db20fec716887711aa227a102d5af17363eea0fbc0190066078c87c82ff2ab5035e00c86cd0c8a115482080d715ce1bbc2fa93ef0b8d074648d95d483870064009891b1bae00b422a8caf0826110465082570db60b54323826f0b922b9c1fd88af10ee20c445d88d527c64ebcb198fed02c612d471382292546169c2b941bf923644d2023c08b008e3ee20dbc02d0826117c70e8e251c561af40dac49b263a4d0a04bc01b012e1f9a06ece1f01163eca06cc2191c3a02146eb40478ec63872009c013036e011c0dd8fa6808f004c0db805f028e14849dd8fd11f86506478f84a107d2237c7e985cf2646212c457835f0d5e4e6c7ea4013836a00c41f58055036e037446f93bb2832017c03180d90236051c2178521038606ec0238fc71f4a3c742808029012a48fc1428fcd05d62154009924323b906ee02f8249250a0ddc8cf40478826017c0a3852100c610bc08d88df27760364a0c803107d601540e88501037e06ec04a818b0cb200ac6e1927f247e15f403688af050a20c445d93c7008d06eea0c805f028e148420993bb00c6237c06c811b03a214040dd8f1883a3104c217803107d6119402a8f231f56025401594c7115e21dc41890ad1176206446a893503be3f8412e91f704de3f949e386b50539070e7e58fe31e4e104c0c58dc324fe15f42c0806d115e3fa40e0c83111764f1a0dfc50108ca015435a8639038e22442e78f18837700b409841b581ba3ac49dd8eaf0826) (ReplayFast.packedGroup 6 0x1fc7264481a6fe12042478ed701163792247c08500fe3922240c47d26fe118424086b9091e00b424a84ad011606d46f144ad8d7211846ed84a983ee3b5224ac085091e11f4016937f09021ae4230807f036a391a247d37f0f7a066c2478ebf01163762247d37f0f7a066c042807f1c5d120601e84811db612260458de8890301fc0428e4c88fb4dfc9fb44758b5e322a234c4fd07e511760538dd2887b1ae41d7c02d03690de6238816d1af642ac037427b827a092e125827a833750c401e819b2a1e43e41d7913b06f2467a0e6c3cf039910e603f8ed4814304f4050419ba8621e740cd4115827a04520cdd43103c6543c87c828107b651241bd819b2a5110de27e8358886342142c1908a885b556446e83371ca510ae325867e884f39bc03e8efc880310a4b0a43ff829e03cc41d4173889205ca199c597066508d620b8a5483ef106411a40b1888202c20c1c22103ed034e0c180d2836b10640da401f8fae007a13cd5cd04f1071e02b81c687671f6c1d943b1889a0ec21fac455108d0d0e0428342859b088491e42c988be0b3201dc3ff007506e616481b887e7112455f43f1ac8646da13cc15d04f1093e35a824e838f0fa40e34233a75208ca175c05505d508ee228823a849b56b47a7423fa40642c20cdc22f033507ee6198c110f9607ea0e6c1cd0bbd08060098fce839b093410081cd047d013602685252405030ea0d80c287df161c81243e7969639c21e4c5890b3e40ea1e1c46f25150a2e46f8218821b043414583c32a123f621e2c0d126ae3aca086c10d2b923f7a1e1c5910b063f5a145c5a5051616347f043c18b0239fa1dbc3b70b06166481d43b7a086163481c425b84b6163cab243b5898e0ed464687e118390ed63ed87d90fa6306a1d9c7c10fb2307a1d8c0271b910eb646e8f9d210e08ec738413180fe022c01381311da90eae0a08085011637aa19fc73f1ae9086619f80d981b2086404685ee87530ee41da86aa869f39a41a78e6a866f111c19b40c981325314064410d890204321d3c35f10950e960b191c2874703b470443a1896a156a1cfc89d00e50e760468e40807b496401e433f867e472447e4395872a3b821acc44906b10e6e04180891bbd0e660418012807b237c01e4393883204c21b8c07d1d210d6690e88eb02e50d5677b88db1d210c96250879685cf4d8c7bf403da0fe00f2065c12f01950b56137835f1e890a1620c95e2807b00f4142804b809646cc816404b8096377c0428e428097022c02542cd88c2119477842c5806205aca6e42638b2e098a14fcec500f63ea2065c58309fa0a4a04dc0f30602053c1a483710196026c2f384a88527128401581a28513025428393fc84e34d3475141cda406027c010418d889a0632073d4b10982143c2a640d788a2140409393c4807b535414280d7007a496407341c180660a7a085d4b926c63b5a073c0d707fe042c073804327f6070206bc8df01ae042c1ff925901cf23f48e4808d0025035e6a580d704e24fda06bc2710526104c06b8d4b0216039c74e8ddb1daa140401381270261039e08582931a96035c0e686cd0116596c6ec8dd5005a140404584130882117c2c9849b036a50d49c680e70ed222bc1ef86cf119a583c1738de4839b07340458e9d1daa0a2489b41cd88261104b2d8dd31baa00ac0e6818b07be0c9206bcd4b0cae335422f810b0d9a191422a951f0f3a055c06b867900864fdc2e493f515f61104209854b0a9a15f424b83f7115e22d443b88cd11c6235424380e71d3a050476b84f30a0e12e43e3855a81cf022c073429382161b3432288df058a0a4c7698de11d8a3b847518265004e1134a378ef7024e0174414887729f10b1646f810b058a0b347708e5320423d1c800905d1f1611f4957918f2ab20994686952c859b042c46f82c504e23b4c6f08ec51d223bdc13284151b590b16366864528dd0a4e23e8033231e4f4c10981f595f236e209cc0f321be04e491681791aad042ea6a828511be042c1ff8083002601fc042865719aa01a40218e2f03ea070470441f580d24fdc01684410826021403f8cb51972195c018846b00aa1b341f586450d0a07d4b0885010526392423c849b0b264e34a1a88af1176223c9d784070ea212dc2f585bd0d4a1eac0a087710c850a4e20992888513110420982cc83eb01a49fb841307fe020c009807f010a547c9448e488217237c08582930542052432286cd28de01a412b82db05aa546c9c483cd072a0e4c6658e351cd2388c73882890b3a16dc96e84ab2bea10d4afd8b79025603ac0f981f50ded0a4e46f833e82171b34a8e810a84971474964410b9a96042c7fb821180fa38d2085c0691a964fdc01680691a964fdc9fd80430d9a1914a3781c10216053c0798415042201f481c8f7f024e140424d81a30afa165416242119a9601a49fb864500864fec0e0810b082a03cc0a786cd28de2374018846b1cd2383c1088429093658241fc8e6b115e20c445d93af080e12d42f5824b0d5209bc149806f02c6583ca8c83d9066109b61b285c284231914366946f1cd201a49fb93fb0cb619f433f8e710bc2176c3b48fad0422125c7358415114d07069e683548217352c1c3806927ee1914366946f11ba00c41f5826d021601f409190391efe140404a923f04de41ac81d8415094249fc11d88af0afa0702085cd4b070e))) (q (ReplayFast.packedGroup 6 0x50ca558abc83e7239ca4a4193825a014c27e926907e6239421488cd00664b642af41738b2200f4842903f239613f401e82e31eae04ac13e835882d716443de902120c61aec1df87a3095905a604d87bd0b6604342c8803f007a05a40b587a302e6237c73741738f4607ca0b5c7bd095a322c1dd912328fe0ed42f982d282d3237c0b4809b0f7a16cc0868591007e00f4120821702d6064c7349149193a327c3dc8e0f024205ca0c9c5910f7a00f40c99149193a327c3dc8f95023e05ca0c9c5910f7a00f40969149193e1ee40b9c173165105ae23682a102921ef42d98591007a192c8a487b904f2332c7348de109fa05ac5a7855f032623cc125814311ce49a46fc42798f7a1ee42d9859106ba104403d8ef7025a2ca4861825704c20dcc16d4217807a085a120c7a3042f39bc0f9c07b12363bf20b4c09b0f7a16cc0868591007e00f4831905d0f4611b40b4845905c618cc7a3812b2b262ca40a38f8a82e70dcc1bd83b3191d05a648d8394821b026c01f8fb1007a3f743d187bd021a16cc0b48fb70d760c5c645416991be00f47ee87a312361ef42d9810d21ee388c01e8db3178e016ca6a825716520a7c5c8837d03e62fd201fc8df007d057e0428eba807f057c04d803d011a1b14230858d002605a45ee808b007e38aa0b4c2a101b1057e04d816902e609e410b82410f7a16d40af42418f7a00f47268e1d0f46090210bc91b11be09e40b981690136085a120c5b50b1a1ef40d642178f7a163401e964f0f46115410b41cd9bba020c70f415f88aa057a0b9c1690b1a026c3de803d0b6609e40b982e1123609040e68480848300f41208fbe85c316343de891b1c8240a422c87a30c66322a0e6c7a3035b322c25687b9077206b45a641738b1a1ef40e687a302e509e604d8169007a1ae413c82839236120213cc6b9039b237cb27416d825611a20b4c09b007a05a40b6827912360734044824188c21634009803f816211dc01f87a308c21634120427982d2026c48d80891f65090646883470482233413785eb21c24f2c207416d82d2026c01e86b905ed05a60b4809b02da09e43d184550b1a1ef401e82178c6656720b6c059013603640b686b9013600f4b2b41698b1a026c3de803d0b660a0c3d186b9191612b43dc927d1b661ecc891947f06520c9c1c883b9180e1bec37c8c8917ca2d34170833521c2004c2648601077a05a40b38c6f190a520439b82172a450cd602c922701b10a0e04d803d05060bde48d81cc8507026c13cc03d011223d20e6c0891f7d05b6241835c816b0cd473e409b9f6205b440d809b02da02d482f90811f2e3434840803d21161ef4141903b0d7645ac6a58e6b024e0a0c81d81cd201e099457180cb029e3d4a0e6cd4b1cd6049c6de950f06be47440c18f52816b026c0b6803d1a9602d473995891cae39f435c81cd075e38e20e6cac90c9603746a58cd30cae335485782f6816b022c0b6809b039a02d4231828304f10bde0198ac90c960374a8781e321f20b74112927929ca34d213cd04303ee409205ac09b02da00f405a41cd813605b401e86b9016b246c826409b9f6209e405a81cd013605b46a587bd069e1aec3d183b684f3026c05a81cd02da1aec3d187bd007a09e432580dd0f722f3c132900d2a1e0bdc59a847d08ea322a13cc6bb0f461ef401e85830c9603743dc8c8b179e11d413c447d86e60dec61087dd193111d60e782b918410ede01e864b01ba1ee423a43a19a1a141c7ca40b59f6207340b68d4b016a0a0c72240b582da0e840a481cd0f7a009c1418d7f076e40e427e827b1efe049c1bc94d51e763fdc06584a1263e0d6404a81f9016910c69909392874307340b6828320410d1e23b803f0d72163423687a311b223441208923119a17ac903840f084a0e8217bc05b179d07367d881cc856b1ee4a3f82f684f3016c59a41cd81361ae42c687a30f7a00f42d78173895a322c1dd91230d060ed204dc1cd007a3ec421881cd007a05b46a58e6f08fa026c809826520c6371c6e287bd210a13f406583791ead032e097922121b205ca04dcfb1039a00f40b68d4b1cde418c84285cb0196026c7ab41cd88fa00f46a581cd0116396c7d884610d8a022c01681b51ced07366a5847d0d8a00f425881cd0116336c13c8b9b1c01073601e847d0b1a1b142588d4b0cae33543de808b1c7a39dc66d85af1786126c5cd82b50572313c7008b8b18322e240e683468963352c0458e5a88fb05b401e847d050640fa240c8df1c9911f67d8816d1a9611842c681490f7a00f40cd82831b22393482384fd06f23d0c09794b9052605cc81a84112c4223921bccdb9029e03cc57c92228337246c814416d890205b40cd8d4b1cd5066e240816d26fe40ec03e8ef882db237c7d8819b096212dc35d87a309021ef401e816d1bc209945e783178f7251fca6f416d88fa12dc258848126fe1ef401e807d1cd20d3c665816d198e084613d8e0e82db09cc35d87a30f7a05b41bc9393005e37e40a794ab17da2d5418b9178833712dc24087bd0422066c76242118336084225bcfb126fe12040a48e45204211346bf8ed309620edc81c84fd04f63dfc0938d7b02da23cc9c988e7109a0e1c2978935029e03cc8be44b189024dfc01e8427207d09f62e4827c8903237c7d88480895b322c6d98c18892b110435c80a7046a44dc6ca804a891f) (q (ReplayFast.packedGroup 6 0x4394160c08d04fb550c0094247845e05640048135011a022c10180ad1cba16b40ab82470f2a0f7c9bc91f325e60fc2123c1570b5a1e541ef80491566204c3538328845f05640048135045e439411bc08d010a3aba117c00927ed056609a93bb001205a409a906502b23b8411780bb1ca508be87295a71ca609a4116d0e51ca616b40ab83df156607647a3816302ee458c7c541598012056411b41398272464a0acc06900122fc409a413789ae2c72004c1370012003c09a815906f504de09b93bb026904de004800f01b200240b48135001e0eac0ab819d0d86118428f85ad280a0f7c02484970e82022c2c3841901622e6c5918c1911aa04dc4708857061e13e20ffd53d094e55740f180e50669064e2c381928333058c9aa4009801e002477d822f001204d40acd0e5022104e6289814521ce0662004c009026a003c9dd821880cf18e400e4009801e04d487283e7026a4394225800f02d2080c021800904a24944025800b00ce4fac5658de080cf16b4225826900fa0a7c6948e9115ea127c45a83b111c6046c1ef804903ba1d0407484f6801716b4559827d22f1002687280091bc238d41b9804b007241fc20d8e6f23421adc31c8159070d0026872816b0a3e01f47628009007241fc20d8efd23421adc31c81591d21002603e85cf19ea33e4013804b08ce0a7c69490d5116e22bc45a857910ca22ec202800b005e002463581ff045a0b0c8bc80671a0a3a44212863d0c761c4c24f83ed297904d60b481350272419c830858108c213f46d38dbf011a022c0428fcb1cb23b9c8d18f8f2a86416420b84b906aa3d2c12388fb024a058c43a91450d7a0b021aacdb9171a2be46684139801e04d41aa813906f7023446b4355801e04d477d8139045f02047ed4139a74204e20a6c449093658cc20a92668273003c9f48135826a04e41aa808d010a004caa18eae827304d4007822f02720234b2e4139845e003c09a816902721b0c042805f029a2e6c749436788320b4eaaa80b0845f04d40b486c3000504d609c8169026a0b4c9d082371dc200cc031805f0852051c8c7839f03c608ba169d001274241747e2858504ce08dc77085b124b2572c5e1423781023f1209ac139001e04d477b808127423f5a0acc49f003904d609a961f06aa112c007813902d205647768eb328320aac748415981020804018805f023653fa09ac35502d213f4225800f07d2056409a8ec504ce00b42e7907f24a23bf4116846d05a504d627e805508de02041cb813520fe3f720acc35502d2003c09c8237001e02041cb85cf00ca0f14290805f249a05647904355a74204e21a7cae52aba039421792ba846f13f47628d29005a126c2bf939103450296018805508ce1054b1980a5253a108209cc1390d860d3c0b483550116395472893f70066003627e858108c2105c5eb88d11176233494d8237001a396a1aac1390d8605a4007808b06cd04e61a795a702d20d5400781391bc239a472f805508de00c41bd8415014a582431b94391c1d0dee0078de11cbe38d41b9c4151db904e61aa800f069e05a402580bb00fa3bdc1b9837b00fa119c45d829f1a5256e409c4373801e01f477b804b04d206341b9837b915e53e21b9c02f08ce003c45d829f1a5210121aac34f2b4e05a4729905d20ca4154029826909fa4fdc05d8355200200941b98825244251b47a381271f160f7c0bb960e86e713f48d2925920c50d5682a826900a636741669063234a209491092391e8d0d3e0b4834f0d86022c1aa800f06cf000cb08435581160234056846127ee39542c0841b08ee4e3c705895f02c613f434d953511e658646fa434f82d200e4b0f816b069e003c10c818d1c6a3784b2d805508de13f409a907f1cdd063603e8ec51dee173c1aa91a122f210441168c6b031a077c09380cd1d450d3e10180392b4e394c6ce93f7017611dc4af938f2bba058c0be8f8b22c64cf47a3413984d201f477b8217093615fc8d08139082208ec7514349a4e2257a1a3cdeb0b5a378a19ad1bd25750ca693e8388864f320426a8c90849b397c1269074809316b43ca8048862f12e455a8c7b09d2312208ac17906ce0452189c453089e39a217bc30b28d10b861ef942a85a742e4993831312290a7e25c8eec836f46f40db427d806e00d48ba42798d520ea4886424180fa3bda10bce912b5a3bda0f9ce69093a37e20b5c26704d238d20b4c16902d602f403f8e4901064e847dd41ad80fe3b5a0b5c16902d6022c04293a11cae003c6f24193883230c20b5c16902d60234641416b801e05a40468fc882d305ac9d0816882d7417c0078ef902d640ea0b9c0f3069105ae03e8e6a82d340ec82f800f1df202047ec410d821a022403f891b1d7504367158083065500fe46f810d007e026c0b48fd91cd6021c81d4169821a00fc0b48089011a39220b4c09b021a00fc713808b1f75043646f803f02d20434735807b12363be2086c03f02d205ac086416d810637920b5c08902d3026c01f8e271fb201fc48d8eb6821b020c48d8de4807f3ec404d87bd0b6604342c8803f007a05a40b581730f4611b40c9845905c618cc6458a890d7640e40b68f3a832700fc086809b0f7a16cc0b4803d02d605cc3d18591035a1ef42d9817308da1e8c2c886bb2072391427e812d00f63b4c01e81931e7607cc479855b0abe12d40b181671efe) (ReplayFast.packedGroup 6 0x12e4068902308aa16b43c88afb2a0e05447bd8f370586493a068c3eb09fa56ec46288bd11e6100c345855a811f023c32583f4811f195c66a816902fa111c06890432062164c24d94f9047622d47c190d702ee4e3ca5a8f3f025e023c29b40d1804e195c66a816902fa161c068902f09fa126c11d83931efa04bc0bb94b51e7103462c380270cae33540b4817d088e12e40d680b701a24e3425985f9115e03a40e7956f05c23e020d6c5870cae33540b4817d0066111c07991d9048a096443d81ad0bf2073c6c28af91c25073e1f4805309fa231ca7c41ada08e364424d813104763e1a0b4c033083635e466640a38012028c15e81410f22115421540a3834e002415e81ad01464fda098c0f3039d028e01e8419014601fc89b8ed5025e13f409840a38832161c01383e908c2111c029816900fe0c3476a938d047613f40fb88af1d3a223c46680a329690af604581a6839f52d4995817902ea0f2a0d3c009034e073c0a0834d1afe408481d82bd051240e2161c16329e90af624d857f05861044181953508ee3cec9c784311efd073e19a81a7001210b40e7908d1b7636f482f908106aa3d4c25582bd083611dc4af961d271e058c8078f971a1a09944a142bd893641dc6d682bd05720f7c60a435581e654d48ec862115f20d5a0e7c1a70012195c1aa92b520ba15fc1ad8f8b024e0d847a384ab2b5a127415e82b9162a313c0e78c1486c336747f7435b82ee52d49c78f472b5a09941b0927a86ab069c004803d06aa424c8b5908708da126c1ad83ad082254d4ab0824c86b713f40298177296a4e3c7ac8429025e0fca1aac35507420d6c1269561233a1044074837d1ea23e5424f8ff0849b0e84019837f082210546b3824c86ff0df47a8900d0246127c13283b086fb009c24d857f0476068c0918f1486b700cc079953523b2084c20d862106ae058c57c8db7277236c21abc03300e61e4c2004355806605dca5a8d1f271e0d542f1927a86ab05dc4af842d049a0d546db827a86ab12e420a8027093615fc259834981d20b82126c24d04ca4022162d08520f6105416243359f620022162d063004e13f424d857f0476068c7cd812f02ee52d47ab41a78012069c1f38140834f069c81d82c51f6240e2162d021004e3b4c27e849b0afe05348168039058610448d09137025e0d642e48aea858713f401381a30476213c0978f7f0ed21edc79d41a7834e16b43c8964300fa33dc144c15715f5069e03e8ef929aa069a0fac0f306fd069e77080271dee33ec67b842d1d8a099413d8ea3024e4734a4a4181ab1a048c89b416980fe3b6a068d0471e8652e482640a38d12353a047c7691a6901861c18ef680130024030808f27423ef481e80830145023e0308009015501860d3808f001205a40c081f50586018404180d12a863b3a068c083001e3b5498c815b1d3a491474540619f663ee400784571d5a056c78d931900c24f9429080d102360a22161cfb7204240e40ad93191e763dfc96792b7009d07d60fa84610026161c161800f203e408c25c815b1e6e4c649438f7a8587004c1948013088a020c76a8ed102b60aac74541f59f6e4084816903908960aac0ad8f3a8303069c047800902d20604aa181690012023c0d3818103ea0b0c162832981063b3a162c08300061ad483f831a8587160427e8fb31d5a0fa402a8419049e41fc7df41f5889e13f48108ed307d2126c01c907f083640fc85886391fee107445793228303147c2d881f5001e40847d9901f07de12e40c0925906b507d627e81f5002605f40418ecf262e080ea0c8e8a83eb3edc810902d1da60c0c16241a7a742023a0bec41917d1023e00482c3011e05f415180d8830331bcacf92eb156e069c5a6417d8176023e0b482c300120504047817d015a390400182031c8d023e0b4800902820b0c0be83df088a023c72385ad02ae501455981dd092e39046f980e908324f440158180811f0b0c0b48009028205f472183df033a05249e883291bb6023c41e88a9078e07d46f9849d066a496410d4335982e52c460a41f5997607d4b074329882e160427e819524c64ec47048163118204f4b0781d311c637cc0748c2a82fb0f7c222814902fa1e542d68157280a012409483571026125c38f8ab325e607740ec8691095e1d2407483b9158a1bec19887bb23e6012c9fb84130972009c0c0c587096505f6222817d1b2a0604007895f069205dc79b81632bde458c7bd418180fe014c222846127ee3b5489b83e909fa160409784a1019614bc32e92fc82fb01fc029817d0302003c811901f07de3cdc27e83eb082e56b412795ef232e40a20c0c07f27ee012c76a94b9226d05f61ef81492c1e058c194800f1b7205f40c08d7323d50ca69fb804b27723b52161c009058602ec722430f829e0772161c0091c8a05040b483df08a640840078ed3048e16b4a02804902522acc3488f3b158a2b2c8164247a042009c81c814d093640b401c841b2c3a46847fb8b131e7504a62148433025108be39e840c840716b483f841b0436064a09ac07f209d02b683f821a801304d400480ad0f0e4184872869482b3022c72c40ad826a4eec1178159001204d40b4808d01164fdc10180ad01160d247288417197e0b3472d863907d600cc16e84450d8611841238c471c15091e09f851302ee514c8ed943e845f056409a822f048e))))) (q (q (q (ReplayFast.packedGroup 6 0x403981411c8a16ac01180df2072501402481290e3e075c79d90ed275a048a06fc12f024e0d8c79d4023800201cc0a085ab1c8a40f406f802307be1e54a0280490252055c24b871f2042484c7fb8aef1e7643b49d68f7f158a0c0ca178ff0804740f42d5802307be05d481c8f3b093a4abc769903f08e218e481092131fee4d8c7bf81c708225872011d039255e3b4c81f84710c72014c22985ab205a0fac01883df02ea3cec011849d026e3dfc2808239012a223c45e883f11ca02bc29784ed09bd04de1ef85ab01e9040e07a8f7e81bf41fc06f80c72071037e49e8f7f0a02391481e84530b560f7c367876902ea3cec011849d012a14d447288e9215a210408183a5015d01ce00080731cda39c406f81371cde1adc31c81f308e605dc3ca94050092125c729801d1c6a2bbc3488ac483e74abc6f086390d6e16ac72f817707be1e54a0282551026125c21f8e530f42007484c8e35123e2bbc4588af51bf105de2d583df02ea03d45294137a0fe037c09b80c7818e501209bc93d0b5605dc52940df8b564abc6f08e6d026e00e423982711cde1adc13983df03e614343ca940502ae0124a2f881315da037ca328691081d07ce1ef92af08e616ac0ba81f31bf239a46f08e6f08e218e435b80391ca612ac00e8b151c6a04f4707894b038e124cb114271a0fe04de2d592af1bc239b472f81371cde1adc13981d707be03d470782710a1a04a40ab945f15da44ec3b042718c7211ac1f580551cd20c4c0f985010472469448f88e52132414c29a41d78b5605de1ef8174826f39b49578de11cbe11ac1f585ab00aa332c66384790f5624f470783df0d9e05d43b487951bf207cc73483130a0214d447290ad111e495c31b81631ab61b94a0081da81a3394cad38af5082a581a039c001255e2d2c00092af27d201cc00085ab255e09a40688473026e01f477b8efd0d6e18e41ef8795280a055c0248813092e1c7c770801d1d8a05dc5778f7521da4eb20bbc4971646037c1d884d321da2c7209bd2af00fa05dc1ef845304d216ac95780f51d4614040ba8e910046488424e8095128620a40b18841247503d60bd813d03b1037e079814f03ae2ab4591856f026d034613485ab255e03441ef881501be01f477b8efd0a1a04a4a0281570d6e18e4a2f84971dc2009c694801d23f60ec476285c91eea094497980f481bf16aca70851902f6037c05181290ae504fe2d5817b119204fc0d680df03b21fbc2ba41ad8a1a05ec464950701be31da0c9cb01269a0dc20bbc12f024e09c474840d1a55e01f477e83df04d216ac9b180d102ed01ce03981930001065632886a483274abc1ef86cf0f2a028a039c001255e4fa403e826900e505de9108e9102eb03cc1874073927a4abc75181270a0233dc1ef86cf0ed211443d585ab052211e43288d5b0dca0a5c0ba853511de20bc91080731d220394762417599ee125c24e83091d2104c624d8d29076103469f4882d124615e4412845100a64f243b488130f4242647768ea30a024692051ce69048240e2000c00911be0002047c587014501ce012826500b90006004803d011e00040a0834d1c8a393465d958900e60a2472340739c92161c720841919760d340398df3265e09ec70440739c92161c720841919760d3407980731bb605a48ec93d11c8609142fc813101a2015c704407389fa161c720841900e638240ca8d951c8501ce0798cbb069a52d40b1817902ea498c8f58b7f1c8500060478009007a195c0d68cd5000211540398e5d1cb6395c2d687910d7a161c9fb81691ca212e417f8c6e80e7195c66a80731cfe334c144407388820fa432b8cd502ee01cc35e841917364f7c6538e0311a22bec2d6813f032637b420d80e10bf237da0d3d27307f901ce32b8cd502ae01ca0bbc44107d2195c66a815100e61af420c93df11a6234445881a7075605a44948e67060a3862039ccdb15f63a12000c08f001200f40d695890cae33540008e5b1cae395435e858700e612acafb8a6327ee05a472880a38972105c2fc80d080e7395c2c386bd27ee05a4a9a8e51082221ec25c85f914ea0342000c08f001200f40d69589000239f473986bd036a00ac01680851bfa38e491c8de480030fa4216808f001200f40d6865719aa0004255807302d21064afb80a30d7a2e6c5318dfb1bee17e4add40a38b0e3a147008e771cca00ac99783df0972385c25980e9285501ce01e80a30003562432b8cd501e605dc0b4953523b2467420c887b0c4218a42c380730d7a02c446888bb05720004016929b1c650ae62c380b111a622c40da938d1cc2125c18b40738066336c73b8e3d15f213f424d802d00e6213c3b48400842300b40da9610835b023c0048cc71ce2332c1448e531cd6331c2168e690afe06b40b48e5f082a12e41088df92bd655ac1a48e0e8423331c0b48033199635aa0d6ce690afe394c6658cc71bc206b46fc8d890421073e60a82b9176d06b673481ad039e383cb0482599b2a397a0e7c0f30afe13f46658cc7296a058c0bc817524c647ac5bf8e5e835b394c208841529f6397a0d3c7910b5a0544ab89547268d028e05186bd17364faa0bbc4190146584422086bd27be234c45888e709360cf41fb87692435028e0428de8811f002401e865700a6069c66a80a3006605a449082bd02fa050404783ef1ae64094814901f0bf2) (ReplayFast.packedGroup 6 0x1e494780ad00921da40ff802f204234fc769903d1afe00043de8ff7062a033c2d4903b06e636548164049829e03cc0248ff7020705cc00a925c815b35fc1a6826b03fe3fda03cc14f204240f43de90390ee6126c2ca80ad1efe049c5998b2316622c52017d3a1005d0186039877c8093173c682866b08222454925887728ae0312017c02f02224182017c0012b4e1b0403c804904d200bc0308ee11e8e4abc82f95ad20ba055c957905f00661ef48cd818f20c60ad409187a31669018600086c104d234fc748849f00c2055c67d8cf701a2040c0508f7515c5040e24f8d3f0d823b1400e863920fe3bf2068c49f19f633dc7768d2915ea0ec445788b502462334471936326aa028477c81631d8a0a7c2c484f308ce34143df856080c33a4477b8061095604bc09e8b14805f01e4024814f0d5a00bc77092af06c100be0a786ad01e609a400086c10f7a34fc67d8023251e07fc6ca8d3f1d8a173c67d8eed1a5234141188769115e22ec06785a91df221ec14f929b18ea30b4017862122f1033e0a786ad01e655c40ba81d5094e0f641e7874b0b8648d412286212a420c9c63a402384d23bdc01187730b2a14cc7514079800201f4067810302ae37e436087bd021638d4a9f80792c3e397a050c1570a264efc1b480a12872068432981c9026501e6729849f2b4e2bd40688079082a22bc25a8e6b106222ec28685a902f60a9c9f193c702c6152c0ec91ff041a15d20bdcbb71786575c26a8bcc8217394c24f86c12986007445784230c6e18e441888bb1cde41fc72f803100f2105473584070b52082c23c85eb266e4f1a081ce531bf2127c36087bd1cd212ac3b98595189e16bc9b18df91cd2383c5298501265e0c9420884150b9e397cb0e8e34819f01f400080f32b4e394c067814f251e332c663806903fe05ac71a82590b9e00b40a780f31996331c360841506e655dca888e6b0c6e39bc2d48479129a04060ea83d902fe501c13c40cf81e6332c66386c10f7a39a43b9849b0b2a02b470785010a5a23b4474857910ee4c8c71a953301ca17249768e6e81870c0406140ad829e4d3404c836d22d616bc958879f191101e625c80d080c33b8477b8e911d463dd403087730a022d149104023a69a496c86f80911dc23bdc77c849700463b12024c1911bc1008e2e7889680034e840118001255e0eac00080230092195c66a807900024abc05680cf00464fdc0218049007a012ca8f8e4d255e376c20c85ab0cae335472385930936075c6f984ab27ca062c62788af1c1220c445d851902f6153c9d785eb0d161a3425a8c55278e50b48b087a9225e4af49408678819f008c00092af015a012432b8cd500f24fdc025951f00fe106476a830d0b2608ec74e934d021644da056c001255e008c045808527ee012401e8de90d7a15240eb93eb005606d4a8f961080f300e4239833f0b56033a024c001255e4fa40248205004600049578ddb08ca040c89b81410b560d347208419093e00ac03c8473015a06d4b08850d28be106c562945b184a12fc25e85ff095e1e341f8407980464f9443b88d5116a210c45788bb106200ac20c83e900024abc6ed846500aa010c22281410b560d3402580310a9e4ebc2f584b52462393410d91a5036a02c427d9611027e382404a84df1032046c08081df27c609bc1ef81290f2a4bcca2f81e923d601e2102c001255e0124011810300fe44dc0a093f7083205dc01c907f0636106c85881959d7e09ac99a4177a7ca127c20c807f0b56012c22f817706361ad40fb8ed5027e3a747f880e927fd05de45a90d7127a3a744ad80c71da9038e2c9849d0a02049443a404980024abc9f4802300024abc1d5810300460004957808b010a4fdc9f593e5116e15e4024907f1bd2122cb0f8dd88093000495793f70046022c042810327d64f9445788bb116e15e420c81772c22143402193fb0b56038c6f4848b1bb209441ef9405009204a40ab91e70e92517c97984af2406170c9818491040a18440f0807881c702140458ddf08be11e43d580e3096a100c2f5819482ef000495793e90046000495783ab0a3e040c25580230d86000495785ab010a4fdc8748593189d04de1ec83cf0661040e0118001255e075c1d54023a742000401181370282547c81c85ab1afe0d34810879307be204c40b87a9020611cc20d8ac50e8e516c25e921082074abc1818175226e4e7c08140cf88362b14067945a826f008c00081371ce208e408d81770a1a4aaa11cc0010046547c00081371ce2008c3c985ab07be331c11c847308362b14a2d84bf0bfe07a211cce691ca610b401e8e6f255e37842388e5f047200c420a8df900562bd49b188af116a383c45d88432c6108e67298e5f082a126c2d5803d1cde4abc6f0847104e6332c6628cc9198e03cc9a68e0f04724f8c0b181db07aa0f8c901923524ba47ac71a9519005a12d4b0383f88473140420a849b07d220cc41a88e7116208e445f853507f20fdc9d7802d059507ce5808127048104de01180012a3e00049578b4b026e000401187930b560f7c40987a9102e590c957842d03e600e423993fb00fa4fdc07a8ef71d223a8c81b841128b610242fb84bd056d02be27680ae83e710b41ef85ab255e01f49fb80f51dee34a474890371d4504de0eb8000819f12fc25e85f70bfe45d406781e880e7127424d8f468047)) (q (ReplayFast.packedGroup 6 0x37e2051ce3500021ef43588e6d0dc21dcc0b5907f29d23412011c02329aa0904011803d001a109c03e8ec50b2a09940518039083646847488217019605ec77c40a39dda04c4a7c8127025e07cc4578371032652d446695b51df1026e0798b7e805f51741a9832f02f210cca32945a8047028c9f48001001a1ef4370907f04d201f46948dad00463a42006c00101720034832905d1ca61b64830826927c24abc82f95ad06c23d1a006c42d000202e4006800f255e05a436c85af211a45ac83e90871ce212e49dc8415004e126c2598163075a03a409e81d4801b0fa421680010d6200347388e691bc21b64369849b00aa39b4737863908e2007471a825103c651441048df90b924874457888f25ca1404017400d80020034134813b27d10036120800d013636b403e80ad1d21026e006807d2c3e34a2006c001001a026c36c8b4a81370004358809b27d2109c03e86392aee3b1204dc09b00fa34a2057c0af263d026e01c809a82b305ac132901082771b641f3409ba7d234fc0b5818c801b1b4c5a5400182760034000809b08e6087c00688df001a53540bf800d0002026c9578159007a068c7208e471c5e39342a4843c834705fc006800101364abc0ac803d03461ae40b941a38002003404d92af27ee0564000800d013605fc957803d033f10e40ccc1f708c605ca0bfc13b02b205fc0c8d61f1fed05fe0008159001a026c81c813b0b2a408424d8e450836037c9578ed300aa0fa401c8473067e0d348d08f3b04f63dfc280931f272602541ac88e511d201ac0f8415982760034000809b08e6087c00688df00020564006809b007a53540bf84630d8a4abc2a8808b010a0cb40c5cdd9075e378a0bfd2af010a12220acc13b001a000404d8473043e003446f81592c3e04ea0acc0010276003404d92af0072106c0ac8ee11dee3784762859504ca468474880cb02f714049b18ea282b304ec000800d007a026c957815908e6106ca2d85ff0d7600e4139807d1ca639a424d91a109562f7ca8181ce82b30034000809b11be00f4957842682770034000809b2a3e000409d800d007a056404d92af02fe237c0b986b90096117c9fb817b00fe12a20c0c1b51da905ee2098441001a00f495788df02e60004723935f02ea234c0bd913682ff0034000809b2a3e04ec006800101364abc0ac803d11be05f49fb804b066e117c0b986b91fda234c458817f00fe0c34a1d417f842238ba0b9c48f1db504ee0068001013604eca8f815920420034000809b1c8a40e4181849b0b2a08ec1734159801a000404d951f001a000404d92af007a0564045808502e6237c21693f7009658446f4841902ea4d7c9f588d302f703cc458833a82e7003446f817282eb104ca23417382b2021404580010d8a003404d92af007a4fdc2a482111bb1056600694d5001a000404d92af027610b49fb804b02b205cc6f08ec51dee3a44132812f026105ce03e8387082a39a42ca932f1de6383a0acd2af00964d340ac8de11d8a3bdc7518265024e04c20acc0f3001a00f4213804327f6000403e8415006209cc71a8e691c1e00b424d85950a020fe40d188af023620c445d93e3284e058c25a81d306420f641e781b9246904ee46f800c8123049c0978f7f01223cea099c08b2cb5044622f823c820711942308de4819f11946ef402f9cd64d8c707400da7420034055800d069a00bc00087bd0d7e033c0818e411ae601fc76792af233a0b340b480bd2b3e40a415a901f097231f2081c0cf005e00040068d3f0206376c232841902a6234c45893e5015a37ca081cd3f005e000435f844500fe10642cf825107fe3a2c0539283026a21dc76888d508be02c2067c02f00021afc222800d069a033c720807f1d9e4abc05e8169203e05f444f88d911a2248c46681030c72042ead4813b240d040e03a8ece819f00bc00086bf001a34fc0678ddb1c5e10642cf846505a5033e69f802f00021afc006807f1d7e09ac20c859f266a012409a804a8093111422f841329ce531a006c00d005e0564088800d8092033c65e800d1ca205a49fb400d8092033c017844500021b1422f8417010a4fdc0a9832d0066234400688cd1caa496472d86392b5255bc0cc8e0a819f00bc0008d3f0092033c01c841b20fe02148d0845d1bd1033e0008419010a012c22f815311a622c4a6393e51bb202b49f54049811600be9d0802f204234fc769903d08960004722802700923cec24f80cf0d6640fc83f902d06062bd445788b5117222ec421882f2c664ebc81d84b508f2040c1358ff726c609440918f7f1202467a081d221015240e42d493ac819f00bc0248f3b2042127c7228027207a112c6bf834d0002033c81c810304d63fdc05081231efe0254128919f22ee0bbc2e481a6820700bc000903d204239140248f3b019e40e424f8d7f069a04047fb825124a20c0c1d880a10245040679d9021093e391469f8ed3207a112c18a94c3030222dc2bc866d0c7240fc9b1907f20760dcc81640cf825e12849098ff70ee6112c03c865d2b06112ca19921c80f304bc3b99221033e20ac212953a809300bc8108e451a7e3b4c81e8d7f069a0004079814f00921acc81f907f205a0c0c03c9039015a3fdc1b9903b0b5211e44a68651020102b6079810280f3009c24d8595029a08ec1b54049805e053c07990211a7e40f46bf834d0002) (q (ReplayFast.packedGroup 6 0x458580070d6200c46ed8e4708ca10649a1849b036a234c016802b116238bc6f983f704a2053c2e480c28063007400380010d6200c476a8199209641fc025403180fe00760008b0b000e02e46bf8ed31c8a007401a8ff704a2587c8168303006202b479d9283093e22bc45d929b275e40ec2d491770142186430b8f7f25ee3fc201ac0070002391481e8d7f01721ac4135810101e6507c01c8037006a40b409b8373129a40ea00ec0071c8a40f47698001161640e406f849b287a22d486b801d1fee02441d89247207602b4b0f93631e7640b47bf865d08d6071a00ec0072072007490940df800e40e481e8e451da60c0c24d907f207e11c431c8191004e40f41f4831504d6072c99140d1a7423902051c465075d010e2318eda803b037c123903a800f028c00e803305ba010c00390e5000202e417c80e7197e0342073c08b01460be400e803305ba010c00080b91b3a0346ab0919d04a2183407881c523b643c2051c0a30087007409d80e7003a001c068961f02ae0944872851f000202e43588159008602140568de927d600ac9f2849f1736029c45a8de51bd60d1c421850d027e04a41ef93f328be07742e181c501d218640f0917e82b34394000803d0da602146ef8de71bd6117c20980ad27d64f948ab815281a3039c00390e51996007400080b904a2535406886e107be1e548bb940f0c3209b2068c01d04a2039c00390e51996000405c80d081cf039c00e813ba9aa003a073c08b01cd030e07980c281cf0074003800101721ac412894d501ce01f467d8efb1dfa09a431c955d014245dc7488f751231039e00e8251000202e403e8cfb01a34654a9f9177052e186411f40778b5a106c0ab8129280a0f7c3ca8ac528b61234a07838f0c1617dc39691031021007600080b9003a05a4068801d0066466c9578069000e439400086b11242055c0c7813b1ca6396c1968e511c160fac20b85f90b0e12e402b8507049e41cc03b843f0db21e7462880e7056a397430c87a3185d04ee000805b05f24abc87280b90d62003c62886190c362b2402890af1996334c5cd8ca682630bcc90340d1811604c48008265003a00cc8cd9063255e417c06880070002016c36c8f4720ca0ad43d181570562048c57441318116007400080b902d2034400e82f9000e000405c805b02ae314415886190c362b2402890af1b62346c9b58415093e048c58340d1803a00cc8cd80010dc2022c00390e51a7e00044398b0b255e08b482f40a3800e43949f0401d800e43949f0801d0146001c00080d10262031c00380a3003a034409880010db2439422080851bbe37646f48deb082600b40538fed1ba6234c07981511162507c9c68015243d04c687280010d621b84a028497010a379c0988dd882674e141b7413180ce37a2068c08b003b001c87293e10146001c8728001003a332c06890e51cde38d400086b10dc239b49718066803b028c00390e50002007402180d1818a031e20d879d02ae314430d85e10c06026c84a945b21da315a00ed0e500021ac421393e700fa18e47629577003a1044694849f0072468474840c5aa3e11fc11940a3800e43949f0907f007a001c87293e90002001c87286b10146022c042804b1bb201242cf85870756031c6f240a38002001c872803d1616194405180c51bc2397c71a802d0b9e10541b983fb1cd622dc45785a90416219441888bb278e09bc15681fd03be0972062c00721ca00f40518001161602e435881570da6010c03e8eff01a23a44079941f002a005c01a938b0ef247ac17a40a382d605647364073882e038a017c033283d00360169577084606d2003d3a1001a01cc003808b1ca9001e0178001017205a4039802f006610b400680010172022c65f8e5101460fac034832d09fa160400086b100ee496472d841727be093c4688007266501ce017800f007a0034039800100b61b640458dfb1cee029c73c4073805e000403980a5817205a2039c02f255e003c01e800d014a0004358805b0db20ad403980c5026216bc2558b9b0936441c70141319cfe37f40ba8e62818b399473e8e0108264f0c5eb40a581160032017d3e1001a04cc017842d001a0004358808b010a4fac01580a50d6241fc3698ddf0756117c2098599253d02962a481b480e716641e0402f81e6003400086b101160214056941f1bb200e46ef845f0421008e95883d1018900369d08001085a0034011905d1ca601cc957805b20be3d1c01794d520020994ad6402f8002016c7a386b120c209a4017407380464f82017c07300f1008e000800d0172008c0078033005e332c051c2f915920a3a02dc03301e6507a017c7bd255e00f405c816929aa00bc80790771b7a09941bc8f531b5a4202017d2af02d21ef415a916b0b5e0b143d18bc704ca016c6b68b2906f204f41264023805e535401780231bc239a4000800d0f7a10b405c845b1cda1b843b9907f1cbe165420a80a51cd611e42ee82511996085410e81d11c1e145499787031bf20c1c2f291be805f008c6f08e69001a10b471a802d014600f473782730b2a378473480010c9600bc73593631c1e14040988e5f0072106c23991a128b637e4529860f23a242ec92041318936332c00080b9082a0fe499788af1bf220c407993e3283e058c01b8035026e583a017c03d1bc2053472f8039083600bc8d08e0f1b12) (ReplayFast.packedGroup 6 0x624a6b409192361064099891b21aa21dc46a809120fe004c067815e8123246c222810d0a921732003c2a10292001c01c8473067e095c20d945b0bfe56441c0400781c601040738d0704ae03ecafa84191236033c1f482a10292111400389552a1604c4358848711a6234445893dd07ee380465385c90d5e02446f640fb829e04d490491fc800f095c20c891b019e11149b182df2a1604c43588487000e234c02488e71be2256c70340e38082246c0738de3199e119409a84191bf64f9443b88d502a639e407180fb20fe39da07dc04101ce106448d8de308ca333c09a8dfb27ca21dc46a81531cf2038c25595f50d6a106cae140e3833a0a844aa80c4819f117c06740419236073468380e71caa396c35a80fb08e632fc09a8df507b6246c6ee8465054205249b18e0b01c6104412b8ac523f2516c0209591097e03e411341358542052409a40fb9ca20fac48d8ddd00aa105c2c9824f0a020bf2073c0fb01ce115c17840e7829a4eec0734169a48a0a72073c0fb295203ec073907f027e246c00995310026246c1cd845f0826531c43b88d502bf057c06fc44501bd057e167822881f74eec07d4159811a057a07dc0e701f605a20a6c0e702b2039c0a64169829a05660078218829b387c09ec0d9011a0a8a07dd3bb01ce04340a6891b0a92039c650813d007211cc19f925f08362b14a2d84bd097e17fc2fb87892a7e03ec198815d06020f341c7413d81ce246c009962d0d6a11141cd841312aa08a42d2848711a622c40d9813c829b039c08686b51236039c0e6828d002654c41cd85a1009104fe48d81cc827b10d408ac5a10222455c57a40e781ce000415081490279039e00085a921ca04fc12483db2306055ca8a950b01f207644aa82490542052490281e326a2089430c8cc3022a039a09fc0010542067428f80c4827b000401c8473067e16a41ed918302ae03c40ec813b830a221a062c1490026000406286b50d7e120c4ab813a816702cc2a7413b800204ec8b690968277000487285a91cb60cac66d8e651c7a3a1486a83e52a7222bc137883127c6058c13f828103b607141c040c58026052406293a1000239547308e370092095c16f8130818b000418880c4826f095c1ed959126a20e02062c00104ae16a41ed918302ae0b442fe827f215e4dac8c480c480ef1274075807712b504d61ed960f029e03cc0c293b5002a55d2099cdd90106386a098c593067104a6000828a822b095cacb86df0b3e337a073c73b0e72337c20b81fa804b110c012826b01ce0172085c3db253104062c985a11c49039e2918f84819311e406440df8b4a5512068c7910dba10aa065c00f0636010c35a81b481931eac36986a4818f119423080bc818303046f540c582ae53ba061c3cb071d02e636d81be816f0f6c0d040ab8e7e08ba053c3231d0102962c38e7a8143147c2cd867a80131ac435f800880871194021409d827a0f6c1b49299070a1c9c04e404185a20b5c3078041081651cc121409d8f3e195409940918a32045404e94e080ef4b84960406b92aa3baa02dc3690132050ca57938b23e1012e0f18cad069d00de04a802b0a0204841ac921d249a06ac879403586020322017c7bd0da6002200ec4152449001e6fb8e611bbe383423280e28003000405c86b1000e00749578035007a00bc8109025205241b46a58e4100a6111c1f781690db2407c0be814107d617e4088907311b2141c49181311ef500be01a88df003a000405c8169005e110401a803d003a4abc00380010d6255b40be805b0db205042cf848711a6236446888b1124623349418f3f1e723d0c2fc810a805f00740038001017239140b48007003a4abc81d8035089a0004816805b0db23cec0a0830309720f24ab580e9005d00d600e80071a7e034400e8d3f000e00d480f83eb2042409c22292af00d202f400086b102fa4f7c46988d111ce016c01b925920521b8431c945902524e3c7bd40379e6e408c05b812f248d00d600e80a50001007600e93a127ed00c622f93d6803b4e840038001003a00f436c8141006200d4a8f80371bb6393424a8e48806f0074003803100021b640a0803d006e00e420d81732342029c89b4037803a00d4a8f80070062000436c8141007a1ac40be956d00fe05cc025859f1dae029c0588e8b11a203cc45d94c1283d00d6003801d0062000436c8141007a1ac401a8e470a9239340da80a7005a37cc0fa8e2e806b001c00e8031000200f4358819e8063001c000801d0062031c01e8d7f018900c6003801d1c8a009c769805500021b640a083e92072165401880390836587c8d08ff71e7612ac097803526c63dfc280931f27260254065835911ca01ac0f74035a072126c0a08595207616bc6c48b11027a3dfa018d039093616540138ed3205a0c0c0a6823b05ce40ea00ec00700022c2c00e8031006a392c01b804b20fe01dc37040378d62376c23284191976055c05c82351c9216a4286803704a202b46f993e5115e21dc41888bb11aa153c0a985eb02820f7c094825503ba517c9e380f9240642bc13790f0806f055c3588e2f0092167c0a083df128900d600e8007015601fc20c80352c3e065409a4035803a001c000841900fe02ac358804b08be00d475f80ad226e2e6c9f280bd10ee05dc46a8153028100d620c86b1009209ac2cf933502821b4c76d4031803a)))) (q (q (ReplayFast.packedGroup 6 0xf446f8de880ef012400188df1bb901d6024818a80d70f6c5594063800600f40008fbe8093020c024404383ce010a024c05700c6012403480d880c70124146801280af237c001404d9c360ebc7124049800601069bf8000800f000c00086db04ae195c66a83e08007000c0038d3f00820a84000837a808301040448041000e34fc00180490106379ca0c8e94809301240038d3f000601342cd932f0106589c0328ea6809b001c69f80030106379c9dd8f028093106400340418092001c69f95d30092001c0018041009a4eec03293a12832017c2908fe31e4e046c280802b072501360018e29000e000c12483ff1bfe00aca8586b11a7e379c23283db19ae33540da8b9b093e4f9473a8e7b116a055c2d480f5108607648c18e15030a03a404a9295215d0106003800300821214241804d27760194a0c93a11fc614849978f26809b000c02080491c520f6c358800329ee029c12b9344808301240038d3f0006010475c8e291f5e11949dd802d036a3f8a020c0071a7e000c9d08de708ca001c20c8441000638ec01681b51cea013405888d311620fe49f28497008101360ab800319ae0f6c66a857d014a0764979813b03b9012600180011f7901068728dff04ae3b32003c003000e39640458003000e396403f8298800f000c00382a100021a52003c00305324e8412940038006001c01880bb0006001c69f95d280630f4c0004007800e022c001400988ee0bda003c0090292001c0018089004a000448d8cf300530924787950a8013000c04480070292002401280011236106c6798136804b3ecc48d8eae8013000c00380130002246c0048ee9001b255c0004009854a000435a863912363b7c1f5841704d6014c22280090222093c46988d1104e244c7c280250ed23b8c0068ee528b2042c74f400d8002246c2d48311035a02a474640098002095c48d859f05be3baa003c07f0007000c0148063085e475c128919f06ee017a001c007001a002400080410062012404680132a863abc75a80031d6d01260188041000e003400480010052031c12d80bd0092013469f802d03010136767902300ea550c80f83eb09fa0134127805700d50136aa1817c80930a9469f8ebe8083001c00680090062020c034808500023ecc0518fb880634eec014400d805206ec0068007123600a414682c9006201349d080130b1e4eeca0c805f023601047618eef1d1e173c21b4041a83201949dd858f04ae246c2098041298e012403b88af0d621afc8569599259e3a5a020c91b06320104744404d84ae246c9d0804d051a18e4009858f12363b7c1f5844509722ae40328e9e809b563c774403192360a3416482571dca0c7c77894c7082621dc46a93a10026037c0d78f08801b00a4146800c805300c469f8073006234fc0038029009a0284041819d013610641f484450c721ad45cd800327be374c6f188d101c237540f18138814300a4026858f04ae00c469f800701423764056832b20fe1b546ef80490d7e070c6f540ad8b1e040c35a83668143020c014404d8052001c0188d3f02d9010e2ff827f045500a602680132c3e0134009907f1c561ad40188d3f000e010c08184190051026ea54832a8123104409b404d800e00c469f804304ae013404880ad2a162bfc6e94091809a587c12b8031088a02b4a8586b1173608d46fb404d800e00c469f8103009a376420c858705a61ad435f832b1ff637aa026c257000e00c469f81032a1a095c20c858717360134169809b1be1013620c844505a608d471940438206389c0218257015a2554a858e7f0daa02d2021c41904ae38e486a887711aa054c16f8e7e8063001c72b80311c3e04f409f80318062000412b86b50d7e396c36b8e5c8063000448d8ddd197a32fc22282351ca2106c09b4029888a161c4b08e1a801b4e841cc4007801a0234006800701ce00a400780c50b42003c00080d901060c34018907f2c3e032c0168ebe8063106467780011942111401886b50d7e3b6c0a080431d7e09448bb91950ca20a5c06486070099010e06790d4806300c40da802b0405003600380e70052003c000801308e62b1425a804301221b0c00980852c3e106400640438002004c83f8fb901423efc021841909361ad49a180a311aa497c47084f48053000407182c10052038c2c985510552550c7bd901f02fa015c28083eb049e01d2071c001046e00041948fb2819f22d486b94cb21a100360068eaa814700047d180a31d5903160418ed481230004b2e407380020862035c0651ef500a60008fc7011a408a003c007037600a2020c91b265e020c0328e9a8053001c146802901ce0104009807305d201ac20c90d5010622d486b809100ca01da048c121299901de86a887711aa0a3412b891b1d42117c02480df0d625664754406b80ca5064035407392360194a0c80831d4a49147494037894200da035c08302d20b62020d3a1000d00a600380e70052246cb0f809100824e8400980652832020c0358e8d1d3e3b7c35f80728083246c0204029800e01dc146891b05424e840098083054a0194a0c8e9f00523a3203bc28d12360a840738ee301060312014c02900ed024622f84651dbd0106771808327423f1a01ac1430069001e0738041000e2ac448d84450202106424d80910492587c4aa8013019e08a41cd86bf01be045446984351162) (q (ReplayFast.packedGroup 6 0xd742088380804b0a840a4801300160244024937f04ae127422883db05be542c04e86b1004a06240628133168604da012c45107a609ac03c80248093002c009937f00910246044818f01420d7420891f9218603c407c80478c964a34959922a8027011c009804280d714dc20f85308027004c9bf817c8027061c0858083089e001c0488012809304ec1e9803a802749fc45783e908e2015431c81c725ca05d49b181388017004c10c8129001600e61ae838d0822080401c90c080270004009800b054205240a886851d96095c0798411083647f4947835d094e043c188806b08fe14e429d81b68027004c00480010685004e0058013020244f40ac804587a60442009d13d03220a840a482570016004c0af80450252127c909819302450116208835d0251004e0098039083602ac09b4013808a05a41e98012808b0e34022857d0b52043c05b817e808b095c022819308220d740c2404587b6055c97981d92306095c022957d026d01161ed8257082201141ae810f019e2cdc02481308323002c0c886db07ae026a0c8c09b031f05ac1e980a0830b043c05b417f8262033c00984b9078503be9dd804281a3530c877804e817302040a64043807e019c0ce821900ce010caab81e502fa569c0038057021602e405fd61f014d02e620a8af5261e22bc0c781748087019c02b8191000e010c14680a7082a029c36d8455030e015c0418685017203442158d87086611fc0b987850b4644bc2529291096a15ac2b1856d275e579c4618175107205949f18b4f0d1e2d32021c191000e022c12b8187010606740ae92d702ea05fc053841b00722dfc8b4804301de0cc41e694e306ca0a040f5825f070a0e2cabd842f087602fc3c4854725aa16d20bfc16502fa173c31c941107d211c402a818502fe105486a88b7115e15e447888311176223c9f193af0a9e142c284826f04ee09d425d85ed0d1a1a4cab482d10cd205cc1dd876f0b46243c3f487431039064689e810b0116095c0be8007298622d4421804f02ea0644053841b032757fc9cb419182fa530c457818f90624d54a0e908880cf002c03393a101b1019e01f800b80164eec0bb40618d6e019a005d0e50016020c0c380910001000e0018060831b000c80b418b8006423a0c4c0031b81061e0018cc6830b000c6624181800639ba0bfc003199105f60018e6c82f7000c7ee41798006351a0bbc0031c4505d60018e0e82e7000c738416d800635220b5c003202105a6001907882bf000c7ed415980063d520a9c003207905360019020828b000c81f413f800640e209ec0031afd04ee00190828273000c735413580063f62099c00320c104c6001905e8253000c7e2411580063b82088c0031e8d043e0018d9c821b000c7a8410b800637e2081c0031a3504060018f2081f7000c79d40f58006418a073c0032109038e001903a81c3000c7db40df80063f7a06cc0031fad033e0018f8a8197000c78a40c780063a8a062c0031f3103060018f9a817b000c7bc40b580063e52058c0031f3902b60018f7e8153000c83d40a78006397a052c00320e9028e001902c8143000c800409b80063ea2047c003201902360018f2e8117000c71a4089800635b2042c0031c89020e0018cca80ff000c748407780063aca03ac0031d89018e0018ef680af000c6f0404d80063bea005c00321ca00046f0825724a2000c000825721ca331c6658e5f009a054407983110016394c1ed81d31cd639c40b1963324c256a2026c00321ca397c00082571bf2394c24f802b009a38d468b8e6d261a22bc41888bb276239ac2d483db02ae5454a0e81d8809b000c8728001198e332c0208e6d026e000c8728e530002095c6638ccb06e639ac2d483db02ae460c0ec92f3008a01260c293512605011e00180011c4500fe0018e688077000c82e402580064192009c00320a9002600180011f6d001e72980038012022c0048007010600241508001000e000c01e8158801300240038013050a02240314013800e000c01e8283000e01fa004c0070092000c01e819b1dd1001e00480890012009400380131236000402c80468027002404480071236000400984770076012447b8233000500960048089000e246c00080090092022c0124007801202240048059000e574c0394007809233cc0038eae8013015c026808d007e246c00080030cae33540048077007e246c03a8e470936021472480010b6204042318e4327a2023c52d94b114d902160268075007e01dc046891b1c8e106448d8033264a4c040b183a2809b01dc03a803f1236000423180031c3a1af4a6a804c80eb000c46f8075011a00fc48d80010006195c66a80850013106c004408580ee00fc48d80851c9232ec00080750b4211041f484631c864f442fc82ab157237cc70482bf0a2605148738187021e0702042c03f0226000a03bc05700ea00fc48d839c80eb00fc48d800104f900fe01f8057010a067406c403f807e01dc024800311be095c23194d500ea1ae49c48dea807f026c050800308aa237c02486db007e03446f5409b8136028609480028137000c46f808501360a341cd409b8092000c46f850d01361ae4060409b80ee012400188df03ca376401680850b42106436d84550882340408840858006012446f8ca3000e375a041c08d12360004001803d11be38aa03fc0490006) (ReplayFast.packedGroup 6 0x7407080fb029a00bc05688df010a1144095930101c6005c15580a2803b005407082e3010a04f41a6814d0066007401180ac803b126c09685970476105400b80a2802b007c00e8015000612ac2cb88df021610b4003812b01d600bc0ba9301289200b4045402f8256013c97094cc805b16c409c8bb109fa4e9c1ac88e903f2045a00fc087003b007446f8176803b005408081550039005600f82e3010e060400382e3010600cc10985970c96060c06e8ac90116016c0168175002a1404a66834b11ca104420a88cd22d2029c1989423096a12fc9688138803f00cc17181771a8a05b40aa8129004e126c00f80d70a42008e0a18099019a4e2c011401f89363514171817702aa15fc09a847b231a148409383b108220bda008c00f0251000e0018010803b00cc91095ad104a04d485680d32649005e4af954102c6053420880ed004e126c05693151e52038a006c0870251002e2e78036800b0014020800a800b005c006800b000a062c07a80310301005e9d0800a801b0034005c005001605ec328800b003e036401e815f0252126c02180e1003a026c2e7932304ce22dc45785791176197c06f802f019217ac2fd80170401007600e800b003e036412891770b9200d2021c00b003e036424d803d02be52a4163809b04024c8c1b98415115e04d445d8479016500d603285210ca205b46a280e523ae0e9c080401fa7760014005817b003b002c0348177025241fc100838d0431002e00588df003e00f4005c0810015005e20a854e8017007400580050289002e01a800b08ae0bc400e814d006a002c0ad801d02a6112c07180fb1596005a01ac01d00f6021200ec01d2776002a00ec01d003f01ec0028180803b002c9dd807b006a05f400e801f08f241fc05380452aae52dc04585eb02c1007e03d801d02fa010c09c8373003d00d600e807b021601149878046803f52a4045401d80164eec00e400b800a002c0a2800b027e01ec01a800b010a012407f801e8093105400b400b806a01ec002804901ce00fca0c804b082a002a025c10d261e0152024c0350092255c002804b082a0a34054404b800a03fc03280c0809301ec0028181006a01ec02280ff008f3bd40ba4045882a010e83f80a6806b0534002895701e9007603d8006802f41fc051400ba0fe0292002c017000a0074034800b0086019a005c00b11be002c01a801d002e04040af80790251010e03e80e0806b002c46f8017003a05b4005803500d2057c094849b00c2012404d4035802e007400280e0803b002c46f801c8047050c04c9359065e53f40f386fd00450076040800502a6002c00e851f00b201a4077401d801600742258639000a11c409f85970936012c00fc0650159007600280b8802b048409681748017001400b806904310016002807b0015004e905834124c9002e002805900d2002c00b8129071a554c1004011893a0442002c00503760014a6a80050022554c0534011802611c40348043002e05dc2cb8011093611240be8639009605d428f8005082a098c09c85190069004e0be8005002201a4021801702ee07b408580bf025603ac01585970892126c20a801d1002069445a877311c6065c1994005802650640024013800a0044009808f0b2e112424d847104ae237c1468015003e18e42e79323009622dc2bc95b100ca06bc058401f82b2536c00f401591be02340b5802b002a019405e4013800a01bc0084005854200440a4847100d2002c021808b0b2e126c2248005002605f436d8083008a05d428081652996239409090ad28aa011a022c1430495004e22484710c72004c02584fb26b205d2002c08b00d2010c005810b000a05f400f8411082a029c04182a10292011200fc12b01d600b4224849b0b2e11c41fc82931002069445b88b5084a13fc491886111c60ccc00f902b0f7e1f4c0de806d0d310016085812b01d600b4224849b0b2e173c06893230026001437b8175116a13ec0b982ef1086435c1ee80d500d6024c3b4836926960462047c8df002e04040af8079805600540b8406f91be01a403380ef021a04ec04780d100ab019405a404b82420594ad194ca80230044a0c8006802300440dd80068023012c00b8471000e044409480a111be127409581330c72113c03280cf02ca0a1c008883e800b04ac31c86b30ee64c4c47688e90af22104172866903f20012025c06901de00ea00bc069033a4e8400b40498376012a009c44b002500be01e802e807314048e8401984420062014c59100510076224801c80531aec2f8402585da025a00bc01700fa005c0058149004a00040878028804b00041e9955329aa0e340b440158c72126c22483e908e2015428081c7024a025400a888f108a239405740178016587c021800b0a3e001c2168001014e126c20a94d502fa094490282df0b9205cc1fb88b32b61005622782ea80270fa423880550c720092005c00b0432002c0bb80390251002e000801300160a840a4814f04ae45e48fe8015002e48249c59586808f20c4856806f05aa0412012c8c72645004e0098219002605dc6a2816d004a04a41ae838d08220804022c64b0db6095c861805105b6546c023826101b60dd469a8ac4804b004c005809b02ee095c06c810102be09ac910882d0af20b940d780de8027000400982a102920094081804502b2232c088827f0502))) (q (ReplayFast.packedGroup 5 0x2c0c57b864b0106061c36c8aeb07ea092c2e48023006e05d2008c00b005e001c69f891b000205dc00882bb0db22c5200dcadd001600bc0038d3f0106246c0008177063a006c581801105661e4c0618acc80370c74aa48351254e2bca00bc01d0016246c000800d00060074005891b0002005c011802d008a006a00bc00b1a7e005c00e891b00020d1401a401780060074017800b1236000407e8015002e34fc01280230f3a315c043800b123600040b68232804b021c00dc15516ba040200bc00b12360004006801c80070074017800b1236000400b80050016246c007800b1a7e010c48d8001000605b40124003801634fc48d8001005e007401980030086024c089801b18da01140c0813902ea011c42988f1073e315c3b48791005205ca012c64b05360092023c1670a0e192c9208108808b021c00e4043801600bc48d80010616002c0218d3f006600840f392f9042631b48ed94df0661010e005801d005e246c020c001002d000e002800b0066084c63680cd01324be4001851321ce0d1469f810f258d0076005891b029a34fc0a28009008203ec02180e308da00c47d88345015a007436c814080870014005891b029a34fc089800e80830014005891b029a34fc32580dd159204f40a480f7007705740074035810e1482017d3bb00570014015402d825e0632015c02d0015007e92c800a802b00540bb81230201005600a8175023a042a00ac123023e032a008c085077e05ca005c00b0002086400280112776018a008c005003d002e002800b00ae004408a400b800a00ac03a88df009a0054a0c93bb00ca01fc08a80630016031a015c00504924eec02f811500c6046c01584111aa242ec02885c9040e03a4a0c82ef0dee01fa015c00500be046c9dd8063022a0054a0c814700fe00bc063927f005600dc45a85c9041d00560028077002a00149d0805707a60452011c02301cd00c60028002805f001403f84a1022900b6019919b0005008e011813f000a246c0314023800a0a84342800e803b16442614003803a000c031801f822a506403f93a100ca01dc01780c6803b000c02b8115001e0046008835c802b4dfc0264011851a34a2007c00f0006018c08a801100fe005403280c6802b00bc000807680235064007c0730007246c00080030022237c007803a8023036409f8087007d000e0008015001e05340008015001e00440948597003a007c0a393010b6212ac001811102562c4200fc001002a003c00bc0170251007600a800f002204a42cb813300060444067844f012a532c91b88e5026242b423d91ed24ad00460088015001e506400bc087000d00460088015802a) (q (ReplayFast.packedGroup 4 0x34fa003c19d000e002c019891b0006001469f800f0602338a007c00d027a0994044400d807a00c422a84a5094e084c32482af001a1e2c2da400d88aa084c009879d02ba4fd42a540078016246c0ce8007007a02ea003c00b1236021c0ce8003092e00c400280bb000e0ec408f82b10159001e005891b08221054aa080a2800b001448d800f001a001c9dd8030801b00340a6400fa4b2001600281148007002c48d8003007a34fc0a6802f0081000e00e8003001e00c400c811b02ba052c043800b1236000400b8825215a34fc083844d07d2014c0bc817b02aa0404290811318a2025409a85c90a0e06a496680712b1a450c31f816f0932128c8cc4017804e113400b805c8033002c48d80010019005e0438154801f0014001802f0016246c003800f0076042a007c0050016246c08d800f0023002c69f891b000205dc08982b1027205d496780951155000e017800b123600040198003002e061c00381770106042c69f8ac900360094008808b03c654fc00c82fb2a1e43e401082252706088c0ba835f013e2aec55585df0356314401c8022804b002c01780071a7e042c48d800102ee04ac00a8345007d006e0178017000e000c24f810a8023002c0178017000e34fc32580dd1592000c0858083123600040bb8187003a2b7400d83310022) (ReplayFast.packedGroup 3 0x56001400088df00223ec401e800b0012001c001817b02aa04d436c800d0b6a1ee400740118002000c0bb40098022537a002c01300020012003c003000e0022005c1130015004e69f800a80230a54005400f8f4616245e3400d8006037c000c001000f246c0054003803e002c0ce8031000600141588d3e80070034043800d033a0014226800b1a7e001c001936b123600c405680fb0362105405184770465003600f80312776002c0ce80051a7e007c003810b00620ac400a8010800f002c0ce800724b2002c01980030062056c0028083001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38772 : (runProg 6 (evenMask 217) (s38772,get4 s38772 0) p38772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h86 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3303,(R (R Z7523 u98 98) u104 104),(R u1 Z3 1)⟩,⟨Z913,Z4416,Z913,Z913⟩,⟨Z1773,Z5676,Z1773,Z1773⟩,⟨Z2646,Z6915,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z361 8),Z3566,(R Z7803 u104 104),(R u8 Z361 8)⟩,⟨(R u85 Z1176 85),Z4656,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u8 Z2029 8),Z5839,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2804 u86 86),Z7034,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,⟨(R u94 Z1350 94),Z5138,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u37 Z2285 37),Z6160,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),Z7158,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,⟨(R u94 Z1542 94),Z5388,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2437,Z6469,Z2437,Z2437⟩,⟨Z3187,Z7337,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3339,(R (R Z7644 u98 98) u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z973 91),Z4484,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1876 37),Z5749,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u116 Z2689 116),Z6937,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1201,Z4716,Z1201,Z1201⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨Z2841,Z7059,Z2841,Z2841⟩⟩,⟨⟨Z675,Z3823,Z675,Z675⟩,⟨(R u91 Z1383 91),Z5172,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,Z6245,Z2332,Z2332⟩,⟨(R u121 Z2976 121),(R Z7194 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4204,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1570 27),(R Z5430 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2453 44),(R Z6550 u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3211,Z7385,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3415,(R Z7666 u104 104),(R u65 Z129 65)⟩,⟨(R u68 Z1021 68),Z4552,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1906 37),Z5787,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2714 37),(R Z6972 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z504,Z3647,Z504,Z504⟩,⟨Z1219,Z5072,Z1219,Z1219⟩,⟨(R Z2217 u108 108),Z6066,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2874,(R Z7085 u98 98),Z2874,Z2874⟩⟩,⟨⟨Z702,Z3864,Z702,Z702⟩,⟨(R u27 Z1401 27),(R Z5215 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6316,Z2371,Z2371⟩,⟨Z3052,Z7235,Z3052,Z3052⟩⟩,⟨⟨Z806,Z4276,Z806,Z806⟩,⟨(R Z1627 u30 30),(R Z5487 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2519 121),(R Z6620 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,Z7433,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3472,(R (R Z7745 u98 98) u104 104),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4604,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1960 37),Z5812,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2764,Z7003,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z555 91),Z3727,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5097 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),Z6109,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2909 u104 104),(R (R Z7129 u98 98) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z719,Z3942,Z719,Z719⟩,⟨(R (R Z1469 u21 21) u30 30),Z5328,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2407,Z6356,Z2407,Z2407⟩,⟨(R u121 Z3142 121),Z7293,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4344 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1649,Z5556,Z1649,Z1649⟩,⟨(R u116 Z2578 116),(R Z6893 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3282,Z7474,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3309,(R Z7531 u104 104),(R u1 Z9 1)⟩,⟨(R (R Z932 u66 66) u86 86),Z4436,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨(R u116 Z2677 116),Z6920,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u8 Z368 8),Z3572,(R Z7809 u104 104),(R u8 Z368 8)⟩,⟨Z1181,Z4669,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z5848,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2808,Z7039,Z2808,Z2808⟩⟩,⟨⟨Z644,Z3786,Z644,Z644⟩,⟨Z1357,Z5150,Z1357,Z1357⟩,⟨(R u37 Z2294 37),Z6174,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2948 57),Z7166,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,⟨(R u94 Z1549 94),Z5394,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u44 Z2441 44),Z6476,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u94 Z3194 94),Z7342,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R Z7650 u98 98),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4504,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z5760,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2693 116),Z6943,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z472,Z3618,Z472,Z472⟩,⟨Z1205,Z4732,Z1205,Z1205⟩,⟨(R (R Z2164 u98 98) u108 108),Z6038,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2855,Z7067,Z2855,Z2855⟩⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨(R u91 Z1388 91),Z5177,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R Z6261 u104 104),Z2345,Z2345⟩,⟨(R u121 Z2980 121),Z7200,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z783,Z4228,Z783,Z783⟩,⟨(R u91 Z1584 91),(R Z5466 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2465,(R Z6562 u98 98),Z2465,Z2465⟩,⟨Z3240,(R Z7403 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3437,Z7677,(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z4568,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1910 37),Z5792,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2734 101),Z6977,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z510 u66 66),Z3665,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1232,Z5077,Z1232,Z1232⟩,⟨Z2222,(R Z6071 u104 104),Z2222,Z2222⟩,⟨(R Z2884 u52 52),Z7090,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z706,Z3874,Z706,Z706⟩,⟨(R u91 Z1421 91),Z5281,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,(R Z6320 u104 104),Z2378,Z2378⟩,⟨(R u116 Z3096 116),(R Z7251 u98 98),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z813,Z4292,Z813,Z813⟩,⟨Z1631,(R Z5496 u86 86),Z1631,Z1631⟩,⟨Z2541,(R Z6625 u104 104),Z2541,Z2541⟩,⟨Z3270,(R Z7448 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z300,Z3508,(R Z7758 u98 98),Z300⟩,⟨Z1111,Z4616,Z1111,Z1111⟩,⟨(R u37 Z1970 37),Z5816,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2774,(R Z7010 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z565,Z3745,Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5101 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6116,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2929 57),(R Z7135 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z731,Z4076,Z731,Z731⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5337,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2418,(R Z6370 u104 104),Z2418,Z2418⟩,⟨Z3158,(R Z7299 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z872 65),(R Z4360 u86 86),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5579,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2592 u98 98),Z6899,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3289,Z7480,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3313,(R Z7543 u104 104),(R u1 Z16 1)⟩,⟨Z936,Z4452,Z936,Z936⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨(R u116 Z2681 116),Z6926,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3578,(R Z7816 u104 104),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u85 Z1186 85),Z4684,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2100 121),Z5857,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2817,(R Z7045 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z665 u69 69),Z3810,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1371 27),Z5158,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2310 101),Z6188,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),Z7173,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z771,Z4164,Z771,Z771⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2445,Z6488,Z2445,Z2445⟩,⟨Z3198,(R Z7361 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,Z7655,(R u1 Z101 1)⟩,⟨(R Z1011 u52 52),Z4520,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1894 101),Z5770,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u116 Z2697 116),(R Z6949 u98 98),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z482,Z3633,Z482,Z482⟩,⟨(R u8 Z1211 8),Z5020,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2168 u98 98),Z6046,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2859,Z7073,Z2859,Z2859⟩⟩,⟨⟨(R Z692 u30 30),Z3839,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1393 91),Z5187,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2352,Z6294,Z2352,Z2352⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7209,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4244,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1591 91),(R Z5474 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6572 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3257,Z7409,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3446,Z7685,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4584,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 Z1914 37),Z5799,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6992 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3689,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1248 u72 72) u86 86),Z5084,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u44 Z2227 44),Z6082,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2889,Z7109,Z2889,Z2889⟩⟩,⟨⟨Z710,Z3879,Z710,Z710⟩,⟨(R u91 Z1425 91),Z5305,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6332,Z2382,Z2382⟩,⟨(R u57 Z3110 57),(R Z7266 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z822,Z4308,Z822,Z822⟩,⟨(R u94 Z1636 94),(R Z5507 u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2562 u52 52),Z6668,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3274,Z7455,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3515,(R Z7766 u98 98),(R (R Z347 u69 69) u72 72)⟩,⟨Z1154,Z4628,Z1154,Z1154⟩,⟨(R u37 Z1974 37),Z5820,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2778,(R Z7015 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u68 Z596 68),Z3750,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1321,Z5113,Z1321,Z1321⟩,⟨(R u44 Z2243 44),(R Z6130 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2933 121),Z7140,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z747,Z4096,Z747,Z747⟩,⟨(R u94 Z1527 94),Z5361,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2429,(R Z6454 u98 98),Z2429,Z2429⟩,⟨Z3170,Z7305,Z3170,Z3170⟩⟩,⟨⟨Z892,Z4380,Z892,Z892⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5616,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2616 u52 52),Z6903,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3295,Z7488,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7554,(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z1829 44),Z5734,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 Z2685 116),Z6931,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3593,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1190 85),Z4700,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2126,Z5871,Z2126,Z2126⟩,⟨Z2830,Z7053,Z2830,Z2830⟩⟩,⟨⟨(R Z670 u69 69),Z3816,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),Z5163,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R Z6202 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2956 57),Z7188,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z775,Z4180,Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z5422 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,(R Z6536 u98 98),Z2449,Z2449⟩,⟨(R u94 Z3202 94),(R Z7374 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,(R Z7661 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4536,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1899 101),Z5778,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),Z6954,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z488,Z3641,Z488,Z488⟩,⟨(R u8 Z1215 8),Z5043,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2175 44),Z6055,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2867,Z7079,Z2867,Z2867⟩⟩,⟨⟨Z698,Z3859,Z698,Z698⟩,⟨(R u27 Z1397 27),Z5191,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z6304,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7229,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4260,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1598 91),(R Z5478 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R Z6609 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,Z7428,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z247,Z3456,(R Z7738 u98 98),Z247⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4592,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z1941 101),Z5807,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2755,(R Z6998 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z546 91),Z3694,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u72 72),(R Z5090 u86 86),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2231 44),Z6094,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u116 Z2896 116),Z7115,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u94 Z714 94),Z3883,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1429 91),(R Z5318 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨(R u121 Z3132 121),(R Z7271 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4328 u86 86),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1644 94),Z5550,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2567 u52 52),Z6887,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3278,(R Z7463 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3540,(R Z7773 u104 104),(R Z352 u69 69)⟩,⟨(R Z1170 u21 21),Z4640,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),Z5829,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2800,Z7026,Z2800,Z2800⟩⟩,⟨⟨(R u68 Z608 68),Z3756,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1332 u30 30),Z5134,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2249 44),(R Z6139 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2939 121),(R Z7147 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,Z4112,Z753,Z753⟩,⟨(R u94 Z1533 94),Z5383,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2433,Z6460,Z2433,Z2433⟩,⟨(R Z3182 u30 30),(R Z7312 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z901,Z4400,Z901,Z901⟩,⟨Z1734,Z5663,Z1734,Z1734⟩,⟨(R u116 Z2624 116),(R Z6909 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3299,Z7506,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3304,(R Z7525 u98 98),(R u1 Z4 1)⟩,⟨Z918,Z4424,Z918,Z918⟩,⟨Z1786,Z5677,Z1786,Z1786⟩,⟨(R u116 Z2674 116),Z6916,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u8 Z362 8),Z3568,(R Z7805 u104 104),(R u8 Z362 8)⟩,⟨(R u85 Z1177 85),Z4660,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u8 Z2030 8),Z5841,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2805 u86 86),Z7035,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z640,Z3780,Z640,Z640⟩,⟨(R u94 Z1351 94),Z5139,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u37 Z2287 37),Z6162,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2945 121),Z7160,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z759,(R Z4132 u86 86),Z759,Z759⟩,⟨(R u94 Z1545 94),Z5389,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2438,Z6470,Z2438,Z2438⟩,⟨(R u94 Z3188 94),Z7338,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,(R Z7646 u98 98),(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z4488,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z5754,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2690 116),(R Z6938 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z455,Z3615,Z455,Z455⟩,⟨Z1202,Z4720,Z1202,Z1202⟩,⟨Z2137,Z6032,Z2137,Z2137⟩,⟨Z2850,(R Z7060 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z676,Z3824,Z676,Z676⟩,⟨(R u91 Z1384 91),Z5174,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨(R u121 Z2977 121),Z7196,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,Z4212,Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z5445 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2454 44),(R Z6552 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,Z7399,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3417,Z7673,(R u68 Z175 68)⟩,⟨(R u116 Z1022 116),Z4556,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1907 37),Z5788,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2722 u21 21),Z6973,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z506 u66 66),Z3651,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1220 8),(R Z5073 u86 86),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2219 u108 108),Z6068,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2875,Z7086,Z2875,Z2875⟩⟩,⟨⟨(R u94 Z703 94),Z3866,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1402 27),(R Z5221 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,(R Z6317 u104 104),Z2374,Z2374⟩,⟨(R u44 Z3071 44),Z7236,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z807,Z4280,Z807,Z807⟩,⟨(R Z1628 u30 30),(R Z5490 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u121 Z2523 121),(R Z6621 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3267,(R Z7444 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3491,(R (R Z7746 u98 98) u104 104),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4605,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1961 37),Z5813,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2766,Z7004,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z557 91),Z3729,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5098 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2236 44),Z6110,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2915 57),(R Z7131 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z724,Z4052,Z724,Z724⟩,⟨(R Z1470 u30 30),Z5331,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2413,(R Z6362 u98 98),Z2413,Z2413⟩,⟨(R u121 Z3143 121),Z7295,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4348 u86 86),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1651,Z5557,Z1651,Z1651⟩,⟨(R u116 Z2580 116),Z6895,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3283,Z7476,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3310,Z7537,(R u1 Z10 1)⟩,⟨(R Z933 u66 66),Z4440,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1814,Z5703,Z1814,Z1814⟩,⟨(R u116 Z2678 116),(R Z6922 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u8 Z369 8),Z3574,(R Z7810 u104 104),(R u8 Z369 8)⟩,⟨Z1182,Z4672,Z1182,Z1182⟩,⟨Z2086,Z5849,Z2086,Z2086⟩,⟨Z2811,Z7041,Z2811,Z2811⟩⟩,⟨⟨Z645,Z3789,Z645,Z645⟩,⟨(R u27 Z1363 27),Z5153,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),Z6176,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2949 57),Z7170,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5399,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u44 Z2442 44),Z6482,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3195,(R (R Z7354 u98 98) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,(R Z7651 u98 98),(R u1 Z44 1)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨(R u101 Z1890 101),Z5761,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2694 116),Z6944,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z475,Z3619,Z475,Z475⟩,⟨Z1206,Z4912,Z1206,Z1206⟩,⟨(R (R Z2165 u98 98) u108 108),Z6040,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2856,Z7068,Z2856,Z2856⟩⟩,⟨⟨Z684,Z3833,Z684,Z684⟩,⟨(R u91 Z1389 91),Z5181,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,(R Z6262 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2981 121),Z7203,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z784,Z4232,Z784,Z784⟩,⟨(R u91 Z1585 91),(R Z5467 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2471,(R Z6564 u98 98),Z2471,Z2471⟩,⟨Z3245,Z7405,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3441,Z7679,(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u116 Z1028 116),Z4572,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1911 37),Z5795,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6979,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z511 u66 66),Z3666,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1234,Z5078,Z1234,Z1234⟩,⟨(R u44 Z2224 44),(R Z6072 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2885 u52 52),Z7093,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u94 Z707 94),Z3875,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1422 91),Z5283,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,Z6326,Z2379,Z2379⟩,⟨(R Z3101 u108 108),(R Z7254 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z815,Z4296,Z815,Z815⟩,⟨(R Z1632 u30 30),(R Z5501 u86 86),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2547,(R Z6626 u104 104),Z2547,Z2547⟩,⟨Z3271,(R Z7450 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3509,(R Z7760 u98 98),(R u8 Z305 8)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u37 Z1971 37),Z5817,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2775,(R Z7011 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u44 Z578 44),Z3746,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5106,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2240 44),Z6121,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2930 121),(R Z7136 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,Z4080,Z733,Z733⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5338,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2425,(R Z6371 u104 104),Z2425,Z2425⟩,⟨Z3160,Z7301,Z3160,Z3160⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4364 u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5582,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6900,Z2594,Z2594⟩,⟨Z3292,Z7481,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3314,(R Z7544 u104 104),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),Z4456,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z5716,Z1819,Z1819⟩,⟨(R u116 Z2682 116),Z6927,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z406,Z3579,(R Z7817 u104 104),Z406⟩,⟨(R u85 Z1187 85),Z4688,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z5864,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,Z7047,Z2824,Z2824⟩⟩,⟨⟨(R Z666 u69 69),Z3811,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1372 27),Z5159,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2311 101),(R Z6194 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2953 57),(R Z7178 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z772,Z4168,Z772,Z772⟩,⟨(R u27 Z1554 27),Z5404,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2446 44),Z6490,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u94 Z3199 94),(R Z7362 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3384,Z7657,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4524,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1895 101),Z5771,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2698 116),Z6950,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z483,Z3635,Z483,Z483⟩,⟨Z1212,Z5030,Z1212,Z1212⟩,⟨(R (R Z2169 u98 98) u108 108),Z6048,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2861,(R Z7074 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R Z694 u30 30),Z3841,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1394,Z5188,Z1394,Z1394⟩,⟨Z2353,Z6296,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7210,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z789,Z4248,Z789,Z789⟩,⟨(R u91 Z1592 91),(R Z5475 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2485 u104 104),(R Z6605 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3258,(R Z7424 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3447,Z7686,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1032 68),Z4585,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1915 37),Z5800,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6993 u98 98) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3690,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u86 86),Z5086,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 Z2228 44),Z6084,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u116 Z2890 116),(R Z7110 u104 104),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u94 Z711 94),Z3880,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1426 91),Z5308,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z6338,Z2388,Z2388⟩,⟨(R u57 Z3111 57),(R Z7267 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4312,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,Z5529,Z1640,Z1640⟩,⟨(R Z2563 u52 52),Z6884,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3275,Z7458,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3531,(R Z7767 u98 98),(R (R Z348 u69 69) u72 72)⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨(R u101 Z1995 101),Z5821,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2779,Z7022,Z2779,Z2779⟩⟩,⟨⟨(R u68 Z602 68),Z3752,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1329 u30 30),Z5118,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2244 44),(R Z6132 u98 98),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2934 121),Z7142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z749,Z4100,Z749,Z749⟩,⟨(R u94 Z1529 94),Z5366,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2430,(R Z6456 u98 98),Z2430,Z2430⟩,⟨Z3172,Z7306,Z3172,Z3172⟩⟩,⟨⟨Z894,Z4384,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5618,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2618 u52 52),Z6905,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3296,(R Z7502 u98 98),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,Z7559,(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4472,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5735,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2686 116),Z6932,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3595,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,Z4704,Z1193,Z1193⟩,⟨(R u44 Z2128 44),Z5872,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2831,Z7054,Z2831,Z2831⟩⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨(R u91 Z1379 91),Z5165,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R Z6204 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2973 121),Z7190,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z776,Z4184,Z776,Z776⟩,⟨(R u27 Z1564 27),(R Z5424 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R (R Z6538 u98 98) u104 104),Z2450,Z2450⟩,⟨(R u94 Z3203 94),(R Z7375 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3394,(R Z7662 u104 104),(R u65 Z125 65)⟩,⟨Z1016,Z4540,Z1016,Z1016⟩,⟨(R u101 Z1901 101),Z5782,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2706 37),Z6956,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z497,Z3642,Z497,Z497⟩,⟨Z1216,Z5064,Z1216,Z1216⟩,⟨(R u44 Z2179 44),Z6056,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2868,Z7080,Z2868,Z2868⟩⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨(R u27 Z1398 27),Z5192,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2366,(R Z6310 u98 98),Z2366,Z2366⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7230 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4264,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1606,(R Z5479 u86 86),Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R Z6610 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3263,Z7429,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3460,(R Z7740 u98 98),(R u8 Z261 8)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4593,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5808,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2758,(R Z6999 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z548 91),Z3703,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5092 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u44 Z2232 44),Z6096,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u116 Z2898 116),Z7116,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z715,Z3884,Z715,Z715⟩,⟨(R u91 Z1430 91),(R Z5320 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6346,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7280,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4332 u86 86),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1646 94),Z5552,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2568 116),Z6889,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3279,(R Z7465 u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3545,(R Z7774 u104 104),(R u8 Z355 8)⟩,⟨Z1173,Z4644,Z1173,Z1173⟩,⟨(R u101 Z1999 101),Z5832,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2801 u86 86),Z7028,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z614 u108 108),Z3757,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1344 94),Z5135,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2276,(R Z6140 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2940 121),(R Z7149 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,Z4116,Z754,Z754⟩,⟨(R u94 Z1536 94),Z5385,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2434,(R Z6461 u104 104),Z2434,Z2434⟩,⟨(R Z3183 u30 30),(R Z7333 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z902,Z4404,Z902,Z902⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R u116 Z2626 116),Z6911,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3300,Z7507,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3307,(R Z7526 u98 98),(R u1 Z5 1)⟩,⟨Z924,Z4428,Z924,Z924⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u116 Z2675 116),Z6917,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u8 Z363 8),Z3569,(R Z7806 u104 104),(R u8 Z363 8)⟩,⟨(R u85 Z1178 85),Z4664,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u8 Z2031 8),Z5843,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2806,Z7036,Z2806,Z2806⟩⟩,⟨⟨Z642,Z3783,Z642,Z642⟩,⟨(R u94 Z1352 94),Z5144,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u37 Z2290 37),Z6166,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2946,Z7162,Z2946,Z2946⟩⟩,⟨⟨Z760,Z4136,Z760,Z760⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5390,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2439,Z6472,Z2439,Z2439⟩,⟨Z3192,Z7340,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R Z7647 u98 98),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4492,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z5757,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2691 116),Z6940,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨Z1203,Z4724,Z1203,Z1203⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨Z2853,Z7062,Z2853,Z2853⟩⟩,⟨⟨Z678,Z3828,Z678,Z678⟩,⟨(R u91 Z1385 91),Z5175,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z6248,Z2341,Z2341⟩,⟨(R u121 Z2978 121),Z7197,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,Z4216,Z781,Z781⟩,⟨(R u27 Z1572 27),(R Z5452 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,(R Z6558 u98 98),Z2455,Z2455⟩,⟨Z3233,(R Z7401 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3420,Z7675,(R u68 Z176 68)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4560,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u37 Z1908 37),Z5789,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2729 101),(R Z6974 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z507 u66 66),Z3661,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u8 Z1221 8),Z5074,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2220 u108 108),(R Z6069 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2879,(R Z7087 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z704,Z3868,Z704,Z704⟩,⟨(R u27 Z1403 27),Z5233,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,(R Z6318 u104 104),Z2376,Z2376⟩,⟨(R Z3074 u52 52),Z7237,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z809,Z4284,Z809,Z809⟩,⟨(R Z1629 u30 30),(R Z5492 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u121 Z2529 121),(R Z6622 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,(R (R Z7445 u98 98) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3495,(R (R Z7747 u98 98) u104 104),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1107,Z4608,Z1107,Z1107⟩,⟨(R u37 Z1962 37),Z5814,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2768,Z7007,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z558 91),Z3742,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5099 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2237 44),Z6112,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2916 57),(R Z7132 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z726,Z4060,Z726,Z726⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5333,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2414,(R Z6364 u98 98),Z2414,Z2414⟩,⟨(R u121 Z3144 121),(R Z7297 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4352 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1652,Z5568,Z1652,Z1652⟩,⟨(R u116 Z2582 116),Z6896,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3284,Z7477,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3311,(R Z7540 u104 104),(R u1 Z11 1)⟩,⟨(R (R Z934 u66 66) u86 86),Z4444,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨Z1815,Z5705,Z1815,Z1815⟩,⟨(R u116 Z2679 116),Z6923,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u8 Z373 8),Z3575,(R Z7811 u104 104),(R u8 Z373 8)⟩,⟨Z1183,Z4676,Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z5850,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,(R Z7043 u98 98),Z2813,Z2813⟩⟩,⟨⟨Z647,Z3792,Z647,Z647⟩,⟨(R u27 Z1364 27),Z5155,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2304 101),Z6185,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),Z7171,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5400,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2443,Z6484,Z2443,Z2443⟩,⟨Z3196,(R Z7356 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R Z7652 u104 104),(R u1 Z45 1)⟩,⟨Z989,Z4512,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5764,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2695 116),Z6945,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨(R u8 Z1207 8),Z4917,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2166 u108 108),Z6042,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2857,Z7070,Z2857,Z2857⟩⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,⟨(R u91 Z1391 91),Z5184,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,(R Z6264 u104 104),Z2350,Z2350⟩,⟨(R u121 Z2982 121),(R Z7205 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4236,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),(R Z5470 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,(R Z6569 u104 104),Z2477,Z2477⟩,⟨Z3247,Z7406,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3443,Z7680,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1029 68),Z4576,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1912 37),Z5796,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2738 101),Z6980,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3668,Z512,Z512⟩,⟨Z1236,Z5079,Z1236,Z1236⟩,⟨(R u44 Z2225 44),Z6078,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u116 Z2886 116),Z7094,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z708,Z3876,Z708,Z708⟩,⟨(R u91 Z1423 91),Z5294,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z6328,Z2380,Z2380⟩,⟨Z3105,(R Z7256 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z816,Z4300,Z816,Z816⟩,⟨(R u94 Z1634 94),(R Z5503 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2558,(R Z6628 u104 104),Z2558,Z2558⟩,⟨Z3272,(R Z7451 u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3510,(R Z7761 u98 98),(R u8 Z308 8)⟩,⟨(R (R Z1116 u21 21) u30 30),Z4621,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,⟨(R u37 Z1972 37),Z5818,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2776,(R Z7013 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z586 u4 4),Z3747,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5111,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2241 44),Z6122,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2931 121),(R Z7137 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z739,Z4084,Z739,Z739⟩,⟨(R u94 Z1483 94),Z5339,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2426,(R Z6372 u104 104),Z2426,Z2426⟩,⟨Z3166,Z7302,Z3166,Z3166⟩⟩,⟨⟨Z883,(R Z4368 u86 86),Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5583,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,Z6901,Z2606,Z2606⟩,⟨Z3293,Z7482,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R Z7545 u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z1820 44),Z5721,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 Z2683 116),Z6929,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3589,Z7836,(R u1 Z411 1)⟩,⟨(R u85 Z1188 85),Z4692,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨Z2827,Z7050,Z2827,Z2827⟩⟩,⟨⟨(R Z668 u69 69),Z3813,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1374 27),Z5161,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2313 101),(R Z6196 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2954 57),(R Z7180 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z773,Z4172,Z773,Z773⟩,⟨(R u27 Z1558 27),Z5410,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2447 44),Z6492,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u94 Z3200 94),(R Z7371 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3385,Z7658,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4528,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),Z5772,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2699 116),(R Z6951 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z484,Z3637,Z484,Z484⟩,⟨(R u8 Z1213 8),Z5032,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2170,Z6053,Z2170,Z2170⟩,⟨Z2862,Z7076,Z2862,Z2862⟩⟩,⟨⟨(R Z695 u30 30),Z3854,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1395 27),Z5189,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2354,Z6301,Z2354,Z2354⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7212,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4252,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1596 91),(R Z5476 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6606 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3259,Z7425,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3449,(R (R Z7733 u98 98) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1033 116),Z4587,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1939 101),Z5801,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6995 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3691,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1250 u72 72) u86 86),Z5087,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u44 Z2229 44),Z6090,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u116 Z2892 116),Z7112,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z712,Z3881,Z712,Z712⟩,⟨(R u91 Z1427 91),Z5309,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z6340,Z2389,Z2389⟩,⟨(R u57 Z3112 57),(R Z7269 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4316 u86 86),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z5530,Z1642,Z1642⟩,⟨(R Z2564 u52 52),Z6885,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3276,Z7459,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3536,(R Z7770 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨Z1167,Z4633,Z1167,Z1167⟩,⟨(R u101 Z1996 101),Z5824,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2781,Z7024,Z2781,Z2781⟩⟩,⟨⟨Z603,Z3753,Z603,Z603⟩,⟨(R Z1330 u30 30),Z5128,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2245 44),(R Z6137 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2936 121),Z7143,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,⟨(R u94 Z1530 94),Z5381,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2431,Z6457,Z2431,Z2431⟩,⟨(R Z3180 u30 30),Z7308,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z896,Z4388,Z896,Z896⟩,⟨Z1726,Z5637,Z1726,Z1726⟩,⟨(R u116 Z2621 116),(R Z6907 u98 98),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3297,Z7503,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,Z7560,(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4476,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1873 37),Z5736,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2687 116),Z6934,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3596,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,Z4708,Z1194,Z1194⟩,⟨(R u44 Z2130 44),Z5882,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2837,Z7056,Z2837,Z2837⟩⟩,⟨⟨Z672,Z3818,Z672,Z672⟩,⟨(R u91 Z1381 91),Z5168,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z6210,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2974 121),(R Z7192 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4188,Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z5428 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,(R (R Z6540 u98 98) u104 104),Z2451,Z2451⟩,⟨(R u94 Z3204 94),(R Z7376 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R Z7664 u104 104),(R u65 Z126 65)⟩,⟨(R u68 Z1018 68),Z4544,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5784,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2708 37),Z6957,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z498,Z3644,Z498,Z498⟩,⟨(R u8 Z1217 8),Z5065,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2207,(R Z6062 u98 98),Z2207,Z2207⟩,⟨Z2869,Z7081,Z2869,Z2869⟩⟩,⟨⟨(R u94 Z700 94),Z3861,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1399 27),Z5194,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R Z6312 u98 98),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7232,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z800,Z4268,Z800,Z800⟩,⟨Z1625,(R Z5480 u86 86),Z1625,Z1625⟩,⟨(R u57 Z2499 57),(R Z6612 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,Z7431,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z272,Z3464,(R (R Z7742 u98 98) u104 104),Z272⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4596,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1958,Z5809,Z1958,Z1958⟩,⟨Z2760,(R Z7000 u98 98),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z550 91),Z3725,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1254,(R Z5093 u86 86),Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z6098,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2900,Z7117,Z2900,Z2900⟩⟩,⟨⟨(R u94 Z716 94),Z3886,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1446,(R Z5324 u86 86),Z1446,Z1446⟩,⟨Z2404,Z6353,Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7282,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4336 u86 86),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1647 94),Z5553,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u116 Z2571 116),(R Z6891 u98 98),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3280,(R Z7466 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3563,(R Z7775 u104 104),(R u8 Z356 8)⟩,⟨(R Z1174 u21 21),Z4648,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2000 101),Z5834,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2802 u86 86),Z7029,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨(R u94 Z1345 94),Z5136,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u37 Z2278 37),Z6152,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),(R Z7150 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,⟨(R u94 Z1538 94),Z5386,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2435,(R Z6462 u104 104),Z2435,Z2435⟩,⟨(R Z3184 u30 30),Z7334,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z906,Z4408,Z906,Z906⟩,⟨Z1737,Z5671,Z1737,Z1737⟩,⟨(R u116 Z2627 116),Z6912,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3301,Z7509,Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3308,(R Z7528 u98 98),(R u1 Z8 1)⟩,⟨(R (R Z930 u66 66) u86 86),Z4432,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨Z1788,Z5689,Z1788,Z1788⟩,⟨(R u116 Z2676 116),Z6918,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u8 Z367 8),Z3570,(R Z7807 u104 104),(R u8 Z367 8)⟩,⟨Z1180,Z4668,Z1180,Z1180⟩,⟨Z2032,Z5847,Z2032,Z2032⟩,⟨Z2807,Z7038,Z2807,Z2807⟩⟩,⟨⟨Z643,Z3784,Z643,Z643⟩,⟨Z1353,Z5148,Z1353,Z1353⟩,⟨(R u37 Z2291 37),Z6168,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z7165,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4140,Z761,Z761⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5393,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u44 Z2440 44),Z6473,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u94 Z3193 94),Z7341,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R Z7649 u98 98),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4500,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1888 37),Z5759,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u116 Z2692 116),Z6941,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z471,Z3617,Z471,Z471⟩,⟨(R u8 Z1204 8),Z4728,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨Z2854,Z7065,Z2854,Z2854⟩⟩,⟨⟨Z680,Z3829,Z680,Z680⟩,⟨(R u91 Z1387 91),Z5176,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,(R Z6254 u98 98),Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z7199,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4220,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1580 91),(R Z5464 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,(R Z6560 u98 98),Z2464,Z2464⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3433,Z7676,(R u68 Z187 68)⟩,⟨Z1026,Z4564,Z1026,Z1026⟩,⟨(R u37 Z1909 37),Z5790,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 Z2732 101),Z6976,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3663,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1223,Z5076,Z1223,Z1223⟩,⟨(R Z2221 u108 108),(R Z6070 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2881 u52 52),Z7089,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u94 Z705 94),Z3873,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1404 27),Z5276,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,(R Z6319 u104 104),Z2377,Z2377⟩,⟨(R u116 Z3089 116),(R (R Z7249 u98 98) u104 104),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z810,Z4288,Z810,Z810⟩,⟨(R Z1630 u30 30),(R Z5493 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2537,(R Z6624 u104 104),Z2537,Z2537⟩,⟨Z3269,(R Z7447 u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3496,(R Z7756 u98 98),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R u37 Z1969 37),Z5815,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,Z7008,Z2771,Z2771⟩⟩,⟨⟨Z560,Z3743,Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5100 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2238 44),Z6114,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2923 57),(R Z7134 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z728,Z4072,Z728,Z728⟩,⟨(R u94 Z1476 94),Z5334,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2415,(R Z6369 u104 104),Z2415,Z2415⟩,⟨Z3155,Z7298,Z3155,Z3155⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4356 u86 86),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1657,Z5570,Z1657,Z1657⟩,⟨Z2585,Z6898,Z2585,Z2585⟩,⟨Z3288,Z7478,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3312,(R Z7541 u104 104),(R u1 Z13 1)⟩,⟨(R (R Z935 u66 66) u86 86),Z4448,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u116 Z2680 116),(R Z6924 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3577,(R Z7815 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1184,Z4680,Z1184,Z1184⟩,⟨(R u121 Z2096 121),Z5852,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2815,Z7044,Z2815,Z2815⟩⟩,⟨⟨Z656,Z3805,Z656,Z656⟩,⟨(R u27 Z1365 27),Z5156,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z6186,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z7172,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5401,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2444,Z6486,Z2444,Z2444⟩,⟨(R u94 Z3197 94),(R Z7359 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z7654,Z88⟩,⟨(R Z1010 u4 4),Z4516,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1892 101),Z5767,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2696 116),Z6947,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨(R u8 Z1209 8),Z4923,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6044,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2858,(R Z7072 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z689,Z3837,Z689,Z689⟩,⟨(R u91 Z1392 91),Z5185,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2351,Z6276,Z2351,Z2351⟩,⟨Z2998,(R Z7207 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z786 8),Z4240,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),(R Z5472 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6570 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3251,Z7408,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3445,Z7681,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u116 Z1030 116),Z4580,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1913 37),Z5798,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2740 101),Z6981,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3670,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,Z5081,Z1245,Z1245⟩,⟨(R u44 Z2226 44),Z6080,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2887,(R Z7108 u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u94 Z709 94),Z3877,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1424 91),Z5297,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,Z6330,Z2381,Z2381⟩,⟨(R u57 Z3106 57),(R Z7257 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z819,Z4304,Z819,Z819⟩,⟨(R u94 Z1635 94),(R Z5505 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,⟨Z3273,(R Z7453 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z326,Z3512,(R Z7762 u98 98),Z326⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z5819,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2777,(R Z7014 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u68 Z593 68),Z3749,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1307,Z5112,Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z6124,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2932 121),Z7139,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z740,Z4088,Z740,Z740⟩,⟨(R u85 Z1493 85),Z5354,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2427,Z6380,Z2427,Z2427⟩,⟨Z3169,Z7304,Z3169,Z3169⟩⟩,⟨⟨Z890,Z4372,Z890,Z890⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5584,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,⟨Z3294,Z7486,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,Z7552,(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z1823 44),Z5728,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2684 116),Z6930,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3591,Z7842,(R u65 Z434 65)⟩,⟨(R u85 Z1189 85),Z4696,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z5869,Z2117,Z2117⟩,⟨Z2829,Z7052,Z2829,Z2829⟩⟩,⟨⟨(R Z669 u69 69),Z3814,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),Z5162,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z6201 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2955 57),Z7182,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z774,Z4176,Z774,Z774⟩,⟨(R u27 Z1559 27),Z5413,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2448 44),(R Z6534 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3201,(R Z7372 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3388,Z7659,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4532,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1898 101),Z5773,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,Z6953,Z2700,Z2700⟩⟩,⟨⟨Z485,Z3639,Z485,Z485⟩,⟨Z1214,Z5038,Z1214,Z1214⟩,⟨(R u44 Z2172 44),Z6054,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2863,Z7077,Z2863,Z2863⟩⟩,⟨⟨(R Z697 u30 30),Z3858,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u27 Z1396 27),Z5190,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2355,Z6302,Z2355,Z2355⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7228 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4256 u86 86),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1597 91),(R Z5477 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6608 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3260,(R Z7426 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3452,(R Z7735 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4588,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z1940 101),Z5805,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2753,(R Z6996 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3692,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z5088 u86 86),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u44 Z2230 44),Z6092,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2894,Z7113,Z2894,Z2894⟩⟩,⟨⟨(R u94 Z713 94),Z3882,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1428 91),Z5312,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z6342,Z2392,Z2392⟩,⟨(R u57 Z3118 57),(R Z7270 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z826,(R Z4320 u86 86),Z826,Z826⟩,⟨(R u94 Z1643 94),Z5535,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2565 u52 52),Z6886,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3277,(R Z7462 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3539,(R Z7771 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨Z1168,Z4636,Z1168,Z1168⟩,⟨(R u101 Z1997 101),Z5825,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2790,Z7025,Z2790,Z2790⟩⟩,⟨⟨(R u68 Z605 68),Z3754,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1331,Z5129,Z1331,Z1331⟩,⟨(R u44 Z2247 44),(R Z6138 u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2937 121),(R Z7146 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z752,Z4108,Z752,Z752⟩,⟨(R u94 Z1532 94),Z5382,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2432,Z6458,Z2432,Z2432⟩,⟨(R Z3181 u30 30),(R Z7310 u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z898,Z4396,Z898,Z898⟩,⟨Z1733,Z5639,Z1733,Z1733⟩,⟨(R u116 Z2623 116),Z6908,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3298,(R Z7504 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3337,(R Z7643 u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4480,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1875 37),Z5737,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u116 Z2688 116),(R Z6936 u98 98),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3613,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1199,Z4712,Z1199,Z1199⟩,⟨(R u44 Z2132 44),(R Z5922 u104 104),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2839,(R Z7058 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z673,Z3820,Z673,Z673⟩,⟨(R u91 Z1382 91),Z5171,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6234,Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7193,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z778,Z4192,Z778,Z778⟩,⟨(R u27 Z1566 27),(R Z5429 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2452 44),(R Z6546 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3205,Z7383,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R Z7665 u104 104),(R u65 Z127 65)⟩,⟨(R u116 Z1019 116),Z4548,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1905,Z5785,Z1905,Z1905⟩,⟨(R u37 Z2712 37),Z6958,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,⟨(R u8 Z1218 8),Z5066,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2214,(R Z6064 u98 98),Z2214,Z2214⟩,⟨Z2873,Z7083,Z2873,Z2873⟩⟩,⟨⟨Z701,Z3862,Z701,Z701⟩,⟨(R u27 Z1400 27),(R Z5214 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,Z6314,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7233,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z804,Z4272,Z804,Z804⟩,⟨Z1626,(R Z5481 u86 86),Z1626,Z1626⟩,⟨(R u121 Z2516 121),(R Z6618 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7432,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3465,(R (R Z7743 u98 98) u104 104),(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4600,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1959 37),Z5811,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2762,(R Z7001 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z554 91),Z3726,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5095 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2234 44),Z6100,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u116 Z2903 116),(R Z7128 u98 98),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u94 Z717 94),Z3891,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1447,(R Z5325 u86 86),Z1447,Z1447⟩,⟨Z2406,Z6354,Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z7286,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,(R Z4340 u86 86),Z830,Z830⟩,⟨(R u94 Z1648 94),Z5555,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2574,Z6892,Z2574,Z2574⟩,⟨Z3281,(R Z7467 u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3564,Z7789,(R u8 Z357 8)⟩,⟨(R u85 Z1175 85),Z4652,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2009 u104 104),Z5837,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2803 u86 86),Z7030,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z621,Z3776,Z621,Z621⟩,⟨Z1347,Z5137,Z1347,Z1347⟩,⟨(R u37 Z2284 37),Z6158,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),(R Z7151 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,Z4124,Z757,Z757⟩,⟨(R u94 Z1539 94),Z5387,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u44 Z2436 44),(R Z6464 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3186,(R Z7335 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z908,Z4412,Z908,Z908⟩,⟨Z1765,Z5672,Z1765,Z1765⟩,⟨(R u116 Z2630 116),Z6914,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3302,Z7510,Z3302,Z3302⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38772 ok38772)
