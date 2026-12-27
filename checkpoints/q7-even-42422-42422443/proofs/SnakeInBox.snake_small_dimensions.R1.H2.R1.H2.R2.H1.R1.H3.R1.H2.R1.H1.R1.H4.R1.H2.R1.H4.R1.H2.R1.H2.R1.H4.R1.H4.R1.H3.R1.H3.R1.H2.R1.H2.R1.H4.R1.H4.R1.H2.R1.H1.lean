import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s39296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304358953183) (lf 7010609521500759752752) (lf 90117)) (node (lf 11342749859) (lf 13690830853) (lf 11342749859) (lf 11342749859)) (node (lf 11953832472922519257092) (lf 1022418279878557708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 1153006176531857422) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253509) (lf 3211553) (lf 7969930291925018607676) (lf 1253509)) (node (lf 11879620749) (lf 1144039658604183652) (lf 11879620749) (lf 11879620749)) (node (lf 114912724082885) (lf 1022421579353014298) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 990882084149297172) (lf 2056429) (lf 2056429))) (node (node (lf 936845489248256140) (lf 3162463) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 131953073193006) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832787653) (lf 1022435875286089788) (lf 14832787653) (lf 14832787653)) (node (lf 141303419314353) (lf 6789149499130388987926) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 102815008776331) (lf 1026907585519583262) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 9372026955618059157562) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 7674521151578461880332) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783959) (lf 8560117997202043240474) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335429) (lf 141304224751857) (lf 1153029268558086192) (lf 1335429)) (node (lf 15503532199) (lf 1035945570965700694) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 1022418280012775438) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 7010591488410552565774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3309873) (lf 1153049060707205182) (lf 11476770955)) (node (lf 34637904994343) (lf 1144050653854679160) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415695) (lf 1022431475628900388) (lf 14027415695) (lf 14027415695)) (node (lf 7584194637) (lf 855785088431357972) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 8855274923874838855732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641372183) (lf 1044959921273897028) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 7010591492808599076886) (lf 811059) (lf 811059))) (node (node (lf 2080595983) (lf 1035923580867362862) (lf 2080595983) (lf 2080595983)) (node (lf 1548475) (lf 119861129461846) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 7231916387398939181068) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 6789194542823244169252) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 303109) (lf 3178761) (lf 1153024871048380472) (lf 303109)) (node (lf 7046897705) (lf 1135026961925505114) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 124806918242324) (lf 7047159881) (lf 7047159881)) (node (lf 136904835916005) (lf 1153029266276384782) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187981) (lf 3547567) (lf 1153042464845299792) (lf 1187981)) (node (lf 105015105872015) (lf 8412697169198452523038) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065127054) (lf 1044959919260631078) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523751535) (lf 140750642249748) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 3219847) (lf 1677910037) (lf 1677910037)) (node (lf 16577454231) (lf 139650057355316) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 140752723837016) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 8117423158830949711894) (lf 1859763) (lf 1859763))) (node (node (lf 87421577519247) (lf 12080021511) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 8486529214475047567450) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587351) (lf 1153035863212032012) (lf 17114587351) (lf 17114587351)) (node (lf 9445854496202495295672) (lf 8560172045895129923620) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 204807) (lf 3293455) (lf 1153049060304551992) (lf 204807)) (node (lf 1433771) (lf 16644104312) (lf 1433771) (lf 1433771)) (node (lf 13758980291) (lf 1022418280549646358) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 882787994900283412) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140973581) (lf 3260753) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 8486313017503677579310) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1022420481854636088) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722499121) (lf 7010456384819777716246) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 32437673615371) (lf 117656670355463) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416622745) (lf 8855355991966666555450) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 7674485122781442850828) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 1153040261929697302) (lf 16980549813) (lf 16980549813))) (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (node (lf 516153) (lf 139654620758136) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 6051207674188580175886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 114852565098911132447113276) (lf 1153025969352065062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155655) (lf 141304358756543) (lf 7969840213335401267248) (lf 155655)) (node (lf 15369314469) (lf 1026932874287022156) (lf 15369314469) (lf 15369314469)) (node (lf 13490495683) (lf 1022431474018287628) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 1153011674090078222) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384593) (lf 3178789) (lf 8191327249606954909756) (lf 1384593)) (node (lf 15906250893) (lf 1117019160485757030) (lf 15906250893) (lf 15906250893)) (node (lf 114912724033677) (lf 1022435873004388378) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 936839987327189012) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 8486529190285791756334) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482309) (lf 140754334220348) (lf 16443482309) (lf 16443482309)) (node (lf 9445818464107210014896) (lf 1153012774138593302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684845197) (lf 1134993976576671774) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 119860458373196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 6493947545257412608012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 1153024869035114522) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335431) (lf 141304291885296) (lf 8191291214212866113584) (lf 1335431)) (node (lf 15503581351) (lf 1135024762768031830) (lf 15503581351) (lf 15503581351)) (node (lf 15503909063) (lf 1022435872199081998) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 8560117990604973473806) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3309881) (lf 1153042464039993412) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988943) (lf 140752723410980) (lf 14966988943) (lf 14966988943)) (node (lf 16175177957) (lf 1044936275599491092) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044749778950) (lf 3482023) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416606359) (lf 8855355988668131672116) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 8191183113528157863958) (lf 2056437) (lf 2056437))) (node (node (lf 4228112407) (lf 1116988373152940039) (lf 4228112407) (lf 4228112407)) (node (lf 16980091061) (lf 131955757547606) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 7231952416195958210572) (lf 1826911) (lf 1826911)) (node (lf 136905641238745) (lf 1153018272636338212) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1613957) (lf 3293449) (lf 7674728341350577111096) (lf 1613957)) (node (lf 15637749927) (lf 15301910628) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 124807857881108) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 1153035863346249742) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81604190059559036492267526) (lf 3260741) (lf 1153042465382170712) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 131951999451166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 1022420481317765168) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735087) (lf 990906273405468692) (lf 8523735087) (lf 8523735087))) (node (node (lf 204821) (lf 3441021) (lf 204821) (lf 204821)) (node (lf 1107989974287270038) (lf 9298185932829023305780) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076770979996205891734) (lf 1044959923018727518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 7305793441184017317910) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 1080962875541815348) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 131956697071716) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530088606) (lf 1153049057351761932) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1007707) (lf 1153035864822644772) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335889) (lf 3227925) (lf 7969849227131725791292) (lf 335889)) (node (lf 11745452195) (lf 16912539772) (lf 11745452195) (lf 11745452195)) (node (lf 1794251) (lf 1022431474689376278) (lf 1794251) (lf 1794251)) (node (lf 893027) (lf 999881586956746772) (lf 893027) (lf 893027))) (node (node (lf 139277) (lf 3211609) (lf 139277) (lf 139277)) (node (lf 3959857203) (lf 9297996778346138517550) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1022431476971077688) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 8191048005539336503318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10404224882845061103626) (lf 131950321729543) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614280873) (lf 119859250413626) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962432152) (lf 738667307118788620) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023543) (lf 1153043560464629782) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 1035930177937129530) (lf 11208532131) (lf 11208532131)) (node (lf 499761) (lf 9372026978707803340900) (lf 499761) (lf 499761)) (node (lf 134705812644005) (lf 6936651389728249266190) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445872513900345131196) (lf 1153035864956862502) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286731) (lf 9445881521099734106334) (lf 1153024870511509552) (lf 286731)) (node (lf 56628003282983) (lf 1117004866700378188) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369609413) (lf 140752723214348) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 6936768483318561112078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3162407) (lf 8560289152679581302844) (lf 1646761)) (node (lf 15906349197) (lf 1144040758250029158) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898132676) (lf 140754333941786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 855780690384781332) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8855473078959908634670) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134154915823812) (lf 1044959920871243838) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445818463007429755056) (lf 7231916392896497319958) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12617728140) (lf 837765197262700590) (lf 12617728140) (lf 12617728140)) (node (lf 9224227823600260169882) (lf 136353133035596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 8191291202118238208026) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597579) (lf 3195139) (lf 8191345257408394657840) (lf 1597579)) (node (lf 3288670247) (lf 14630469637) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 140752723230734) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 8191201123528620867598) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3473723) (lf 1153035867104346182) (lf 1155085)) (node (lf 105015240155303) (lf 102265185058846) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966939791) (lf 1022420480646676518) (lf 14966939791) (lf 14966939791)) (node (lf 16980484325) (lf 936852081955274772) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 119858847760436) (lf 12416508055) (lf 12416508055)) (node (lf 135804250415303) (lf 140754334302278) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 7305757412386998288406) (lf 2056439) (lf 2056439))) (node (node (lf 6375858207) (lf 1144009971319816199) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 8855473100950141190230) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 7010609501709550452748) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 7231970443788607258660) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 319495) (lf 3244301) (lf 1153030368606601272) (lf 319495)) (node (lf 12416589993) (lf 15436128358) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 124809468690452) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 8560289127390813863950) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3211591) (lf 1153049062720471132) (lf 9731956875)) (node (lf 3288719377) (lf 8486529181489698734110) (lf 3288719377) (lf 3288719377)) (node (lf 1513271052884082704) (lf 1022425978875985968) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175194287) (lf 140752253059092) (lf 16175194287) (lf 16175194287))) (node (node (lf 729113) (lf 3359103) (lf 729113) (lf 729113)) (node (lf 1515577) (lf 9298194940028278063156) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 140754334580840) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566517) (lf 1153029266813255702) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592727) (lf 1144013270325116980) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325167) (lf 131956831289446) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 792711602964168718) (lf 1892579) (lf 1892579)) (node (lf 2056411) (lf 8560081975002093977638) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598057) (lf 3162391) (lf 1153025970828460092) (lf 598057)) (node (lf 12550758539) (lf 1035953267547095140) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1044959918186889238) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 846761396367736852) (lf 909387) (lf 909387))) (node (node (lf 663569) (lf 3342681) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 117659421818926) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1044959920468590648) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 6789140491931134230550) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550660251) (lf 837756401169678366) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399003) (lf 131953878499386) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357895706) (lf 936825693675880460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 6789194537325686030362) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013854883) (lf 1116994971095728186) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9298276037806919712880) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 8117243010447808053262) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 2089087) (lf 1153049059096592422) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548899) (lf 9408965512754617893054) (lf 1153025970023153712) (lf 548899)) (node (lf 10847144907794660253702) (lf 1144026464598868044) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736542807803314182) (lf 1022401787338113038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 8191147080333092323342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3326247) (lf 1153030369009254462) (lf 1812045835)) (node (lf 1062952877965000844) (lf 1144046255204073479) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854107422429315212) (lf 1022420480512458788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 990888681219162132) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1243006692703223812) (lf 3309929) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025317) (lf 9372080992216517935150) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 1022431477776384068) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 8191147084731138834454) (lf 958515) (lf 958515))) (node (node (lf 120958896783500) (lf 11678031918) (lf 120958896783500) (lf 120958896783500)) (node (lf 68723570860085) (lf 8855464088253328293964) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1153012773467504652) (lf 16980353243) (lf 16980353243)) (node (lf 141303956299993) (lf 8560289133987883630618) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7010609525898806263864) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1026940570868416602) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 124804904730644) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 8560145012202737745934) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1207006482650996740) (lf 3375425) (lf 1153049061244076102) (lf 1207006482650996740)) (node (lf 131404458762415) (lf 117658348077086) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065159878) (lf 1022425978204897318) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2072813) (lf 1044939574134423572) (lf 2072813) (lf 2072813))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 12819259543) (lf 126455917625396) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 140752723771472) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8191201127926667378710) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870927) (lf 918833288956182580) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 131956025983066) (lf 8523341871) (lf 8523341871)) (node (lf 122610245099679) (lf 7674728317161321299980) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445854497302812360888) (lf 1153024869706203172) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1368199) (lf 3162383) (lf 8191345261806441168952) (lf 1368199)) (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 1022401787874983958) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803241) (lf 738672804676943892) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222795) (lf 3342663) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795094032) (lf 9150620975343705309214) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948557) (lf 1022439173015715888) (lf 16174948557) (lf 16174948557)) (node (lf 2089199) (lf 6125012669280108625942) (lf 2089199) (lf 2089199))) (node (node (lf 14564139161) (lf 3473791) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119913) (lf 9372062981116543303732) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248486395928) (lf 6051171644292049518604) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2040053) (lf 8191291199919214952470) (lf 2040053) (lf 2040053))) (node (node (lf 999903581552459926) (lf 963872583899070522) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228358201) (lf 136355548954736) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 999877188910219278) (lf 57731139018789) (lf 57731139018789)) (node (lf 14020088513050675347548) (lf 1153022670817132582) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253511) (lf 3326231) (lf 7969885255928744820796) (lf 1253511)) (node (lf 12684976293) (lf 1117018060839911524) (lf 12684976293) (lf 12684976293)) (node (lf 51132727140365) (lf 1022408385213284378) (lf 51132727140365) (lf 51132727140365)) (node (lf 614443) (lf 828752495148040212) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3473755) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 8486484154289517969454) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 1130507972691607612) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347153) (lf 7674584207470803320854) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627467) (lf 10603446277) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 8486529196882861523002) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350219) (lf 6051207673089068548108) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130791) (lf 7969786158045244817434) (lf 16712130791) (lf 16712130791))) (node (node (lf 10773132748219717271556) (lf 1144016568389681159) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161600707) (lf 1022401787203895308) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 6493947546356924235790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 14093884496544902529086) (lf 7674674293757002055728) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 141304358953151) (lf 7231970450385677025328) (lf 155653)) (node (lf 12148056227) (lf 13691297868) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1022421578413490188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 6493992582353198022670) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384581) (lf 3244321) (lf 8191291220809935880252) (lf 1384581)) (node (lf 15906250917) (lf 1144039658738401380) (lf 15906250917) (lf 15906250917)) (node (lf 114912724082829) (lf 1022424877887946778) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1044925280483049492) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 136351119769646) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832836805) (lf 1044959920737026108) (lf 14832836805) (lf 14832836805)) (node (lf 132506789224625) (lf 7231871356900223533078) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073901723) (lf 1035914784774340638) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 9372062984415078187066) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 8191029985643268849676) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089207) (lf 1153022670011826202) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597573) (lf 1157564759124410608) (lf 8560181059691454447664) (lf 1597573)) (node (lf 11745419427) (lf 1035945571099918422) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1022424877082640398) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 7231952417295469838350) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3375413) (lf 1153030369411907652) (lf 13624254603)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988999) (lf 1022435873675477028) (lf 14966988999) (lf 14966988999)) (node (lf 8389501029) (lf 882806686598234132) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256524826167014998022) (lf 3408241) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098981675319574692) (lf 9297996781644673400884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426780905495) (lf 140752723673156) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 7231952421693516349462) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 1080959577006932014) (lf 4228112411) (lf 4228112411)) (node (lf 16980091067) (lf 8486484176279750525014) (lf 16980091067) (lf 16980091067)) (node (lf 1810637) (lf 7674638245168773726220) (lf 1810637) (lf 1810637)) (node (lf 141303956283625) (lf 6936768495413189017636) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 565253) (lf 3211529) (lf 7674701319752812838968) (lf 565253)) (node (lf 11342766245) (lf 1144034161046044762) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 124807186710548) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 1153030365788028942) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13758505101) (lf 3178821) (lf 1153043564356943952) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 9298140884738121613342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 140752723427366) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584210991) (lf 936857579513495572) (lf 7584210991) (lf 7584210991))) (node (node (lf 204823) (lf 3375485) (lf 204823) (lf 204823)) (node (lf 16577257623) (lf 8486529193584326639668) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571270) (lf 140754334449752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))) (node (node (lf 105014032031895) (lf 12080701492) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216607263) (lf 9298239996915272777818) (lf 69823216607263) (lf 69823216607263)) (node (lf 14967038111) (lf 1153040261258608652) (lf 14967038111) (lf 14967038111)) (node (lf 2056315) (lf 1153029267752779812) (lf 2056315) (lf 2056315)))) (node (node (node (lf 335879) (lf 3326223) (lf 7231979464182001549372) (lf 335879)) (node (lf 1400995) (lf 16912449541) (lf 1400995) (lf 1400995)) (node (lf 14698520779) (lf 1022421579084578838) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579047833768) (lf 936831191234035732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 139279) (lf 3342673) (lf 139279) (lf 139279)) (node (lf 16174686353) (lf 9297969756748374245422) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823225868432) (lf 1022421581366280248) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129454063665) (lf 7231817313704694988822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738740763) (lf 1089543) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 117660227125306) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 8190993956846249820172) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007269) (lf 8191345243114743496726) (lf 2007269) (lf 2007269))) (node (node (lf 158331687862288) (lf 1026922978548154426) (lf 158331687862288) (lf 158331687862288)) (node (lf 516145) (lf 139654889193596) (lf 516145) (lf 516145)) (node (lf 130307766132933) (lf 6124994650483552600078) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224719037) (lf 7674728331454972461094) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 286727) (lf 140204310388959) (lf 8117414165925346115632) (lf 286727)) (node (lf 15369412773) (lf 1035940073541779532) (lf 15369412773) (lf 15369412773)) (node (lf 13758931139) (lf 1022435872064864268) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 6936723447322287325198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3195173) (lf 1153040264479834172) (lf 1646737)) (node (lf 12684927117) (lf 1135033558861054054) (lf 12684927117) (lf 12684927117)) (node (lf 121510062301325) (lf 1022439171539320858) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 140748628738068) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 8855464071760653877294) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 1022424880303865918) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8892402629997261095088) (lf 6789194535126662774806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328845) (lf 1144001175697211422) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 125358016593996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 8191048000041778364428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 7674701303260138422298) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 141304291852528) (lf 8560226095687728234544) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135024762902249558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 1022439170734014478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 1153022669206519822) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3359035) (lf 1153043563551637572) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 9371729702649489375262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 140754334023716) (lf 16040730767) (lf 16040730767)) (node (lf 16980517101) (lf 140749836845076) (lf 16980517101) (lf 16980517101))) (node (node (lf 87421443301523) (lf 3359091) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819308711) (lf 9298077846437966217268) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881991) (lf 1022439174492110918) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 8560117995003019984918) (lf 2007267) (lf 2007267))) (node (node (lf 6375596055) (lf 1135002772535476270) (lf 6375596055) (lf 6375596055)) (node (lf 16980091061) (lf 136353804124246) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451415) (lf 7674674273965792755724) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 7674674287159932289060) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1105927) (lf 3326217) (lf 8560172056890246201400) (lf 1105927)) (node (lf 11879653541) (lf 15301640199) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 124808529051668) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 1153040261392826382) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961376916589078724614) (lf 3293509) (lf 1153043564893814872) (lf 9961376916589078724614)) (node (lf 8781505959783715618958) (lf 136350046027806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884082760) (lf 1130506872374657072) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194343) (lf 1044949469739221012) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 3473789) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675349635222) (lf 9371972909123995729972) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061472918) (lf 140752723886174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 7674728322658879438870) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592731) (lf 1116991671687872519) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911243935) (lf 136354743648356) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 675618010907705358) (lf 827491) (lf 827491)) (node (lf 1007675) (lf 1153049058962374692) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598033) (lf 3277077) (lf 8117423179721670639676) (lf 598033)) (node (lf 12550791339) (lf 17046741118) (lf 12550791339) (lf 12550791339)) (node (lf 1663115) (lf 1022435872735952918) (lf 1663115) (lf 1663115)) (node (lf 893003) (lf 1044917583901540372) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 3227993) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 9371783754641110941742) (lf 3557187603) (lf 3557187603)) (node (lf 1761491) (lf 1022435875017654328) (lf 1761491) (lf 1761491)) (node (lf 13577312605488242360368) (lf 8559982887014198624278) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10404368998033136959498) (lf 783713205506916382) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 9298140900131284402234) (lf 136901614280857) (lf 136901614280857)) (node (lf 52233044189211) (lf 792710503452540940) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523817079) (lf 1153049058022850582) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 1080966174076698682) (lf 11476967587) (lf 11476967587)) (node (lf 466993) (lf 9372063007504822370404) (lf 466993) (lf 466993)) (node (lf 128108474179749) (lf 7010438366023221690382) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445872513900345000124) (lf 1153040263003439142) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548875) (lf 9445881521099734106302) (lf 7674701315354766327856) (lf 548875)) (node (lf 10846892702916925472774) (lf 1117004866834595916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8412634141899923931268) (lf 140754333827084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 7010555459613533536270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3211559) (lf 1153043563014766652) (lf 7379454317793767374980)) (node (lf 846773498378748044) (lf 1135039056419192944) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8117504253868195217548) (lf 1022408385884373028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 882802288551657492) (lf 2056395) (lf 2056395))) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593222676) (lf 9150620984139798331438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184259268) (lf 140752723623998) (lf 134155184259268) (lf 134155184259268)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965))) (node (node (lf 14765211788) (lf 918829990421299246) (lf 14765211788) (lf 14765211788)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 7674584201973245181964) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872496543863466033208) (lf 8560226083593100328986) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1153042462697816112) (lf 1335443)) (node (lf 3825541159) (lf 14630821978) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 140747018821646) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 1153024868229808142) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206973497100812292) (lf 3506491) (lf 1153040265150922822) (lf 1206973497100812292)) (node (lf 97318524477583) (lf 8855274911780210950174) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 1130506871703568422) (lf 14966907023) (lf 14966907023)) (node (lf 15906676941) (lf 990895278289027092) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 16577405095) (lf 9298140896832749518900) (lf 16577405095) (lf 16577405095)) (node (lf 119311441649815) (lf 1022435876628267088) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 7674692293861860409366) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 1144009971924451374) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 9298194958719975735382) (lf 4228341791) (lf 4228341791)) (node (lf 1576312102422495262) (lf 7674692288364302270476) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 141303956054201) (lf 7674692301558441803812) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 581639) (lf 3260685) (lf 8191291218610912624696) (lf 581639)) (node (lf 15637815465) (lf 15435874311) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 127558583386132) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 1153043559927758862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745239183) (lf 3227975) (lf 1153049062854688862) (lf 11745239183)) (node (lf 7583703087) (lf 8855464062964560855070) (lf 7583703087) (lf 7583703087)) (node (lf 1513271052884049936) (lf 1022431476434206768) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114718439) (lf 140752387293204) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 3383707) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 9371981916323250487348) (lf 3825639465) (lf 3825639465)) (node (lf 1549304248486510616) (lf 639588114242846732) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7852564533) (lf 8191246163922941165590) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592719) (lf 1144013270459334708) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 136354877866086) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 828740400520003598) (lf 1859779) (lf 1859779)) (node (lf 2056379) (lf 1153018272770555942) (lf 2056379) (lf 2056379)))) (node (node (node (lf 79791760605869320014184452) (lf 3211543) (lf 7674728343549600366652) (lf 79791760605869320014184452)) (node (lf 11879669925) (lf 1035953267681312868) (lf 11879669925) (lf 11879669925)) (node (lf 51132458688581) (lf 140752723296278) (lf 51132458688581) (lf 51132458688581)) (node (lf 909355) (lf 882790193923571732) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 140752723574840) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 6936714444521079078934) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698143899) (lf 918821194462494750) (lf 14698143899) (lf 14698143899)) (node (lf 33539064487979) (lf 136351925076026) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584816600607743361050) (lf 1044912086343385100) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 6936768489915630878746) (lf 8523800663) (lf 8523800663))) (node (node (lf 8338730055520019054755) (lf 1135009369605242938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1022395190134030348) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 8191029986742780477454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 69826975227999) (lf 6936804530807277813808) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002361) (lf 7305793455477668479024) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 981902375571374166) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 1022407284896333838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8560081961807954444302) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3359023) (lf 1153035866567475262) (lf 1812062219)) (node (lf 1062952877562298508) (lf 1135043454465704056) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854109071898083468) (lf 1022421580024102948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1044931877552914452) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 8043618184630142189620) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232775720983) (lf 1022435875822960708) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 8560081966206000955414) (lf 974947) (lf 974947))) (node (node (lf 14765490316) (lf 11678048302) (lf 14765490316) (lf 14765490316)) (node (lf 8389107765) (lf 9298185946023162839116) (lf 8389107765) (lf 8389107765)) (node (lf 1810651) (lf 6789194529629104635916) (lf 1810651) (lf 1810651)) (node (lf 141303956299961) (lf 1153043560733065242) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7674692312553558081592) (lf 1089541)) (node (lf 7046766629) (lf 1035947769988956250) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 124805575901204) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 1153025967741452302) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155211) (lf 3408193) (lf 1153040265822011472) (lf 1155211)) (node (lf 131403519221903) (lf 8412679154799943008286) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 1022431475763118118) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941709) (lf 140750239547412) (lf 1941709) (lf 1941709))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 12013854871) (lf 131953475846196) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 140754334384208) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8560136009401529499670) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 981883683873701940) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 136354072559706) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 1153029266142167052) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812229816) (lf 8560145024297365651492) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1630343) (lf 3211535) (lf 1153042463234687032) (lf 1630343)) (node (lf 3959808043) (lf 16107044871) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 1022407285433204758) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 792716001010696212) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745353871) (lf 3457357) (lf 11745353871) (lf 11745353871)) (node (lf 11879702697) (lf 9372026940224896368670) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1044959919931719728) (lf 14027432081) (lf 14027432081)) (node (lf 17114718383) (lf 6493947550754970746902) (lf 17114718383) (lf 17114718383))) (node (node (lf 118759605084310) (lf 3506559) (lf 118759605084310) (lf 118759605084310)) (node (lf 8120639529) (lf 9372080995515052818484) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 6493893502061884063756) (lf 14564384969) (lf 14564384969)) (node (lf 16712114357) (lf 8560226081394077073430) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581552459918) (lf 981886982408585274) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228358193) (lf 138554572243056) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 1044913185855012878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14020088513050675347516) (lf 7010609516003201613862) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3162395) (lf 8191246184813662093372) (lf 1384583)) (node (lf 11476967565) (lf 1117018059967332359) (lf 11476967565) (lf 11476967565)) (node (lf 51132458639373) (lf 1022413882771505178) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 846766893925957652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 3490139) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 9298140893534214635566) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1022424880169648188) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 8117306065240637866006) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14698111115) (lf 10604290078) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 8855464078357723643962) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 6493929530858903093260) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130775) (lf 8191147086930162090010) (lf 16712130775) (lf 16712130775))) (node (node (lf 10773348921001831055364) (lf 1144016568994218042) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8338874188302428700867) (lf 1022407284762116108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902398014) (lf 8191183127821809025072) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548869) (lf 141304358887647) (lf 7305757426680649449520) (lf 548869)) (node (lf 15369281699) (lf 13691314252) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 1022424876948422668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 6789140487533087719438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646725) (lf 3277089) (lf 8560226102284798001212) (lf 1646725)) (node (lf 12685025421) (lf 1080990363332509798) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301381) (lf 1022425977399590938) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 140748494503956) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 138550143057966) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482329) (lf 1130531062436134972) (lf 16443482329) (lf 16443482329)) (node (lf 141303419117745) (lf 7305658333195195957270) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120409073868939) (lf 1080950781048127518) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911276699) (lf 9372080998813587701818) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8559964867118130970636) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 7010609509406131847194) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1138823) (lf 1157564759124410608) (lf 1153030368069730352) (lf 1138823)) (node (lf 127005338427555) (lf 1080981567239487574) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430036163) (lf 1022425976594284558) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243881) (lf 8117396132835138928654) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3424565) (lf 8560226106682844512324) (lf 10403045515)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027382927) (lf 1022439172210409508) (lf 14027382927) (lf 14027382927)) (node (lf 7315693645) (lf 936849882931986452) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517438318590189256710) (lf 3441009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675520925860) (lf 9371783757939645825076) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151126) (lf 140754334285892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 7674674279463350894614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375596059) (lf 1080959575597105159) (lf 6375596059) (lf 6375596059)) (node (lf 16980091067) (lf 125358687682646) (lf 16980091067) (lf 16980091067)) (node (lf 2072797) (lf 8560081960708442816524) (lf 2072797) (lf 2072797)) (node (lf 141303956283609) (lf 7674638258362913259556) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1155205) (lf 3227913) (lf 8560145035292481929272) (lf 1155205)) (node (lf 11879653543) (lf 1144034161180262490) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 124807320944660) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 8191291195521168441358) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1679501) (lf 3195205) (lf 1153049061915164752) (lf 1679501)) (node (lf 8781505959783715651750) (lf 125354929586206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 140754334040102) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1044943972181000212) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 3391869) (lf 3825410071) (lf 3825410071)) (node (lf 855785096216887446) (lf 8855464075059188760628) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8191327264458147414166) (lf 140752723869788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 8560145016600784257046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076311) (lf 1026919680013271092) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 9372081016405773746266) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 1153042460281896972) (lf 140202699579551) (lf 140202699579551)) (node (lf 1024123) (lf 8560181053094384680996) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598023) (lf 3178773) (lf 7305766440476973973564) (lf 598023)) (node (lf 1532075) (lf 16912523388) (lf 1532075) (lf 1532075)) (node (lf 13758980235) (lf 1022424877619511318) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 972859988789870612) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473615) (lf 3424599) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 102266258800686) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728595) (lf 1022424879901212728) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 7674539171474529533974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738707987) (lf 125353386082309) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622825) (lf 8855401027962940342330) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 1152999579327774732) (lf 16711885001) (lf 16711885001)) (node (lf 16443547829) (lf 1153042460952985622) (lf 16443547829) (lf 16443547829))) (node (node (lf 1335331) (lf 1026922978682372154) (lf 1335331) (lf 1335331)) (node (lf 4094107697) (lf 9150621013826612281444) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132901) (lf 6493929531958414721038) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224522429) (lf 1153029267886997542) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 548871) (lf 140204310257855) (lf 8191201142220318539824) (lf 548871)) (node (lf 8412526037914533249156) (lf 1080976069681348684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 1022439170599796748) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1153012773601722382) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3260709) (lf 8191345264005464424508) (lf 1384601)) (node (lf 15906349221) (lf 1135033558995271782) (lf 15906349221) (lf 15906349221)) (node (lf 130306155323533) (lf 1044959918455324698) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 828759092217905172) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 9150611976940543574062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960776290500) (lf 1022435875420307518) (lf 120960776290500) (lf 120960776290500)) (node (lf 9445818464107209818288) (lf 6936768487716607623190) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832607387) (lf 1144001175831429150) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 126457528238156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 1153006176397639692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 66527500640313) (lf 8560145018799807512602) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 141304157634800) (lf 1153035865627951152) (lf 1204363)) (node (lf 1384489) (lf 1144031962022789206) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7010609502809062080526) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3391803) (lf 1153049061109858372) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 98966650126366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966939847) (lf 1022413883576811558) (lf 14966939847) (lf 14966939847)) (node (lf 16175177933) (lf 855787287454646292) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 12819308695) (lf 9371864822732938641460) (lf 12819308695) (lf 12819308695)) (node (lf 135804653084887) (lf 1044959921408114758) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 1153022669743390742) (lf 2007251) (lf 2007251))) (node (node (lf 4228112399) (lf 1135002772669693998) (lf 4228112399) (lf 4228112399)) (node (lf 2072765) (lf 138552827412566) (lf 2072765) (lf 2072765)) (node (lf 52232909938719) (lf 8560117989505461846028) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905641107641) (lf 8560118002699601379364) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 122887) (lf 3178765) (lf 1153029269094957112) (lf 122887)) (node (lf 12416524453) (lf 15301927012) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 124809065988116) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915945) (lf 8191345238716696985614) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448974183116652550) (lf 3342661) (lf 1153049062452035672) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 138549069316126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 1022421580829409328) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114734831) (lf 140751447654420) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 3506557) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287171734) (lf 8855473082258443518004) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798001593970114710) (lf 140754334498910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8191237156723686408214) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014031999119) (lf 1135006071070359604) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866543) (lf 138553766936676) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 693632409685622798) (lf 843875) (lf 843875)) (node (lf 2072827) (lf 6789194543922755797030) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335897) (lf 3293461) (lf 8191210156016643063868) (lf 335897)) (node (lf 11745452171) (lf 17046683655) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1022439171270885398) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 140747554865172) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 3277145) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 112161863598126) (lf 1482931) (lf 1482931)) (node (lf 1794259) (lf 1022438074040942648) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 1153006177068728342) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579283) (lf 783713205641134110) (lf 10671579283) (lf 10671579283)) (node (lf 1116994424494424216) (lf 125356808634426) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 882782497342128140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 7674584209669826576410) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 1080966172666970119) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969646010416) (lf 9372026979807314968678) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307497435301) (lf 7231799294908138962958) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445872513899808129212) (lf 1153042462026727462) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 286739) (lf 9445881521099733975230) (lf 7969849220534656024624) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1135019265344110668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 124804099375118) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 7231916388498450808846) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 3227943) (lf 1153049060572987452) (lf 1138699)) (node (lf 1062952877965000868) (lf 1135039056553410672) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707800064226900869260) (lf 1022413883442593828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 936845484885409812) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3211625) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 9298276001523035996206) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184308420) (lf 140754334236734) (lf 134155184308420) (lf 134155184308420)) (node (lf 958563) (lf 7969786155846221561878) (lf 958563) (lf 958563))) (node (node (lf 14765490330) (lf 918829990555516974) (lf 14765490330) (lf 14765490330)) (node (lf 4094124085) (lf 139651667968076) (lf 4094124085) (lf 4094124085)) (node (lf 191323345494092) (lf 8560027917512914272268) (lf 191323345494092) (lf 191323345494092)) (node (lf 13872496542763149099064) (lf 1153035864151556122) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3293443) (lf 1153043562209460272) (lf 1597587)) (node (lf 7046766631) (lf 14630838362) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 140754333843470) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 7674701296663068655630) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3522875) (lf 1153042464174211142) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 9371783745845017919518) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 1022421580158320678) (lf 16040648847) (lf 16040648847)) (node (lf 1941733) (lf 1044938474622779412) (lf 1941733) (lf 1941733))) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (node (lf 16577405079) (lf 9371927873127721943092) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415255) (lf 1022439175163199568) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 7969840199041750106134) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870935) (lf 837768495663366196) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 125358956118106) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1153024868095590412) (lf 14967070935) (lf 14967070935)) (node (lf 136904835801273) (lf 8117414159328276348964) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1171591) (lf 3293453) (lf 8560226100085774745656) (lf 1171591)) (node (lf 15637881001) (lf 15436144742) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 17181728788) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 1153049057485979662) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911371) (lf 3260743) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703081) (lf 9150611968144450551838) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226405969936) (lf 1022435874480783408) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958119) (lf 140753058463764) (lf 1958119) (lf 1958119))) (node (node (lf 12416393367) (lf 3408255) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 9150666023434607001652) (lf 3825639449) (lf 3825639449)) (node (lf 12691900403601495359512) (lf 5534662810227242549260) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980582645) (lf 1153030366324899862) (lf 16980582645) (lf 16980582645))) (node (node (lf 855771350710796430) (lf 918836587625283642) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551768223) (lf 138553901154406) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 846754799297921038) (lf 1859747) (lf 1859747)) (node (lf 2072701) (lf 7674674288259443916838) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1106053) (lf 3227927) (lf 8560172059089269456956) (lf 1106053)) (node (lf 12685025451) (lf 1080989263820882020) (lf 12685025451) (lf 12685025451)) (node (lf 51132727140421) (lf 140754333909014) (lf 51132727140421) (lf 51132727140421)) (node (lf 811083) (lf 140747823333396) (lf 811083) (lf 811083))) (node (node (lf 9731956877) (lf 3391835) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 9298122879135705120814) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 140754334187576) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347177) (lf 7010501420816051503126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627475) (lf 963857190736281630) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 140746883760140) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 1135009369739460666) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 124803965157388) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 8559964868217642598414) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 69826975096895) (lf 7010591507102250238000) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 1138821) (lf 141304359002353) (lf 7674728336952530599984) (lf 1138821)) (node (lf 11745435815) (lf 14362386518) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504451858438) (lf 1022408384407977998) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243941) (lf 1153018271159943182) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3457327) (lf 1153040264614051902) (lf 9597722763)) (node (lf 1062952877964951692) (lf 1144050653720461432) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14027415751) (lf 1022424878559035428) (lf 14027415751) (lf 14027415751)) (node (lf 7584194661) (lf 140749299908628) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243022085866012676) (lf 3457387) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1022438074846249028) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 1153018271696814102) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 1026916381478387758) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 9371972922318135263308) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 6936768482219049484300) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456473) (lf 1153049058291286042) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 106501) (lf 3547567) (lf 8191201146618365050936) (lf 106501)) (node (lf 3825606697) (lf 1035947770123173978) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 124805710135316) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 7674728318260832927758) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13758472331) (lf 3473729) (lf 8191345275000580702288) (lf 13758472331)) (node (lf 96218744414351) (lf 9298122870339612098590) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074081079438) (lf 1022435873809694758) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 936856480001851412) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819161239) (lf 136351522422836) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068487) (lf 1022439175700070488) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 1153024868766679062) (lf 2056371) (lf 2056371))) (node (node (lf 34636696838159) (lf 12080021509) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 138553095848026) (lf 34638576082975) (lf 34638576082975)) (node (lf 14967070879) (lf 1153030365653811212) (lf 14967070879) (lf 14967070879)) (node (lf 9187586568371679461560) (lf 1153025969217847332) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 57349) (lf 3244303) (lf 8560289150480558047288) (lf 57349)) (node (lf 3959775267) (lf 16107233392) (lf 3959775267) (lf 3959775267)) (node (lf 5167996939) (lf 1022408384944848918) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063144) (lf 828744798566531092) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6420178585566483398790) (lf 3211601) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 9298275992726942973982) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 140752723509296) (lf 16174948553) (lf 16174948553)) (node (lf 1958063) (lf 6789095455934860443670) (lf 1958063) (lf 1958063))) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 112162668904506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 6789041407241773760524) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 1153035863883120662) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552427150) (lf 12482723845) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516157) (lf 139654083887216) (lf 516157) (lf 516157)) (node (lf 107598678076773038304280612) (lf 140747017977870) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14020088513050675216444) (lf 8117414160427787976742) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1646727) (lf 3244315) (lf 8560181066288524214332) (lf 1646727)) (node (lf 12684976269) (lf 1135032459349426276) (lf 12684976269) (lf 12684976269)) (node (lf 100344827939109294114947140) (lf 1022418280818081818) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 882795691481792532) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 3539291) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 125356003328046) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 1130512370738184252) (lf 14832836819) (lf 14832836819)) (node (lf 132507057660081) (lf 8191093041535610290198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 10603446279) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 9298185936127558189114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 6789077436038792790028) (lf 121510733439131) (lf 121510733439131)) (node (lf 2040055) (lf 8560081968405024210970) (lf 2040055) (lf 2040055))) (node (node (lf 88255274414891845003001860) (lf 963882479369502796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022408384273760268) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8117261024846317568014) (lf 57731273252903) (lf 57731273252903)) (node (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90119) (lf 141304358887615) (lf 7674692308155511570480) (lf 90119)) (node (lf 12148088997) (lf 1026932874152804428) (lf 12148088997) (lf 12148088997)) (node (lf 11953940561512800755716) (lf 1022425976460066828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 8560027918612425900046) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1253521) (lf 3326241) (lf 1153035866433257532) (lf 1253521)) (node (lf 15906349233) (lf 1080990361923141639) (lf 15906349233) (lf 15906349233)) (node (lf 130306155323589) (lf 1022431474957811738) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 828753594659684372) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449541) (lf 140752723607612) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014928) (lf 8191102048734865047574) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8043618172539877081226) (lf 1116979578067157022) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 117661435084876) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1153003977374351372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023655) (lf 7674692296060883664922) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204359) (lf 141304291885304) (lf 8117504237917893689392) (lf 1204359)) (node (lf 15503515811) (lf 1080981565829988359) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 1022431474152505358) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 8191183109130111352846) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3277113) (lf 1153035866970128452) (lf 11476787339)) (node (lf 34637770711055) (lf 6862972508620426952734) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845521) (lf 1044959919126413348) (lf 16040845521) (lf 16040845521)) (node (lf 8389501005) (lf 972878680487821332) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777027746147745798) (lf 3457393) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308723) (lf 112162266251316) (lf 12819308723) (lf 12819308723)) (node (lf 122610110882003) (lf 1022431477910601798) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 8117396137233185439766) (lf 2023669) (lf 2023669))) (node (node (lf 2080563215) (lf 1116988374025961518) (lf 2080563215) (lf 2080563215)) (node (lf 1548469) (lf 126458199326806) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 1153018271025725452) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283577) (lf 8560081973902582349860) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1351813) (lf 3260681) (lf 1153025970560024632) (lf 1351813)) (node (lf 12416524455) (lf 15301640197) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 124807723646996) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 8560226076996030562318) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3227973) (lf 8191345279398627213400) (lf 1171471)) (node (lf 8781442908838841073806) (lf 126454441230366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1022418282294476848) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 140750776483860) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 3416479) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270054) (lf 9150611980239078457396) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571222) (lf 140754334482524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 1153025968278323222) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 1026919677798285319) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 126459138850916) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 1153043559793541132) (lf 17114587295) (lf 17114587295)) (node (lf 1040507) (lf 8560226089090658467876) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204817) (lf 3195157) (lf 7674701321951836094524) (lf 204817)) (node (lf 1400971) (lf 16912449543) (lf 1400971) (lf 1400971)) (node (lf 1663171) (lf 1022425977131155478) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 990874387567788052) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3178841) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022425979412856888) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 8117261029244364079126) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707979) (lf 126452897726469) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622809) (lf 9150548933142830039098) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 675616911396077580) (lf 16711884953) (lf 16711884953)) (node (lf 2007221) (lf 8560289131788860375062) (lf 2007221) (lf 2007221))) (node (node (lf 2617548835) (lf 1035930177802911802) (lf 2617548835) (lf 2617548835)) (node (lf 499769) (lf 9371981942711529554020) (lf 499769) (lf 499769)) (node (lf 134705812644037) (lf 6789077437138304417806) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445872513900345131228) (lf 8560226090190170095654) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155659) (lf 140203773386943) (lf 8560136023695180660784) (lf 155659)) (node (lf 1368103) (lf 1080976068271767559) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1044959917515800588) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 6789194530728616263694) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 3309861) (lf 1153042463503122492) (lf 1646745)) (node (lf 15906152589) (lf 1144040758115811430) (lf 15906152589) (lf 15906152589)) (node (lf 121509793800333) (lf 140752723329050) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 846773490995822612) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9298185929530488422446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184308434) (lf 1022439173955239998) (lf 134155184308434) (lf 134155184308434)) (node (lf 9445818464106941382832) (lf 7010555464011580047382) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832607373) (lf 837765197128482862) (lf 14832607373) (lf 14832607373)) (node (lf 9224218816401005428890) (lf 131955086458956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 6789140486433576091660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164312) (lf 1153025968546758682) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335435) (lf 3162371) (lf 1153040263674527792) (lf 1335435)) (node (lf 2751782949) (lf 1144031962157006934) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 140747018625038) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 8117414147233648443406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 8560226107782356140102) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 8855247890182446678046) (lf 97318524510351) (lf 97318524510351)) (node (lf 13624729743) (lf 1022418281623388198) (lf 13624729743) (lf 13624729743)) (node (lf 1974509) (lf 882808885621522452) (lf 1974509) (lf 1974509))) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577454265) (lf 117659824472116) (lf 16577454265) (lf 16577454265)) (node (lf 122610110881943) (lf 140752723689542) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 7010609507207108591638) (lf 2007219) (lf 2007219))) (node (node (lf 6375596047) (lf 1144009971790233646) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 1153022669072302092) (lf 69825364451359) (lf 69825364451359)) (node (lf 141303956185305) (lf 7010609514903689986084) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 188423) (lf 3195149) (lf 7674737348549831868472) (lf 188423)) (node (lf 15637749925) (lf 15435874309) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 124809334456340) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 1153042460416114702) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961448981879765196806) (lf 3162439) (lf 1153043565162250332) (lf 9961448981879765196806)) (node (lf 1450033) (lf 139648580960286) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 1022424879364341808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974511) (lf 140751984590868) (lf 1974511) (lf 1974511))) (node (node (lf 466969) (lf 3539325) (lf 466969) (lf 466969)) (node (lf 1107989973884518550) (lf 9150620987438333214772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777753) (lf 140753059471464) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 8560172038198548529174) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 1135006071204577332) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 139653278580836) (lf 12819226783) (lf 12819226783)) (node (lf 1876195) (lf 738668406630416398) (lf 1876195) (lf 1876195)) (node (lf 2089211) (lf 6936768496512700645414) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598041) (lf 3326229) (lf 8560145037491505184828) (lf 598041)) (node (lf 12550758563) (lf 17046757502) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1130525562327777302) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 792718200033984532) (lf 909411) (lf 909411))) (node (node (lf 401425) (lf 3293529) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 8043744282121173909550) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 1022439173552586808) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 6493992586751244533782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579275) (lf 810734803405406238) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 891789696731086860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 8560027925209495666714) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 1080966174210916410) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 7674521152677973508110) (lf 134705543946405) (lf 134705543946405)) (node (lf 9335178535360133824700) (lf 1153043561538371622) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 9445881521099197104318) (lf 8191210149419573297200) (lf 548883)) (node (lf 10847144904496058220550) (lf 1144026464464650316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027664485213765386246) (lf 1022399588314824718) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076843046387410583718) (lf 7674638246268285353998) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3309863) (lf 1153029269497610302) (lf 1006739467)) (node (lf 1062946280492531852) (lf 1144046255673950320) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132620) (lf 1022418281489170468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 972874282441244692) (lf 1663147) (lf 1663147))) (node (node (lf 945853788618670227) (lf 3228009) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447589) (lf 9372062977818008420398) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022425980218163268) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 8117360108436166410262) (lf 958547) (lf 958547))) (node (node (lf 120958896783500) (lf 981880385338818606) (lf 120958896783500) (lf 120958896783500)) (node (lf 8389107771) (lf 8486529206778466173004) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 1153011673955860492) (lf 14832853197) (lf 14832853197)) (node (lf 141303956300009) (lf 1153042461221421082) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1597603) (lf 3326211) (lf 1153049059767681072) (lf 1597603)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 124804636262420) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 8117423154432903200782) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1207006482449645572) (lf 3350935) (lf 1153043563685855302) (lf 1207006482449645572)) (node (lf 105015240155279) (lf 112160789856286) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845455) (lf 1022424878693253158) (lf 16040845455) (lf 16040845455)) (node (lf 16980484301) (lf 140750105313300) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171532435) (lf 3408249) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819259559) (lf 125356405981236) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 1044959922079203408) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 8117414151631694954518) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915351) (lf 837768495797583924) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 126458467762266) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612375) (lf 1153025967607234572) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854497302812360920) (lf 8560136017098110894116) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1237127) (lf 3326221) (lf 1153035866164822072) (lf 1237127)) (node (lf 8560118009301034123428) (lf 16107044869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 17181925396) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 693636807732150292) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671480971) (lf 3293511) (lf 10671480971) (lf 10671480971)) (node (lf 7583703057) (lf 8855473070163815612446) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1022438073504071728) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 6051225692985136201750) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 3441023) (lf 14563877015) (lf 14563877015)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 5682236762817187397644) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114405) (lf 8117504223624242528278) (lf 16712114405) (lf 16712114405))) (node (node (lf 999886538786652302) (lf 963872583764852794) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 990869989521260558) (lf 1876069) (lf 1876069)) (node (lf 68727329235005) (lf 8560118003799113007142) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1187975) (lf 3277079) (lf 1153029269363392572) (lf 1187975)) (node (lf 11879669901) (lf 1080989262411497479) (lf 11879669901) (lf 11879669901)) (node (lf 44535388872717) (lf 1022407285701640218) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 792723697592205332) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3440987) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 119858445107246) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1022421581634715708) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 7231862349700968775702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111123) (lf 981871589245796382) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 139650460008506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350227) (lf 5682272791614206427148) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114800375) (lf 7674638252865355120666) (lf 17114800375) (lf 17114800375))) (node (node (lf 55528894308389) (lf 1144016568860000314) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1022399588180606988) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 1153003977508569102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 14093884496544902529118) (lf 7231952435987167510576) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 8560172052492199690288) (lf 1204357)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520195) (lf 1022413881966198798) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 6936804512115580141582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3260721) (lf 1153043563148984382) (lf 10403029131)) (node (lf 1433647) (lf 1144050653250650119) (lf 1433647) (lf 1433647)) (node (lf 14966989003) (lf 1022425978070679588) (lf 14966989003) (lf 14966989003)) (node (lf 8389533805) (lf 846777889042399252) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243022086067363844) (lf 3285391) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098981675520925874) (lf 8412553066105004310580) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 47834326425623) (lf 1022439174357893188) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 6936804516513626652694) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 1035923580733145134) (lf 2080595991) (lf 2080595991)) (node (lf 12685107381) (lf 9372026965513663807564) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 7010555458514021908492) (lf 16980353243) (lf 16980353243)) (node (lf 136905775456441) (lf 8560036937906308562980) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 172037) (lf 3383707) (lf 8560136028093227171896) (lf 172037)) (node (lf 7046832169) (lf 1117012563415990362) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 124806381305876) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404901) (lf 8191237152325639897102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758472331) (lf 3522881) (lf 8560280156475442823248) (lf 13758472331)) (node (lf 105015105904783) (lf 119857371365406) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978771065159822) (lf 1022439172344627238) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211047) (lf 1044942872669356052) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 16577454247) (lf 138550545711156) (lf 16577454247) (lf 16577454247)) (node (lf 122609976533143) (lf 1044959922616074328) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7674701301061115166742) (lf 1859795) (lf 1859795))) (node (node (lf 52228882882575) (lf 12080685108) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612319) (lf 8560226075896518934540) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445854497302006923448) (lf 7674728330355460833316) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 139271) (lf 3260687) (lf 1153043562746331192) (lf 139271)) (node (lf 3959775243) (lf 16644087928) (lf 3959775243) (lf 3959775243)) (node (lf 1679563) (lf 1022413882503069718) (lf 1679563) (lf 1679563)) (node (lf 8855486620552901755048) (lf 846759197344448532) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 98967723868206) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 140754334122032) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 6936669408524805292054) (lf 1974385) (lf 1974385))) (node (node (lf 32437673615379) (lf 98965106622469) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622761) (lf 8412634134196832010298) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 7010402336126691033100) (lf 14564384921) (lf 14564384921)) (node (lf 2072821) (lf 8560262110191096102934) (lf 2072821) (lf 2072821))) (node (node (lf 253977) (lf 12483338298) (lf 253977) (lf 253977)) (node (lf 4228325425) (lf 138555109113976) (lf 4228325425) (lf 4228325425)) (node (lf 107598382910851810972958756) (lf 5682272792713718054926) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 14020088513050138345532) (lf 1153024869840420902) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1187973) (lf 3178785) (lf 1153030368875036732) (lf 1187973)) (node (lf 12685025445) (lf 1135032459483644004) (lf 12685025445) (lf 12685025445)) (node (lf 100344827939107644646129676) (lf 1022420479841370138) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 936838887815544852) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3195229) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 126455514972206) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 1022431477239513148) (lf 14564352197) (lf 14564352197)) (node (lf 141303419314385) (lf 8560027923010472411158) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 102815008776339) (lf 10604306462) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 9371972912422530613306) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510733373595) (lf 7010438364923710062604) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783975) (lf 1153018271965249562) (lf 17114783975) (lf 17114783975))) (node (node (lf 10773348927599102173188) (lf 981896878013235276) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 55530505150531) (lf 1022413881831981068) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 8191048001141289992206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 115457101795695841518534718) (lf 1153022671488221232) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p39296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c3db825101fe11440ac92371aa20b7c142827f182632ac01e823b247218f448a8941111607ec0f38cc50656453c68a83b9133948e621a843b1a62349402d8049012548de5408a83012548d639c86890e52193c384827f0be548ce07c8092a4630b8c049522f89be024a871d0e307d948b60ac8092a4570b7c914c6d10591489e3e685a521bd22d61bc88b50ae914561a78347021a055409e450d8a1a1cb428a5225a422163434c84fb09f2099c911c263007146ee17e82fb236123063e786db237522d645a88c111f948863e7877f0da6204a8bbc7d10b3245da87ec7cd0ebe43f2472c93b11c91976276865ca43f0564128921d81fe024a8bfc8c11169244e49489128cf719ec8bf88b0a43710a4308495192a222ac3fcc7c70ff21c7c1ba5219a262250a90bc6e7059e0b1289ec7cb0766058c90a83770cf244f290ac3b321c9484e3b886c50fed4846347873f0b19483e36e8698a41b09441b6520b89b212f20cbc0c5032d482622f8490a40f113c049520588c613b42cb858ca4071f4c86d838f21ba0bec17e91b4a4031aac415487b927e21ea8ffd16d00e5436e3e9869704de09c486d51fd849e198a454c903115147ee3058660a3f31ab438348f38d8223ca8fbc6c10fed247648e867aa3eb1b3440851f38d5e47c623491caa3df1e0440851ed8f8a1dcc3fd51b38fa61d0c17d82fd2366163a8f5c7d30b121d0c1c84839907225128f4c2f5231943ae3e990eaa3371f2422d86a7233520fe41f89430fb5479e06d84bea35b104424848f38f92475447991aca3cb05c48e851e38e5e1d0c28751df8d76477a8f0c2650742477e062829891e723cc3fb883f0e26250c3ec51dd92a623ca8d6c7c90ae215bc33891ac8ffb1f1c3fe41858fa609c40c2838ea3b710a486b51d9928a251c45d51d7a3921a628eac7c512a2255441f8839128623d42b8856f0cd61c5c3ec51d382e246be1e387d3235d45f63e982f522f947463e982f5078e0e2a8e7c4ef09e200e28e6c78902760d3a2a5c9210dd115162a587350a89472e3678698a39311ac2338038a38f1f1c3ec91c5a31247028e1c4290f0a186426184b9058203e406e51c18f8e1dc436287f88c07173430151bf8ba21b5421487850c3146f622f91a0a3770f3440951b987a2204a8aac5d10baa08aa47dc6af22aa0a5416f822a907720ec47d519d8fa646728dbc94711e946d623791b388da00e28d8c46508c200e2488c91112ad46be17a8390a35b1c743fb51ab8ba6175401c48db9252236a8d4c4c5097d469e4a28947124546968708920a34713ac2a451a18d76454a8cfc45b0f8e466a8cec3a30fdd466e4aa883911ea254441f89430b261f6438b856ca3331b048cbc7c70ff145ce17a87d3078e09ac8b95195878e46428c9c3a10529464613282f50fa645ca8c7c5cf0d6a454a8c6c78902760d228c5c0c5052d46268b78950922324ec488518784b60aa28c2c3a10711460e14d918181f60b928bcc68d0cfa45e28bfc929123945f61e38388a2f7031414d5179859e0a523fbc7c70fed45de3af87e6a2eb05641b6517382e20e428b8c8f322df254c4a1489d92522272156c7c704b60efc15687ff113a24a44ac516d923e211a302c2f90e8a04441a442b580b2181415a822a864b011c12181e904190c6e18d872f064945ae4339169928222028b3c4f30b1145961778388a2c71e2409e516185da0d2286bc78721ad457e39b87430a85149e293852d0e8945762e8860d0d31456e3b3831ea2b3016413082630455455e8a986990fa2061a8aac24504860a528a9c7d304ca1a628a8c6d508be1a628a7c059048e024a8a6c2610d7614f623186988a6f14f429b8744a297016c2248092a29317443e7877f0e89451e22987b10dfe198a8a2c94111150006008800103f1450e0098007000201cc20b8841119f24fc46751418f8a44fc2b8837711e61c6441f89430fc144fe3e288ab116620fc41d894311f615bc2b887170cd61f8289ec7230ae544ee132829b03160e3a89cc453012544de89b87e1128620fc455892b06ea19dc39251378cd219b489ac72506ea24bc49d88aea2671b74261513192a622aa86cd0d90b1d44be8318db108ee419a896c0db059144763e8859b223944ae1778322a2530e9c0cd51278ebe449a87dc7cd21f5449e35c91258f9a0eb487d511d82e616f488e51238b9e17c2890c8751266217288fc7890e8944762768588917f1f44231858c907b20f445f511b889a1eda88cc16306f9445e3ef866d06e944563e884f30b6a11a42c351138fa213cc2da84690b1d4446105910f8b9e10442fc510d8fa609941c7510b84ca44263e982f50711441e3e39106a2031f1c880883f128643d4456883912aa441e3fd87fd0e26199c3ed50f586ee1c6487a510592aa440e4a388aca2031f1c455895106ee1c7c3fd50ff85d20dd287ec5a50fcd43ee2d287eea1f31ae43af87e8a1ef03140cd50f586f219b43ed50f3889e198a878c7c711e623d441f8839128625543ec86670fed43be30d8790a1db058c12d856f0e460df2875c26507420bd41c7491b8cf625544a3891aa1d31d2435387daa1cf1d341ab8792a1cb1f240b18378a1c722e4870c95312a1437e3af87eea1bb16343a1838ea1b7163486cc4f909f600e286bc5d10dae08a430c50d58f06206232ec5990b0d196e32d80910cb9) (ReplayFast.packedGroup 6 0x254c45583011d3a377473a8e8b03420a8c4b5430187361f14180929ea543007c00e85bb030d4a6e366839b075e1a8c3a887c5008a1a6494d81930b221f844a1895311564a7c17489dea53f277c4cc825b06e94a6e00f801d0b06061a50bc045003e00740cd81910cf715ec0c344738d46172c3a887c5008a01244fb867b135e096c174837508ae22ac4a989051286176c3f0859108e6126450b529994ca4a6c2ec9277059e0ebc351839b0ea21f1494c8ed4a53b096c1748375107f20fc455529ba4ee0b3c1d786a300920e6c3a887c51d824a663ed8307252f253c41e83eca52b2a3c365861124ea457424e8706a38b1f148e287daa52719ec22b91ca8cf727dc4d7825b05d20dd4363867aa5231ed4288528f85d20c3248ac045008e2452946c2ef073e0c8a945c045008e0b7c1308296a5132734940c75b25014a1e346870ca50b22744585281808e0bb4940528388be125244dc95311354a061b18320a4ff08bc6605257a4ae01ca93ec07324ae02e293dc3a113e5245613289149ab3038c022804701d2356293cc6cd102549de02280470e121a3414b52758d96184a939d131117149c6276859b0a25499e2e79266a4d30bd41a352678eae193c2f85263808e24561d0829a8e531ca402280490d26245424a80450092349450149158e52011402389150d2a1c0c14b524d8aba150a924c9291215349669d8d2508ee304a42cc04d127e21640655239809a0ecc1d880ce9a631f3c3e982b707ad24b636285fe908b24cc4228072910f238c0f188b7110d23ae269923900e51ca692489150cb21a24394870d125a191436f8d3b11d61ed492680930ac6055c62b92691a6210c401f8c75009e33d40a78d3b01e21a2438682df24ce07949318cab04720c1c5afc07316be07e2931ccf504fe498a937c74f0d46172c190831f03ea0e4c936c5dd0fb649ae484893b129149a6215803705be499e39e873104560d2a932c3e11a294936043924ca4c70f9c68448eb9a7603c43c58d43087a054426988df126623ac2ac526182aa024a923c2b1045527964738871927e21c2496c6890d260154445c05b09791f0e4a3892d0e491ca644589e5122a186c92387290e9e1a8c2e587c30e76144428783fd0b22176c484893b12921f62423c84700e547660f191d910e9497e47488679282219a92ec5931729496e21c8558a4b301cc05992579966210a923c7b50e062df2917c59314092df69238cf495d3041409249e5922a1964924873d0e621a243948b7d0e1a2ba43dd89e509be159c049516997c62ef42d58bac909f45a44274ae98d122df438689150cb2492434a922f075e495c1b3809301f20b243e787d31a0a2e141dc8ae89a0b0ed46825257875e1cf4398925580ae01641a7522f922a1a245be870d0c8a196444585d724921a541b3925501fa0a649178296a4ab1ed42e587d10f9e1f0c39d87310fa6024c8a5805714822a944fa8a8d0a921b143b88a2b0b56139c1b187ff139e255c1748753125f24ec4978724a45f0c5c1068029245d494e49988eaa4a321fc927c93f10b1492e0f1923591d64766499888296fb245492487310e522df43dd83670cb21c0c9254d0587622c6267ec8dd196725044274b7d922a1ed43818567249927a60e8834a93cb015c02c834a922b222c92487390e621a2439487090e0e1ee448a825101fe27a45be8093229e016c30989e5151927a64f48b7d808e01246a88cab0bb234924f4c0ff0e521cc43dc8251059e2454049914f0d121ce4398861300b61d3c35187290f720d443e787c30fa627944f48a91072e0ed41f691d90fb527966a88cc50bfa34c2445d2490e721cc4344872911162df44f2864f0e121c1c2f887b90be6094407f80490126453c65987d31a120e6c1cb820b136d32ce34487390e62184c02d87d3151a27d465983950416273a659cd05196617f467e49e5a4921a2491a89e504a2196438452498e621a2439486570e0e11443db49e59116279468483e919bd27965be888b0fa64924684839713ca278c918524996fa29f453f9230a46b222c91a8d08a48b030414c4b7d91161f4c48a8d0916fa48d61f38cf496fb193c1b5923516fa0e545a4523586d6193c58fc39b072e2c7a48ac7310e521edc0ac87b891171ca4398888b0f7248d43448cf5248a49243868915249b1ca439887b90cae1964925c6930d120b8c049914b00aa12f2924c703248f0fac66f52458e521cc444592438ace1eea51bca39146e024a920ca49149a024a5afd1451085222e4458657246a2d7c9208cdf0e062454171827f195608bc6628367229d49061188237198a32ac18b832496bf222c3da8657246a2d7c66f80ef1a860544344870d247e315c01f8d430e761ca42888049090a104c1f98d31031a014c2198c9100e6041c423c8470232247c435516d80e645b4476523f8e761ca42874b5f91161ed439d872916be2e760c7850e96bf48d44458703122a1ed46a18d3b059e191432b835107261b7c3c58c1301da2d7c91f8b9ca47348e4422523f88e248f621e81510ab2135491dc8eb247324cc46f4b9d81da00f421e841307e634c40298c57029a2e5e0398847123e23b42ac4b5f982634ec3e786930fa612546928477172e2d7c5ce83b521c6470248acd3b0d26012402284951a4a304c23b8a06911748d43e787310d121ca436f878b0e12)) (q (ReplayFast.packedGroup 6 0x10c20044058086101205bc03d016d02ce01e80b2816b00f405a40b9807a02e2093c04f024d049602781248253013c0944123809e048a08dc03f0235032602680c8819b013406640cb809a032a067c04d019d08560288214842f014410b421380a2084a08fc03f023d101e021840683ff01040ff421980a2086208ec03f0239046601f81188833014c20c441b80a6106a20bc053082d1076029841c8ff71f1c3fd46018b9a1802483c947120d21264a98848921b254c48648c9923e2322446c91f1119214e48f8852913f247c44f485f923e217a470c91f11c1235648f88d4906724cc41948c79266231a44ac933112921d6499887490d324cc43448d39266234a48cc929123924264948926920724ec49c48a592762292466c93b121122de45b88cc91e322dc47848e3916e238a46cc8b711b1240648189189143240c45048979206225a447c903111d20c64a0883091ff250447f48c592822312417c93f105d224649f8900909724fc448472592621c92424c92b0e4901ce4258072908721240394841908601ca41bc84100e5006e41b801a906b20d400d48339066006a418c831003523d62d783c102c60ddc39187c706f219e438f86730ffe25544a388f50ae90dd63e5837486fb1f2c1be43778f960dda1bdc7cb06f51f663e287d88fc31f143f047df8f8a1f7a874c7c521d11ffe3e387fe8ae31f242b845758f9215d22b6c7c90ad915be3e4856e8ae71f242b945dd8b9617722efc5cb0bbd17862e585e0a4db1abc93652798f9e49e293ac5d124e94a4e26c92a4a4571ab494951e18d7647828fac261245547be3e791f4a2c71f3c8f750df80ae458a15ac24505691f363e690dea1f31f3487c51678fa2459a8b2c7d322c9451e12a914684570164115442b80b610aa40ac7cf1029204e3e78812902f1f3c40b48118f9e204240cc7cf103143563e790d48b171f442c545898fa216221c8c7d30721163e3e8858e8b0f1f442c3458d8fa2163232ec7d10cb91fae3e687ea83e717540f943fb8ba60fea30cc5d10c3104f602b813c81bb015406e45f38b9e17ca2fbc5cf0bed185e2e886168c2b174430a46138ba2184a308c5d10c210836023820c8827012420943898fa60e221c5c7d307150e363e9838c871f1f4c1c745f58b9e17d22fcc5cf0bf11fbe3e687ee8fdb1f343f647e98f9a1fa23f3c7cd0fcd2f163e28bc4a40b1f449025295808e4a52933c6a924cd4a2e357928aa4231f44908515580b24552961c3c30b624aaa417c82f00354b063bb896a91d710c447540a981ba029c054869897e339540d08f9c962b2c541698bf0a57f10ac2e983f90e894af63a2811725714aee27a84f700714ae6348868f015e46aa4f4c9e9068d4ade82083eb20214ad63628600a5670f8c7d152b180aa01641634d978ba208a46cb52af8eae193c3db51cd85ea0f1c8e652ad977a16bc5664bc58f921f1c5e2521b8ef61b3c2e8864524354aae36387710ffd4a762ea8691041a0a5a921c759248549b6171926c97671dc43b98bb2a2370d9c94e45f18eae446c2f852a182664a823e0c77b0eb215743dd47bf8f7e1c9c3e052a988d6035c05752a782ae05543dd52a58d9e4a8e22f84bea543158c2a2529f8eb213b43a2529d86ca024a94dc77d0cb20d943dc529580f600a410652938d9e136438652778eb215943db526d8d9e137c38651858d9e195c26e8706907f1f1441f50ff84b60efc36489518f8a25424a2c74f0d461f6e3e287da915b099414b47298eee230203ad28b00e911ce1dd91c480eb43fc4cc8a650736461403a87330ba2012493380470e5222b493c8945151e27dc1d88c9b1a162a042ec8472928b0ee468948ad80ea1a440238045230a29941cd8297059e1d443e2804924ce0ebc62a8ca9060e0fb445d8947128a22b43ed90970d46278a8c2c07507421a448b7c045008e0a6a03ac07521ff4a044df47dd8f8a1f7284bc25b21fd365e322877924e9285e13a869880eb012493380751491245e10782cf0551242e32286cb0e1122ae1e4927880eb29943c58075122a22ac94c86a30b961d443e280450076011c02486df07364a6c7e18e851b2e1f6c0a480e9129625144948947121622ec2ee861b087649dc16783ed06a618ec48b89191266240c42888490166001c03948ab8e52299403a89150efa285c93c89af13ee0e6c1d888aa942f0ebc3948a6500ea24543be839b115647d41e9839b0d46172c3a887c5142e186c9364a17942e1b3493b870704ea127c34c48ab8d46172c3a887c5135e27dc12d82e906ea22ac4a9890511461774186861b06a225ae3ac87b880eb2994394807512d5267e27385ab0add25ae3be92790d461d443e2839b252625ac84b8645151e267c4f383b90d92096c4a8c7db22de254284bc39b0092461494c9096a30b49dc93c8049135e27dc1d8929504ea46148375097a142176484b529387361df493c86a30ea225ac94d89af13ee4a4c1d892770c3611ca94dd1c525330ee41da898ea5270e6c35185cb0f8a01244d789f707624a4c2398275230b1764831496b85ea09948c243018b561fda03aca650d461d443e283af2532191403a899f0736245494e89e680eb020c03a802125321914115861b075e2994351877d0ea21f1403f8045003a1ca41cd91c5122a11cc8fa83d301ba285c94d82752542064c2c887e11286) (q (ReplayFast.packedGroup 6 0x85ca26c35d0c3e07f2a25c5690eb21de43a2544989fe141c3a241bf828206faa23c6bb09315116435888d03fd510e434885ca883044c3a2543f8daa1e1c309543d820a0462a1dc267007150e63ce86610f0a15a2a1bc1ed041950d62f4820ca86717ac332485580de01ac03881f9111e21b442a941f8236003c059401180de01ac0088015283d50c6a0881f8a85f22340fd542d8112137c32f542b8c0e1982a14c86b284f214c05c5425866a0ca43a2542386761d12a10c8510165507e05993ab023150760f381faa837041c08c54199256505e439941590ce0462a09c00f016922264258888a823223c436540f90ca212c10b487d812e21f2a06c11b276a04929f1c2f30071033604b80cc837f06fc08280cb27c6217243ec0cb281a216a0b5c10b02d6049443a887ca81b32cc05a47f9a1c244c43fc540b8e821ccc1a554098f961c6c48c88b112b21fe238dc71b0e42501e8cb9405a20a0dd2a01c4690b7a163aa00c24b04194ece8e493b2a7ff1df41a353fd834e050c9f2810b10ba21d409252078092481a9fdd1ff00e621dc46c812727f3005c20b53f792061e429fac5ab264d4fce3b391cf0a214fc62d58bb4a7df199c8cb53eda4d6176a9f5c71f06e94fa6197832b24e94f9e0858122a7cb026c06553e390ea048a9f0c03f0086010473e53df89e21d12268c261058d132e265806b09a14f763c38618a7b71b2412d8950a7b310f469b53d783ce085a9eacd29197a17f469f53d381ee0adc69880a8a7a3223c42153cf8b3a17229e6c843120218f29e5d2bb0a8d4f2608b8038a78f096c155519f8886467a9e2c77123824b6c9e1c90312ad4f060f381f8a77f314c1858ca6a77b168c28753bb8fa60bd488f53a585ea4e929dcc6d5044e18629dbc11b276b219c43953b38daa1a629d8c6c90ffd4ebe11d91fea75b1d243ee53ab90a621aa9d4c2e9072a0dda9d3c08705c94e961e2826b07214e8e3b587faa74305741c753778efa4dda9cfc2f5078a4da29cec229069d33f667e80b4a7371a9c3ef5399821a04f29b4c26b26d24b529cbc2f527294b2e1b192caa72b09941d08388a727256c4a687fd0ff6199c38987d8a42b096c90a53918db24e3e3c183c910254e3635c87e8a7170bd43a253778eb64dda9b2c76b26c94e263b38744a70323f441d917f12b64e029c3c6d50f0a10a4308538588aa19929c1c67906f94e061e087fd0ff619cc38f837ca6fb0f0c9be537f873224b29bec6c90ff94b2e17692ca92631e0c36d8930a6f71db4497537985ee08aa4a0c3bd04b625029bbc3630f754dd61308298a6e71d943a2537184c21a629b7c0e901714d861e482f50f064d84409536d8db60f3440c536b84160c8a9b4c18d07214d9e1c18744a6cb1f648c487faa6331b5498c53638d4e2e3a9b0c68d072206341c4535f8ef218629aec20b06354b3e35392cea6b7082c2f953598f0a184a9abd1d50ff54d563b38510a6a709c41c653518c36184a888c763222121264248942a69f211442e534d8d2e0a629a5c7670a1d4d26287850d0ec6104a9a3c6790ae94d16275850ea68745c42b853418816142a99fc42700714cf604384e2a6770bbc18f510d8742443299cd18923d94cde1468698a66b219c420533384164cc635a85f8a40705f4901532f84ca0e22996c2ef0e894cae1d992fca65320ec4ad87faa64f1dac3a490f0a64b1a8c3a787d8a647169c3f7532184ca459298fc26f263b09c48e7531b84060a5298cc42909714c5e3a890f0a2ef190491e465d8cba1a0c8bb53158efe1b4c40853138d76031424b50f1a1e215b433586710fb246243fb531181a60b22987c3bb0ff54c3633387f6a61743842b686710fed4c262a7878ea60f13b42855305a3121f6a981c0f905914c06174839925f9165e2cb84ed25ff104428952fd8fb64bee90c8376a5f3069c72752f78da61dfc30c86110492199297ac4eb0a154bce0cf8f46a5e32344977c8c508054bb68db856ca5d7100445b8072a5d31ac43ae87e6a5cf1d2c2ed46538b4612422f8c6530be11f0e3e18954a5cb029406e52e38eb215943dd52e1907224da96fc1590ad14b7612a865ea5b71d2c30f8790a5b30e7c1c752d78eb21eda96ac26b07114b4e9678570a5a30ba41bb523d8d6648f2967d1710fc14b3623484ed0b36161a965c75b063d4b260938871106d4b1e3b19122a35b1acc8d652c58d4e1f62923c6b3248d4a9635b875f25494b0e3a492b58d4e164c94f91710fb1458e36c9162a55714ac2b452a58b4e1f9a94fc4e70b264a7622d856ca4fb06a46fb526f84a6197a923c763247b1044891522584a6198a8e1c77723731b6440844bb8d1612ea7f5cfeb0bfa42ca8cfc3f3085545ee36a91c291d7014c475513b807a49f289bc7c524dd44663e89224916b1f2c45a51178fa644ea876c3bd21d943d63e29136a1bb1f1488b40a980aa02a286cc5cf2539145692a851491f7016447d50978fa24362574c7c521e917c62e785f0933f03c491e49538d3e467a156c6c90559251e3e990dc92831f2c88c493f8f8e4b0a49dc5cd256924e63e392aa92671f4494f48ab8f9e22aa498c7cf237124b63e590969257013c57449298b9a24b2493c059248d247e3e3899e923b1aec8bd43798f960de22edc5cb0bb517fe2e685fe83f701040fd41fd808207f20fcc04103f1100e02184028803) (ReplayFast.packedGroup 6 0x121624295358896104aa99c61d1a9d54c617082550e1154be6538c53060e33c2a96c44b01fa1224271552b8b9e174403e807b0cbd54a667883eb19b5549e64b85d919c933b667683eb19ad296e2e785d114aa293430e8a5c9497173c2e88a4b14a6187452d552581fa5202a91c159012609441268296aa43111426154b1849a0832186c7530bb20c3269eccf307d6337223fcd2b1a7a1474636445985be1c221ffc6a507fe116423f54518b9e17449adc08f011a197a971c8fd22fe0dda8fdc81d23dd1d763ae87eea2db05ec0bb803894f71b642e390d493971b043b5919693531d949ad47c1815a044c0c3460f8b562d8a306c44923f5019602780651bed15068b68550867719f434282c880cb014c0288e431c1a1f04305860d0c1e272c03287b729621ee2032cc31186a014470680531c861f0430789cb0c1601942a08e4b06765124a8e454180a238341988e2b0f820cf471d92211351019603280511c1a0cc471580531c861f043058e55064a382453d85411c9529ee0288e0d00ca0c947048c31186a014c72187c10c1e182c72a833b14f5272e0298e4300a238343e0860b1caa183c0328c3518621cbc3b18331064a38ac70489cb1c9629eea2494511c811f0603280511c1a014c7218057186a30c41a1833b066238ac53d85330a761f047258763064a4b8c70489cb1ca929ee71580511c1a014c721919f1c8229ec3ac8763064a38249718e5528a317641fc89c6a5c70924a284a7b80a6390c8cf8e2b00a2383461a92bf088e11249718e4b14f6547e192951d8d6a448a53dce551c8238242fb8a7aa8a3112433049cb8eb215063c689cb07f30c1c6ee406580a238340298e43186a30c43b38065067614ea032c76700a238340298e43186a30c42a0806502aa055c1fc8e2b1c96182c3c68e5480cb150403294510ece014470680531c86015c61a834306760cc495f8e2b0c1639543c685691c95150603294510ece014470680531c86015c61a833d06860cec71d92bf045248842a04065a8a21d9c17f80511c1a014c721800900c230d43c58ddd023621bc478951d00a6390c03080650a2e14cc2aa8e4aa8a3014c72184491caa111c72582ff00a23834004806100c6377408d886d11520cc4a288e2aa3f709248fd4a7b8f1a176453d551d80ae0d0c19d83310f72182c95f4a9f88d212fa4d4c0511c1a014c721860b045239543c68541953e0ee44d4453b8a7615043a254239c3a0fac71543f9811e10ac1fc83432845546e86f9422aa330a9c7e75517848a094c30b551585f609bc1c455138bf2093c89155118d6610342fc550f8d760a6aa69c74b29a5543607d80ff0929542e3cd87a70e89542637e86f30d31060e0c191b30306541c1c851b38e8646caa83c69704de09c484b550589ce15d2a81c3c921a954062e88785259d4e26288848f0a1d4b3e27593888fef4a7c2c992ce8e234c143fb470f8e2219f438745778e8615dc2c090db072153fe8b88572a02f405c1ee900ca9fb17fc3c784150a9e150aa7dc94b12121b928d9c58f08de46ca180c773060153e63be938aa9ef1ad414c54f58c561e3aa79c5a10f9945462e89150a7171f4c9c553e384c6099c9f1510f8ec6443aa78c22b068d53be2e1813b0a8953b6a68878ea9d7465c3398374a9d31e444818924a51f0d5c94754e78e6a13bc3db94e5889e104aa71c163275149ce93983eca9c31f3c3c194df85da1d12a6ec61b059e1b9aa6dc41124cd53663c38744a9871b043b5862b2986465a98ec743294a4c741c751118d764442a65d4cb12b1535e10586b50529241e4838922a7ef4fdc4ab523d8b46104491e850d0a261154a6ac4eb0ad1534e31585daa9a3241c49b543b853a0a64101943aa99f13b42cd934aa99b18742ed54cb92121b9aa64c7350f7945863be836322c1531e3a883990fb553162fe90d0a6b71ad49ad54c3a34a1b92a60c3d3027952fe32c8075012552f627180f9098552ee087811129731ea43ce8744a96f0a9c10954b5860e07e2a59d151085552c63da87a10662184aa57c111021e1d129b8c45f0dba4dc2a56c8d910c552ae0ab8533027952a6082811a8937197c9af86648927126c3418492a94f03c444384cca94b0bec137838ea8df10bc1f8811928de100210ac5fd0429528e01b84130ec65286102949f8d6a17caa4ec0f111be1332a4dc007016922662fe8215083a236444c54998c0e14c4215549781d200f40278105108d52563428697092d524e22984e329231bdc3778698a91f1d942fc548d91b221e2260c3f1080112ee25d84c09ea7014c0278f52a9171b4c40c48a19086228416c4857916e215aa44c663290f02342b4548581fe138aa41c0870ad13fae7f590cca903122c27144838906138a9d3c08d274d51fe0918015042551f636c869890b7216ca3dccb3016551e612882e4a5471b6495154778e4e1cd428754758cfa1a2c24b54738f0646e29b8c6bb26e151c6242850ea8df22dc437546d8f062052a35c6e321a551a630e8402a8cf1ed4331546581362162a31c4351089518604882e4a8bf1a7c3a8839b0fb551763c386d70452184aa2dc6830d2e0a52a2cc6b928af1d843f744838906123434c434d84720104027814523fd0d161a687370689515612a84550f6a1992a29c14d020a147409354518f1a0d72a27c1e700ce01a444b88a9111e)))) (q (q (ReplayFast.packedGroup 6 0x5962ae3c7672b8d5966ae394aeacaf1eb4a575637ac6e043c8ad5637ac6e403cb2b822d1992332c19887871f9e594c1178fa2acaf595c8079637846a0904b1b565785fe3a3c038806d00d208b40818cc91996595ca5787650eb6196c33086df08a6401c08d886b11c2134ab2bc10f2cab1c9c19a831eaca7044401994af063250d2b28c1a703423c340868f72a6e70bb49b9564f820a050428b9418ac9b04140a088690231578607695e0ac97026405a5649829206acb1256478f021704aea561191be23744698cb32c2210c420b56458ad62afab21c143033e4764092564184aa024ab1fc59b2c7b13b42c6487d81c211ec43e558f8282563ab1dd007094a3842b1cc0e110f958de7f983311f9d58d634184c2ac53025c07080caac43193cb0dc6a90e11520674794812c3640340ce96131992332cb10819b032a027caf98f0d009e069c0d481051c22400407a84b301ba12c480284b709520b0415f90071f9e1a6421880f1108e08bc1478fa2ac435204b0d900d033a584c28185050b36400c2e496291ee657ccb108f0d200e069cb165629ac3640340ce8cc91996067c0d18f0d200220340ab9627a95e04f2b10c18b2be636747868477034e0414a378e1109664012a40d6131992589c28285a509fa3a3ca4096212c5240443d98569104e5384aae56299fe60f8480095b31992332c08296311e1958860ab9628a903140c8018e8f09fa14146648ccb01be01ac07480f101c636748038e11008a062c228948100aa02747b986cf0d5e028c25484a1094a2194435900d0d3240141fd88cf119209ec131826107e258847d1803901ba1014786812b0bb252bc2b4879d201d589eb13900d2c263a3c0ca963503c656ccb12887f001e3c3492796232bda3842b1ac0e31c22588cb14563382b2453ab18c33906821d12b13d6132c4d58a678681052b1f046443288712b1d589eb1490072c4e58be071962d89523842b15c7b50f5e4adab14c0f12c4f3a3c0ca96252be63c32b12c1052b65588e0e095dcac43129480283f10a42105ab0fc32f064e1d12b0ec24f2295586e0ce81a50356586a431c863249e238c43f84cd00de078ab0dcf0d2bba3dcab0cc4ed0b1126364c6898b0125585e12a836cac2b11442b4561382923a3ab08c0130169583e0299462ac1b007c0138092ac170074012809286330c6418a8744ac1310c426655f3838a57caa0fccb3283d581e043808b29a95816a5795c487eb0fd4209560391be23744348cb32826046ab00c77b0ef210aaaffc05307e24baaafec315041957ee12a8660abf306acaa855f7a33e57d636a8612a83708e4020814f01e223aa051c1492835028605080a30d3157ce29795dcabe321140048118abdf17ac20955ed835e032aaf5c2a7019157a60d993e4908f00fc42355e7807e053421e8846abcb0fc42fe8418abc7071c97255e188ee02d2aa0c6af2a81577e3af87eaabbb055c9cc4cfd89d61532267c43701ce11dc04b8cfd099d576e25084ab0d31576622884e2abaf231446855d58db22062ae9c395076224b2a2cc7490fb5458e2e0916287530ea4a2c55d1895e12d434c55cf855e0aec34c55cd90ca0462ae5c1c5273157260838307023550ce2279432a46b078c91a8550ab8f17a419255c582ae14bc09e55c380a210d42fe8843112e085aae0c1430216067c8ec8122ab7f0534adec11924be1542addc539022204f2adcc22f03ce07f2adbc4eb0aba1d6428855b591aa47fc0028416ab67078c8b58118a27303fc89c55b1808610e48ff55af8136032267bcce307c233daad6cc3d0bfa3122ad5c51d18e156a61f183dd1991569ead38cc907d63382ad3c3e707d2331a671c3e707ba338aad2c0a52355568e28e93fd81c64ff2acbc6912b2d56861b19554ab3f015c02c940a968f2d1c681559d80aa01dc16682e4ab3755ec64b8ce106163102accc0e3184d565e14d8b550531449635c872b2249565623b80ed0171564e182814b023556460a0958f820a048a5a3c3e719e12d0e2e785d116862d1c3108b44aaf30f9c6205575aaea348421b8d36a4ff55e493f8ca6ab1b00540fc558b86164f02ac4c7010cb5561e0a8814918995616348916f0e7e1d042e7872b00b20c948d5831f0662045aac1c0f52b03027406e557f81d255f604c80b296ab173c2ea9400969f2d545a7557baaf6310c1818c3aaaf70c141838c98aaf308ec11a8c92aaef010c0208c9caaeb10fc21d8d18aae7079c5af556faade2102604c0e901e23022ab8c84510822144a0fc867283d55be433811eaadb03dc15b82e4aad71a1c34784b8aa6f1b8ca9b5569aad2336c1188cc0aad308fc11a8cacaa77111ca9d55678e064b72ab2cc490a3a30daab1d47b1101558648c88b106f5557e044808706d95576047809106d9530e34e94c293cb04944f2855096ab18745aa555b81d202640cf80b3109f213c0f1555990e2048aaabc5cf0ba20954330808f06d955562e785d52961554eaa98bc70c562f42aa9c61f0c422f22aa8c1430249553e029804f18cd55360aa87330e7e15242518546aa97353c6a0878d19e5552622a8660aa8f1ccc3a085d10baa08ac1e88348aa8b173c2ea824f0419550e1278296aa830b8c38650d980fe022407e80ff21b154fe2e785d125ba49bc69e553d9202210aa9dc5d10ba614ac215553981fa1c32a9bc2a31141) (q (ReplayFast.packedGroup 6 0x403292dc087088e00d43d0c111021e512a303d6130256403c74783430206014c21a87a1200e11443038f0d02ae59acb0646079d1e1e8480384512c26040c013801f1992332c425860701be03a407180931b3a048c708815910e63fcc433811b060e3e8c147827b2bb5181e3d0900710963a3c095900f086a014cb09803f0686181a425c1ab2ca258b480647a18256403c21a80532c263a3c1a1810301e2211a304d0110f4a1e64a574607906e21c408181228bd3067c0f14553813203b492b95e08983332466584470a660a74b2b8568853b1e8429a856882573a3c0a48607053a17a47d18e8f007e0d0c0818027003e154c095900908aa1304049856901be03d407e85171c22401cb28941712563c3408685331ee6401404d8431269e032a260c15702b23c347f983070206046c4328871024e145ca40412b8aa6181c747834302060464432886b1096232409584712976400c21c84c1080e100480285d70032112430686611f9e17ec10b412b9d1e0a74081834324b617a43038e8f053a579ca2d8103023221ac446854f0686114cb068609200604acad8562b8dee1992095c02d004e007c0198cc91996473c286851103161cbca49811701c6098409580dd1c2118260168027003e00cc01a8413239e175c3b185e30c11579e1a1810301be03f4af390068c133e8c1a18cc919960a540fd860903ce3f3aa5dc103053a0d0c244925ba00e03c4af345538aa658ac804455382063a3c08c886f11e21e2c303803524b6400c22785590aa610cc21e8517200a401cb3184890c82104a92dce8f0206046443788f10f16496a303c60729761e8c80854bb9d1e0a746ce8607297640240a6965b020604644358343006a03a4af395b1200e400c2f39670acb70d0c081842d08a659a442344e189c2104aa5dc1030f52141c80194bb1e1a050408c886510e205041a1966d200a10bca4b54bb88aa0a741a18103004e007c0ab809301be0524423842f200a14cc2b446079d1e33246658607028205340a58f0d20123fcca5d965b295d181e6ce80e91b3a040c747829d068600b4013801f006600d46648ccb108e10b4b3a95e70866401c80291cf2cbe332466587370c0e10ac29d8537094a3c348068e11012e06fab3ace8f053a040c1a188470232219443890092cea400c281819aaceb10b401a8cc9199610bc8029499295e59b478656718cca1364209429d809e59c4786429385261a1414e565b8a6a596ab38c03500a601448028fcf02721124305842aa857014c42345e98bd23c34013801f2ce250ac8038453025a024aa15d42b0bd23c340868f731d1e59ce07881492cc30d0c0819660ace33a3c2f48f0d021a3dcc0a4942b0686040c06f9661908e56cc029804d034a59848025453809a211aa15c5e91e1a043c08880351992332c2169453200a50ac80184392012055ca25c533289610aa2f4ce8f0bd240140a08103282e59b6081966d201a12cc708966faca2048ab36c1ab024559ae06f8846ac77038cb1d53f3805a009c00f803327e550ae224802d004e007c01985eb239e0834179876722b61d143cf942aacd303b48035659919e105a2f4d4530bd158de03988b70809514e219842f2012514c80145e99d1e0504027803f068617a4804945320060fc4b2c8521201a599c03988b72c6e175c2025637806658dc106566781e2038cb169006acb30fc4b2c56379d1e17a4b1b9008a91b523420d563785e611540168027003e00cc6648ccb239e1d9ca5c831f2cb65404330545388aa00b4013801f0066332466585eb239e0834179944929721e1c33045e98282040c019945310e6219c2f490030bd658dc10645e9a8a621cc43381410bd252a42eb82ff04195966081812710ee235420b45e987e25964a2943438bd20d0ca1ac2f322b50d0e013801f006600b48e785e91fe6090480782391f4608cc7e78343045a3324665820d286a17942f585130c120a6417c94d98316045a8acc03304560be4a6c4609a2b21824b2fc2f90e895976a4090088aab1554a0a88e8abaf17ac33053dfabae10129b9c1592c2d17a62f48fa3045e3f3c01a823b201e4dcc305966302060d0c786806d0a2e597c09353738bd23e8c1178fcf066608ec80782f91992332c9b987ab27bd4dce80285e91f4608bc7e783330476403c17c83431e1a01c4036822d020600b4013801f00663324665965d02b21154b2d85172576049c3a288770a0e235480183f1083617ec33093732c2d597680283431e1a01b408190090a3a049c43988672cb959961f884168bd30d0c786806d020600d42f4878706661df43c48fcf046a403cb2d90092cc6401428e812710e6219c462966505fe046c747566580e208b4019820d0bae17ac80183f10809598e224842aacb705642f7c4550ad117a66658cc905f217a42788745006608b418c820d0bde400c2eb8757201e08d47e7832b20020d0c786807100da040c8ba90092cb64014b2f81270246146c0de9661a01a12cc708565f90e6219c03681032cbb0464747565b87e21474093965990e623142025653aa3a0832b1bc2ff023517a62f48cc9199613c418c45e99992332c74782f906863c341168103006608342f48745022a3dcc0cf958e868708b46648ccb06863fcc19883351f9e08d4117900f2ca63e8a1a1d6371992332c119823904823f3c7d1900f0686) (ReplayFast.packedGroup 6 0x1db496d4857849e215ab37c24f2cdd58b6229962cab7b0eacade55fd849a57f2a19c24f286557be22795eea78308bc9e050d98cfe4362a69c69d29a5565e33f9596a7731e1c9dc40cd81c203328bbc75722ed24ee3b8893a9257050449549298ee224a2493c245124d22ae3c188aaacf703d4b3d4065809a019253dc3d314f5522e3bf948aa6671d9499954f38d6e53cab49c6dd01b60b3248dc5cd12364702056c115015a061ab48c39505a649ca713c1a70356389ab47c39b05a64a5ca2f561387924422947c2f32c2546ee8d891bb02ea0e3a911c74d251d103606285cf08c6446424c869902ee05ec2069222a4e70ec493995d2ad1b0b7c9ba568b875a1fb2b44d17f129e1f72b00c7772c015a1e8988374aa231d94105891d2a22099c131803905e60c8ab42c4630b3a162ab41c6670cda501a916c25124595a0636b8614acff114c381967d84a61992aebc7630bed215e22795d6880f03b423b840710ae02e2b3dc09d0dba0372ad8c1c10dba4b929fdc0530a3a4fecada80032b61507611a85d9283959e63ab85f2acef024404586dd0d9e0b92201c07100d202e442b8402aceb1b3c38596738d0612fab38c6dd097959be2f5820c82a7054c422566d8d5e1c2a463c043118e21140068400acd703dc97256698d1a1a5c261566780222152b30c307023d597e0f195b310b321fc0078858acbb4bdc32d55af834256bab2dc67d0d1a0a52b2bc04901fa122404996518056104a89cc253227158ee05680ab0d3158be3b187a0ac5b1c0c912561385e200e2b08c88103c55826367845f0d5a1a6223ec6a708b6164c23e5601903e47ba996c7d32659579e36d83d51025578617882f3239156f62d39456ab1f44348a994cd82f205d48d554838d5a117c949944dab9e50c607b80a8a34f469c374541585a61b9a5f7d24f10e2032c00781228597022ca4142c385961a3416142ab8d860aaa58bcb1721ae2fba3aec6b10eb9503e4ae87fca1bf08140f94fa385ea4b52664c69d2999226634f94c68c131d2438846078cfa20622abc6cb0c211556082958e86870504a1e4243a1be56ec3a242218a7e04f20ddd6112c1104de8ff88ed0aad04ae6648ccb0256024404685551e1a06ec28b8137201218242b44137826e10cc1219004826f06ec09b8e8f0686040c110900500a614648069667108d08860dd80350c0e04ac0488517085608840958091006a06ec28b842b0f0e5102303c035025602440dd8517085617ec09b8e8f0686040c124824f04aa3f3c7d18ff303ce0c1ca07811a8377181c80481bb200a090c09b8e8f020656f23d0c6a90be5181e0dd90050aaa3c34095808d012200d46648ccb0f41090e2aa8f0d021e04ac0468091006a33246658243201e110421d9009200614cc2b496012891090e09b8e8f02560d0c0818249049e09547e78fa31fe60c1c08d886b111a4f020ddc5551e1a043c088812b011a02446648ccb037610cc21784352012400c80794b90a0e15a429a94ae837715547868e8f026e04ac0dd8fcf04863e8c1238ff3021a3dccae48e8f068604dc435886d1152223443288cf025606ec7e782471fe6090c7d183070492403c20e841700325132260c8d7112e086214ec103023106ee09b8e8f02060a7400c81bb082d0a76747812b053a10742fe900f049e09547d18ff3060e04dc7478343020650c408d429d826e3a3c08181bba82a234209bc5551e1a3a3c0868f73025602340448091068600b46648ccb00de019c0a6814b20123fcc12384c1053a093412a8fcf200a52bc7d1900f0bfa079c3d685690a2e04dc297900d0c0e38440dd809b019652b420e460781ba0a7c44c45558aaa050474745558aaa145c303965ca88357d42154115822a5102303c555009e0d0c081851d0a36401480686070966128c7089007087a3a3c01f91ff10ee59baae6c4792593025c96454bb8cb6443e359910ea593038405a484b84f61a622aac04f0686040c01a814329763dcc08a81131d1e00fc425900701e2155496455b190ee049a425ce8f0286040c4259418a977040c0cf955110e6219ca5d555983ce084aa5dc0a31d1d5266021843723fd213e42780b4a903111c0494555885a10fc218900f0aaa4012a25c03d01e2050c0cf804f2ab220da2aaccc9199610dc21e90032012141ca4c8744837f0ccc3a2412b8aaa512c095900f037e4024b098e8f021a3dcc22096608aab520480280df289604ac80781bf20121104b098e8f0206009c00f94bb012605547f9878d01e2038c2aa90071c221464254900ca97752eca4090050256403c0df90090882584c74781030896400c1f895cd119e105c0df90092902401428c962f201952ee0789006a903512c0868f730256403c0df900908823a3cb39963aa89704ac80781bf20121104b098e8f0686040c786804f108e512c28d851d201a181c802544b8232219443881268c0f128c259900701ce38420dfc12b201e06fc803843f01e2181c80284472c263a3c01f834329023c3408681571ee65834a258e11009a59449a793e4a90303c41a18103009e211aa25c0f501e23a3c01f834309664034a258f0d021a0642a25c04f0356505e8ff925b910a078a0dfc607200a12947478607200a111c013801f1c2206fc0498e112ca23a3c0ab8f0d0206563a0dfcccb1992496c78680fd1b3a025c07184a3037e))) (q (ReplayFast.packedGroup 6 0x15d2bd6c1af1c595eae31f8708af531b6440957a78d1a0a62bd2c6af052d5e8e1118346af431d0cb7d846d0b1d5abe27c96af0b0d5e7e0bd846f0b1d5e7635782988c071b14301579b8b562ae2bccc3bf2ed15e5e3158bc6af2b1b3420656ad8b3a5ab2b44c3992d1148561748849298d44fe0b1913f24295e4e3c18814af2306540cd809f030d5e3eb1d8190af1b0ef4b4c55618b9a5582bc5c2f52f1305f4886578783da1d12b7dc2f72df516e60b985b8af0b0ed488057838b3e0ea2bc0c7810e89162e23485bd0b1516e62dc9166aef3161c0c6858e902b2054bbc8818aeff05f4889577d808e0c8abbdc5bb2ba95de6366882caeef0ee4bb4491b8d8a246abbacf0f034e384abb9c94d258948063f592010fdd4e060b185af270215babb8c5b117415dbebb18b1d07362dd2bb6c4d90e1519be3e3866e923f16ac994891eaed7036c94957698d92465abb3c5b1157d45360be93a48e4b1b0434f969a8cef1f44368914c8cdf19bc392892f22fe255ca75466f8cee19babadd75b16ee5d961dc8ae4ad135a244965763872e0e5459f5761835e38cabafd09307ce417ab4fc6d12d3d5d76396854ca0b7416c1f59032aeb70ed41d88b06aeb3038cae05483a90648aaa30c08b28c15d5e3e786db22995d562dd91b8ad1f0d5cb4757538f060f4c93c54e38766538ab42c3a72e9516fe2df81732d095d461d98378ae9f1ab426c96deae9b171c2e08ab8a5071364941574b85be5d2613091deae8f1364ba2c45f26255d0e1e990d4824704140a08122ae830f54b9fc5c72ba95cf6b738498ae770994b09573985da0d8418f56cf8da61842490c2d32d9d226e1d889231242440c44d9716ae6f0b4cb9b569186ae5a42b9bc6c30dd15cd63c08542ae6716a4b7145c587a604ec2e281dc95570ecc1d88aaa88c7118c24b44f7827213dc08b57318c7e51729bdc5cd26f55cbe0aa920cae5b0224330572b847e505ab94c68f0e890bce220813685e30bc417957278daa1842b92d28f0e891c8633b872106e91d6e3be875b06c61ef2b91c04503255c8621f9416a9931cb4a6452d985de4b621c6c3cb07195c7e3bc8610ae3b1cbc39b87bca69f4f940a7934eae37016402d8618ae331a5c14b571785a61b0cb8181a1278d5c561e49320ae27069c0f1571181965c3e92881e2909f0264074884e82474edc091570da2d6078ab85c6212e131db43c8534f887e4d3a486c90d0dcd5bc62e696f0906b225c41a570788d2479ab82c46f08da4a3c01c820306394e761e7939cae070ec412d8378ae0313cc3a256ff874e1d92b7ec13b03b15bee17c8038adf315cc33c8378a4470e5491156f78f0e08a41a556b9a8ba5ae486b55bd8d6e56f2b7ac32b05915bce48386e48ceb19d449756f18eea24ba9a8c89d12120aa4373820f26a15aae17896aaaddf1b4c3bf8612addb1f2c47b88fd125e45fc33b837cadd7081414a56e982c622d2b55c2632d555b9e341869705355b96023804505255b8e36d83d121a95b8625f845712312e6e350869d17355b7e22f8496adbb00d40c3536b822a061a3b2c76526d514f6356853c9c4b068471256db84060a6ab6cc3e72daf5b5c79c81af1bd15b5e0d581a71c61389e7138f29035e379a990c39d26415b560d78de4ada70f9cb695507aa0e46cc1c756d3a01a06947b956d1a0720fa47fa56cf8d861b9ab66c7790c253e8e1e28fa2ad9701cc47184cca31b0bd48c691cd2d93091c115490d921a2482b63c15702794e763c3939cad8b015c02a81dca3d747ac34b858aad87544c3319122a0130f7480441bb88f206eab60c3bb0b6247b28f3c6dd23cd5afe13583cb07215af61dd85af0ff55aee1dd85af0ff94bb618084e70b564bb44aa56b984aa112433256b78d5e1c3248bc6cb0e16245c93a531b84c64c6ab5ac15502795ace114878728ba0d1c30d83510f215ac64a28943226243843a786a325fa0de438f8673232d46d6351874f0bb90bce3a182f3236a163a9f7c76b0e9222ec45c883921c24fbc3ed54158d86505227dc4f922da16242c584fb2d5f11bc01c44f989f211b42c356ad88c60314a23534388b6164c9a19324ad57080c0f956a982e25a96177910ca997532c3b583e52d495a9e1328294ad4b18ac9fbd3f71395558612d86c70f965582b51c2550cc9532e360869d139618aca6556a1a71e1a34b0952178dae5174114861b242d5a1e4a186732d0d5a7e13086af0d315a762d781630ffa1fec33986710e3a22d2a00c6bb2a1e500414c52d388b6164c96954e9a9d21b9ab4dd305232d5a66a63921926fd120e07e8482a97f195ca5f53b38ba24eca8bdc5d122f5246e3e3891a815b1a4c05653fb88664fea91ac1512469590e0a19624837703b40dd55ff885e57faae1c2352b85567603d959cab6b014cada55858cfe5612ad9c1492b65539e27f94e6a47b1d8c91e5439889a50e295fc05b257d43b63e590eca4e70e549395511874e5442203c437080d505634f94148217042cb215159a2aa4562304c76b0c11512e085944a8bd3050c2f454978c1e2da2a44c143292d1c6e22a94888cdf19bc38d45978ec6165ab30c14b2cc1595e2259656ab93052cae4569781ce4f92af6c0e72bd9579621d95e4ab1708bcac5555b8286556aa98c6af2a6133de1a88cf6ad2b052408c4215846a0852a5ac2392969519e12a9466a5b7) (q (ReplayFast.packedGroup 6 0x25145e588b314c2297cae983b12fd62cf438c95110fb61a9c5c85897830a2dcc12d8b03072e2534c4b9899967a535c4a28bcab12f06145b9866d129a531ac4ac6a50e9e624e2c987e082632b2c0988bba91fb20ec4ad88fd22fe61aac48d1271059475e52f8a61044609843b185cf0db61e0c3e791cf0e8a0be435a91d6b0c70bec1378390a9e753cc3c09862b11f38b40d38f2eb11b5b64404988b9e7a069c71958899c3e069c78f56bb881e144a982d3050ffa1fec90986c90ee62f4c581917ba3b62eaa8a8c7710e2143c62d5877321e11d4e1248344830b620c0c28bcb04ca298452f919515960bd41d08fa32e760e3c5818be102ba1b24bc48bbb0b5e5aec8ea919b0b2246ec5c841858742622459e875314c245445c886a52e762f848f28acb07763e8c58186c9224e2f7c413839b238a41c44a2969b17a6250c3b982f521c22eacb5d9869177616a40c2846922f553ce2d495d4a2a309948a8961317c145468a894f317bd45462eb988904ca24748f0824b286e1aec59e87530d460e6c3e98389075e47148a88bd2b113298452f9887ad4a05e40ba91ab073a4c8417787670fa6601c1918203239e587ac42c09f00714ca69948570b107449c5ef57018fa25c02c40c7230e2e19cc333883f06e95c1e391871d0e2e0e5cb43c3b505875a0cbe796870fb504c63c386d52e3608a41e780db2e0e4e741618131227161fe3b38047064120ce90c97ea80c321a44198061023561f671581a71e5955ce0289572b0f720b48b1573d8d765cf2c3cc4e702c615d28c5c6bb231561de90c8944ad1b1abcb4654fd8eda53f2c3ad0210bb23ea2c39d2e128b161c61c98944b0df0e5c1da969ab0a31b2c93a9813230f083c8c343df8d821dac4a589491286242448190e10dce1e441ef89cab04f609c4a157b592126142985d1dd261553d621284b8a7871dacbda93c329e92bd6a2e8af4a61f1dac987586d872e2512c35c3b527d561a636483b90ff946268c487fcb0cf5f5c2149319277204e48e4586590764e4a9f5c7fd0ff619cc9f558638b5a2eaab2dc6af2cb61c32c30c0f1282d4ede0828141276d617e44688a695b3187456c56b1876a5ac2c2ec6c10ff9616ebaa8bbab0b316b494f57ed8c3a5fb2c2bc5c723714cfe36a8227097e12e406b933ea7b70e5c9ed5855872e5c0c90c9458b0a711241278664b0a30f94373584f884a15328c3c2cf230d613644d9414b097252c4849414aa7b1d643dd45f18eae1b343bb85f08c7754f431d56eb84c65baac24c4b9308f111c2155845844609a4162458788d216ec2c356ad89da11a42c6521f88165ab22f8c6a90c9e588495785f10e0e487c3dc52458d5e49129b5d63b26d5610e9d58342b0830434c1fc0a5030d59062299640b07b394c0d38f68b0770d5c3a68790b0731ddc40d91b8b06f171c8e1583582e65862c19c77323ed60c63be87bca80705cca01579387a65e4ac17c7630be5194e354845f08221364329582d8d5643f2c15d127104d60a609d85c301b60f3c0ee5827a1c25ddac12c4210975608e275855d0a8d608625c84bd01b61722c0fc777103155ce1179572a8ff21d444a947eb03b025c064581b80a247fac0cc7550fcd605e226804900aa03dc91657f983ce570a1d1c3a32ff160561f19046b0271ab4c08c8270e11603e22f980d89b212421c6c26b02e20e328ddc6bb04ca0e8448e80c5082208148dd8498b0171d9c19158098b5a4ad2c03c39f26771d9c99d51f989b21b3c8fc520f84d6483abb9c83b2ee560168da926b264911f621d847cb007495cabf57fb921222c29f1c3a726665fec3b2840f27c560060828846a9af098416f83a729ad5ffe22d8918affb16943ae48f5878223d2bdcc2e12f715ec62e797b08a7b1f4429e46038ee2180a941c6ad25052e6e34f8b9aae0f16f4b83546788aa519aafec1ed2bf95fbe2cf83a502fa0e3c39797ef128d5fee35a83a72666082c14d8765081e02ec94757f98d721f32a68d4d125b55fde0a48846afeb1ae4b4556cf8efe5b3a334c669298d5fce31f85f4afe3036c89957ef8d061fbabf6c6bf0dc95036082940cafd7096c1ba52fb872e4bec3ee57d78f0a5f5a900c75f24011f6693587d8a403169490057e987e6104a9c1d103236e4e0aa8ec7632a39116635786d108b15f9e36784bcafcb1b0437253098ec6491c208861b2612142abf1c6cf23ad27960a389e4a9bb26a4a6e94d6a7074e0c2ba57e183d259ba3f5c7cb0d92096c48c47618ec21faaa7ac74b29e95f7e2268512ad3b0e9c57145b98b3616e247ac8f5220a5a72beec2610da20b7c16257dba2fe2574459883b09ce16ac3ff86710ae95f6634b82c6afaf10a42a657d58d061a2c38457d384e60a0c34c57d18d961852211c6470f0a1b2c211861088cb02f42328496a9ef0994a7b57cfad065a6abe6c4690b0d5f2e3679482af93188456357c78d5e1c22be2c37524321f82bd5c6cb2f555f0eb4c8b40af835a6455657bf84c659bab96c08b2e595ef634f87d8a6471adc99148498b96212499257bb884a0fea0eac05700aa0752bdcc24d2cb654c22c5c1730b155eae35497aaaf6f11a4b4f54ed8c5653b4a6957b58ed647dabd9c6c106015ec62e8865b1a9d5c9e3c39726af5f0ba43b59407877e1b2412d9406a8af0eaca2b56ed8b521fea4a0c1630f962504b7688af0cea) (ReplayFast.packedGroup 6 0x17442e787bb0cb6568496e844f2aee112421683630f161ed430d8bdd179e29b45eb8b410d3a1afc6a08ca91a5e07dc8928be328be252c48486e705ae05441f181371a2614741968c728f772f742e785d1179e54cc5eb45bf8e66173c2e8872b0b7e196cc3b87bab14332a4679830718a9627e22484b8b13b173c2e8808b0112197ac38d8710529620e1ae985f278148468b69210a4671b8c66e45bf8e661cac8929233224a20942df8b178e821cac19085cf0ba2353c6548cf318aa0c1c5a945bf8e661d0439c85cf0ba217543959883041a0c940488347069644942df810d027204d495f989d104a44341eb8d4f19e6330c697829f162d6276399872b246516fe023959f235602ec023959f235617542e798830e661d04192834b068e08345aa95970b7e4ae40e680d931392c5e5a983570bfa2c5ac4ec6870d1e1d0433f958f07ad48ce41487b88b7f1d043998347070202942df923307ad620e1d391251052620ac4dc7330e8217442ea822b068e16fc1eb58998e661d0415b82b3068d625e1d395a6b107341c1f38cf2b1031a1c34787410cfe563a3ddc7bb08aa54fac3bd125105161b6226850eb007301464180e90292600ac2dc14901d2614642297fba3fe214443580b32fe3003cb4a57db86560b1abdac7bb08aa49baad2c10d2b4959ce22a865ea85b173c2e8942ca4671a1c348821d058d47362e7923296b3114c4a84b5396b22d2c30f8b5284e34734138523389d61d8c9dd491188a248ca301d2131222180aa40c67d2ce547a62759480a39b020402491cd078e47a412396a92b6e0db2138c3c70f120bd492a81712d7e09c2bcac3970fbd447eb7d911ea7eb139c9fa57578cae196404956358cfa58d2b94d71100ee016c02a807d09c612eab92c4eb0f12153229dc4690a755c4636c845f09855bfe03c807d2c0215a43c084eb2d715bde9098b6ea4171b3c02d805508be482aa74c6d30efe5c6a9fbc6cf0d06127c38351e7888e114425c43dfa3ce0bc4bf843d98e921a7c360876b07be4fdc1ec83db29d14fde1ef87490d3e1b043b589cb27ee5ed44ac43df8d3e1d241ef9458ac3b1914b8f518d808e5872138c13b0b860f1c8d7986304e2463495d97d6ad73015c02d854caa231e2417b8744a9031d649dd53838efa24ca5efc5190a3a3da25ecc0972e212f2e1f483e320e12eee02d94809723166c88a4b7382aa572a581c2650742584a565c4e72de1297e2d1819a917f0f3c0ed48998d92226234dc7732fb519be2c992c48b7f0d1c0e1834a8b1f1d4495a458789da166c2c3453b8db2130a1bec5ab09ce5f6c9c1837d12aa19cc3ff42f1888a10aa0c2c7730b621ffa06ac0d517761f445308a5f224e2f7c09882f10b3a061434d86a30d3e2f2cbca8bd8830b297c53080d517760bc42ce858f117e05ec0bb91ab224e2f7c09885bf1596061429d8b728b1f03542768bba8a7714ecbab8b3d2f1a2c0a178c0d5177613b40c28b73224e2f7c1788b3d07321d441748b910d4e04c406a8bbb08d216ec2c7940302ba4cac56542f185e2297c53080d5177605dc0bd91ab0ece449c5ef866f02610bc606a8bbb09da03545dd82f108da5ae2178c0d51776167c8938bdf02620bc44008a5f14c25444b5cc59b0b1954463b387d10d1e11bcb9242f1a24e2f7c098878314be298406a8bbb05e21d9c27694058fa25ca42c7459f81aa2eec2cf80d51776166c09880d5280a2eeaa79c7710ffd50162c3873530b54c1611393dc8ec30eac3b0459f97be167cbfa517b88d6035c26140d581aa620a87fc5912fe92f861d89018907f03dc17240bd89e2473c8d880bd0931035606a8acb14f604c206ac18516e60ecc0b1813101aa2e441cb853b167a0ba43a892fd0d461a7c5e5865317b10dee41f837a81ab06145b983970b261a9c22d80d5107606145b98a7b1596058c2b8857329e61c5c39183af25f914ee1d38767030a2dcc9918bdf21fe0e5c5dd8be116065d2c5ec882d0a76341c3e79370a1ff16741d390f697c31d9c1d3932317be297c5309511179606145b9825b02c60e5cc3b975097a71784466894912892eaeae997fb124125462e885cf0cc119be27694e08263298452f81310d4e1a8c5c88bcb0cde544459e466f830a2dcc098866d0cce2f841cb83b52e0e1a8c5e586a7172214ec5ec87d505d21d4433783750ed21dc44588bd3113a5cc431f9851160504c60c28b73072e2f840c28b73076a2f844a886c517a61b24581818516e6620429d8bd914be5cc4a2e91db17962eac3a78773260a19bc2d585b105ce04c24a8c53b17b22f840c28b731132096c581895112862f84870917b232d25460c28b7304b62c0ca6398989133254444c8719280922668cb871312a114ee5f0869f030a2dcc29d8b3d11320e643a8894321fe438458186c10d3e06145b983b530de45ee8e0877322f62f4a29dc2ed2dfe1a7c5f087d50dbe208cc36894321c20bb43b386c1074e2f2c3a7818516e60e5c1da986f1a12341c87f91c10ee62c0c5e98bab2d72435c29d96f6b0db06145b9989730da2f2a06ad12717be253406a8bd9030a2dcc1cb89451796226459e989794c2297c9f154eb8d3e1f6a06ac0d53105475e17494ea81ab22cc4a6818516e60e5cc4b89451796626c58194d7167a0ba41ba83af07660ed4bee91f515962f8406a91d6b13706145b98397129a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c3d8870c965b2cb44e98b7f0e7e1cac0c7851293a72dfc022812d09c204dc34387410cfe1cac681839b072e274c1b18323050260424e9c6870d1e1d0433f8b2513a6563a596c12d04aa1cfc2e785d10e562cb4096873f0e564a425bfc12d0ba233b490893c906be51c45bf88572aed2dfeaa0812d19da48449e49471062e07d41a884e10ba2340c1cb8b7f16de49745c155778e7e173c2e8872b165b2cb43305541825a33b490893c928e20c5c09b968d05fe13842e88b8516320ec4abb88572a8155de6298d11065a0f5c638819d02455506676812d24224f24a388137062e19fc348829906c22a948c9873f0e562cb2a68c44f0cc152fe39f9354a8e333b490893c90d2219fc1d3829aa79304b427081370e661a443a0867f2aaa555c14b918d241a0b7c0aa8c53069e31c41eb9263833a1552908cced025a0d8c33f86912b420a5c0968351314535066a08be299db1a4433f926309c21a442e7867f19da0e74b52829b03ea4844a66525da9a246d2908ca83154a066c2c8980499db0e84acb4b35981e31c4aad8c8c965b11542884a8f86ce1ec4a5f4a6d862e0a624e8d8730f2118ee63d83eb18f904b64e8863b2b4e567c3a0872b06424844022818f14da33b40968b5b166a03142c98b2c825b138431d89d12b4e34f409b959f242201142ea85d32a5e2a3c06080bb007204b4bab8826a42318ec4e88cad8d2219fc14b4be7834e3062565c24904552a3e39f86910e8219fc2ea85d3052e02ec0c493c893a3138409b89d10cb1290e05d829a8cb319641f38cf10e0233ca4e8c3a10e821ccc09b863b050a46341a383af05be4ae4347873f0ba248441eb987f1546274454789af13ee27a409d87c50ea24dfc1749779145a22bc5658a428f7709148aa46599a061c0468346578cfe1a4414a463b826e18ec32b8b552a8a2f9a32bcb53312d18ee399872b0c761ef4abb95448c7718ec09b86870cfe195c3858b5504fe497232bc0472b3e1ccc343867f0e56195c32c87af2a821c3404992a7257118ee09b84e10e661cac31d87b90e0a54a231dc7030dfe34f2270c4e10f7618eca3887330c361cac3de8451026e1ee438287410b9e55ec192834b1a0217446568bd6aaf71cacabbc7412a4f0e9c18f4cadaa4e0fac66885fd1959549e65785fd19cd095e10e8256a8e304dc399872b0c3613843dd87b90c761c14a3887bd2aee140ca9383eb192a176466755778e66186c270872b0f761ef431d8451026e1ee438286910b9e19fc2e9829717d648c6244841297d71cfc39585128c7751c43dd81370e661cac30d84e10f7a1e2cacf86870d1e173c33f85d30e164ae40ab8beb1a02464c31d80490826140c24b80fb05c2024a8c9c047049648c231dc6870cfe186c09b870b0dbe17442ea863b048a0b7c115463baa4e186caba863a9a0317442e9853308552fae399861b09c21cac3dd85650f792d4e3a0872b310118ee1209577029e2c5c0288b531942327c07885fd0c752d4e2ec81e71a32345c07895c2962f324c2ec8cb68f77186c09b8be70f762f8c5bf8b170b9e1eec09b84e115022facacf86870d1e1d0433f8b530f1a338413f958f24212d4e09b85cf0ba233ac680835704fe48441ce8b52962f173c3dd81370c36138495c8157162e464c1719236a3271a1c33f8451104e1c1a58bc2e1026d1eeeabd861b09c2464c5f1959f0f76209c58b47bb8ba261c4343868f0e8219fc13f98a5072e1eeac52c8271a0d55ee27091930e821cacabd988196aa09fc18f557baaf617445f184e10e82173c3959881063a32641cd8b52b10313848c985d130e204dc90884e10ba261c4acf9880aaf71384acf957b0ba261c4c40557b83ea2f8c27091930c3e1744c38813717060e5cabd9211ab3e1ccc3a082df05c20a148aa9211068d55ee0fa85d10e82173c395831d19c255ec5a95193a32604dac38ca8f0c3e2a728c9c61b17cf19fc343981089c3186c09b86870cfe2f9c38488270c3619fc09b868717ce0d8cad08be328e21c2cc3889432262464cc52804909c161c6348867f30e1464e33f86870d22274c95889b32ba6464c4fd58a58c3619fc09b868717ce1c243d9954d8e7e1cac28844e18b9e174c22584e1223551c62e78bce97cf62945f198ab17ce1744c5381370c3619fc343870701fe0944a38954d1a0d51c607f873f0b9e174c395827f1952176469180490896104c9169470aa9b04dc30d867f0d0e1c1c39f87410b9e1744395839307362d4c1b0977d01261144225935497cf04dc30d867f0d0e62ac38382510b9e17442ea8be72a9a34bc2fe8cc308b208aaaa6c5cf15062a0407f82510e661d0439c85d10e56111491b922d2a9a4afac55d8a5104d2dfe2e78a8315021a1c34787410cfe0e5cac78b7eb14f2a4430f8aa0b14b0b3c1a88be3026e1cfc33f872b06c6629cc52804900ea62a63d98510b14f1ccc3a085cf13a62a0c92a839b075e4a5e94b8944b14b0d8c1a886870d1e1d0433f958f314704dc16f82cf16822ddc9398b06b13753341c75533aba62c1a95cc7330e8217442ea8349124e502a92ec3630e561d0418f52118e661a443a0867f052e463416f82e106960f5cc4d8135039a4ae28c6c6910cfe0a5c16f82e122a9350692e8bbe9a27093c8c68455093529b62ea85d324211f663ec85da8f77563c5b745bf81ea024a09bd8770b7e) (q (ReplayFast.packedGroup 6 0x346442a81cf19ca052c8ff80531a2e00242e885d30856340428b95bf1a352156216843d086256b468d4217839e1d043959527039e3394abd88551906041c0e78ce50296085c08d886b111a2d4c64e85d10baa0f846858927278232da10bc8551906073c6728217029600fc399873f0e821ce42e7872b060e0c1464e8cfb008e2d4caa29295064a0a2c6678d21196e301407580512afa2144422960f2cae345c25292bc90ab073c672814b10aa03bc07480e3199e30146118b53008a062402a84a92b4a566c68f8c6530e206aca064855839e33940a5803f0ba217541f383e107d633ec6858ccf04fe06244938c9d180a32dc18381e710aa55ca10bc5cf0ba208b4120823d1a42333c38184530cbd073e691873f0e5614440a4803f1142333c07785d1042e451c690823f302255d4632965700e623640aa81cf10ce11443d98d010ad2345c28b93f9023155d60e7953990ce0d0a5cec23f2c1d228645081cf10ce2e746028045013e0a040c48c9d19f60c2c0a4811b020604148d5805718c92e760748b9d039e0524a0f4b9d81d20bfc0e78cb30166003ca9c920d173a1ecc6915471856e578a5cec2ff2aaa327410b8b9d1a4208ecc088d1b28e205344235539839e219c09f81189a3b03acabe48a19906073c449c8670145085e01f873f0e8217542e99575196e0144bab8d1d199e08c40a483e31a16085c14f82a3184601544508893008a03d404e80392a720372449c8a12aea32dc68e8ccf04620144449803f3005228668e8ccf2aea32dc01f8051039e5d5c118814907c6342c10b82a31846015414f88670baa174caf180a500fe00e40819694842f346410b88931141085e10b8d22af6b11e405c547b812e02ca68ecd1d18465ed46028097039e5d5ca3d57b5850a0a0464e9575196e073c8a297b4823b041c08e4d1d839e5d5c4338055300a32740a48d1d008a02748d58103050a33ecc2fc30b0235347601f9575196e073c8a29757300a3274117889300a232cc602958b19f6600c9b789d393a6063468e580580aa073c65980472aaa0a0417f8c05283e55f40a08c832b4a3192bdad58b19f55d5e0788d18aaeb224c68c824722aa55d407980e7199e0acc6114893885a224aabad757066231940a0832b1a16604401f91ff10ee55d2babc24722aa0a7c1958d0b06623194bab887710be5ed466782b3184606f406757b58656342c2e78237193a0c9418b83db19f5073e43981cf2eaf0cc41958c651a1655d60d49590a5bb09543da8b589127173c2e88d19087a55d468d87b52bf5085e2e785d10dbe1b8c69087b10cb5073e65b88930e661a1cbab832d039e206469182171a4208d496e821303ce3274ad09125104d4b7668587330d0e20641dc812ca32703c40f142178d0e348c34785cf0ba21ec48a3989f2bf5073e0a4832d1a16224c01f92dd039e3484b2b9813042e079c64e80472aaa0c5c9908cfb2326308c07280e13009464e02b85d12b4a320c1b8919316dd085ea5b82171846464e2fe84b31a2d073e8c9832d1a16055402b805111260954c2f8c9d03ce52dc1098c23053e0a840e780dd199e007404e960b180a10b4bda8840b0bf095402395a101262d642168d19108203b40799805980a0a0466752dd846208d466798051a41464e0aa80570b9e1744045985f045e08c411a8c9d199e34848c992dcb0bf037c045832d1a16014444985cf0ba22104b2b8d212bf656843da8c9d1a36079c21e94b71a3203e46115757996e0144439803f0e661d04632834f02820414ac8812730be333c11898711a3e5d5c0d38c22aeaf03bc42084a91a3212ccbab58718a2e17442e9851b0a42346cc238d16b0bf069c61180f7056e578c0cf8c82b027014411a8840b02301440278cb706623192c02c5cf0ba2348c3d8958883f30d74c2f81f8af6b03b40708d191846015489c547f819e51fc42e57578862345ab2bc42d28e210d4ad6cd011a2d565e2168a8f2ae955ee1f58cce99ef08cc1094ce382de46aa60fc0e301de307a521c6910cfe290a670cce319ee3382abbc61f01a9559e0cf81a1182d550639985cf0ba21cacbda87b8a66b047c0298435266954e60e68116a7ab4f542ac88e910ce046cad68c52a9a352fc69353d9a7b2110421f8d32a7b34f6469f44858b9e174c24254bf9a6e17f465d53bfa77e353aa38c43b0882346a9e4cd170bb2327a87dc67f0e5643ea9dfccc30bfa34ba9c4c47b22754a466a78d230bb232a292ec6910e82626a908c1cb071d2e762e785d108a6559a5c1c455151d2dfe12a8b58951f094c4a8412da24a04b24e9cc0508f23462270c35724e504de659936e825b04dc413812d09c2353a096c137025a09542e885cf0cc2115467694bf2aad04de4e98aa516fe04b409b86870cfe2e0c3d88a8f01f654e25c1c9d3025a0d8c5ad836706ca56845bf84e1026e1a1c39f85cf0cfe1cac9df8d03050a1c2c384965731512cb61ca8b84964b0e6c1cb8b2493a72dfc09681370d0e173c2e98b2d170633b44e98b9d082648441289812973b1cfc395844d173948460968b2d170633b44e9839316fe01141a881370e661a1c39f87410b9e174c39584132712604c0ac82cf01f648b491b9297075e4952676c5cf0ba20954a684b83965a2dfc09681370e7e173c2e9872b06ca0d9cb2b8b83050a274c22787b52712104a5c1c6870cfe) (ReplayFast.packedGroup 6 0x124a4481e318d6015cad2832d185206b46864005908232cc05a800f108d000e3c68015246612149ec8c97064605442e785d3000a11c4209808f19f6000c4b288450a82220c28b83711892559428c8c512b9630e40f181a31a150dc6191815112ca2e5c3c5884110ce047c17f955c800748cc00a848527b2325c002847119f6173c2e9841300fa1e341918c7d02a201242e8818b031e169492e8c7f1872310c693800314c627745238a4f07320dc430f93d506563112693c32302a21504ab283dd1a170cb46224c7f82a24c0c6908c7f18b20f741968c8099f7173c2e98015082601f424280490d0e1a3c3a0867f0ba203c407795751812334c68d818f0b4a563ca688cff16de0e5c5ea4005a466005424293d90f1a31f464b800499d75fc405a4965807e00f45fa432399720cc4aa7400582a2005424280490b9e33ac1918cfb099a237c471886924a615644b28005189200fc0518073190a0134aa795a518490016469960f000a106430f8a4699f7145c0a88015090a349c02985190a3a34d463481552b96321c9818c4a8647005424287410e5603c40778c0919a6123c140818f189632841918cff06162c9a675c1510aa2239c4678ceb01e203bcaba8d2719a6107468d94be99d71544476923b2b6a349a64bc01519f648ca63ec151002a48cc24285cf0ba2174c69b80f118fa110c8cf84130a2e11c491d4c7d82a20054919848518fa303c69b80f127b234b4029803d108a220c0f1819d1082219c3c6854118a6145ca93969502aa040c09e4c7d9a5a014c00a9233090a34dc078815127b2314c01f8cea8f1b0054919848527b2173c2e995ab192e1e3463e8d3f1a6e303c078848f18a6104c01f84431a5a014c675c5411082549c43389d30146323263ec0152466325c3c695ab090a4f642e785d31a1633ac6748c01188203c4247803f0826110c67380530a82210428e886718c2028c4e98c7c9a1748cc00a8c970f1a1ccc39587bd2b5612149ec942b1a1634cc6268c0b01e2062c4238107191150ae00a85cf0ba61cfc39593bd0826110c39987bd00a6342c6945303820e211a64bd303047e090411d8cc716a6325a981ccf1047a08e466d8b53194d1e36074803d0e661cac3de95ab002a48cc24293d90ba217543c68cf101aa314c1f0952906ae344408f892710d6606c660478d802a48cc24297fb19d603a401e87330e561ef4ad593d900921a1c3478cfb19ce014c06a8541188214749818c6128561e32bfdc7330e561ef4bfd8d0b18995fee399872b0f7a56ac00a9233090a4f6467d8d0b2ff634a267dc5cf0ba6110c67d57fb848203a401e80532c1e5feaa15c0572b4a12f2981c1072855091e34386910ba21754123822b229e0cac07f9302a94f0684a5349678a3a15424b2c04b0b9e259c30f862912ca01ca4b3c04b0b9e174453989670c6601ca91dc43d099a48ec2a857578d220a5ab87c3eb1801595e07780e917fd56b60d381ad18e20cb46884cb980a6014465c459f8b3e1c1c18f8d4eab5705440a78ceaab33519443f5155845a455493f558d914e0d72abdc1a12e1e56baabac0f12b31554ea538c4aaa6f00fc0208c3aaa4f34fcad58d2ca81b334c1f58ce8a8171c144164b4f98e210d4633478d991232343c68c7c969b1f944164b438ba22d0c5a795770c562d329fcc7b119d948ce39f872b0a1d16fe02a80490d1e173c33f85d3089a140c0ac84130b7e125a918d2331a9d2d3e2e88b4f1685451e0a0940c99c705b46714d2390a602ca690c1413001218644b886082d715ac290816a9a3f173c2e88d1882a710cc0a94d198e0649ba68bc5cf0ba6113c67dc5a30825339611d8846999f1cfc2e785d30e5661b42094cb78d461d3c8e24c9d9a9e48cc69c49e58a3a2792641c5cf0ba6112c91847d98e9e1a8c3ec447f88fe320c28c851b18cd320e694852118d5274e02b810d13a531963d7865a988f1a3c34384be9847111c6804015802a311a602c05700b615225afc0e90215228618f80d490ab1c14a42431f8b9e1744aa942f18d1e19fcc0642178286078a0e7c5d10ba60bc200ac015039e339411e8239199e2d4c64e4015842e34640e78ce502960054632810510aa3014450811b063e03cc95c8cce9143073c6728307060a32741458cfa90ab00546328105042e34640e78ce50296173c076831f02360bfc1838c9d064a502a18fc105009e34640e78ce5029600fc2e885d310ca21ac43891ff085a10c468b842b0a2e049a00ac2171a32073c672814b007e2154450886b01e20054611804d1082451418f8c9d060e563408d49d38baa174c0229884863f085c68c80f1007e21540e78ce502960054611804d108232cc450886b00ae1d042ea85d30e56011c5af82ff063e046c08181070072320c04f8c0513a64b225afc1cf16a6333c0268ce5029600fc2e783252a8a32dca9b8d20802b085c68c80f1114221ac42a8057039e33940a5803f0b9e347c6678015193a011cad28c83020e046c17f8305064a551467d8cb71a420a2cc098c051966347200ac8a110d6085c68c80f110aa073c672814b007e0c1c08d8009002a2d7a68fc1cf19ca2d4c64e95c919060704c4c966a9143085cbab88a09a37091415991549143085c68c8855039e33940a5803f0e661cac8ff80531a2e228422384491a3634843de8d0b8f1a0352450c03f042e))) (q (ReplayFast.packedGroup 6 0xc2e88595233e157428180d500da333c343867f18a65db418f4595802a000c2818ccf08e2313c6248659189601b461f80ef0862222c26a88dd11fe16543ea867f0d0e0fac1f18c41188a31549fc87b30e162094404956a911701b40018c3f0b9e174436f86e318aa3194629465980da000c61f865918a64b74431c3eb1881196600a800300da30fc22680490d0e1a442e88863188205641238659187a03e42fe82c7182a0a8c57f486380da0fac61f4659886a01b400a8003187e08fc6418bf50a06014c0778ccf08e2012432c8c1500aa44ec0c981432b4a30da32cc015000611340ac8049229e30f42fe8bf50a0601b461f8ccf08e21a1c34885d1018e4b2415182c710a2268444a8093042a09340f38c3a80db00540018503199e1134024868f0cfe01b424b80ff1a3e1964629888b1892218c1208235188258cc61e488b80da0054001865917ea19fc2818ccf0d1e125c23884a5111630544f2c1a72c71218e32c80150006218c620814f00da2fd4074803d089a19fc2818ccf0d1e125c68f8c5301fe11c4b07885107c24b24b258c45182a51c461c486380da0054001865917ea03a401e844d0cfe140c667868f092e347c62980ff08e20124c0b922d182a015c025805b259230dc62488510286518a32cc0150006113433f8503199e1a3c03684971a3e1d042e8872b0cb203a40718c0f17e6129468d9817180e2ff45a98321180217f45fd8307167119660a480150006113433f8503199e1a3c03684971a3e03fc024886310a221a408f834305fe2d5432c952f18e2015c9164659802a000c431885110d20d0c44581490232040c659888103c619fc2818ccf0d1e01b424b80490d0e17542e984d914b60c7c0c9803901aa02942ae85670986572c32c8c1691170054001844d0cfe140c667868f00da125c68f85d1233e340426c855d114231c2431c67f002a000c2818ccf0d1e01b424b85d113ca222c4318c07166b467c26c855d1141218e4f2888b10c6052400a8003089a19fc2818ccf0d1e01b424b8d1f08e201243c692c9016a0254003800f108e2cd4b248b4700ae34048d5810d19092d1e5a784a5182d2cd60018b35184a54ec6154b35894a12a469549e5802a000c226867f0a06333c347806d092e347c2388049181e1e349648c8d185a015425495a5124f3524b248c709117014c0a4803f0cfe00540018503199e1a3c036849701fe11c42268049086a218c6908841108e219c007811f016a0bfc5fb8b5500ae2fec91696611801218e33f80150006140c667868f00da125c07f844d0092090411a8863180258cc5fe4863802a000c2818ccf08e24dba3c6c0e901464eacb25465981c6052401f80150006113433f8503199e1a3c03684971a3e11c42e885d5034e06b45fb8b4f18e2318c96489271966604c62e406d80da062407d8281002a320c001844d00921cfc3a0865901e255d46258ca1190e015404e8d1b302e028c8d58cbb19d221b408b830702ae024c129944f1a6d19660368189002a320c0018503199e11c432c8c4b18721e3460a81a110c606849f2478d8502005400186591876320c625806d031254dc2818ccf08e21134024873f0e82015404e8d1b302e46ac61e8c41022e0144117814f1a02312421896ca8cb303ec00a80030092196402a809d302e46ac08195b3033a626406e465980da062407d8281002a320c001844d00921964916878d1116259462c80150006113464186870d1e340425e4965820e0684ad9488b82920054001844d184230646138c1b182e08e46808c2500a610c4981478d8242222a32cc14900ae016c32c878d11170414ad9956717cd1e3600a80030a06333c2388c67182e316421894a680db03ec00a8c830006113402486870d1e01b4c0b888b24591966aba8c2718d2069cb214485886247fa1b8c43523fd01b600a800300da05242e782812b36047c4348c83089a174424283710c361964937448599d20f9c67f4371968e00540018503199e11c421f949c80db005400180fb089a0124621806d00ae48b4abc406d988630dcabc8143002a000c6418c4b0a0603ec6678471089a0124c0b922d182a016c0d38c490862554a001d233002a345c2e885d50f1a000c116806d1a7e0dc411f823519aa32f41408b35045501b6001878d002a48cc24293d90b9e174c4b2823f047601b424784130886302c195833113ca555414083172b5233324f2cc3b1936316c64f810503522792605d569050249fa036c00312ca08d43c6806d0006259411d878d045a08fc53680690662302a536c6910cfe32545369554981717442ea822b053e0cac68d8b3518762fec64d8c5b183606a4c0e91212b212cd613f95a12d1a2282036cb3500da01a461e956917fa49fc62e955505fe507caad888118f2078c0d381a9183a313465a4b35866255a4198927f04fe32c41ee832d19692596001806d00d21e34348867f18a62594aaa82ff062e340c6058c0f0532507c44081e307ba34441968c71166a069c6168c4d81ee51c2605cc530f1a000c4b29555062e340c14083e919b52596036806924fe0cac1988d1118e206a4b1243719a7e08ec651400380063134ac3878d192e0c8c00a9233090a34cc07893d9260632241b8818b18150dc60018015246612149ec9587189a34cc078878d192e0c8c9818c89007e34fc694960f1106) (q (ReplayFast.packedGroup 6 0x20fa036c27305065742034d4b528225722033c3bb07662baa00dc3071d69000603580e901c601b40008c0917e6135468d8c0f17fa129460385fd00362fdc00184a5180e0fc42548bf5181a06ac290948d1255006e074800100da302426a8c0f01c62fcc68d8bfd094a301c2fe806700aa569400d40678006173c2e8804714e217645fd401b81d200045fc806d01c62fcc68d8bfd1812135460784a5180e17f402a80df0006173c2e8819104fe2fec2ec801b14e216fc8d58c03034604d4568401b800203a403680e317e6346c5fe8bfb03ce000c60484d5181e2fd408384a5180e0fc402f8043012a006c46c95e4800301b407880012aea0a1468d8cff1976019c1408ca12b16312a033c0f1000201b41408ca12aea0154022809d2356040c1428067111a21ac67f985f1895000600180e3000204bc61283f100da1354616828118361764022806b01be01a402b812d08a2055c0498405048a230c60e88cf2bc904b600183fd2a9901a60718c25000601b426a8c2d0bb21ccc39f85cf182e01a42288c290a9214745d2406981c6305c00183f100da135461685d900d601a4614851d27be105a034c0e3000601b403480df025a3074af285fd11ae225c9eb412d80b204b2097c06d01c6000406f81cf088a128c09795250e0a30c2097c05b00060ff439f872b025e3404285412f808a1ccc39f8547025b48b495c400180021cac0c5811b80060ff439f851280030154022809d2356040c0368d1b09aa0a0402f806700d2000c02184a5025a34b46608ca707e2079c629812f02362194435882f111a0002097cc530502329c18582851a0504b6036828109aa027402a80452356040c18f84a9094a059c06f812d034a04ba096cd1b00061ccc34386910e82174463c8c7718b23214af281e70b7e17f446b8819072232045b78897025a0efc10a412f80da0a0426a809d00aa01148d58103063e12a425281670e821cac399873f280a346c03480df00060ff434385950b7e2064265812d01ba0a7c0978b17279257942fe84c0825f12942548055008a02748d587330e7e173c56085ab1576150c09782db122116fe0e682b701b9165639f8741022d132e04e8055008a46ac254813503b1059e3a0872b0e661cfca02806d1a36017c06f800300861a442e785d1197e32946458c6d1a5635240f384cb07e217642fe95e515a22f0446881cd10620e440b38b7889ab114c68f44cb833a068c06e82b71a1d0c7e04e8055008a46ac39f87410242045a036c0ef01e21cfc3a08c1f2cae334c02a809d008a46ac0368121063e536466b431f8b22030e00183fd17d501b600183fd0e7e1cac62f851300aa011404e91ab00060ff4348867f031e569c14a8155049a555448893f2802b08fc120823b14da331a001c31f029200fc03680150006140c66784710186320cb2b84cb0b7e13544408883053a2ffc5ce8c0689ab005400185030186320c0369657063e333c238859510ce0a741a18bff09aa2fdc1f1832d1805165618f8149002a000c0618c8300da595c2df84cb0c3600fc22680490b9e17442ca8159048e55a41918841086a34bc3d980d50c62189c5e345bf8996030c00a80030a06333c2e88b348b2b0c7c0a480150006140c0618c8300da595c0f1819d099600fc66784710ba213542ca878d0aba18ec8cf95dd2a9e16fc12083eb108210d466845bf863e01b46638ce718c208fc21a94888b2b005406180030996140c66784d911411356036970f17fd132e00180c300da173c2e884cb09aa34f437f8c6489ab132c03695288997005400185030186320c0369657063e05246678471089a1ccc39f815925ba303c66d88dd082a0a7444081e307c656b46a78d11185a1ecc19684a90a9a15a214eccb310ce33aa061c06d002a000c2818ccf0d1e19fc24b84cb053a030c26a8d3719b6196411e8cf089ab030c036859509aa090411f8cc68b2b030c21f859489ab1a1c33f806d053a1c2c525831f002a000c26580c30cfe140c667868f092e0524036847110c64c0c69084d511fe18ea061c67f053a132c00a80030a06333c3478497111616fc061865991ba014c21886588b7f01b400180150d0e1a442e885d5045a55a42df96f50455196618f81492606348464689d318e1030e44586590862014c00181590cfe01b414e84cb002a140c667868f092e0c7c0a48471089a0124061914f18164c0c69084d518f623fe4e98c5e8cb31964343867f00da0a7438584cb1142237618f801500061134696953b1a02249a26ac03f087e1b8c26a88df10d257c2445c6590d0e19fc036829d0e16228469b4863802a000c28184cb0cfe333c3478497063e05249818d21190e274c634465980061ecc69c85d1002a000c2ae919f0cfe140c3d981590d0e01b414e870b199e1a3c24b844d009248c45e880c3229e4efa14ec003002a0a743da8cec853b0054001844d0b9e174414e865b0f5e54fa14ec06d002a000c22686870b9e19fc2e886df0e1a1ebc330807b05391656036940c899701b407880ef19a50a7603680150006140c6678471053a237c265940c853b19fc00a80030a06333c3478497063e0524024868710d2165414e84bc8b2b21a433f80150006140c667868f092e0c7c0a480490d0e54ec25f829d813a0a748d5431f80da005400185d1187e16548cf855d063e33b4431431f802a) (ReplayFast.packedGroup 6 0x250c3b5877321c2274c4d089fc93cf0114024928293931b2cb0e49a39362011c0248a0d1392443c35d8a750d46268c4f3876b0ee60354adb8a249347008c1dc89a293cf1d4401189a30d925a64b4d89eb072609948b749d784b622624e9c04500924a0c50849c591fe271249ec6a91279274687080232532470436497770ee6274412d83970ff127464f3921b13ad26c61d38272934b1abc48a49a193421dc4bbb49a1a43629424b4c3bf26fd24f602380492fe524ee1cd969a91bb0e84b72463b808e5b9418d82cf06a24a5a2dbc4c52fc9145636086e6896b1aac25a42ad8fca20a2107c047009218ea011c2ad14ca008c024820f2b6e1d6446e869f0a2a4a042db83931f4609848b786b5163d16de3ed8751137d008e1078759009256dc00f86a30a2a4c944a285910a1a144c3a184ed1252008c042842b072616dc3f8807f008a011c130928b2a1e5b9c8b784e30cfa6082494c77d28ba435c11487b506964ffc1e794aa8a2b020c040807f010a017c2db894b12862424870921312521454360985d075e098490b4515841e365c041808100fe021402f85b7144a1dcc3fd83af076a14544f549298b6e288494598331509237602380492662237246bc04f1a4117d650e85ab1465168635485f48997116c2c992ec841f132c501820f1252186c2d080d50c3e24ec0408049010a143446b8569270e28ea49dc0d50b4224a430f861b041e51742cd8a3a925316842eb84cb0b6e1fc403f8083010a4a2c33284e31056165602280491b9242b423b90c4841f020404285a101aa25a42b4854f0e9616dc3b589a10f1e24f449a891321c2083c8ed8a50841f16dc90991c1125224ec2d485af075e1054107859512f5268630d861f270e29424b4c74b0b6e020403f804901060214286859112d24b149fa8943143a43848ed8a5100be484a4b4c5b7009214342c8845b0ed629943af851109ca1d0c2758a1d0b564bb4985856d0d8a24d441d8a5112b61fec1d796b28a2b09ac9d282f523b608a43c396930a291686023804914921d8c99844cb8b6e1fc42d0882709960354023910f149218ac9458a5889974a2c06a80470106021488786651f963b542d085b70ed6132c5498a750d4625a44e487670b46249a265c0470b42443c2db808100fe01240418085134229f42d1850d0a9e15a426593c293430f642db49698e920c2c18389d0924f02040248085124d16860408049010a1d7c2d089278a1a535428948ff808e01243b186a90bf1166627680490ebe166246bc0810092021428691150ad116de2db8a6a9183117c24c45b78b6e235c460974112f523060408049010a1c9c46048dda51629d22ccc5990a25235e3bb97410b6e25ea468c04924e1230e34f87de91831cd43c085690a2120be35392d28b6f16dc41789310b4a4a2c41645b78b6e5b8a431c7430a2516de024850d105e218c04080850ad2067400f801d0b6e061cb9148638102012404288630a1a23049b685c10ad12306024888b8e4e1cd42894863879a0bd49b4482f810206743bb882f11820f3400f80492b6e04f43ac88630a1a144c3d987430691218e9cf882f93be24c440d881f105e4a041d98a3314ca29644df976302c620fe34f875105d24bf2417c0490eb249c240cc23b0cb310eca44456f82c64b8c2b7463b8eae4cc2313c6bb052d180e0a78ea68b2b036cb349692842b025c070885b3039017e02f8093042a132c06d80230b521654114842b07be12ec22f928b09c516561e782612d25132e10a80db079e16a409d81dc89834b843ca44b590426062257c7890ece0bb4b804215842a0c7e2d492cc855b0eb415642bd87820ba41cc97ce842b017c0498215146509ce3b382ed2ef9085602f8093042a09ca156c2610d7245ba139c5a92dc629aa10ac5af12f5017e2d496e300be29ba0f7c05900ae1d0c39a834e825f016402a806d8d2e1a2c166405f80b6016402a80570b521b7489984692cd20b341e7972500be16c42d78a1a80bf25d42d589768097017c6c1804b00a23c1c7a986bb0d5e1ad40ec8f6703de11140368f59025e283a0f7c04b0d6a1aec0268df31ea65fa47a681ef094a3d620f7cf5300a23c1c02586af0d6a07647b386bb00be360c0978477141d017e025804d1be601447838f53094a3d6435d828f0d5e1ad477e81d91ece04bc02f8a7683b30924224860b0cbd01b622284431eb211dc7a6405f8bb23d3402ec4432fd1012e0268df3009603dc78c80511e0e017419583eb1e5101760268df3009603dc78c83e31e85012e0268df300a23c1c7a9804b18de31b410a84a5096a12bc7ac80a903de182c2148f67025e09cc02e89a512d2289c99f8773055a27b41e3817f03b101760288f071ea631bc0268df318da57440f7860b096a12943858f53009a37cc6378c6d1cd201b413b82751dfa360c79c805d001a002c004800700be0c2c030942084e73d4c0268df318de01447838215094a3d640f7860b1ece04bc63684b50152574453d84af13622a6438582731e86454c1d889f884e70144783832b1e5209d41f38f38825f04bc3718f1883df3d4c0288f07042a31bc0268df318da57440f784b5015212947ac8053045609141248a7b1e321c2c7b386e3150e180c54c4215809a37cc0288f071ea631bc63682bd2ba1059e0bf82fd2d7d04be36f80511e0e01346f982b3048a)))) (q (q (ReplayFast.packedGroup 6 0x1e4e0a8814f0f25258e22784110cc12586176938285e347e491584d90d5a117c36785d30ba21ccc001966307fa12e425e92832a1a0bc4ac082b724f24f3a49ec01d23f248ac12984d90d9e117c94984b9290603dc224914b0e561cfc39989510ac64a9c2a3492786721d1248bc1e700d1245625b84b10d310c863b3832091ff038c0d2946510c923760aa95bb284922f617688bc91a30074b2048bd8f124b3a456c435015d217e071896490ab038cabd482190be23540658013082d1e561f8842f080918ce21b804301e2053c4204631835e078a2d0c357023d166607480f11b8115ce275877b24990c3604580890cc50bae1a2937906910b163cd87a7022909ce3ac850e84d7114442a422181d2592a107d127105107de8938b1882630facc0a40bf8d76099c05f8296815f01049d7408584da03640574083916645fc41d894f0ae619ac3ef4081878a1b4413582c480ff4774898913c80eb0074049922d04a61ee2024c01d01fe44e491687b8808f007402b9260808b010c23b843725d500ee0d38d56803b26c400e4023b096517a010ce5521420a9c7f8401f86565bba00ec01f0262007454b8023137e01fc04182e50262008c4d782731546517c4a191312ba623744fb401f808a007c16989a2803f083c36c89bf00460084041839b00761ddc022869f28be252c4a78909107a011c1f6835114f62664b4c941513be186c175801f2d9e08aa023c03b0eee0ebcb9f802313320edc4bd4045803a296201dc9bf004601fc041801d05ca09cc040836d01aa0d5c4168ffe803f020400f8048803b26fc13981310046020403f8083010a01d400e89af15460e6c022861b007648dc4a289430d5e44c4ae9891513ed01160988a9d008a2a0449e859900750116139813115460e6c1ab8751004626bc4a2894912861abc48191310f22574c3b789f7145a011413882cf13160edc94b4045808a011c45640498792540c17a8221069100ee02380490b41007602380490076168403a808301020db4107801d007607dc01080230456269c53c86a305d627c41d8969885d71e0c1e4926883ef008c4d3839b0d9a174449e877f0c2229e44a289432262574c4f886af22a612b4a81403b80ea008c041808106da083c00e89a70736011402388ff14f225144a186af2262574c4f8826511561c0414b401d87361d44041808506ae20842eb86a3128a252c4a49249114a240c00e861b0cc21e448da85db0f2a1c7c3b781f708720c3c1758701029a00ec18680450076366c07789630a810c36074985b000e002405993ab2d290bae022803b1b5e4c54a44985b1e5a014c4b0853f20a100761ab8821073625144a48903114a1d44011807f008a00ec00e8047009229ec06e82eb1f5a36b48258ea91c521e540fb804d0872616a175c357008a00ec02486330c620bac7518da91c460524074804d012e4962175c6310c660d5c02385d9061a39e47028d5905d60524a294821810201fc041808511fe49022ccc083010a23fc330420f84e6299203ac273041e207c357807484e7008c03f808311a20b9435582730b321d7c3f4459984e6083c011807f008a011c041881d05ca0a4a139c5a504e60e94107877710361d542cc83d3102619f42d287e68b33007c00e8599030e1694b9142738ebe249a00dc01b207e0c2c754420f94d604c6011807f010609cc17288d1041e09cc011807f008e020c09882e510423ea2098c13104e62a4c169898e841f04c41398a93131e0b4c410813104e62a4c4c7802300fe011c0248083122e0b941dc8e9d25022734185830707da083c45e8a7d12121a74c3a8514922f208448b81311536020404196e5133a27cc1ce89cd06da0d5c7ff491784e6008c03f808305c9208613987f110511386174940684e7263c09889a11042449c54d96e50d5e0b3c8b7827304ca273427089f29043268409888212dca1abc03a916f0e021c1448b826513e5245e41081312512263c12d83bf0d9204c417483952ba6501c45887690ee2227448b8a8a90431aac3aa88209343263c0988393075a268454d89a52502273417494070ee61dc4514921b15152696098927a93431abc1c9898f02620114023876b133a27cc132839d052e27341dc9777059e0d5c871499d8ed60e4c4c78131280e0ba41d389cc93270c1c74e482190421fa24c7c0230262449c4d548d1875a5b9200dc303003518ee1cc85948beb0e5c2cac3bf13ad04c60988a030b461652098c63b0d821fc402485f502621d64adb8a1d0996234451945f5804626642ca85910c761dac3a498272f79165631d86df0faa1fc4040807f010602144c7847109c617d441189270ec619942ca899301a917d64c780490c761d64adb851309da17d44ce9833143926768cd8a32931f263c50149938c5649024c7c049008a226622f94468c77296402389a10ece4a344d0804926661abc4c986a70046269431d898f13c61b241dc874f2d361dac94089f08c77264c353802325320e9c0249333004645bc31d8259113226724d2c39304e526864c986a71342268c4dc93db0d5e26941c9916f04ca0e6c4da49a59372268c36489a113261a9c3ed969b12861dac4d289d113e126e63a787511389268e011899893430ed43578023077224544c74993804626c44d189e7132626e41dc88ff140e1a8c3a8802313261b241cd89452d36) (q (ReplayFast.packedGroup 6 0x1b14a7940a794a61c5c05385a92dc61e0c3e78bd515fe47ec5e886d914f6540c5638b6f0b5a5a445d38c071671294e38b80a70b522f54c1c80d48e2f029c2d48a7b181216b438b87831816293cb718ba714a62bfc5e880d50db25754a8183af16de0e5c15485911341302eb0080d48e2f29ec60480a70b525b8c60586cd2a062bfc5b7816330aa1c5c35385912e8e2e32605c5a90f0646e43ea878b1059302656380a78b52303405385ad0da6540cba18ab1014e139ca4583af262a1b4cba196e30f062aa46058ac9103e03543b78c090b22164c55b8c1da526560cba74c098e920e5c1d789b10fba43d4556894905ce240c6048c1b874e456a60cc0e92b65305622d866f0b2653fa053d48b075e1b4ca8197430ba25b8c3c180a715722bc45b18c0b02c62ea438b85910b265d1c5c34c0d8b5230342d68c14982f13ac5514c158ba25b8c0538c0fa24e2eb2606c5a90da65d0c8938acc9817096c1cb86c305a61a7c9a888b112965fac38c94ea98130d4487793e8980f0eac87d88bc980704ec5ffc78930451c5e1cb970322fe020c4a787170fb9216eb14809710b52fde13380bb02de4aa25f9d15914592fae25c845329792f9e22984e2814f1e1c36a971b237e10a49c3822704922f9c551873b14a211ac98c84c308a603e405380930152524c95086b32c552a8e9c391bf0492089c21487870daa5c6c55185432fae04e40ab8a2d1222130a5f3c13b22f629442a6483580a220d44f3439d873a0bbc3b242a984b61a7c36182d30fbe252c4a1894f113a2424898883d05560aa4b9b89212e0627141f680e7046a4d3a3e4c7c92ffd277606296e7262526f64de839913b92f06327870697771b141804b9d8c9e26a25bcc397076a465c4aa910310721f7438c90dc969f00f402080431f860a046dd4b47afb259c22f0c6a3128a49ac02080430e9e1782123d58b0616223443589ec803b00741234b35803a338a488c01d12212c6600e94cc962f007492e4aeb803a2eea560c01d223d2aee00e920295470074c3345f1803a17c254ec01d23752a6e00e93e295330074bf14183803a060a54bc01d2a0d2a4e00e96fa95170074b574a87803a5e82542c01d2e0913ee00e84fa95030074af04a7d803a4a3a53cc01d2459103600e840c94ef00748b64a75803a44e2538c01d2a4515de00e857694db0074a1d4a6b803a4c7a532c01d2639298600e91b294b700749d94a59803a4f2a528c01d2575292e00e92bc9493007488d4a3b803a436a519c01d223128b600e91c8945300748d84a27803a473a512c01d2355288600e9096943b00748a74039803a00e2049c01d0125286e3e797809423007439e82fd05f60994bf14a0f85965762506c01d310d281e8c494ea94071b6c369822a93fb0074228921c93f306b493e4061807e0182242c05309090a76074829c842f03a410b415380a6054a1bec77306f927de020957290931d3c42448ad80a622b24f9c7d3241d27c62ea951093db0504a5449eb885e5992042c46b010916fe07b85be93cf08bcaac49e381c656ba4efc08b285913d627a97ba8a7716ec29d49d781c2607227bc2f909ed274e3b3973893a31d9c99649cd8ece538218ec7670639012e027804a938b0ef4b8b4941877a2502424c7c5109126fe1f596d293731d9c89b49b58e9653b24d8c7512d1126be3a594ca9357051c9fd40ad8d1e02b24d3c0432bfd269602c959c93471cb4a734965abda4944318404588ee231c42880b5000e004c022448581e21212110c477044125864b0909f035a394a4b0c1b1035e38ea4a3c3e1208124fe41c910305d2531c33683748fdf0074b52839d0ece05e48958203239d1d7635a87630822443c1028513017b007420880bc8e8f1dccb4346b1869e0d1c08896b48747015402d84bb0746172423484bd0d9e297453783a300b6015425d85c912fe11a425e86d50d7a1a34b38807900ee01ec03e8747143e266c52a893f12b22554924890910721ac4534869f0fb60e4c3ae92410c3a177428a81f522f11d7634f87ef13c25e34a6e89c28d63287c49f895924921dcc4a38a4d0d621d744e1839309c225924a3ccc907fa13b43af85128fdf05f44a3474794de0e8c02d80550976172423484bd0d0e1a34b38899913361d1c53487490ea229844b089c28e8f1c6438987470fde0e4ca038965afde27824a9c755233924e63aa87ee8fff4be47b247eb9eca06cc7274491834237c21d1c491222a29bc02a805b133212ec2d4897f146a28141d18a5d0d9e12f43f5859314d21f341c983a511ea27823f5c7eb14aa1a5c22d897f0ffe266c1e1893912aa46dc88184eb21da15c44b289e102ba4b644e180d512fe01e402a807b06da0d5c71247ff8d2e0b7c95843a3a22a28d402a805b133212ec2d486df0d820e8c36e9671025e0ebc3f58a550ee21ffc4a984eb14d22594415968a8fd71e14b8d43a3a22a28d402c899b074646fc52a43a387861a8422d85cd127225644a987eb14d20e8c4f0449180b6015422f84bd0daa266424883fd2ce2482c53784bb0b5225fc52e899b14aa0f0c49c8959249201e403b807b00fa13ac8d689652482534c06a49a189d61574139499d80b6015c3bd855d2345266633e86830979261e4c384b51309263e0a0946e93171c9c396854892f70ee41dd896c8d631ac4a2b496580b6015c2ae877b0a91) (ReplayFast.packedGroup 6 0xfa475b4d2383364d2c286874309de112c244876508250dc60298370800f110408f8c7710d6001c6914d498876235a69fc6df139a20a269bc0f9192d34d631681fe9a671d0c60d4d2b823620b441487770f7a159c4d087cf2c4d34a62c381869a4f201cb1d4d1f81f20372688c0fd09c5343e1f4903e8c67219c3194d0daa4a54b422885109a170f9c79d4607905a20ac30392269a07016c0cd81950e861d9c0c5809f0a260fcc53e4d018b4a20b267fc2ed183533ee356980e99e31ad43ab912299db312c5a04cebac9e15a2674c92b276a0d0a673c4470a66338e0ab85688aa710dc2a94cdb8f9e1f442e44cd79012209a66ad24f2c51293e2fe8a4e99a7334c66a823f04623f5a66accd31f9a08d47fe4cd38466090411e8fd099a33f641188ffe999f1a642c1936a999b11143084cc7a6a600e2660cffb20a61b8c82e44c18e920e6c1ab84c128b132fe22d96e8997b3b840d38dfa9977068c0d0819f1bd509b6151826c924f14a44934cb58342067c0d28df2994f610c0594ca58296211a651c1b30aa932866508ca31b8a11d46dd4ca388ee11e48544ca1a14e370423d90c0993f08e411e8fa899371b642e094f4992f112c2714c9587f600e2646c16323ba44c49a390e48be3207c2f84c8b8ece17443c394de99130984641c5cf0d6a1a62488c05512213206225948498ff1a2434984bc98fb1a3c34384bc98f709d414395d0826b00b409a80dc98ef00fcab84c7181f201540ac88d0856b07a415a8059089e17acbe98a2907e931be08696b4842f03c40d58479042e21fc44088711966504cafc4c6d820a57e2635c7c524291d1e17483950ea21d1a292c14302a21492634cdf9034e3b6a633c19f034e37f2632caf10b562bda631c43d0ab1318607b809298bf24345678baf0b5a2efa62ec0e901e235c262dc05700b20d1262cc61d1719314e02c824901253146341867d00aa016c2614c4fab6e01742b94c4b966216ac597490d921a5dc455f490d8b5e5e6a2ffc90d0bfd31267bf8f950dc63e72622c043008200f46c84c439dd2069c6ff4c3f9d720c1c822493d857e128434c42f1927a0bc4be54c3b8ed660ea61cc46d08de00e261bc76706c61ee2616c3f91c1130ae7b4832d20bd2e9e12d83bf06f125a636e912c86eb0ba41ca837490930d8cc03439f87fa000a0c1c5bd03050e2e1cf934a82ff0bf40bf838a881310242b285108feb250cbca47f3811e4cf22c7c24f04aa0c82134c5a504d2163c5f146458e9e4ad22c7c5910b4a168c27285010b362f14134858f0fe621245d38a6f172a2ddc5e786a7072e1d3c32287f71292250c2d69131159e25a45a08743074e1fd4c054ba7972a2ddc35383970c8a25244a1913100fe2b3c4b49333168125a6537875105d2574cb788b0704522f5a424c59b04d22efa3fac20317ee289a3f9c58f04d2168c2d2859b0b222f8c5378b95177e1a9c53591d3159e616441d894d0c8a0e6c3f78b408c8b1f7c5f1458f89d609a45d743df87be0f3c34b8a2d04465a4a134c64512d209a42cd85a509fa1404275873509ca1cb42d180d5178a1fcc2c7926710521edc30d86410fea21245988b39185a2c9a424c5910ea20e6c3ee90f112922ee45db96f100460ba457b939f16d11fd62c88b2f17522e9c36080230ee22de461b47f38b22172c351874f264a252c4a191dd226230ac50f8b8717422cbc22d8c150ada05742d78ab910921dc43fa87f3174e2464114825915e246bc9bf8b6290931644992894321c22124bbb82e9186f2bc49cf8b6298571644992894321c21d3c3b988492eee43c457b8b31273e0ba45b4458f966e2e945da8b8b27e2163a322c96904d213f428084eb0e8616942c880d518561d6c1b193770c36601c41489b924ce19145b68bc70d8a2de2616c6c5099530ae3b88773174e1d6c9bb864510512996b8d8a8892d316942d1859b09d613941348968873f0e7c5324c29874e4b2a4b4c59101aa2eb45de8b93184e116c5dd883b12b64bb490986c10d922f545ed8d97160909a62cd85a504d2168c272874309d62eb4613859112d225548db8bba984f16ac5de4bbb977a4a745c949698ed616445348bbd0b560c045dd87fb0d922f541d78b0526d22dd49c08229159909a62cd84eb12d22e843b587430b46166c2c88c272eee2bdc1349369075e0f2cbb387fa984f1d244aa8839258a2e22134c7490ed6168c2cd859116d228d45c486a7076a1fec8e385b1176e2afc114c22904d125a63a4876b0b3616945e284eb0e8613942d18591264e4fd461385af15722e1c59792c5182a25244a1815d21c244c44b48b632d7e5ddc578496992061d243b5896905d20e648eb8af126f60ebc6144c278e86309c60d4c29ad662e9a613c7490b22168c9fa84eb0ed613945c392c5128643844a489030d4e4c9c1a887910c3616bc55c87490ed65aa4bbb860f15e20ed41cb91c528ba2e9a610d7df0a1d307e79e81231d6d30361da9197220a4ea2605c55d01a9302613190de980f1e243c3919e80c309441268292801b00340058009000e0184a104967828e10cc4b34bd1871e52943a082fd153124fe1cc893e96cb13cc2da8aa28033002c00c963695cf1ad4b3c426d846251fa134c6d527ba109c06d83cf059a09b41348a93007204d49ce47cd877e4ec2355c6ab0f991c8e391837694a72b9c8ed8b648e2f))) (q (ReplayFast.packedGroup 6 0x3a7481b814901e222b285dc3a7033603040628195042626a400382ff0dbe44848919129050242ec896c3a7000e44ae80883e71ffd44a63b3980b06361d0c0ac911f8a26308488f512385fe081c87890bb0635448606080c5074e449c3b3882d1cea15942b3915b06361d0c1038513223f5944049511b905220b43bb973ea23340d428d8f1c836f06dc8628435216106de21f8431217105ae0db816aa1f70d0c08f814d1e2934ae73a8d2aa1eb0bb47e650f18496094418d4cd599aa21926d1c0e901e2368a877ca2d2265358607480f101c63582871d0e31d1930de3be8c368bcb114436f8e9d1c3a369c78e89ed034e21ac67588530bca1fca876c43f11ad35fe0d681a71e8235fcae68f3e9c33069c0d58e18a1cb57645759710a1c70f847484ce5820a10fc67250df9c92069c7ae50dd829e050c72e507d9c3a40d40d7907ca1b7067cb2150bba12e3a7477495f3065a25846dd50b380aa03d404950a9996a31a284bc0e301e2385a840c6212f2d3f367e6915aa0fb052408f916b20f922b608f88ad10d541f60f18d5b81d2038c6ad5053997631a2109c213074e414c0cd505d9d3a3c746d38ca7012e3872829c3a70ece031406090530f6a11542b3935d0636456c12787430126144c01594e4a0a74d2c286874309de57bcc0545e588e24b22109c6df074e084c2f294550ddb0bb43b246eb8dda199c3754f3b9ffe0f8480c4ee99c3a3a7478e80e3034e36ea680ce1d10bf3a7442f8f7e8bcb1d9c8ad831b0e863cea003ccff06c6001c67f86df20a61794a2a84ff26651796829905d0a02001c36f85e52666196a2f2d05319fe340400386df074e09a491086d30e6a1d0cc058ee920fa1794c29832b0c3141f639f873b01425e3a82ec0070dbe0e9c109505385da417467f8d01000e41f42819052a0fb1b7c003905d19fe51542eb94671a021d9c17f85132866322c62b8cab029208dca22811ea0bb001c36f935528663d7e1768f5ea0a7056422a85690dbe5154a3387672a021a042fc831707d23422828cc530695230646084e2a08b1a043498496a07f25143a793ec9fe33aac7968daf1dc238aa7ecce5d034e374a7a8c2cf1ea13f5e36b971a9f873e540cf8f5c9ea30fa495b4f3ba866144a774d4e90406289a72bc3eb20ad34061d3800719fe1b7c72b86df000e340467f4e57a8aa5ff473a4d018f6234041094dcdac76289a69acdcd034e395a109d34b0a1a1d0ca19980a83cb0794109439f8dbe33fc8938dfa84871d9c9aa839f0e89047602d84430125001e1218fc3059e001c62480ef19fe0bfc79d86e3047e3b3408e886b111a3ba418b8fc91ea23d7469a88d69ea30f8c196909a9dd3090c7e1800719fe3ba479dc2cf189203bc3b382ff1daa353c08e8867110217a46dd819d034a35447b588dd21a5001e1218fc301de001c67f82ff1fb23d44371823f1d9a37040a4811f10d622347eb83171f9207fc0068f3a9faf3b340a48dc1047e03bc17f819b0a06429c006843b18ed3d4617f8f51062e3f5a7ecc2431f8606247a84fd781de372476a814905aa003463b96671f953f463e794c1100652ba7e6c24d30153f0e0038cff0c0f1ecc1d5c6df3121001e30385a50756090c67f82cf05fe1b7c6fd80ef1f8631240038dc91daa047443588532afd3f0e12186df19fe0eac30385a51bf603bc17f8fc3000f1b8c11f8ecd1b8242ec0a480069f8733fc303818d0dbe16946fd8d588c0f44a41d5c2430756181c0c78f519ab23ba637183e9210d181e30383a703290eae3038cff0dbe0eac2d28dfb86c620b21d5c6df032a0eac6fd460784860bfc0c58189013e4d2ca3b850d09de13c42758eb92bee3d4437186071d9a3f3485846079ea21b8c9a584eb28ee090c67f86df0c0e3ba47e14fcd807e08fc077814926693d466ac8243269613aca3b850d2bee33fc17f86df1ea2181e1968b7306c6181a774c23f01de0fa48408ee91e653f0e1f48eb09ec30724c1f4f519ec200fc7a8814910d60b541f49085090a41f27b0c3e91d693ae602c8eb89ebf0e9cc054f53823e27b40a68f609ea3047c4f6814d1ebd3cee3168c769e53139c65f4efd87c64282121c3a70485049e08281269b8708dcb3388d69b770524b86811e9a4710d446b42439a461b7c2d185a519fe0bfc1218dc308a2140c27180df01f239d47948d57007e05246ac811f047e21ac03291ff087636ec7a88ee11c8139d63d9882c9b87090c69186df0b460bfc73a8efd1e763d0c9aa8c9701f2370a7a1c735237209a26e1c0ef1aae00fc0a4811f10d6356411f806523fe11046e18f611dc2392a79dce7519fe3ca61968bca9dfb39d412182ff0952128c77e4f079ed6069c72a4efd81de355c01f8149023e21ac4298efd1b9251ec72a4efd847e01941b891ff088242ca774c44111ad3b8604b8ca69d9f06bc0d38f669d7329f401c81e9301539a60d781a71cd13a9e0d38d829ceb1b7c6fe8d229ccb050c0a88e649c4b06a46fa4dff834e06b47a242439a461b7c2d187f30ece062ca928d0d085a1114228873b0e861cd439f84f104d237fcc2b91b9048612a46ac823f00ca03bc712814911ae4c0c7764e259cea39b47678ec72b4637726ffcd230dbe54942288dfd8b4a37ee3ad882c9be75aac05d8a269bd73b546758f6a9a471b7c0cd80fd1a4611446c8c0c509c535661f490949aaf) (q (ReplayFast.packedGroup 6 0x50947ff4a7d85fe1e2c8178e9d205a0534631925f023d277e0df82af019a0e7c9bb87cf0dbe1d9c1098409006a001c17f902f1d3a3374816843d029a03c46dd80d5033a0dac7ff88dd065a51b21b5c35b07c2383c80c8051067a3f4a066c1bf04261b7c3b382af019a0dac204c5a301f2325c2548f430a210dae06682af006a06fc003902f1d3a3c74816843d020a56fc28d851d206a056e2599024819b06fc36f8213055e277c06680f90b462f9c6fe40cd8426169436f882d0f1600d40df800705fe033470a824306d243ec43788f10292056a1b4ce6f033e396a121cf77033e3c4a0adc15b18c6067c78a415b98c63de2066c7cf0eee0bfc0038035037e084c157815b0f16368c1218e97019a3a52121cda31b75056e02a818f01ea02740ad836b06d2024c12184ef09e23ae46f942438ece090c2048a7c82b71d9c8ad831b02b61ef43a18207240e4d524fcce1d1efe06cc78e49df8b4a20a240bd57d0166025c6fc4765ac524f946c4473b9c3a069c78e462f833e3c72280c1a70aa90aee0d38cd4856720a41e9911a855f084c3b381bf055e144439f8007006a0bfc15982130b4a1b7c6fd8767037e34cc157c007006a084c3b382ff07fa000c15782b399be3a74680818b031a3ba483e9011038a0f9c46e8ffe855f0ff400182130a02169469f428393f238ec0d38f4680db304c10a8c34806b33fc12881bf0426168c2cd86df073e00d402a80f705ca0e9c54d82b32d5601b40c880a5144e4d5464086df04a203dc17282bb056640ac02e968107fa000cb558055014a289c15b82af0ece0bfc8918315050618bc39897d307ea28b448a80db085a043440b854518be3b4c8618f691fde434c07889de8c5f1edc3a28c1318ae35440db8599001a0524317406da03a0a245404035837e084c2d187670dbe373401a8c81290a14441d3807d2cee1cec3a1980b1a6a064201ac39f19fe09440df86df05da00d40369461074e1d949bb866480db00d41768dcd073e33fc0df82130ece0bfc36f829f00da414c12887670a02345c22787450f3e322c331406d9826315c0a48fcd186900d66e6839f19fe09440df82130ece1b7c7af8317032200d4288873b04d224c417280770db234d201accff1ebe0c5c1768dcd073e084c2d187670dbe0ff4280800300da5184105805d082600c401a8c0718fe5092603c1b700ca4b2c0c88d610426166c17f8c07065e4c840c3819d183e0f7471d8f471d763b846db4c07837e0bfc12186891a86315c6a8861102a218be3178e0e819b399473a406d87fa000c109850119fe1d9c7a9829f07fa000c10985011b9a33fc176839f037e1d9c17f80cd0e8a587c603833300da59c2829c511126209a27a9c32d284a0cc434486950599033662b8c13186a03347a9502b889e017424d4dcd84260bb480e4d358e7e0a0c1018dcc9a07340c69a501d831e0a04c054e75a496318a540c7410e7a015454095ce9cdb03b40708e489c371b64b9f936a9c1f00fcab74d339a6614426d2d05707c2426a6d0d44313c5180e0a88602986f02940e3818693bf08d446b45e5a10203520dfc21309fa168c2d280070ece1b7c0df8d0d08a2138ca4280f913be17943da8c368bcb1b7c73a876705fe1794176833517d530de36f82130b4a277c73a8c3697d7337c66e874493bf06fc36f82130b46114427180f901be01dc04494850ece13f43f98d0d0a06001c17f8da11b4a277c70785e50cc617bc673852f19be1e1436a92cf15022faa707c6df0426168c0df80071b42383c70ac18d2595383e36f845109c603e4a428d009b4b40dc7ff90211d3a01941208149008610ecab74da18b4a30a44164d4990ca21ac92796291a91366e8298809215135266f28e1b1c1e380c70a843b069934966cd8d6b1b4a36846a48d7a969f3a54815901d1ff2352478941bf800e1b7c1098503266633fca2a85a51cea2d3c74e82ff0292047c433803f09fa1d9c6928cdf19ba39b417681be9cdb40dc81690bb1fa53496078902c969f1b7c1098503266633fca2a85a51cea0e9c27e876721e244a40c882ed2596602c2cc8b4f1aea315c62a8ed51d9a3b046459425087e18bc736814300892d3e36f8e750b321d9c17f8149023e21ac4298b4f00ae043419a9139016602e404a8d25144a50925a7c1490dbe39d42cc9455169e34ec85390c51b823d74645843b0c5e52225a7c2ff023e21ac42986df1cea2d3ca2a912d087e44f4223946121ae18bc1b888d71ea918be31b862f0c4a2f9289ec6df1cea056463085690f12391c89ccc1318220c6289bcdc128f63922896cdc92b2a42b2894c3a70502448e176980a9c8f565405980971c8138f61f38e8e9b73053c08f886b10a636e405980971c8e38f46f782410cb136e66df8db91a923602630c05518c1448606f8d6100aa024a110cf7f1b4e08848104cbd9d2a3a6c6b58e8d197a3a4a85dc43f30253f36066811e9a9309046a440cd90ca493c0664d038342067c6e54cf783ce33da65ec14f048210ec0224cbb895a5b3a456ccbb197a06b40d48dde8427084c4d483a70dbe066c06280c11a0657644564d03817603141d3934b0a1a13bc2788eb9082601f46f948ada17601541d3819b01760304062821313521d9c36f9121115a44a41018281144e30848598159225922b61d38213000e0bfc1038fcd21e2340c8168fa9204a) (ReplayFast.packedGroup 6 0xd427e814c83e30a04281814d84fe066a006c0050ace1e643d985650f5e1d643c587cf001a168c27e850304d64f841b5839f029a091400d954718c244843a281f107aa0f3476541f1848a07c450180590f9e09d414382dd17e61a620a6c14f03fe05341eac23907ce3ac47998db30cb241ca0ffc18d03fd0e7e0a7839e83ff053c0ff8ecb1f26245c7f341ff847207fc7318c5d1d7a3a24027843b27a250721b5c18f03160f5477c8e7f1f663db4182836a87ab0f9c7588f331f0e0c1c1b5c19f0245053611c90851fce0c0cc41400d829e00142b387990aca15743d78759029a0dac28993e109de0334006839f9df239fc6c98fbf1f8e013c08280e908760904423400d8472053c1cf8f571e96398c7ad8d81087611ec18380e9001a44ea1cfc239029e013c1cf824518c244841e68d711d923af423d913b08763b2a1e6c3071b710e7ea20839f217e3b2c6df90a5215e041423d898e873f07fc62e8e892ff23b0a0ffc239060e5984435888d03fe4f042ec8fe286d71d6408d814d03361ecc2b287af0dbe2b9c13a828700325d143e783f508260dac34c8037048a280a1b5c7cf07ea1a644038344829b159c3cc85650f5e1d6436f80fb00360a140ca809f055e01ec0a685130e860aee513826303e505363d7875915ce159408d87cf018a0fd413b828928f9033644c826a80c701741f994b280331f3c640848128f9001640d85670f321ecc2b2855d0f5e1d643c587cf000e001427e8503006a0064031822d13be31841cf83d50686033411d8e050576363a066ce29057636b2031c0f127c2018c0a68437019a39746be81490089033621b80f102860114066406381e24f84aeb8007029e018c21b8045019a359c6bc8d85060e17644e38e0e819b013c46b884300e635cc6b48901116e176431c84050f2a17ec1f7842b1add018eaeb85a30b22018c263843f17261f645c54063829e03c400380631cc23bdc18389c11c1d018e0a780f111ae39f46b6944b1ce606340314019800e1f3c27e8503006a1b7c0c7818b01f60dac07d801b01e24f8400c814d086e033472e8f011dba05240289302819b013c0a188d710863aa473c80cd1d0d0536751904b21da3c8a00cc0fb00364f840a6801918c2027416d8a7b01b907f602980511e09006621b814f01e20f342ff8d0b003239649818ed68033176400c81fc8bff01440268de283fb47fc421886b111e59842ff81fc879b053c078804f11ae20dc92783e71baa57a4738414d81f6006c07883cd029a39847818ef7122e3b8a0a6c14f11ae0534031ceaf0606018a280cc59171511d621b80f108ea231c21b8475293910260d581a9034e357c4048d628077067c01d43cd887e0f9c83a436b845a460404982770db60f444d2414d87ce3ec2066c88f283900d65aa824b2f0e594a00dc059048a024a002c81b0ace1e643d985650aba1ebc3c5800518c208b412582450036033401a8285032631341a24035832a313401a40cd886e10fc2188ebf2bee3b1201ac14d019a00d418183e11d59053686e80f1029a033674f83dd1d41006e6308245049608b4003814901e2033400d8285032631341b58437087e10c41e68fc12bee3f121e6c307187e3cac0d4964286d703c446b836b060e0f8477a436b81e200fc7958d7d1e023c9cc0984790539006e0788149032a31341b5834311ae219c21f888103c6006c0d48fba86d70dac778830b1e3d0336078803f01ee047c066886a800b159c3cc87b30aca1ebc00280f1079a066c13f90dd0a02277c204804114fa375c6e58d5308f2013c89d4a7d809a211444188512e26399cae68d6693bf277c754823b1cf1277e11c82411d051406263843f1bb639ac4f28d7288133a046e78d69009a00f492b95cc879b1e2c36f8281050a0654157822d08120f3421f801b1d050f3686e80f1079a140472c85ff8606397a280c03506060d346ea88852e251026204843f1d6a0f9c7544409a1ba03c40a683cd9fb2374c7548e7903c601340578884829b00d403183e71cbd018e1a6958c806b0f9c73d4005898a159c3cc87b30aca1ebc36f8149006a05340cd8d6104fe001421f83cd060e36b479580631c510f366ca8e071dfe018e0d38bd8800b0014031839f079a0f56795823b1de10f361a1886b079a38a40578e04879b219c4409712873f08e41208eff0a02381a002c03f11ae00141838f271bce35f4ae6804d24ad001646b803f1af2378477d8479009a00120a6c14910360a04142819501e20abc116814d087e006c7d683051f6d0abe14080fb0eb2046c3e79181012609dc14480c515ce1b6c4d28699223e0f541e684ed0159053646b836b11ae00fc0a688451106078c157880931120f74790436b860a0c1c77942afadb2389a0a6c04d14ce0e6c6f440358f660524262881b0ace15942ae87af000e00d40cd8d610726047c4358853007e13144e08b3f1b761a7c0a691ff2932131c21f903f164e491c59b414d829a35fc15783e1048238e2157ce210352379a0a6c8091c4e08e4120827f1d9e381a01ac149023e21ac01f800701f600d4066c2cf1386270459f8b2f01261a7c116824523fe1214b77843f16721afc3ba85fe806b001c26480c5164d001e36f8767000e084c0df8035055e03341cf840913be09a49aa83fd00061d9c17f8a7d205e337c74e902d087a053407880d506d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35b2121d653286e090a4dac1a9034e38d217dc0011ac21d1408a8055014a12cc7b082fb09623252332c4a91ab510de21884371e9118d631a81a3033e3c3a31acf7503523b6a23dc4550cca597404686348033033400c40af88f602ba4c7c115186d231e0778da28f831f041a548b7807e010401e8d68911f2b1434e89b5207e2b7243ec0312db9218eb77833722912136426819f034a3d9a426ceeb03563e621a6c6e306990dae25d844706d5205e40b8ad50c422b4231ac447255518b622f84bc8c4718b431a862317c9196655b8659157d20662e39582902f18ac56c47d985024cc23e0c72f10c51d9601981868cb3164c566463989e213b4bc845ff956e2ab45588aa9159a1a84b4c45d98f060baa23ac4c7156d045e08b8a2488135b8c204442b81e2013c0a1949924b50d361a6819f034a3d62204ca7b2b051016a8e832487ab013c2ff43cd835e377a1c1cdef035a3cfa1b5c6d9097e12ec233842a869b3e440d58ee483fb013c0fe42bb81de425a146cedb034a3c620f8c3eb07c63a820a6c1072b6500361fe800305160a4413e85f307ea1a62002c6df3122003414681f1000902be463814d2711001600387590f5e1ecc002828d015e033400680ef0575033611f8237047a033215dc7b30f5e1b7c15d834d086e10ec1c195d901f20fac6d68f2b06d638a21c1c3eb20a90d361a683eb1e450d3636f834d2bb203e41f58da91c460dae0d3836985a6085215dc6df05760da41b595d901f20e0c1f58de7009a0acc1cfc14921b90e0e1f58d7c86d70fac79586e31e490da602186df009e050c46b83692bb203e41b582b307d6374a1b5c143009e211442e840907d60b4c0678d5c86d3235c0a18369008a0fac752436987d636ac3718dac85771b7c15d83691e463d3c0a786e31e96576407c8ded009a0aca1b4c6df009e050c1a695d901f20acc1f58e22869b0fac82486e320950aee1f58da88567025c01e9258815f0a3400680af03e3168c44c414d90a2526a057c28d001a00143d985650f5e1d6400386df069a05347468ff71e163ff40a483430876013c43588d7015e07fc7d0414d8dbe1594002800d069a0a343d987af0eb2001c00c82bb029e07c45a795d901f205340c6836905663a646b58dd11d26069c43e43699af63c6c78b8f111bca11ec21d804d22750ace08288d70566128c70c95b2829b38f40a7814d1e363c446f28f0d087601341828e0e829b235c1f3814d0876400a159c2b3203e10bc81142b3887610d480d41f1898a07c465e88d7056635ea15dc7590f5e1ecc00c8565069a1e643e781930576349427e8b4f2bb2022403b80f91b36292c6788817286e21346a4924f0eca380cb308dd0869b037c2718da2857713140f88da31a4a32f40a782b2803307fc00c42b391ae0114788428d8dbe001c3d787b30ace0014006850303261e643e783fd000651243ac8115051a0ff400185030f9e491c20586bb056607b41929295068a349c01c42b38d7602fc14b8263292a00e403d805500ee316c40490e4851b1d643d785650f32003428181930f9e0ff4001944903360e0c08a82b304f20a3436c858714f61f0434c42b390361b7c573841300620acc69442afac7600e2121c5d50e8907fea8f8cd283e310dc21f901e803308e41208fa6801b00143d985650f5e1b7c00c800d03e207fc01a8ea483ff1b7c1f580351d2907c636f81f103fe03bc12186df0069090e8248f2520aa10ec11f88d683ff00d47fc41f18dbe0fac01a81f11e2606241218554806b03f46c8400d803200143d987af0eb2001c00681ff01e2052401a86e31e56412c0278105086e211c11b80cd99a6547c7d64035898a0aba006c00d07d63a6c7498035031e38f201ac241029e11d474c400d806a0624145800c803300143d987af0dbe140ca968019019a3fe47928ea501de050c1a1964910ce3304440880903c606a482140cd83fe033415d82af81e23c2c08296492b6633040d488091fe9033614581ff029203c40668189055e0aee3718d0e855f3c2c7d08ffd009e33920ffce8d0dc63aa2066c0f1029203343718f2b21b63e02066c0f11e163e847fe8f71009e08ec21f930280331b7ca968019019a0a2c0f840cd851600d40a686e31c7900d60a680f10dc610fc120803480331b7ca968007003203341f58fa4819b03340c481f187ce0fac80340cd819a0fac74a40cd860e0f841f59013204e3ddc4049619205215ac5984019801a062407880cd00320532066c0cd029b0fac1f3900e819b03c4371843f1c7a08e401ac8d707ce3c32006c00701e2003400c8e831dfe436c7b740198dc610fc1208e7711ae3bba006c00d00320fac78d401980320fac74d401981e2598443383eb110217a47be400d8472053c07886e3087e003472d8edb060e2704981400d8472235c1b4814f069a496a002c7990f5e1d6400386df000a00d4006814d0eb21ebc3cc80350f6600640f8826b0b4603320f8cf251d4a41548248fab103236aa00cc7590aca00d42ae87cf07fa140c001819b15ce09d414380630032413c7928ea520aa3eac6d58435047652220a6c7590f5e15943cc8567006a1ecc07d801b029a575c14281f12a4a3a9481d905520923eac18585d9166d07c607d801b0eb2144c0ca8743013e0abc03d82ba829b54b41428f251d4a40ec7ea82471f5500d63e7828103e2) (ReplayFast.packedGroup 6 0x3cc4d34d499ed6349e78e86e31eb932f67e985fd20492ce635d8263052d20d60f3883484db039413647558eaa4e32182d7c901a9011684a8ed520c20c1459c400d997a1b7c0028045197a06fc56a800d000a2fc265ecd27000a00340c88cbd1262560a65ecd530aca1b7c00681912a4a159c3bb8505000a352465e8d010dc63d443da8d589abf587c3dc4d5d99e2196a6a9c00d03293526498807481f728145348593146901d607d918100f601d265ed08707d240b2634c80f0d31250627389408fd71fac7cb4c5987ce62325f8cf5122552a06624819f1f86126c3718f6a87f7369c6e486e31b8107c649885d883db07b47c781a91dd907b60d192f281a301f403c8568801b003406880050dbe01164988c58801b0014068800d19fe1b7c5078cc70a0613f428282cb0f9e06fc0c781ed03e231a425886d909660fec38d8c49008a067c62e95d7086f17947b543fba4421dfc8a483370c3101168ba839f118e331c3e796cf036e3174aeb8019102e10dc6e48045215907c667f80050dbe06740e992210e3631244639175029a07c20f6c00d0dbe0344507818f037e141467f82cb03da31a41fd480b97e23a721fdc00519fe45d446384f883db003436f80d1141e063c46381bf000a140c28283fb02ae07442f78c4902ae15a421680050bde33fc8ba806503da006451281f087f7003436f80d1141e063c46381bf000a33fc8ba84f8801b2a0400297f501a21b7c50783fb0e4e1cd4610888b0efe202c3e7871b001a064a5f8ced50dc63b321fdc5bb01a2352400297a90326203c06187cf1a560fec69f815719ce32f419e85ef0ec618642f28bf087f7340432c83fa9a930014c2b4d43a18240cc37190d09a7f280c70081a71dd934d6b1c8e1c9a6761d481b4d2bab060a4413089149a530b4c1554cc78dbe17442e79673193931a600295c502ae32f4b0684551939319e1f5987c95b301444e08da720423ffc7bf82330aa5280e0d0819f1bed27e663481a1033e37921fdd0c101e211d40328f971da20b5451242c781ee01d2068c5650eb21ddc00287cf0dbe1b64bd480d1050e0a14a42819309fa140c6338c7d2a82015407b8a7881a300140df8ad9031e0b1c25483fb1262034221bcf5d1d9a06dc46b43fb8cfe1a4464e9545052d034669383a10eee0014bd482c709622b6428184fd09660fec0c784a9118e01541d783ad037e159c2b287590f9e32f43a2961f066e2a4c04a80d12c1608b421b89f88adf139c2b749f99eba3b346538dc0886f17fc24d84370c5f0fac7554437886e3bb46538d8c886f07f41cf8107108e067c21b449b8c5e3dfa163cad9031e13f46938777000a5ea436c81bf0ace15943ac87cf0dbe27e465e8745093609841638a0309c6037c19384f989f24172501c101198e34ca4fccc7d21b2138a24dcd270eee0014bd48ad9031e140c27e86d90aca1d643e786df197a1d14b0f83370f7227e424d8e57140527e607889f91a512b666938777000a1b642b385650eb21f3c0618ad9032632f405d829104fa1a6448a84671a564ac41638093049234ce50e87b89a571ddc6958a49152641443dc4d2b9a020b4c4cd4d2995520b4c82e449b89c6127c251808918ba4cc424d4c6784ea09fc34c933108ce11ac25687452c3e0cdc54987b900f6126a4fcc0f113f213e61f58ff0892313e463384909a4f0014c1b4d258c9a024a68bc1a9035a37a254fca9f015a12fa66accd51f1a067c7a2484d9d9e21346fa4cc798a60b04080429d853a58420bfd51502fe331a08bc7410e7e045a510c2631441343e13b828922b90c6e8ad831b0e82212a685c2030071285e15882e4909b06ac72844f998ce3b9a1a6c84d069a08ea146c4f910f908ee14681ab033e3dea066c287142d006600c80cd1f4208ec7fe4cbd82ae32f267fc091290d33c635a96c299cb094c6304cd5834606a47754ad582b22b5263ed53b18f90a6e33f86910535330633f8691053132f63e7813d0f0652ba651d743027932564e6955e99031a0c9a64c638cfa5e9a5f9ca2717e5317613c933698b34e9ca308568892f1aec24b4c3f87a6591a60fc55d0755301e3b196ba97e71d8cb5d803897cb5834b058186969f1d8ca4f4b39967e2c9c06a8b3125862cba514ca292625212e147884a94073a547bb8e1719463c4a12bc6832e310016003800502ae095c3d98a030a5e2b56aae85689037055caae813b0ad1101601c8a2707f5095e0028157000e280c40495f3100220142978ad51036095c2028b392b8a043c1a34b398b8e280a12bc00502ae280c297825710371ebc2f74257800a280c40088051012055c02b87cf0dbe0eac3ac85651036171cae296051a5656ec016810f0d22308c2d193ff1672095c049931122b1095e04482572bb2037463e4b398d1e346c13584bc95bb03040804ad98182064a56ac1570f9e140c2268507032606542b487af15a3031400641ed82ae17bc2b48091089a10145688033298207b2568d6530ec608320f6c1ed0f060d1a540c193050a0652501d127140507c60f890e294071b7c501882c94fb1a7ca7d89de94071e64aea8a030aca15743ac800502ae1b7c4038fd10e7e1a3c61185130b4652f425c4a2582924c0a501c81b0aba1ebc3ac800502ae1b7c1fe8503000634ac7e8911a93bf1d44a754765805e1d924e3c45523f9270601f8043007a)) (q (ReplayFast.packedGroup 6 0x6ac6fb475383122fc2079c0e701e6387239bc7b517e11c6e83083eb206d1b4e49e80a88bcf06345f84583918e202c0a68c4889f311ec27c44ffa15a11dc6e4447b81de356a1c2ce192daa3c6217dc43b086a428a0f8c149029e3aaa0a5cca120ae3b3485890a7029651ba0dfceed03563e6a03ad285278d0116aa18092801b00140f88819001a07c40c580c30dbe00140068075008a06fc22a81f10f9e0bec91282772cfa4884369877f19061d8c2c180ad0fb20e14a2442fb80ea011400681f10dbe062404f80c30f9e034423d871b0ec61ad43bf81152dd62fca0dfc1cb24421c6a022c00d03e2062c022411b8576202c08d96431a91011602280c503e101162dd81f1001a01d4002818921f21b7c50785c72be61f3c0228cbb2d9e5bbc68787a8808b01d417d87cf001a07c404f80d1101a118c0df8005031243e42d48ad50bca0112231c0c30ec6045416542fb83e201d4006800503121b7c50780d10b8e57cc17d85bb2f521c9c39b873511164cbc610887d08250bee87c809f169e0b2c14081771a860a0c32c42cb969e08145f941f180ea003400286df03e20b2c2318d6b2442168c6b584550952072424982fb09fe12cc1c292f70bce4522231c1f10b46003416584a903e2124c0cd83fd00061f3c28385bb08c620341c0898e88c7001400682cb039201d40f884a928ea124c923819b072612ccb6783fd2be6204c3b48005254a153c3a985e5086e06a485042cb83e201d400680050f9e1b7c2e385a3059635ac2e892210da61dfc0cd838108f6165c58c42fb9ad61dfc36985d10f9e11ec24986b30bce118c9b542cb80ea07c42d185c7001a57cc00287cf0a9e0b2c17d84a303365b3c06186d90b76203c40683811132121c283936a901f0e4c95288130ed2222c1fe82830ea7205c44742fb892a07c2165d24703e307c4407880d0ea601d40df8cff05960bec36f8a0f001a57cc00287cf15aa16ec43180a5189a12cc61b80dd0582331c08981150c3251243b185050e3632842f28cd290c716ec03a81f1101e20343a982fb0dbe283c00687cf18fa2bac27e85051ae24dac43186b508f52bae36f8075141e31f42dd81f1101e20343a982fb001a1f3c575847b16331d8c35a936a95d70034af980750dbe283c6b0800505f606fc0cd8c7d15aa07c440787530f9e2c6465d8aea963331f42dd880f101a0034af980050f9e35c43b185070bca32846e48e551e0e58e2575c0cd09f107c603a8005244206fc67f800d2be607c23e0d2c7102d1ea66a1811b0cb11d4e03a81bf19fe0034af98005039648840f8cad503e1176678e81a92031120e09885d885f700149c8411b9e0e1cec37190de80eb1ddc00680050f9e1b7c03a845105f6344424598370db216ec40984830f5a046a241c00d05f6001436f807508a260dc2dd87770db2204c688848b0f9e1d4c3d4811b8236120a3a9c0052581120e688848d09060e1c9b5472981c603a46b24641960a2bdc2c98aec8bb33c7424bc5551d390bee17d87b500ea114400286df092e521407f82531ab20b9224bc075000a003417d87b5095257cc24b84f885f700143bb87590f72159c03a8451001a1b7c2e382fb01fe0944172960b2c1a16ec394818685f700343ac82fb0236063466042fb800a1ddc3ac97a90f9e0bec6af84fd03350bee002800d0eee1d64bd487cf05f616046af42fb80ea00342548497000a1ddc3ac95f30b8e5ea41c087cf101e4dac25186b52d9e24c482e82d315523c1c57f861d15f9076612d8cbe80eb00340ec818b0dbe00140068d6f03b217646b6880f0ace1ea422a87770f9e030c17d8075051209dc3948cce85f716ec3bb8d6f0f5200343e780c3022a00140ec85d91ada06244078567013e1ed422a95f3030e0304394838525ca0bec95f864d15d50bee25e945b049e024c17d897e8bb3159c3bb8005001a072c6b787b52bce07643d484550dbe01d40c48d5285f74adc1f4873a83b3125436f87cf001a35bc3a98b190f521ed43bb800503b215ec17d8c4d186e34f408a42fb8f9e00343bb8d6f0bb21d4c36f8b1903b215ecaf984fd0f52140c17d85a5031a06fc3da800512620ebc7f88c590bfd07662dd87771ade1ea400687cf0186045436f87531632203c2ec87b52be630dc6b8887d26d619044cc94e503b21f0258cc3850702066c27e94b92a562c626b8c87d26d6611c4cc47539ade1ed4002800d2be648843a981f08bb31ddc6b7800d000a072c91095e70f6a57cc2ec800d1ade072c2b381c90f6a1154af9810118a60d122ecc2530bb135be6b8800d031600143bb8759001a171c6b881890f9e030c6b783c90c72357a24ac45f092935c60068d731ae215ec0cd4d719ae600146b785c7001a066c27e8d7118fa313464e4d718eb21ddc3e781150e8a0e146b84d73800a1ddc3ac87b91ade171c00687cf0702063406181151ae21604b0f4d718eee1d643dc9277101e30dc056887d097a0caca204d6f800a35b63bb97a89ad71154331824f297535a60a0814b1e59359e22f96709ab31f3caa09370997b32f481b4d53826244aa56ccad905aa0fac6d7904d0aa63e0a56ccad91fa5003600680c51aa5206649888189aa700342d181928ccb1cac3a0873f1495125e0778664892b1aec24b85030929334e6698d528f1b372476a878d1f39354e8309037218a42e48568f6b028a) (q (ReplayFast.packedGroup 6 0x369c8129021086e387220dcdc9217242b421b8e548567270417d823f0566106c0a48d751d82377421bc9eb012e52b4065441b80ca21148a1883710ba233c06589eb1c810ace0328ec71b7a390c0a482b286d3356c6e442cb87e251a420d42179dda06840df84a91bed0826aec80f91b1d07c6bcf8a868023004460f855d0dbe046e45097b0820311542af87630fb102ae6a68d47182631d410b8d3a808b03ac0328045047e188c15988d71bed01167b58e5503663e7201ac77f307900462ae80350dbe004402b852f02ae339c080855b008a02ac08d84bb1b52560c04e827d2166301c104821d17e62a4c0f9417b87420f5a08dc045031213da055c045031207c2022c55d002214bc0ab810119ce14a402b86df0236064c08680452ef213ec3458257260a271a022c55b006a1b7c6d48763239a144cc1f81870bc602ac022411b82361574008852f0202156c673852900ae307c01a83931a86354c0f8810d01aa05ec8b1867d1a821964360876b255a06c434f87492d3505ee003855b0a9e19740bd977909f60b2c34583f5260a2e6c2f28ca1098107c660f8101002214bc6a98d430a5200d42c48c490ad6368c55f411b8022040406285350a52015c24990450a0e52bc4f88a28820315740088ce702ae14bc29a8529006a1b7c08d95d901f236440808da9061a1d8c6cd91be820315740088ce70a5e1b7c08d95d901f2037c60f916308a234440809115006a015c003955f032604340f8896107020f5c3b290ee83e3019432c8bd91b8a434472790b503e208fc431411b818a157400881570dbe046c91e8da8823700442ae8c1f248e046c1968331237e179477e90368237157400886df006a339c60f8193222a0da426d84370a0e046a21bc10d0a5e14d42948d6f307e36441ecc92712c10da62ae9247006a307c9c3871a82034a943af87e72bb1004608083690aba307c01a83ad086e11542af8007197600440c483d91a7e06fc07a8c531a560a2c62b8c9119ea331448b8caa87b3052c7b28ceb1da1052e88a86588023001c65d8c1f20b6307c65d861b0dbe00442a7814b222a458c1ec83eb1b11052e6d78fff08f21b82008c8c719763d7481690571b823b3411e8d5f020a0d0ca44852b10d6052c44694331f920044a5a46e18dc2130606a8b9309822c9a21bc369183e352428b880b07f70d0c4328871024d04061b4855d0dbe0fec062810087f70da42ae8c1f1a92156c2af83fb03122a04675880a87f711c446383fb101650a41a143698aba307c01a86df08a210dc68895d9011203e4003917506d244541d6865918ce1cea21bc55d0dbe10dc6d484eb190510de2ae8c1f006a13ac2af8c8308a24e1c6d68db3095210da6d9c5e51e0d36b640b8dea886f10dc2f281ab21a51f663ec8c53237d36ae9fe8e549b53196c9c28249237d1f9e3f380f92c69368e6248a81034a14bc6a94d9ba95e546a6cac8ad0952129467e4a118e822842318c0e30c6125960788964940f1b0450346b18e861ac254ec5a3153903b607697b4942f091450b46038292180a6c9c6a3207d35fe11793d69ab30e5cb584d278382610263ecc7d188d049e0a08126980f13bc6034cbb8f6a4dca64dc467193520660a48e648cab195440c44f588ce13d2024c4510091103635a840c857b1d4415e41f9847207e2542c7671509286e64881a51a99264ebba81ad0352379240dc1ab035e37c2010ce551b92008410a43699eca4be41b447e394960dfc45645c587ae021456041ff9f5207fc4c98ffe8907086c1a542139bfe3892033c3b700cd046e44c95d8806b1b7c01a84830aba156c08d8159033a1714109881b2c2e202c6758d271bd517162ae84a50b86084c40d97248907030c2ae84eb0fc620ac50d83272c8d046e2ae80350dbe120c2e282130aba056440d9617023518be62b914718e917162ae8035042617140c485c31036075a2e2c2130dbe00d40c9816f02da1574aaf91752bb2093435d8899052e2ce42e18507197659a2241c5c510550da66e2903306d2393a01ac483183e00d42ae855b0abe06746bf8d5902630674098862f039a33ac1f58f2c9aff120c6c280358dbe35fc2ad803487b3302c6a083d91725364634486930985363e2e181d69b1311e46d3467d8ebe4ba43f3851307ea19f402e84b89b0b170c25d853303ad35fe0c984839afe070460f81c7033a120a6c0c7272eb935fe0c48c1f033a13e40e1813117b135f6a1183eb042a36ba6bdc1cb1ae535e60e18d7382623cea0ffcf1d228e3a7200cc1ff003135c62e184ba8fc71f8c3d2882c9adf1f4c9b34d6b8d76095c24c4d5fa1863b34b248f5c97b33ffc0a7847b1b4e2f6470e4d5bac7239526acd02d1efe3a7408380f12b65354e861946b2069343e34b81f31459334eb5685c8998f5bcc2ee4cbb80b600e451383f30a25320e3b192fe974b2e949f88bce98b346648d285148c870174321919e9873174c2e8868f0d0e612258ccb95171216ac5c34aebaa5a064a340d3850cc6523c3408c8a95cf08245a741018d76124ca4a9433052d01160808044941f0b7416d8092931f03c40718e44927b05c4447c17d0b91222e61c963c90c710d4159481984122b9a407cb690b262dd2006c00d000a51ca406c0f925c906fe0df819f034a3da238dc8170e351f6622a96c30cb5088665982208f531154912477f835e) (ReplayFast.packedGroup 6 0x69c71b42b19e8206b46f842879bee0a8c78442858d9e130a122c45508a21c3a113c003087610bc696422197c623d45de41ff99b20fac67741fd8d8a61ba0f6d17f281d077602a805b097506de1138038836742d4a628fec82f70b84171809281ef0f448b0403b876a0ee455340218f8e1dc43e1921280370ec4bf54015a20a1f32008c015224a005401080110dbe006c2ae987a8037173c2e886df1052006c2f297b080371ccc39585610ac6006c63e40218022005413f8021000a00ea055cc0117f22fd45fd891717f900ee008801504fe008436f98768043135400183fd0b9e17446a792910bca13542e785d10e5600ec110805b277e29ca00ac3ad0029006e02a82c6802b004436f80152c8e20a400d855b0abe008402a84b70962283c07b40218abe15742ad801b0a5614bc00a96470dbe20a400880ab00420a0c0bd9671025e283a0bdc007241a0a141d084951ac23fc41f085fe81ef03dc02a86df28c206cc066401b802a591c36f8829002202ac010855b0abe05ec02a801b141e59aa00dc0110dbe591c414817b00aa157c2ad8a0f0022157c2ad86df2c8e20a40bd8c61049633949c380f700361574003920d2b0603741d08b4f092a00c420981b700ce3aec7f090471f7a245c7c741b7860a07746d2417b8abe15742ad80110dbe12ec4b0853308521ea41828dea802b004405580210dbe145c00a852f0a5a14ac2e0882902f60adc0ff855b0aba157c3d481b7031a0e8c14341b79a7e0c140f64015802202ac01086df0a2e156c2ae855f105a458c0bd86dd056e0ac425d84bf237e016c29985310d061a4c3d48015050e00d41bf81ed28921f02055c5c3033a008400886df0a2e0acc07b80db05ca09fc116824504a2094c14283a1059606340b98c4d1a4e22dc1cf911b015631ec2cc81fd036e505a165c5c32dfa004436f82b301b603dc1728251048a035c02a85c3039a1e241a58cfd084a2a4a159c0211ae210a42988533088e016c2e1819d00221b7c28b82b3031206340b7855d0abe307c3d48deb0156118c2f242b380423612143c3810029085e1ab8aac83ff0ae4158861883bb13fc3c641bd89e65de2080c69f11e500861d681dd0dbe004422881012c8e20a4010948501fe06f425482830aba157c00d91bf042d06f636f801108a252140ee81010042117c0de81fe84431dec2b1804883ff591c36f882908be004414181ff0aba157c10bc7a9248e36b20ffc4290daa130a0eec6df002211440808021290a117c2e181dd037b129425581bc83db3dac6d58f9c837b33f439880cc8203008436f801108a2521423881bd020202349d3956d050a4dc463a8c1313ca30d20dec6df000a20a20dcc81b1ec6069c72641018dbe0044228948501fe285c8df8021020215743d49247037236cc6d641b9856e34c42558287286106d634f91a71185040636f801108a2170c07f8a17237e5214238855d0b461ea49238101189a0a1c1428aeb118104060ce81d7031217941b44021875a04ec36f801108a2521429781012c8e20a40ab805713fa14d4299951701fe006c53a8287018a09d40d995db12c200842ae8304836729e49328cf4820314cc29786df00221144a42845f02021f3c8b188070199040608083a102760f5a080c2b72265005650783d680231b7c00880150aba2d3201dc4510e661cac2b1801d0f710056008803b0202327422886df2a4a00540c68517191e30445af8c72802b00ec0808c9d00221b7c22895250006010c28186870d1e145c2978c23297a11c466e8d4f18aa34bc077801505f605241654101802206340804131894a1992080c6df00761744a288455313a314c2e786871a26519c6798cc31952323c48b8c54808b011408081b5037237da080ce01037a3bb2022ce3b1e8e06cc7c7403b802206342608011031e157401d845500221b7c275855f0a060f34008803b0aba04c408084550b46140c2af86df0a2e07fc022830d18a6085c1cf89c11f8606fc29581fd15b101160ff8011026204042d1850309d6141428b8785237e085c0f68045066e1d1210bc39f118e2704159847512fa08820ffc0110076157422a85030a0a1b7c6ae852f182d040601d80071976004436f803b0aba04c4080862308aa138c18684eb0f0a140c27a916300ee106c28281ff16fa085c6ca41ff807611542ae81010dbe188c271830d09d65f5c24f86d50836145c5be8c5d07b207fa080c6df0aba00ec275801108aa14bc08084e315460c32080c6df1b52140c35984db020104c6008818f0022140c2af84eb0276157401d84550dbe04c41e6c2552c2e0c5c34041318abe115428b83cd026213e220dc0f92bb108860f1941711020b5411043d985a635f21e6cf1d1b4e2d7c7bf42b39b823d745af8f94842f1f8c2e24209996a310c0d583cc81bf0e9c19240459922067c63a403b8dbe160c31195d901f2037c01d819d0022140c260855d08a2549428b818d0412339c159403b8dbe160c31193870982576407c80df01120044281855f0a0a157422895250a2e0634003865d0076339c1ec8817083500ee2288dad13f2340c8ba8d69008a00ec10b465da70e114467846238b4600421ecc52f0a6a286c1ec45838022063c60f8011031a368c2c145e3ac523872260c55d00221b7c5a644379256208443b42cb80a6210403988c511b20b2a159c41b0566)))) (q (q (ReplayFast.packedGroup 6 0x8143d04817a0f641e428d8f30901f1b5c1128618817b1aec05e48078e465be2154c3b105511e161df87848fcf20ec4a6939a8fc75b241a743dfa1163cf428d9092845308a41ef437d85d20df22abc7871fae08a2223c3fd088d111636587870c8e59b422285568fb31f442768c8a8faf1d4463547cd8ea21d3c59b47c78d8229f2175c2eb045645d43e1c2ed069d17be2f787068f831b4416f96b6802b0efc00a892c8f5325145e7479f928a2db23cbcd471a8a4dc20edc1db065a075a3c6c94720e11e16bb49105174d073e34381cf09851dfe341868b0e0d1c6e9fb97e68c7b18f481e83eb20191c460d096388b1b08cc11e8fd28aef15dc2c646e187e657ba08ec05d15ce0472355c4a10dfa1bcca2646938a1a112c9a4468189b21b3cb0d953489071cd43a184828cfb1df4231465d85da456a31ec3e907ce3fea311c69f26c517fe07f870317cd17f63d5879f0e891716631966c8b331e6c3d381552c4d162e5e5901107ba40622c4c5890346067c79f45899f1606a477245838e0a20a22acd09307d240d2298c7d108d228841d64201840207ca296ce691bb114ae7538d6289c30fd427044ff8d461d3c5e944f9a1923d9428e90b489c3017414244c18dba322225bc7a30f2e1d12231c76729bd10a617b834a86031d249b2416f8e961e420b6d23302da05bc35c8300863f0ed455943018fda24e4415416f8d5605b60b68abb02da162c180816d02de12dc1c594cf02ba0c7c2148ab12f0a2b3a214c42916ee2f745a083b3107d10a61dd978516e22c743a88a0682df2eb45ba8be317b62b342d883b530ba2554881816f16ea2cfc21493a8860305b455d8300888f1d64983430182da111cc1a8301088f05b4231844709f5118e35784b702da1f442d4846308d21b3c1d6969f146609640ae8581098213845bb8ab1077641c4139882689c31abc23486cf14660574bc28b072e8e2e54353827330aa0352260cbad16ea2f8c5668b050ee60054ba844b782de5dba24ac72d0e6a1eda231c7d12f6e0f5a223c263032d0f361318038871713b419bccd30b110c062de816c84431d649a041978fa247ca0b6c16d032e08844148265060245f42e4430184ca0e2c867422182da065c1808221066e42321c5d17d18bd0c060b6819704421abc508932f0fa609945e8817118be431c86781510dbe0fa41f3903120b21c14626832d217a263c0dc843d110e134a110c5c90fa609943578a1117a2072c997419782da0c040cb8221066f479462f4221905208820cbc30102da065c19b8d41079a317c58c8171071a164c353838b0c822e8459883b90d921dcc3a8969a879b0c040b683cd0443088484943cd866e065c180816d104e1e2c1e68b890d4e2e846a086af02de284459893950ea20ebc1ecd3390fb50f366a08593170e08841e64337866e05b21e6c6df211205444cf90830e0a1bfc806909107c608fc22091ed0ab2255447788391202251431e43378fa60994b04430187b20c0487b8d41066e05bc1cd86c1164e2cbc2658b3086030f645d68bbd17c62f6c27385ab0d820c044aa91b721ee2e4c22d83cc87b3065c3eb97471a8205bc1cd8c4b164e2cbc95a8b30832f05b45d68bbd17c6139c6138773032d0f362148574832f1abc0cb8a1110764e544ad83af0ff508862e4893d23a1065e35782650fa62f441d6815d08ae15d20b7d34b032a1d0c27884ef0336602c04f8d0a82db05bc965816c82df065c0b78b6316ee2dd458e8b6907b21dcc273931682df05bc0b68bc5211e20a41108bad167e2ef45f1877309ce16ac27088fd160a5d2c5dd4221879a08845d78b4109ce0ba43a887dd1292250cb78913117ae574c6cb8b0684430ed4835822119da317c4d883cf18c90886835908d220217240e881d31e6e5d64717419782da05bc1108829032e2d8c5bb8b75163a0c341ec87730ea2536c5b686a30e221b143648b6f1b2e2b920cbc197175a2cfc5de8be305d20ed41be842982ba06520cbc3cd0b2610a40cb856b163233ec6ac8411174910a65a08d4129b62f3c4a289432e9644c4a994197876a44040ae8429032e2e1a214c747032e2c9a110c16f04422ddc5ba8b1d061a0f643a8842907725d1c5038b70885334249b88ae48443422c0a88429175a2cfc5de8be304421dcc17485ab076a1384849907106fa074c42a8e328853422c231842919d90f361e68b3082df05b4965976e82db209c223816f2116209c231816d032905be24a85c905da4d2c4e9819528ee13c427795cb039605bc75c834e892b12dc4138495219d12de1ec839722d1125641390cb07d20f9c1ee8495206a417c84f8bad04a20d841968bdf0a1a066c85b80c1023912561cb90f70619111e413976f2116209cbb7908f088e118e84985c9032a06740e281c91e7a38cc07196431d6d111ebb7882719da45a4214c3d9079a15ac0b68f88879b2e843a38bbe82db0f6462f816d07990f66a4b8b76879b317c0a883cd1c66349c61b8f3d20e2146c1da8bae879b0674071863110fe493c5f792391e7a070c83842cb8de20b2a1d6c6af23950dfe341868b0e190da611f823704623e7a19bcbdb1772164c5c7430d901e2d72182cb71076a2f7217dc15924190b2e37c8698858f3d547b585fd1e110ade85b90d30bfa3fba157c76510fa0434157422184422b32159c45508a21c2a158c2b10352) (q (ReplayFast.packedGroup 6 0x17440ff824f0cc2115409641ff855a569c3a0980b003a555a087c6870e7e19fc39581ff021e09ac3848d0d198109ae395801d0e661cfc3a08b7f17d6341c1f28cf2821f09ac0c7810f1a7909ae0ff801d04d62d620ffc6870cfe1c3408dc01d0235073e0ff81cf05d60c7600e912528150bae17581ff16a619fc05581cf09aa128c1138ae9003a1a1c95c831d0a5e17ba18ecb5301561b7caa595ab0006010c1fe8cf31a9e4a4400089c727990bae0e781ff064604b20e7c5a505d6073c58b801d03fe0c741a38cd719c10c7600e87410b9e1744ac4831d22b62d5218ec741063a5dbc68342eb83fe073c00e8321068e335c41682510e6617442ea859f05020644b4682eb0259167e00e874130160d3e17d812c868f0074343867f0b3d0c8600e8b83151e007400183fd0e7e4d54aae41cf8b4a07fc1a7827f031e1a3c3a0801d0e66073c4168cd7231a0d1a034d25700d1073e3a08321003a1a1c33f81ce8d1f00745c1812c869f06340c781ff074e0d3a32bcbf917ea0004512434f95ce094400e87330d0e1d0439c867f2aae5cbc332834f19ae1c1cab6432381fe114453c42c982b224420ffc5a5025a0074164832313f2330405d81fe86470c8c2a9c01d10590c8e16495a70aa60b24096953b044e0c8c32b8cc10176062cac280012ad22d1a2a9c2c9025a00742e785d108aa57ecad342c9855a04b4164818d031e04b400e87330d0e1cfc3a087390cfe1cac416870b13f212a452542c9831e00040c6953b044e173c65680df2ad232e45a342ad803a04b422a895104d7093c5a640ab803a1d04190894680d32c24055400b80a2002c6578c93187a01a463c41cf8e0e251a087cb4319590076087959f0039035e5a9829a803b449409681cf00060ff408780d7003a56dc2b2856716a6566c3a0832102f620a40068b3a839f035c399872b021e1ee426a81cf025a015463e41ff8316045a0e7c12d0ace035c399872b021e1ee4096845502f65502087c363018604b406b87b50f6600745aa867f0e82445c33f872b0fd2000c1fe85cf1a0e31546549291163e0c2c5a440d7825a035c00e87b32b4d035e58c801d818604b4399872b003a0ab406b84d50f72168c13540d78ba2174c09682ad0aba611c22886870d1e154c08780d7103e168ca5e40d78d1e043c0c6812d055a15742a987af003a2d34164807b0112073c347873f2ef217542e981ff18be035c06d8117026a00e2164c00307fa1ccc39f87390b9e1cac1d38242821f063c0c68553025a0ab42ae801d0e661a1c34887390ba21eec40f880909520b242b385a32bb22a9c2e38089021e19923ddc18f0b36172439987410b9e32b406f89e88aa7007469e42ad825a157461c8553025a1ccc395801d0f720ab43a08b67103e1a1c3488809134a15942b38a0f0f764ffa5b3c01d055a1ccc39585530f7204b42ae87e51052063c5b38c390b3617240e98c7c96cf1d045a9918d27fd0ab609687330e5600742a987b90aba173c1568b4d01be30e43a0880927fd2d3633f818f2ead0ab633f86870aa61c2c399872b003a0ab43dc46338292053c6204553803a04b43d78633031a154a319c6870b9e19fc2e88b53049e1c34b394553803a04b43d785530ba2174c2ae984715d2000c69c8ca918aa323c67982390c6657222a9c01d025a1ebc69e401d831a04b43da8b4302b21ecc2e885d30aa6114400e855d24fe611c191822700022d1e62a8a25191d154e09687b516861ecc2e885d30aba611c191818f195a2b9c93f8003008634e462a8c8f182205242a94ae995d2346c65c4b4380060ff4399873f0e72173c395824d062e090a58cccdd07d2341a584c0032afa565464349f7995227dc6614aeb993227dc6584ae980a601346124ae78e661ce402c8d1b0662199256cc6dd168d2a9e03e807709c52a8e06a8a4d0c3e29524fcc6870cfe27e2540c07d00f62542124c2490695296656783b5156117be0ab96150bdd286e66d8a1a93f314bc4fc4a33944e143a19fc3d7067e13422c6c58d19a128a63e9838718d1288663182931902463c1064a1ba3e217224fcc2b319c51f8e3f18348920327e44804a17805e0094016826715310baeaf982ea93fb37fc71c49f98352068c76f49019e5e067c7c248638e1a1c3c36586608e4f1c9c431418185265efc14c410f827a00cc08794f082ff05fc0c0803885430a844804371846a0dc24f2c6e32129271e11c82411f95270601f80431d81267e9088388928f5ec4c508b428d0b1a1494342a18542251a151cfdb20020a8c7164291aa8a212a13ec27d05221a624c7c03914a2613a4b0c54500b629624adc7270e5a151a2b1c95b2d9915862b185610125256e3258d24928f0a9470546b9a24a1ae249ec6210c562c2249ccbff105924b63d991748d73099435c8c6319021a62493c4ed0a1d245e844851d1e712406a8c8e1091fb01ec03c836d18b507b61df81ed2fd523ce3548bc091df292494d92430125193632687bc91b314642908f34918f1a74663428580aa016c14247c98b9a1b1c3e444278eb21ef20dbc7872e4e57d421381b6918b1b5cb8f48c18eb2289ca7c40218b9a008245bc25b077e5022450c4bb08921dfa443d3a714e9218e39a8510907f087c32696cc9057096c1d88d28900f1dac3b98b6681075c1c1da808315d245c440340bda21e4c2410280bc9037) (ReplayFast.packedGroup 6 0x1b7c35782df05c243ac0be81712cd6584c17a910b01661b3c2e4835d0d0e119c275877b239a1e2424f84ad2772209c383806529ca19844e0842d0ab6557428685490c06062c19e8d61036e10e4119884100e632cc47184d3226d10e682b8daf209a133c71541b79b3238347f484cf1fc904d609987890abe151a059c6f321d606dc1d0910b04ca584c0b882df2cd605e40be87d3075a119c09a81e901661a442e98c5f2ebd07a626e88a081671d8c1d0826502fa05c4b0981b70fa60eb40ba86af0d0e04d489382e308ce442c17a82df2cd605ec1fa813f138220fc0c591170a0a07a4059813312b502ce0328c5f1ca642ac6e390cb1fde10e439480e1012e069c0598c2b10a208cc422483fa692055c2af883f13d104d689382e305be13ac1348c5f219e196409a816c90371d643be918511dd06de17a82650742584c0b882df2cd605e489381750fa6209c2c1870106421d643f2877d10360d1c01b8269097606dc02e98470a1927de55b8abf158a4d0c56649e998be196486746f38d021a2c1d089e92a2a1bcc2d1931293e70ae436682e48de7478415c83a104ca247412580ff0de60b920bac2fd02ea44324f4c2650742031454e940089231244158838717c927460789720939b21fc2a8806b03c5271ea9c8880928316b44a049a5a54e1eba4a8c39729d6252c4a1889d2262271225cc4c31a6e12e203ac3b100ea006a391d13102c60ecc3918c8c928f449c5e6493d8822168c97a41b7ae4e016c0db49338e921dac392491785da1a623bdc77b0eb213ac1a349158d9649d48c3870891f7139c2d68c8c91bb0594ad948d991b255dc588862b16252366586893d1615230e0b1810e879b48140bb921f04cf099c1e648c1890e12041a64147828e0414a0c4135907e5774b638f9b026a068472948bd82463b4a45bc4550efe479a25fc6cf097d20fe41f81be9057427c0d58f4680d31abc1ae404d80d20134415408581760212443c3b51395205e40b88d9122d216e57d82d31785212e2759734907f4b9401a45d184ca1742406c80d006920de2199234906b058c8a04001800228a2408c001142d1fd600094908fd3000450d427d800209f23f2c001118114c600085308bfb00042fe46ab80021aaa2ccc0010b3119f6000867c896f000425b42cb80020b2a0cbc001032d0eb600083ac88c7000423147bb8002542a157c001055d1ebe00096268da7000436940cd80020332031c00100c51d160008c948e830004425473f8002386a39cc001199d0ad600082b48e67000446e472b800222f2162c00105891c6e00089148e1b00044f9470380025f4a358c001284912be00084ae8d3300049c1469180022b02347c00126d51a1e0008a988d0300048de4677800219da33fc0012c75199600094308caf00049b8453d800214f2319c0012d3d181600096088bdf00044e840a18002028208ac0010229175600095da8633000418c45d38002587a2e8c0012a11173e00094ae8b430004a8d459f80024e2a2bbc0012965154e00089cc8a9b0004a7c453780025122293c0012775138600093d28153000405444d5800224ca268c0010c0911fe00091a0886f000429b440d8002149a1aec00122a50d3e0009156869b000434c434780021d12190c00123d10a6e1cb829a863b1b1430f94fc82ff54540bf42fb957a16ac56142eb85da0d2a156c5af01550aa6360918911850a6e03f87f485333ae4b55426b841255b41a64243867a13441eb4227800258c2110c6c9116d07b636481ec83ff1c6c25d4083872e020a0f8c57723d5073e340870e82634a4c270412d8e8607c200cc7d10031046e3818886816302c439440e181c2216a08bc4ef0441043e1cb97848017051400540d78d5e2842061c7350d61030636b883e8157164c8cd91f70e26116c38e97730ad901a61cb82a8803b05242d040198b3a1032005c23306b9000e02088348003030c2d28003001601f400e812d00f215a400087330e820064404925480330074001812d00f201f42b488270003145c00e8a8100b6089c02b800100aa31cc6188d2f18aa069c21b400b803a016c02b87330e7e5ae4068847f143d000e2d281cf0032043c00585d50ba6064453b8b3500060074399940b104e20546268c468007035c343873310221a3c00180431a9631546a78c1118be00040a4843b0a2e0a6c5aa82ff283e21ccc098c6d19860cc4639400b803209fc0878003022e1a3c005831d015646346a798a1000218cc21d89f680170064087827f224a045c0c6868f003a000c02183fd2b2e030416f918d22aa002c000863300d1045e00c801d074e0d3a087c741031600642ea8281031e1a3cc05801d0d2217445218117025a308c5748227021e0b7c47d82fb22aa566c00086331c1e55e4575410fa24a030600e882d02350066348867f00320a6400c95a7021e0074343867f031604c412691250176030408b812d008e0acc41641318d2219fc14a801984d6063c000818d0e7e19fc34381ff021e1f942a9870b003a000c1fe87330d221ce42e7872b074e0a5c1218325003204b467f8517055a308c09842ad844e32e432b8003008618cc422883710a2233cabf89eb190909ae0e7810f0fca00743998827102a0cb40c6818f0cfe1a1c0ff81cf021e1f942a9870b003a1ccc39f87390cca12942a6812d08a24b7a0ffc01d0b9e))) (q (ReplayFast.packedGroup 6 0x3dfc04c81cf029e409420c8f1d02d60f8481a81d3203110660e783510831125e0e78351092e3c7425681cf029e0fcc7bf9025033a038c2ec902d023e14e481045d9a3264944b4b4539839e053c116819d0a710fce2a083f28b4310cc2c6c42f205e157e28190208a83073c1a88d788a73014c021842f282d12b670e8419839a35ca1f9cf1d039e0d441f98d7b20690fce0e7814506a20fcc70e81c71ae50fce31889c71d39073e0ce8fff08320fcc81680f104aa073c1268fa900820224048808d143a3f4c028822d09590fce7ff824d04aa106408f8d332042073c81b80890122023450e8fd307e6138c2388539204a0fc497895e48a733ffc12a8419049a0244044819d039e3ea4020808d143a3f4c028822d094a387407184ad8456505a1f9c6cf2a61047ea9686cf023d073e81b843f087610d48169021204a54b41f981ce88333ffc6d380e9049a3ea402080890122023450e8fd300a2095481b822d033a126c81784ad0876408420c85030325106620c81c3099f06ec78e44ad833a08b47ff80890122023450e8fd300a209347d480411b4e03a420c84ad282d133678e88d71d3912b60a1832d1e3910666d3824d1f5201040448091011a28747e981e704aa40dc116819d2032106470e84cd045612b2266c43f086a08bc81644ad81d23f4c0289416893705442209416892f067424b441981d23f4c04b95eb10ba2254a5b441381c65664318427d84fa06521a0c2a71fa60cc46b94329839a162a08ec64302390c2e0a18087287a2194438892b0a4208ba0f2d6491d39051e2528e1c822340bc043903502223c7428d81471d39044674e810d03ca478c1858e1d02220ca46d3958303124b5496697908653021c0f29033205e0c2c70e850d02a203a414e847108f240b469b92cd305a1962185d02f206a054404380e3051f18c442c95b283cb40bc0438e9d051e387407181e4851f07240e090351e3a146c0a341e582e2079474e81892022021c6dd82ff06163ea414787ed2edd07968178151010e369c07481e310fe493c0f285e31106494c0e08f1d12ce08be252902483cb40bc0a88087206603a40f18881196640b421e95cd246a38740e481c1223106ee74e815b810e155209ec0f101c640b44888e1c81db00dcb374087810e1cec78e81ab206a12a4816813d095a013c74e81052fee021c78e8e9d020a06ec6d3815b0e7606ac81a84a9205a12b42ec80ed20660ca481b969510d621bca1388f108e211dc81081e50dc2140c8128967205d07967d4822f03c90ca611a81e586563f4a076c0871e3a3a7408281bb1b4e1cec0d59035095240b4b4a886b10a603b20ddc0871e3a06ac81a873b0bb2067466f967b2b0612c41608fd3037608bc3a08fa88377021c78e873b1d3a04140d59035095240b409e84ad009e5fda0adc08709362fc40ad81891b4d056e0438f1d035640d439d849b17e23a74082818d20663ffc254902d027a12b4027822b08f25fdc1a99603099904f6218815a810f021c81a81af034a06c470e8f7f20320446086832d17e20e049668c36810f06ec81780870a2e14fc8128e9d007e04cc2198053045604442a0413381e2038c81684a91c3904460ce80870a72044466f813d1ffe16341208c9f206e571c09985a0827b021c29c819d19be0554399833106521d9c7e98235206e17f4b0b4087810e40b425481bb205e021c8168219033a044409e81551d3a019470e80e3035a406419e858d03c9086621984a3204907967ff803f045600768ff886b003a2e5a043c19d022204f40aa81bb205e08ac21e81e50062021c0328e1d034206b47bf9019067a16341a0408781e2055474e803f010e08ac25880dd0dba12cc10c833d1ae50866812805321ae0a7c817843d19be3f4c2c6884311d6225c36f8219197a32249ad41e5833a044409e808700ae079480c81a3035a3dfc70e80a52b624b94c22803883cb06ec817843d01e20674088813d02aa3a7401f808700ae08ac19e8fd30b1a01444218845112e21440f28e1d03423dfc1a0c75301e23a7401f884510a2369cae685e7206507960f2809d014a369cabe8f7e83cb037401c829f03c904460dd902f045604347bf81a10346387480c84ad095212cc8169025087a014c19683411ffe3a7408881030066337c2e784630ec6211c116820d193d06ee0ce8413083206ec80c8fff2be657147bf8103067a068474e8fd30b1a387402884ad095212cc816902508623292256c0f1095240b20ddc413203210640ab819d206a06bc0d28e1d1efe04349cc94ab0a5206ecac1818b222a0f14c1f41bba04a145c81a81af1c3a06947bf80a5033a369c5f88381030e0634bbc9033094206ec816441988260cb480c4413834606c47bf95f3206908ae0a48e9c827f2fc4196858a823f1224be3811f0942119caf7945b0312340208fccdf0912112c319827d0e820eb48088fa904c612b402e8413204a0fbc267808d027e3a74185811f10ca21ac467888d2b163f4c11585fb083210cc817815917e1133e244844b082600ac07e97c711a22fc2256ccdf01fa0eb413187411f5209f480886332f8e5eac3288acb1fa612b490380571e3a091c74e44ad99be1d047d4827d20223a741238f1d02aa2fc221cd583094218ca1aec6af102106de129815d10bd02ce73691371cda391a039d1270de605d413283a10fa6) (q (ReplayFast.packedGroup 6 0xfc4021843100b2383411980571bee051403d80651c660fe4704943704fe0a2c2eb80f31aca210423b92ee811b015c6fb805b1c861474725835100b21df41a582f513c21cbc3dc82ed05ce0d141d785211ca6147c29181451c1a01dc61a8c2f1866023424f95d90bfe1fd4377962104b24a5470481e703f20c241819134811b016c72180571bee147472580790a2e148472996150eb21e2c02c8e0d00ee01ec2388c35011a38ac0a282330162390421783f1134e100446588971152002c17f80b50d66536c2fc865708be129c1728291002203ac6b240b580b2383403e92951c1233dc6bf82d10bf6346400840b180f258543c580591c1a015c6fb84111bba0d0c43688a900160bfc18392951c110296172801081374edc093408d8a2e147472587b52c290226229822d086602241188e2b002203fc0238df70a3a114c07f80471bee0414adf4089886608cc03280b1029200f4c2840878bae1e52040c5ff1c91017e367952c8023044402f80110b22066a008d033011a40bc74e8011205a04446d380e90456021c281902108ee0a7202fc09b1efe3a74008902d0222369c074822b010e063481984790539004604d8f7f0022179c046902f00be3c7404d8f7f01125774294801119be1414358405f80be3a740888da70456021c0409035014a14840859024814b0414092813710e502060438e9d00be04446d380e9095202d470e405f811a40bc04d8f7f00223a7422881111b4e03a401e822b010e043470e805501f212a42529035204a017c78e81050a42554443b816b012605642f3405f8112026c7bf810d1c3a02942549035011a40bc238841b01f20374008845102ae017c10e8081023b166c693410d802204446d3809b1efe02348178089010e047478e95dd021a52ac28b90252c52217446989eb0abd04760888da7012e3a740748ca6816b025c05a885110ea5642008ce9d0222369c07480890456021c04d8f7f20660234817819b02b63c74aee801115920a74c1684710295044604d8f7f011a40bc044811103163a7408e91152bba3c7408f84a9061640d208fc08d205e026c7bf80890316047488a95dd1e3a3a74043902d01e2590a08ec09b1efe02240888e9d0312560c04f8087023a40b407895b302063e8c0c3411d81363dfc0448cdf0222062c819818901ea59ec043858b2bbe1b4c246865882233a7470e80e30456021cb2f409b82ba0234817808919be054c07880e901c640b46d38e1d08a21284b3d827d08725492046ce9d011a04cc088809b0b1504460438111065a047a088cbf101373a7404d80d50222369c0748087023a047eb218f1c823b04446d380e9007a0234044822b010e25f4ad9829d1b76041c7bf818d206611e48168219246a505c28b835918de3ffa088c08d0266021c0c48110813702340998087013604460908f7e8137153c043808919be063474e96431e3a51dc4d0875913490236044808d0a2e40d428d8f1d0a9e026c6d3811f1efe31bc2f38110813740d41158087011a1464812809b03c622044338e9d0a9e06dc0c58110813703c40718147205902362a7808701122ae4046822b023a026c78e81691efe063409f41699d3a041c0a9806b2b7d054e0438121829a3a7208fce9d020e021c60c409b810e026a08ec87910e223c44e6408da06a021c04490330222459cb228f7e8113023470e8153205a1294044902f02423c740468e1d023e3dfc0e490350a3604746d380e9033a20dc812411f811a38740a9902d023a369c044902f02423c7425290250a3a2d7a08ec11d02a640b208ec08d1c3a0474044902f02423c7428e822e823b048478e8143033a06ec438887f02d2023470e81bb10ee235408f84a5023906ee0908f1d033a026a0b4d193205902260908f1d011a3874044819d02a640b448881591d3a56440908f1d1d3a04147ff887310e2219c43f9593202205a40748da7031206de0518f7e82d3048478e808d1c3a0f842f49019038e3dfa0a9c1211e3a3a7408280f1033a56ca090c1211d3904f628c92348243023470e81cd2032048407880e9205a369c08f813d07ba40440c7850c827b02240ab813c824304840a4819d03c504860468e1d03823dfc4498880811b02347bf812103863c740e5903501c60792090ce9d024221fc927808d1efe06ec78e819d0b1606246d381b713ad04860a4808d1efe06ec78e81c50c6240d204dc92b1d3902360a9809b033a3a7408381211e3a023443288ff10f640d40b481d117c106de1a0901882433a74090889310e504860ce812082a7278c42e8869011904860a193e6823b40844f590248113133c04485411efd042e2528d348113022423881cf033a053c085884f1b4d042e0628088811b028c74e40898112073c0a78153033a128c259902d1c3a0aecacc91928113073c0a7819d206a022478e84131c3a073406d9191203251b4bad408982ba054c116808d0112067409081d7094a40b4078810b0856145c08e902082d7014c11685a123fd054e0ce822d039e40941f98f7f092e369c0b581531c3a03a402981b7206e093c7d485a101d200f40a791ff10d6572474e41b7839e0d4411684351ae60734266415381d200f40a7805327ca217442281530b1905ae24b8da701d200f41f981cf029e3dfc812822d033a40cc0b58e1d27ca2174b0781b7206d05ae24b8da707e6) (ReplayFast.packedGroup 6 0x12f407d8029115a0ac434b8027004a07f210cc05b00aa18b210bc0d5140a4b0c51a41fd830e063488441fb804e009433d41f9948a276c1df899683cb202447e41d3933a17220e8c59b09da500c1d141cfa24e29a20e6c985241625ca0e4c05b00b22a4436a935e838f016c02c86d527b907161cb881683771de47eb41b786c60baa0dad1bf0b91061602d80590d964f720bfc05500ae22b469f8209103e335a052c6df00ee01ec14f82d3014905aebb0909282d306bc0d58dec82cf467c25c40d186ae1d243b78397127e22ec49b879307da60ec87380ef08825caa063c61f01a24b6a00dc2d3072e1a7c3e586c304b60ec40b387db0e2a1c6403a801b018e22c448489192e6e115c8d4416784b61b0c3e5894b12862274484913105565cdc39080c7098a5b820a3c0c7028d059622f85a3262623040a9415b8e9a1d2c0038b4882a7031444c414b80aa016cb944147898a4a8a0a2c6c9030904fe35787d1102214c209bcb25165904ce5928b5a824f273c1cb89b6824b03142d18411113104861c987552edd047ec2c85930fcd04468938587104d043671f81a71e99042e4da838282133e0c0d2905e81e70ecc9d440b5847a090437340b38f12301434840a781b6170c1e581672a2a05fc21290ee81031574006407390661f6a014d12712fe02cc562802915362ab2014c0731562029c567802915522b341cc80810b2902ce0398ab1014e2b3c0148aa9159a1a8c2fa4029814e2b3c0148acd00e62ac40598ab70d4e02d4562874f14b20e5c65b87db158e25246cb945d1206035430d876b30760b0c0b78aad05ce03461a889b8816b2b340598ab70d4e00a40538acf016a03540688d97158d03463b885cd00e62ac4b8387d729ae2ab205acab70d4e01cc55887490ed65cc40fe8ac6816700a40598653158902ce0538acd00e62ac456783971ab20ed465b815d128a2b1c902894321c244c4c3591db18bd029e01480a70163168cba340a7959a00a40588ac50d4601cc5588397156e02cc55483b104b65f043a786a30f9e154c39584ed15722afcc4a87f712961f2405340b380520f44b7187cf0d5e098438d91f4816301cc558839712fe1d8c2f880d50e9202c455682170166194c8748ab6816725244a188a5120644c491195d303ea2aa43d097310c365c2456340b192fe2a6a040c97f0d4e1a8c55b8ac50b461d72014cacd00e62ac45648007155a0e64174945f1286438489895d31552020404380290b4602cc1bb80b1157e2b3c414986b0ad61e5a059c02915922b340398ab1000e2ab4a2f89432262574c5548a5901631f3c32b402995922b340398ab1000e2ab4a2f8943226202040438abf2ba62aa40148ab70cb202cc52c9733016102ce55b945f129e20f44a19131129222944a588db00e62ac41cc82e900521a7c4be89792f8a0ddc339825f04ba059405980b507da06d41a9835530c102d616b82d52b660c3c1888355108232cc8a288311a3a0ffc0fd40b388ea11f453e40b195522b3495a974d2dc5021e2cd96ac81032b240038aad00e62ac4566945f128644c4ae98aa912962424924839905d200a434f815d06f64bf412c8673075e296490b87cf0f0624c4b7186db158e20b400285a90eb21ce435d86b5158a27dc664857b088d01ce89383a100e62b24040910a80e7021c5569127159a43ac0be897f0de6196455b826507422afc0ae80732f3a062c3a8839b1d66402c07795b302123052044c32118bd021e4bf8a0c81032b340148007155a0ebc1cd808107922b3a040c72512661dcc06a8321157100a63a880071559002e6ee800b005238cc02b80811a7e0a0c1c089e08017002c6ee808180ae15546fb400b80ae37dc0a1836f00f201dc03d807d033a34fc01a828303c22f942c08ddd007e002c715805b1c86016470680571bee01e403d8c3500ca0cbc19385d308c60db43c585fd0f5a395472582350a3a0bca014c05b1c8601647068029010e382494a85d7016235943948ddd011239041f880b3046a08c42018e55002211c423b80808167016c7218e41085e015ca448df68113016470685eb1caa08d404440b1810e3824140808d87d20042044c05b1c86015c6fb85eb1a463952043cddd00b2383402b82471bed00a602c8e0d00ae37dc6ee80290e5203bc0088281048e3822014c2ff00ae37dc6ee89ed10d623244298867007e050c1c9800b1c56016c72180591c1a00ac03283711caa00a47048315011a210411880110162390404380591c1a08c4008800b1c56016c72182811aca02cc044967f0f6a392a058d5ef0502297a046c05b1c8601e403d8c35085e10cc7208e4b0bd650e429b402985fe015c6fb8ddd13da21ac446805927823832005c0571bee002c014809b1bb900a601483e71c65010e03b807d09c60e8a014c3f91c120d4413f94228017023400582ff00ae37dc02d8e430a3a392c28b8351005203443c5877d12d6010c720966f1859023602b8df700b6390c28e8e4b0a2e01e4046400b80ae37dc02d8e430a3a392c28b807900160236b0a878b0119002e02b8df700b6390c28e8e4b0a2e01e403e8e490ad2016c721805700b20d446fb8e0d046605143c5877d00160d2c45382ed12be1212021ce4900ae01646fb805b1c8638341198145008602c40058485114d02c6724805706a201641a582f513c20bb41ca805b1c86))))) (q (q (q (ReplayFast.packedGroup 6 0x52c2d2800101060ebc5208397079e265c3c287130e3e4bea0a5d6c5075e052c0008a3522fe257402c869b143e46fc8e08a5482975b141d780010296020c62893a928ae270a041c08314d1052e0008059275226ec1d483a714820e5c6ac8ba71fba28e40e8820b1f69049e3b9891e800329bc0db8001024e008403b805b004e009402a805700f601f4271814b08e214ec36c88090b8e061c07388ad12da0b94062898512e20b4c1d88f751b3e1c447094127903a207c0bf9793103e049c0f2417f903a016c02a853b004e00940c3817f0051049e093805900ae1e0c1e987c2824f00841d3881d0de21f3c02d80570aa60bb40f788092dfe1514093817f131225c40e28974824f0e9c03c807700f601f45f285850afa602c3a0819a8167049c059839513e904be4f782d31321039e02c805504c20b32059c39b024d02963be80b2800329bc00094e9014a00848b1807900f601f4c1680e70ad2198450f8a5515460722073c4d900b6015429d9163238616a450f8a69146a28143228a4c800300840529163000201e407396150a06499a073c0a500b6015429d802109b260b48b1812f01ce16a450f821714d1039e0108001014a016c02a86a9305a039ca74812f2c5a1d8c8f782852cd21cd40dd8295031e095a0ddc8570a21039e09786a914f6136402d80550a76458c36c80570e1260bc07385a9036700d4014412f8eee4aba073d4e90f9e016c02c80e7056e127c38140e7947a282c5468a2325862a22052c0a5000353a4010807700f601f40009163025e138c9528a8d152a28ac006812501ce29fa097c05b00aa14ec000802109b229ecc1680550016015c07d8989034e3d92000d163143e53a452a802100b6015403d807d0a7628d4000922f24162974092800d149a039e32f861d0391000602d80550a761b6450f94e914aa01e402c8027004a015c7b290b501ce06cc2909615001a1e74867983714ba00a4409849f0dee1fac000818681cf016c02b84f8814b008403b807d0b46138a010c0e714de016c02a80a51ace02940e7802114ba07ec0dd805b00aa26640ee812f0b520ebcc2e89591212075435081d321fe29a20ead0fd1429074e167805b00b2145430d968114aa186c02d80590366169453441bb814a07e401080e714ba1f5434f80fb03ba1b7409785a9075e0c0415481d507260e5c0dd81d3071a08645b741fb814a016c02c805515b102960e7802114ba02944cd41f9839e008452e80a500b601542349671133504be02d8055025e59c2073c1cf01ce06740db8027004a015402b81dd0b76061c69f41c980b6016402b90b91fd6147416341b78f060f2410e40e78052171c0ee402b932202944f74021839e008401580e70422072403c807700b6015402b807b00fa5f9c09781b7232225ec141898c836f015402d97e7025e11a40fc81b713f6264436483c312e235c426589d8836f015402d97e7025e07742d4807900ee01ec03e81fb076a06dc4c68aa11ae24b0c517421181ce0084108805b00aa482cbf38a19025e0ee44ca42118042073c0e4c78324f106de02a805b2fce04bc4d98469148a482c50c86a70d2e115c0ee85a90d9e1f144e488f3039206dc54186c70e9e267451787750fee139c94f839311f223dc48c892f04b60b9c1c489fa81cf00840e7909b1d76016c84c843100aa002c07386df0422237c269421180ae59347a3402b8042073cc16805500b65f9c097802b00aa016cbf3812f03fe002c84d80e700b6426402c8fe100ae3d1c4d6807b030a316c5468211135642743da8cbb2a9207f61d386ec805726b41dc83b700562a920fdc3c1077a26ca0e6c593106906de2e585cd14e502ce02c8057036d008602d8055004216a425d402baea62622010c021039e016c02a81dd24165f9c22b8469005602cc0e685c1042e287a0e6d20b00f201dc02a805700f601f45508a19148a1d2496185930cde28bc4a185c323ba263450185708167073c010802b00aa016cbf3846903fe482c32780b314322914541899d0e9e4ad451740b3a416015402d81cf03fe193c01587d52fce11a40ee86df0b8260dc07d80b3039a25d44bb8645130102ce3ea81cf00aa015c0bf87ff26c207ea015d82d14d100860e78021305a29a41d7920b00aa016c0ff861b2fce11a4c1686cf18fe0094015805703aa4e8c3b5874912ae240c3c787910a9e07f44ff80fb27ea4c9c5c384e5131602ca0fec35112aa20e48cd90e906ae0e5c4dd980713b5075651f8a132336484c3fd876914c90746adc888913cd0086905805b13920ebc0e7807900ee015403d807d03fe5f9c32784570d2e11a4c16899d004207444aa883914d203ec8cd9325146d074690987fb0ee6288a010ca15141627fc5048b870ee21b14909874f0d46139c4aa969b0042246c8db839305ce0dcca8293a113a9073e0ee85a9039e1f540fe8829104e07541d7822f03a2482c0e98a6f00b60154bf38d7108ae28d412398650ad9091e38e84e70ff6466c5c3422f8faa164411585bd074507560e781fd03aa0772115d20b01f5087617a925484331dc4362921316f2276c8cd89d483ab016c3ea8829104e27242d48a6f14aa1dc410c802903aa05740b8810f13c1086653785a900aa015c0ce88ad07760e8c0ae85910af64d5c51a41fd80b6015429d81dd100a20240e78a7b0faa016c02a80570432) (q (ReplayFast.packedGroup 6 0x4f41844053a11610cc0298017027a3adc11c8b731f12041c184d5b303460906196907084733adc00e908a8467410411c8240803b00fc8208151003a41041198fdf067a1e32120c2411f71005e75b852f211614fc83f843302a2145c2a895bf11ce005cb2c4307867241c209ec0f101c60c1a07ac43d0946421a04ec277002203d404e8309094a41fc254909301ba06740778311083604f48454311802203bc254909309565f1c09e908b18e23d4209ec43302790c26254909304ee004418481b1035641c479e830b865a0fac820430981b600a215ac5eb07e909de68482768513342407880ef01c6421c8088e3304ef09dc14485d4848341046848233047a09047ef9011056a4252183d087095238ca181d62f2a690c061988fde856b5f84a1a82b485e7114c26d802685d71acc3b184112a26491c22f85a30ca6126490480fd08a6198c01385670a190b9e36f87f285af08fc07788d685a3112c07f8046859b0eec1db83b3160e4e945bb42c78f0e0b0e17c834680ef0f2403b9108857703c4ada413785be09841e797a5064a5f72099c13702650ade2d69878856313c417e8346855f117c38642ab8b5e00a2148c2910553449c5ba4291adc60a442e08b6285230aa406a858716d229ec14842a994f600a4498881f16e20aa42c38b6885531f5408f80072edd0456bc8811503290a7628789a30a190a568668f6b0a36434a148c749301200a2145ccff0aa645d2143c7d52edd0a1660b8b6e84fb0e6c503421b89d61d641138bfe8403086c10042678b52305c62f40bb81ce14da03cc2632db500c6018802d017601e212fd6ef30a64f7212bc6df05a62362123c3851c4e0f94b6b422f822a0642115c55730522e8a114c3bb063d087e2d48c5f0f12258210ec2ed0ece59543d742198f12118a10bc26105be0f3c06d9228842303e436940a5814a1d02105c7510d4e24ea09fc6cb0c92087c9ac4129828647640944001800204fa053c001014d02f600080bc83f7000437941f98002206a0f8c001079907be000826683cb000419141dd800228ca0eac0010ac5074e000856083a300044c741cf80021f9208dc0010235072e00081f082db00040b641c980020aba0bdc00102f504b6000812c838f000444541c58002343a0ddc0010809060e0008182836f000411441b580021fba0c2c0011419035e00080d682ff00043ae4049800201220a5c00111a104be0008690824f000455d40fb80022a5a073c001152503960008a8a8167000454340a580022a12049c00109f5006600080188107000453b407d800229d203dc00114e101e60008a6c80ef0004535405b8002298202cc00114b5015e0008a5080ab00045244045800228ea021c001145900e60008a268057000401c40278002024a010c69d2fd9002e8658bdf216d00068938a690002008487589e08003071c005836f016600044e1875105d229543b89686804b1dac161400b94d2008400087f1014a209c012800b0ed60352012c05500ae34fa005c02b004e000402a87f1014a209c00582ed004a016402b804306960d444f080d500520e5c1e793ef13360fb43c2828701ca5702021c02b05da0cbc60d402b804e000402a87f1014a209c17f802100ae01147a381231d75009e0008025076a2782012d6a50043009402180790b2201f4010812e804b020c02180790b2201f401080fb00021fc403b805b004e009402a807b1052117c01582e504c21b7489980e703960d3a015c3a7018a47849ba802a8107010c03c859100fa008435d80fa8043020c010407d938601e44f0812700861644010807700fa052c4a984b50d6e138a0a5c127074a00043f89200824f01e40218127025f482c07dc0fb02fa2782093c0010fe220a4010807700fa138c03c807b024e052c36e82e523c204bc008414b88be016c02a847f098627d44f780b316de16a43a886c10d3e4542093c45f00020084262805b00b21b5423f861513ea27bc059861b0f8d01e60ae8001004201dc02d805900aa01f41da807913864ea48bf895d238229540c284e308be1b5430c84c30ed25bb2041c7612b7a515c37c8aa680f301e4021800102ba043c6ac85a90b220ea496680fb2222293203cc0430b220ea403c8007152a4b34115407980860e9c2c883a90ece008403c807700f6066c06280fb094e127c88a87d10b02533c18d87412c2a447c3da8b4e8087010c0b8817302ba00048938a3501062782021c043024e16a40ae80010fe201e403b805900f601f40a58be512ee06d44c1921312aa47548db89890ae20e943af845b264625ca0a5c5a902ba00042bd817d12e20ed40878989029645fc4ae93a330ba261a0a5d3a92f0625ba021c19d024e16a40ae80010fe2016c02a8057008615ec0be82b1075e0f5c86b800113c22954087871714d2255488193a92f06270a021c19d024e057403c807700f601f45f2814b02fe01ec03b819d00ae01e402a807d09221f4c00087f10042129c24f87ff069a0b2c02186b7105105fe0ce85a900021fc402c81b5146a29543b89357265229a422d85a71409052e1dd8000824f0574000805500ae052c0dc818d02fe0eec02b800100b606dc2a28a1f024e28d20dbc001036e16bc51a41b780ae015401a81b9004200043f885a50b06209c3d9863c82ff00842ce857f050a2a9a0a5c02902e22784b62817302ba) (ReplayFast.packedGroup 6 0x236177980b011a0a040cd408d8fa613f4071405f870e0bbc8ad805f00ef05c41968c4d0365017e4cf888e80170bbc3e9805f027a01dc04496a9011a1bf435582650ba245941c7915b06a20cb417f816d0fd215fc01a8c5f18563b4c8a3849d00150236044808d0011022603b808901d901de3c182ef0ece1f4c03b8346827b1f4c39540fd904e0a0a076d201104d02261b1933a80bf4b2c22882ef22b60564c05824d004e03f40f287670fa615a4206808880830d7c1b08026807f00fc02089c11d0a03b42f59247007e010474289c101da17ac2f6803d1aea0a040a6870f00be1c22076c13d007e0104742803d1aea270452383251d16050414080ed029a017476a97d1149e3b1a0a0c03f138200f46ba848f1da204f49528a630bc20e4c0a0414d807e0104742803d1aea270462b8a572a5a202c22785eb049e0fd432f86d50e8104f60a68011007a00fc6ba813d031e355a09ec157140205343b3803f00823a1401e8d751382315c768876114c6164c5188007124e295c22683a704f604f41d64157829a001c9158a56829b00fc0208e85007a0a046ba41418012577c53189bd024e28c40fd8593140104f6bea82b528b504d6275852681db03b4af7411985ee5e8a033c06715562ad207dd5151441022604480b782fa03ea044d1e50112099405b979d2e7620a42ac4089ae76022408c40af887602ba08cd73b04ca5e7405b882502322fc2083c39b020d0466a7b82652f3a5cec03082932bfa0e241c7832d016e0cbc3e991e5026a04648ba4135904a05f40cd82690a8e317c2ac4119836a0c6208ace691b9606ac296410790460022082c77309ce4c2c4a187df0cce19ac97640f5a2ee0baa078c5c9219d038e3b385d30cb9034e353845b0399033e07e814a81970e5cc354031874e00c201dc3bb007502de3e986b8813b098c100407d8fa60ac2038c4eb026901be3e7873e80c7110c0314053b05206da016c5650ace009a00ec4ab0421005e41388150f02328a009c7cf095603e453d8c97090e0842004c0cf0026002479e83fb1d6d004e0048f3d1d6e0414ad980132116002479e851d20fe005c1ef40139d6e002479e92630026424c0048f3d035600a2009c02d003a004c84380091e7a3adc0828141007e01bc0ce988b035259ac83880110966046483f886b090a08c411e8fdf06564102016c0091e7a3adc7c4819f0aa9007600e802d0026421c03780d300a501be75b80090aaa3cf2035cda101450076067801d00e208b4009908700123cf475b81050282046406a886b06b62384820815906da001c269401d8026421c75b80091e7a013c0788d212c8610c400e405380123cf40d490713116067c7c48c4d0022578c1608fdf046206ac84984b320fe03c475b8141007e2fc447587b513c9004e00984a9005b002479e8eb731161552009d09300123cf4009907f0a4200b2009ceb700123cf40d5964301c6004a016d0931d6e002479e81ab19d1007683f80178966622a009c4a51c65002600e8eb70026422c0a8801721260024719816b051d002600b90931d6e00740298f8900124b340164053834a0532016cd2703825a8462f401d802603c407480e3210e36d4719809d0912122c2864013819e004c08381e31d6e2204433887f249e004c00495b30146003c7c480cb2c4638ca009c009002e424c0ce81a52bba3e22004c02d2116054428b8013210e10f42a888e924a6219c441843d01e2054400b90931d6e5a548c980090362090400e4013802641fc252801702d604ec0144013805a422c0a880170a2e1054219855111ce23a44678cb313d6105c83b801300a6421c037806b0ae60352037c471091202dc6da406b80a6421c28b802d211610cc0a8855111ce233c20b83ef13d641dc20e88ed00d601f4ada406b845a18a411982d1212a0044af782371f71014e28b802d211610cc0a880170aa2239c467841d0bf627ac83b88ed11c210548af8d0901e20aec269822d0c4a1b7c84a877b21e500b60838017212600b484380f100d614cc83f85290a6a145c684805300de1d8c1a380f5005206c418340f5833a07048c98f891102219c0518eb680a7005c849802d210e03c4035855d0ab614cc83f853502ae145c0378053002203d40d8830b20e103d60ab85350a66156c2ae802d210e145c83f806b01e201bc0298329005101be00b90931c6605ac41088850c61014e83f8c6119ca545c128824b212a1794820941b1f7100b6083807d0a6641fc28b802d033a055c02981e3211e21fc28188cf13d641da035c53320fe14d40ab8517002e3424035806f086210bc84390770a0614dc283908f00a60bd417b80930229033e07482891b6900b600b9093005200b4bb0407d81de03a407190111b6a09dc7194053833a005c84981e310fe221492788910b6615ac7c481c3038241c47198821019e10d4152909500fa4042016c1b1034a41c47c4832d189a2fc200bc017005a41fc0298b73065a3e2483884b31c6603d4083c1491d6d03d642a82a70601014e016907f096600b483f8053211603d409e80650471014e820814f005a41fc09e95f31f12014c0f1887f249e12cc9f28e3280a757cc7c481a1096638ca016c0532be63e241849041020e06740d081a32b8a38cc838802d0b7e0fac008410780a657cc7c48eb7020e04f4ad9430980a657cc7c48eb7020e))) (q (ReplayFast.packedGroup 6 0x73c0da813f0fa60e6c875817906e60d1c17181d30a52120c02b42e38f6633b42e482e30c790dce17a807885c70b84016421b80f206d41c9821b02da09a41c8421b872601e40da82e30fa6086c885435b89ba6092171c2650d5e1f4c3f480d70ef50a1e1c98079036a0a1c13281cf005a1d64190816d051709a42a6428785c25ee45f84205934205b20e7c2e3248906d6581807883333e8c17a838904ee08140e74195909201e20bbc18500f104fe03c8393024d01e61c9828700f202962cd876709da3084a6782ed13a612bc34c856880f30e5c5b48287000e0e5c5b88177032a168c03c828703fa0e4c0cc813f0b520aac627982b014904fe3578177072e168c5ae828703fa01e41c9919b242661a45b78ae50846098416f813f1b2e60ac4318bf10ab212a42e180fd245106663578397032a168c5ae8177050e01e4a4b919b242661a45b78ae505be0d6c4858011100e0f6c3fd4195850e01e41ad8195072e05dc0cc9497050e001c0fe8b710ece0e4c6a380b106ba2d7414c919b0a263084c3483f506e506561cb8287000e06545b84199872e0a1c03c800716e22684c1581951a8e1caa0cad747061905de03c839716ed029693686cf13a643d4013842109ba22dca774079833206d43668a7b0f9e0a1c1cb839300f22d7461480d500522d8c3a4980916d2533c27681950b360a2c0bb819b014a448a14cc4ef09e20a6401c407980f206d61ce839716e106660da828680f31ab436687cf050e0e4c03c8553050d01e606280790b46066401c439d800e0a1a1ccc00703f50e463ac854c871f1eccb038745305504162d58104870f0e5c364838716f2250c38987dc871b24fc4aa839927d64864883438984ca1ad432a91832d4d0e1e12d83bf0d921fe21c1c3a12642018407d43818f4e1cca1bec80d037d049e2cd812686f71dac4a48957261a51621b9c63315c90dc6b47893115c9020e983840f01050ae634082b923c10d863ab864f30610d7e2e18c0286b730a4c154359b05600220b2c77d02c90d563ac87630c19003e0ce95b303c6003cab141998cfe06620b4c45502b2009a086c16902190c5e18b819a8497449c1254107a24e041a00bd127002d056e893815a8267449c099434fa24e216a17dd12705f50d368938938868b449c6824343a24e160a1a0d1272edd0c36893830c8673449c3204335a24e3502194d127184d0c8e8939792863f449c57a431ba24e5a7218cd12716290c4689392ac8617449c5d94309a24e208a183d12715f50c068938ae285fb449c5ed42f7a24e2ef2175d12714cd0b468938a628583449c59142bba24e2daa15ad127167d0ac68938bd4854f449c5f142a5a24e2e4a151d12716090a868938b848507449c5ad4249a24e2cca10ed12716a1072e8938b2a834b449c587419fa24e2d22025c051009e012c0d28ed881db067c0d280ec833f360c0cf8d8a81d703ac92c40b38f4e1ecc2cd892681270bdcbbc979f012615fc0594045808a618c0e5839108da11bc17e802a824711b4237824881fb0f5c36882612fb5033e26e84be814322f47b4403b98521abc05083a7019e1a2434687e90cba0d8410e9127104e1b4417f80fd07ae00ec75d8f471056048a07ed12701f9033e89383a7014230a406780fd904e002a067c3a70cba449c15080a11852209c1d382030d5e0bfc1b080cf07ae00ec1518ebb1a2a0cd47a382832d6e199407e812285073d1c75d8123050612a441540cfad1a116406787c085470bb43b383d700765b243f18d1501861ac2150d127014230a441383a70d5e1e1c32e8361054205ec3238ccd0e0d0a86893865d1852209c222926d0081028610187830aa65c543e786cd074e0284357876709da1a3c0c840a18d9a1f3c35780a1007106562cd8194813b0bdc04e428f85d21f144ab8955125e20e4334427d8ea20ee413e42898d1e0822140c223085109ee89385b1175909de0bc910c84e7173cb63426384b63ca212fc3e32011055e0ab83e707c20fac80041bb83762d720b2c96b24ee0152033c6d902c900ee01d80668497209c3c0881480b7049cbc4817d0af2016a0e3c59b0d320be417b81c68493039c34c424585d20f041bb4241b052525a001c0030c0108f6afd82490cc108e61da976484670ff426294d3120e1baa112c19d18bd084670883dd1c2508061d0800883ff0f040b1837c83ab1dbc2738675056d044e3b7874d05d22502072c74305ee044c07241cd805a09ca0e1c25f0cb5070681e8809207106ee1488ae4836f1a9cbc641b58f9e1caa0d9c1fd15a505ae0b183970b5a23ec4a194590cda05aa0d0c2a1054505ae33588b482af5b441ee83e31fe505362258b4f07e905063bc8616827b1ec4b0b408b8c96023c04586d7118a075420f8225005503b60d58d7681c75aa40fd40d3872e034a046c777001a4b5a03bc15d021d017e3ac87bb0efa12dc3de400b85de002c02f870f0b1e023403b82ef00161a141c7870f06fe0e7435796b72cb6318c98d86cb10ae027c33093f3089206ea046c05f048a01dc177800b0d0a459438787670fa6456c2c78159004e581c2e940778016017c387873726ed017e45582ef3016017c140819080bf4c84177980b22b6002c3b387d3070e3134196805f011a01dc21b86cf0c0a12f40ff80e308ce57bc39340e38fa61d9c1778437234501de177807722b5) (q (ReplayFast.packedGroup 6 0xa8c57b8af125862bb20ccc21313f906463a8828e81a70ecc0694181801611ca0b8c00b238905a63b1893c81931f3c064415b86e60ad20acc3a705310546005837a829b12040a641458e92056a067c1e9019d04fe07d82fa825b002c65b40678f9e019a02dc3a100b50396072812c81f71fc411240e38016516205bc74b063901f63ac829c80df5dec037407780ee051403e80b71702083c10040b780ee2c0c5b8407780ee02dc59d407782a20ba417e875100ee038c0b18145265502de0a283a700124b2cc48407d81c601dc2d782fd077601f48cd87fb0e3a03ea03ec0e300fa0eec03b85af05fa051447a8b5d024a2dec4a28cb712862dbc870937d2d82294a03ec07d12aa20e417e807701c616bc8cd800b128a0e840c281fb00122e640cc989080fb0bd407180770b5e1fc40ce82fd26fa484c1dd96bd2d8202dc3b483210eb2153403e8af3176209a4494813e81f7164c9c9883b2539038e0718029187e03ec071802904e20bf40a88bdd16762dc431d98291601055e005835881f7038c27582ff01f60c240148517027618bc10c40fb81c60d7c01440e3805201dc17e8ba902a2139c0718b8f0b2629ec5ee85ab253a20ec4a680fa81c729ec5d480e305fa04945e4874f00ee2f742d5815105fa0c1400583d882ab05f40b8407780ee2e445dc40c7aba60ecc1ab922301460fb411b886b03c2227c16c407797722ea488e85872f1601dc5c082fd001613b43e8815717d225144a4890302aa2d5c17687d90cfa2fb406380d482ab0bf40058945128644c456d83b302aa4ea20abcadb07660bf40058125173e1a9c0fe8b570ea20ba497e815582ba05c203bc2fd001608a403b8ab30e8e2abc3ec8ad7196e06ca03bc2fd001616c4b6089551072251403b8155240a04940ae810f16f501de17e800b09da1f4435390e90fb603543a8867d038e01dc590415585fa002c41c894516c22e643a381fd165204945a2415185fa1a8c31181251791051600582fc821306fc1968108814b0e9c052413d827a38c40d6906c827b06c4bd6412b828a303a08ec2f509a903ee00587de81d30aa41da82a681931e0c13940b980164eb205bd3a301a902664a289df1695024e3a18092812f3d1c2aa8eba811316a405b8c5e808f002c152403d868a2b941dc82a0806302cc162983e802f6244008400f801e055c1ee83e30012005c0d181b10352011c7b990171e1a1e9c5b985c13055005e00783e307ba00c400481570112055409e900f06623f3c11a80511b3a03a401e80170f66126c12f4017801e0f741f18d9d0062055c04483310012055409e900f1f9e08d41b6824d2566079c04b955f01d200f40958e8f0292570c80281912b6212cc00b409787c60f747e780e90422068404b94b710c20322044c00f07ba0f8c6ce80e91e1a050c0f1887f10e2564474740618f621bfcc484031801e055c3b38031008f0f741f18ccb033a06c40d490170e663c32018c00f05fe0f741f18d9d01d236ec747400f82ae003c01883e901de33e46d88009007a022403080fb125a41a40a880470f361ec405987a720de08bc11f844101d6025404c8f85030e067424d404780c224b483482931b626244aae955f0d5e5e740238ead03d63cbca5885d7017241bc37f818120ce101c83140b988820b5a044c051009e3f6c1988f2e80634004007815707060d02007c1570172367c074801101121ec4c4886f5023a40540a894cf1d22064452f829304064c84018800f007221f4af79354823b09541c78168811302e40088089023a1714c484089811204761b18156811302e400898910112047437886f90ece60ac86a8801299e01bc0c8411db1221bc437c815702b20accc1585690b82092a05cc2ff02ae0fa40778db10012047479781d301723ebc6e18eac81730bfc75689ed10d6214c6d880ef017211c41039067225e10fc218906f0dc24192103c42d0435074e0a1804f07d200246d88cf901de1d9c17f81d3062a081c756823f046227b48378fdb10d61ec4199885331220d1c05c86ff08e244bc1fb95ee83a736c47d7823703a5047608e9122843709dc020411d82ae0fa4004821b049a088c103842d008e4c8413b8add062e04740c8421b8462086a13bc28731221ec43d98276850f1bfc1c78277a0de1104834420787d2081a111c05104370cc47ed420781de0bfc75681491c1d074e17f8c771d5906d6c158195801608020bcc00b001101160be804482ef002ca7540a385d20d5c96880a3061d05c62cd838a827f4e941e281790186088c0ee4101b076439c1ab861b08820fb4b1781e1047e07d44238312814f253c4ae910680f305740e3400b8736002c03c8177164d01e603c8185020206d4005813f00f20e6c1c98b3d06e61d24962894321c22d04598876b27ea5ddcb5e8b2f15be029c014400b820201e41c9817105de099499086bb02ea1a0448e827723be1a2c10382030056002c3c189f30bde0fdca86400b82ea099448e820305de09dc01582070d021a2c8ef932105721aecc15800b05ca102ca86417183f601e2080c19500f207ec0ca81d3027e01e41cd82e302ba05c4143837307120aac080821b16510e261cd813f032a2cc21b9cb270b262cc2171d0eb00f10a1e0ca81b507362d0210dc0ab167503c662f80f083a7065403c839323ca0a1c10d87a50f321ecc1c9807904ca) (ReplayFast.packedGroup 6 0x249401086e480a31df400b404f83f6005c01a820f0242002201ac5a30102045c3bb87cf0eb2031411781ef00cd007e0928b36802f049459b8125167a05142d181fb0c561a7401a8017003e07d42ee88cd124a013c59e83ab001204cc11c89ae809f07ec06286bb26ea0eac16780090a2a04ca01ac69d167a18ac09281450b4607ec1d5803525ce01061fe8152806b0e4c34e862b120a2334870892512921f6c1608921063624c44438282803f2cf409281450b46031435d8017003e008626296de803f2cf4315869d03ea17744668925064a231c01086eb0d7a1b0c16781c32e925bbc57040178c560314149973d13ba0b3c11940138026005c00f804f00a2010401a8759064e0cac5fb807d1812077201ac029006a129425584a101f209c417d8091092a0732020c01f00a20b9c009801700aa00a401a84a509561284138809100810156028804f0026005c00f832f26ee0f1c02a81e701f2076c0c680618682002202ac45324ed014600b84db09ae0152027c01708a2013c26d8054809f004c0f28451003e0c1417f803508f60044195804f01c2361c6cc814304d9013e6fb8e532c92377200bc04f0052007c0098007064e557caae832f06560f3c0f3837f0b46049400b8153056603bca1f82571aa23dac29b82950251013e00f8013033a00d41be84a501f2013c2758cfd1b021cc42e9404f800e557456a81e70b4648fc32b4041894a12ac25080f905920c5c138814b0e4e49da00fc013003e00a40df8203036606c41d7832b008201541e383cf04e60db4027802914f64b34038806f01aa0d0401f8060809f01440278f0880df33b405040618e9a01845ae8b7716c60aa45b494970fed01860258baf01a20a9a025d7af004a0a8a00fc1bf036601040ce820300260d4419791b906fa042401a83c501b20afc62684a1032e0c4c18787651a9a32ec10f401380c2004c1d581b10422074c10c81b3037e60ac3e7880306460cac020950300520074104801f03120634146804b00f6065c347872d0d25012e10481150362062423d8385109a08fc1ea827903de0c0c081810d08765fda00fc02906825b5a009c0130f9e027a009c79b0f6602cc030806f01ee007c195875b0476083c1678a7b16061b6407f81670096004c0a695f70985012e3d98061041e0f44014832b06d2061c104804b01f2102406e805501da311404a842d103203aa0c3c7b3031a14320b3c6d928b60a4c20480c52a420bfa07fca7b005252c4017876504120f4468f401f80c2491c07b806f0f4e083c36c80ff0be617dc341801f02cd03fe037820f00c22c0c3cd87a70166547453d80290db2004c2f6828881ef0ccc03740c3843a18740cf405780ae00a42e3809f841e01be0d981bf00a9015e251879b0f6602cc0ce80571012468c2e44057833a128c24f84a709521e6c3d987a7016622b4162806f041e172410c82cb0a921a3c33f826f00ad01be07b84a9115a06743cd84a700c2128c30887b30f4e02cc58185c100de061c04f8363018503de167834301fe074c12887cf14f6078c1c080f705210cee68b988e81872c0c53d8029115a1d9419d96c914f62c0c01488ad10fa1d9435a86bb2a6a52c414980c3031a142a148c20f14f600a458183410db21f3c1d5879b0f4e181c03083910b3208ec254849f1012128c4568993033201bcb6780ff04a2033435a86bb03c6623c28083b3052108ee1078a7b00522c0c3e783ab0f3657541cb8385006208ea1cbc0ff07a20dfa1c8ca7b00521b643e796470b820cb42a284a5093a0e1406696d6871f1ddc040953c84cf099c5db40b58d825a0c1f68c590dd2053c05a89d0846308c44d4438b855620ba1c4c71b04690a761d585530f9e05661a28158804b0ba43a8800b076a00920f8c1f105390e0e130819682471f440918298855f01e4606411d8efa04720f4c1e9055d0dee2d1837a82031a9cc4940178dbe005a03bc10100ed0d861b0807686b70d6c03b41cf839e01da07ec0fd00ed00ee01d807686ff1b7ca3c41c38dbe070a083c6df020d004e36f801286070c0c03b4217842e01da09bc13700ed01a6034807682cf1b7c0b34001800201da058c0b100ed0dee60e8076819f033c03b41f983f201da1b9c91500ed0d7625f8076869f1b7c1a7434d8f8201da135c6df04d50d161ae807686671b7c1a64331af3a01da18ec77f00ed0c66bb58076862f1b7c69b4131826201da18ac37f00ed0b2e1658076832f065c03b4313875a01da187d7c700ed0c265ce807682f705ec03b43058dbe106a17fc6df1a210bf667d807685f71b7c5f340d781ae01da178d3f700ed0bbe22c807685cb47e403b42e38ca601da170c67700ed0b7e178807685b35d3c03b42d7ae8e01da15cd68500ed0ace36f96a285431b7c18c429d8a7a01da14cc63300ed0a3eb3a8076850f59b403b4277a9b601da139d53100ed09c636f94bc84bf1b7c9d3424da43601da125d26d00ed08de9158076846b47d403b42318c7e01da107c6df041d08a640f8076844b1c0403b42238dfe01da10dc6fb00ed086637c807684271bd403b42118de201da103c6d100ed080e367807684031b2c03b41eb8d5e01da0f4c6ad00ed079e36f84e283c71b7c17241e185be01da0e9c70500ed06fe26f80768367137403b41b189b201da0d6c2e100ed06a6385807683471d243a88b3c8343)))) (q (q (ReplayFast.packedGroup 6 0x454b6b8ad506d605240c48e270696182c6b0805106a6018a02fcce70a1900e6021802907660dbc013802b07565b8c3c1803106f6575436c87cf00be0d7425d8a9f08ce11ac10480e701920cf411385cf0f5e071401c808f0a1a1b84a51405fabaa1b643e7802903660864111868f0412032411386390a1a2b440c9402b87565b8c3c1803108120dec014819b07260bdc60782a3054a16b413140278f0657541d587cf09d6009c1a3822713e20be41a281d0804f0eac3e787832baa1d8c02f81b304320074098834509ea06cc03881bf004e088c10c801d03a600a4033809d005604e400982090312091a033c22d09ea00a423d809d005604e40dc8013073e01440868063815e213202fc07107561e0caea86d900be086c270835b02f5017e3b18c170f9e5b8c1d587830db2015c143805984265cb405440578ec61cbc60b84bb06ba0a3c1ad823d06aa198409c824f0389012627585d3065a14142a34043805e0aa201ac6d9271e0aa400187830062458c49880350f9e00a401dc0d505ee303c1518113056a05642a9403581aa0a8cb488007056900c6088975480470e9c01d980a801b1a7c071894912061d2458183572e162dbc91083af06e1000e001800c80372b7c15a913f1661003611481eb049607e2001c00d00361ddc3e78d6d0f621e8c26886d9303e16a4b23861b000e161c5818003163a0aa401880230cae06ea001c34100520ecc00f869f00066134024400380520ecc08c8003165e2cc408f88fb164e250c0bb80f50f99000e021829f0d3e00a41d987512602531c49f815d02c6057c0b0894b1286243c4918ba1249244c41ba82590ce613040429217176a00ac5db85dd07de1dd4001401f87660ad417b8c0f29c6139c459883b056e19e433580590cae017a00dc61b000e161c58186d900520ebc1e8801f071e20241a0803100360a8c15a805f0d860b4c44d82e90d421bac03a81470549006e34f801b009100c65728b1d00460aa200fc3d1075e001c2c38b030f9e00a43d5832d04aa1ec41b383270656174c8b191c309ca16a400f8035072600c434f801105a62b94024cadf15ee058c3a893008063303c15a82a905ee00c4174845f05e64c4c2c8856e806b05e415182b505521b0c16982e906823c340d38074803f1ec48e185a909ca2c0c36c87cf0052007c0bc80350063048415182a905ee0764152401f819a09fc13a846b03e600e2006c77700c6170400692d71606012403185870db21ddc3e7880900ce0e043d3806f070200a402b807b0062007a03dc6350b121b8c66a406f8052033425880ad1159012603185c1001a1ddc037807b2e3a01243df407b80de018c0038b030f9e01ec404807d16060d0203ec029120200c419d407b80c61704046406f80c61f3c033832d070235b2033c0630b8200343bb842680c7161c3ac87772baa1f3c031832d044e1ef4294800c80c7018c3bb91b92baa2c0c3e7806701021ef2033c3650026019ca4040638eee575458186d90f9e00a404087590f7a1a3c196836500c5019e014803100c7004c135405f856a0a8c5d582a880b30a941a08cbe80ab139c0b540518a5606ac0d78d54809f07040d78e1e809320241a44041b056427a01bc4a1062900ce2d497cd18bd00b61d0802f04520994016833103160814016817d006600bc11487b3006e172431e40378aba00ba016c1ad005e09940e7802d006e0bd401787a704521f4c3dd8269026a05b201bc7d3005e0894a64971d00bd00ce1d0802f04521f4c04480d70ef500be0c282650742584c1d08157004300bc06a876b2f160e8413291d31f4600a401097772d7a0c1a010c2f50fa600bc010978b01aa0e840fd876b04ca474c886831308ae00cc3c484eb12ae240c0ae9109075e60ac18880372652056c8738c3b0a9e186c18e82f1093a150a01bd78b05ed00ce13291d3027e0bdc4aa91b705ea44340ae9505181d00be0da82a680430e845818021020e2c0c153802101aa1dac3609397075e465c4ab8903307605d413287d30c3618ac310894705621ad43b194a100b100861d08127005e2cf40fd8021039500be1d083ab02f1008658181fb07420994124828308b61dac8e9910921d600a41d7815d0b5e056c994401f8216264c3718198802f168c020802f00420b3c027839303f6007c34e80170c36364c1608283076a145462c89250e2623342ed4017804200bc0288017006e0b6c16e802d006500de0108051002e1d642d180c50d76097c02a8037000a0124989849308ca411423080ba80ab00842d180c50d76046cb6f4037802e00bc02880338eb2083c3db402f809e008413a806680430084028804f0726007c34e8017024a168c06286bb00aa098406086d7052e0834a1b81f501be00dc0178033101e184c045861b00c60ff427f85df119a249403787cf208a16dc141406f8ef615da031c5a302a501560108051009e0e4c00b801f024a168c35d805501be09e40a981f50eb20ff427f830105a60044002806f00f6186cb6681410d121dec031407b8d3a177c483892080df50dcafe864c80ab1d642d180c51ad6189c59c80bf08161a540f78039058d008602880170eb2168c06280211ad6189c59c80bf08161a540f78039058500862d1802102a50016002820e80430ff4027812503ea0e4c00f869d0b46031435d84ff043a030c35f85df119a) (q (ReplayFast.packedGroup 6 0xeec095403b8022000c0038021056a00a4360803b28ba0c7c572877311ea303403c830680770aa400880290006001c01082b5061600ec47a82f6800b0014c18403b85521b041574021800e0044014800307761fc4010803b072600f430d80d5139618844ac8955113a440c01f82c1043a2714a2e831a807f0eec4e589552206255c45286370c560aa43a6922306ea028c12e942f10d500f61dd80d51396255c4818c3b056900ee00180070fe200841d580608007001c0088003054e00ec0998011005200fc5df803d024a005c04c89432262538c5bb403d866a00f201fc69f0052021c006c15d16822ddc3a8800c807b1a7c3ef894300fe2dda01dcb030022083cbc581fb005e0cd401d4039824a00c2008c03f007200fc01e8011000e012409283990546251c15483410d3a0882024c03d007e0a8c01886a10022001c8ca80570682088201ed11d007e0bdc01f8a7b041e01248b98039223a036c01882a9076a1a843608261000e00f42d485c30ffa2564484805d0dd20b3c1e7896880bb1b041da85a90ffa257441e895711ca2564484803100ca067426384c9056a0e5417482d1181e1dcc27380b50a4a0b54a0b403d807e00e41da8a7b007a0ca4c148c0e807b083c1e7909e8023447400880490062116c01e404981b629ec0ce8048807b00fc17b40118ce219ac33c8a7b223a001c01f80110062116c22e834f060e09245df83b9232a0aec1ca82e924e61fe40f68075029e25942a540118b46115c53d8007007e0e640928017262600f410784c509b6017400882d305450046008811b02c90176338866b0cf2017437489232206017e1ba82a880bb0b4c15081f729860692024c20f0091015e01f9195055100fe53d911d001600fc5df86c10012015c3898751000e0e8400b80599636056c5bc405794f6002c004911d007e2efc34f94eb1286438402c80512332281c0b883a10ee616a402b8c17292e17d45774059a23a29ec01f8bbf001653ac4a190e100b20ed42ab917304825bda02cc00b29d6250c870869f233205c43b9822a80af2be42ca8b6e80a3465411c404d876a0dda01fc03f14f60134027917314f6083c01f804d009e44740ce8b7701b6012401882410155013e8ca8ae4809b002c004869f053e0e9c1d08b1d16ee5d6c3a8827d02e216a4142860e807f29ec0058009041e1a7c1b78007009a5d6c01f85c3009e1654be1404f95be2c1c3a88171182e2bfa026c19d053e036c02480310b2601340c781891c9e3e5c0358ed0809b013410a8dc5031a36340358d74809b393c0c687291c0223746ee4049853e012201fc20f007e0dbc34f975b009a164c0188017127e5a644aa8af12f662c1a026c00b0d3e1f7c4a5889d009a2bc400d8b06809303140368656808f0e84004403b86421d6414580f0807300d41534031806a00c45ca403594f6000a018c031007200d41d082a521d600b40bc4039a32a00c201ac031054a1fc4107819480632d741da8035170e00e4018803b06c61574003836080871d5c27987d113e215742cd8083038d00c60188b5d054a002c053917f30d6255441c8945171500e601d82ed0ece0a945ae8031071a00d45c387f100721cac06a982b2746345462b804312aa20e404d8c7502720cb4ae2915b268a0e4c2c893ac8087067409d862e80770a945ae8031071a2c9a01cc72b30563532018c035170e1e245ae85a90062035401c8c17171900e627582a5238225644ab89551226240c49f80b7164e07f45c54031806a2e1c5ae82a500722e348e08955127e00c201cc5a9182d00d601a85a90b564b345c440358fe20a945ae838d164e30a41d3804706b100c66148b2680570c8401740278b52039200ec311054d006e00581048013083c0044013840e07841218234801b0ecc98040038006004c006802f0f0600c400e97a9075657543e785a9001600a405880230072035401383b30056006a006c03b0006004c1e883c9003a1e0c018800b005203540068749017225244a1894f114a44c441e80b1004e01fc06380231661009e5b4802716b9006e0d0800b006a006a01dc00300260f441e483af003a1e0c018802901aa0034015c59100520b5c19c830d005600d612d87490f8a0dd4174978d115e22cc353883b171207545c3400d81aa1d24018800b075605dc8dc89430b52001c006872312a22bda006c00d163900ae0ad802385da008a013c11f16c5007600587cf22c60eac1a281eb0b821e0c018964707a2305c36c84eb004e00ac00e84e1193606a4097876300b100ae3e7878322c61704b23804900e213ac1d581eb07920ebc36c802906b605ec015818d041213dc11385050a12015c42584f5093a07bc165402b8f9e00a402796d7039226fa009c003006a0eac009880900561f3c01cc26103d60e22015c0130b82010c3c1803100520a7401c40138052010c1d5878300621f3cb71837b00261644015803a8073035417b8c0f0546044c15a402badc60ecc3e5836f0f0600c43e7872b182e035417b82eb05460a9415a83410562058cae9845b05d21d3403f95610eda22bc9bd81df114622e449a86a509d201dc4a34013808600a41d98027005600e439787670ec6009c1d587832baa01440d981d30262004c671850c802700a4009838507d6389a028d6e30f0600c41bd80290976017402f81b9041204340ad83950a1a) (ReplayFast.packedGroup 6 0x8c15a4017806a303cc15800305ee17246a68041002e116c16f8030802f00a400082b7078a0aa200ac0010006085a007cc0f0b524b341944007806a0354000800b06b2003c01890e91286438400a801922e6005c003818d0b52036c45f4019805224349874017806a005406a800b001e00c4874894322621a9c3a4876b305600040019173000e16a4a4b83b5004a61bc06d8ced0ce6033c1bc815d002e4d2c27884ef00a5005e67181d6800f002c8748943226243840658006802b00040018382801f00d400583590006168c007920503120b62007c0010006003c00985a90631004e06a876b02a2240c2d180d50e92000400182b9018a02f409b400f806a00bc2d180d50e921dacc1580030002081c014890d0b920eec0a88d4d0082240c0f0826105de0a6415c80bd006e03f48c5824f00260cfc140820c8003000c00a800f02e616f4000400f803e003c00b80150032006cbc58b6e803700d45eb800b0b2a1a9c35180310b2e2f1a00cc035003e00a41db801700160054010801b16ee006401a8027006a2f3c351978d1681006601a8003040208c400c8b4100621d4417486a700e5006e00182010035008601483b700061b2401082010016006c0158b6d0462006458e803104161dac3b980d500862d8a015c74f0d465a6c3b98b6516c50086100800b0b2a1a9c0f88030803f00d400b800f15fe007cbad8ae500422b7c0058027874e30a41ac4021806a2c1c1c687470b52305c578401f8006003c57f820100360052007c015001e007cbc58ae4803f00d40078017160e008401483bb025a2bf43b886c50016000c15e801e804300d40078b070ee2005c0058003232a013cbad9707025a470457e8191003f2b7c1d3830906b1003e00a80210b72005400b800b004200d4014977f222a16d400f911307ae04f40c5966b001d008601a801500420ebcbad83b7030600a2010c015223a00d400a8155006a1b1c00b8015000600845bb8035001600a412d8469000658fc0ae975122fe253c01380231681009e01a800b0f52000c17181b70061008601a84690ee204b42cd84ed2c7e00cc0ae810f16da07f458e82e3041600c200bc017055200bc00a8017023a0aa200dc05b00d1005e01a80150b360a8c1b782a7002e035448b8341056a0ba40f680270d31005e01a825b06de0a9c1dc876b2ed2255488180a5007d005601a8003002a60ac06a80052eb6005c15382a905461dac364979904b625644ab8955113a240c88181eb007e0e9c0fe865d128e0d449e2816f0562186c3c38372802f00d4002975b002a002c1ac8017160e2ddc1d38b412d3226c43518591066a05fc5e74017806a0054005835901aa0014bad876b00161d241d380172d361b24572804b15bd005e00586a70d4600c40928b6d00962cda00ac01500061e2c1af8008802b005400b800b000a0aa200bc0030f16002400b8051002a0014a4b8b6316d20aa48f680210035005601a80030f16002400b836f00565d6c00a802d0bea0e1c353859105ae00c2016caf115ee319400d91ed0672255413b8839128a2bf200acc0f06520a8c3b98015005900ae1b78c290681005e01a8c29168200d40028b77054e085c0588b072eb60cd44d8400981aa00240028029002e00ac17b8c0f055207fc016cc29056900ae01a801718be00a40158ba116d25b043a3800b12aa2cc441c894503fa2ed2015c8c316c65b0400d800b00432554186883904ee1e7a00bc03518be00a41538bbf175e2ddc00583b301a623ec018894304ee1ea2004c035005203543ac84eb18160c84614834100122ddc1538bbf1682538c3a8917f129e04049de8030801300a419083410022002401082f680230d0459888f51639002601a802906421d44004801104ee00c418686a70b260f041c6818104cd00460148321002100263a88029064200240188169002300441dd88f516da04b41268b6e802300d45b48bb5076a04b4133838c801300d401486a70fc2250c870913100122da40c082670195002601a86a70fc2250c87091dd005216bc1c5929d02ba1c7416687fa800f2d8c9618b68800b099400183a1039e00bc0f5919505ea443401681f88007000c3f880050016011c00b80050016004401480030fe2001c004800b0b520eec49980d501261a62003c007002e001400580110052000c1dd8a07014e1c643a881a322fe2c7403c804c802f001c002800b002200a400183bb0056005c50385af0d3e002c00b81810776281c07d85a90075005e3a880168057000c002800b002200a41dd869f006200ac503818101f616a4156803b982e2eda015c003002200a40028031055a1b04389875100b1007e23485b5037900160158005000e000c008803b003e2e44124403b80520eec3f8985d003b16a4966801c803f007c01580110052255488180f302ba021c17b401f803e0aa2015c01f000e000c00880290682008647a82a8803f00ac002c007002200a400183bb004200f400282f52f1207ec886803102ba0bdc36087fd12aa46dc3be845b0aea13943ac859e800b000c360801100520eec01e87fd12aa440c01080070fe2001430d803b041e01242e48d4d003e0aa2024c2b5055201e4122403f80be0ad201ec27b005100ee0038340800b001c1a08021002200a400183bb00760b4c01e895d107a0fb41a887590efa00143dc403d8052))) (q (ReplayFast.packedGroup 4 0x462cd82d8800f00d40078029000a0a9cc158001000600445df802f16ee034c8ed8007006100460148001229a00d406a8005054e002c0018001040e004401890e9129e20f44a19131129222943a48b77095e031c5a04011800607c2007c0350b5200a400282a73056000c9668c5f177e305c0038031066a1a9c14d802f16ed001e2d182e5046e0bf41298962800b035400380050b52003c3a4801100520aac1dd92cd182e2edc0c0812d0d4e00e45da4011806a0014003982b000206748b985b904820f3c09d83b5012d003e0028007000260a401a801c800b00bc01a80d5000e00140088029261e257441e89552206255c452801705ee60ac00080030552003c47a873d07260d048ad834d05de07f40d991db2bf5004601a800122e603a42e183cf0081001600380d50002002c0029173002600c435390e90c12250c36290e12262032c8ed8b6e800b00d406a81511206002c1ac8017305600040018029000a0bbc1d3861b1876004200bc00701aa000400185b900524c3c4aa8839002e002c87482e10061005e06a80070b7200a4987895d107a25548818957114a166c3e88001001e0f14022400f81aa000c154872b056a0d043a680c6800f00d406a8003000e003c00a802907764c3c4aa91b72206005c2cd84ed02aa0cdc154815d01e6) (q (ReplayFast.packedGroup 1 0x1c5d7800b02aa2efc96181e90061002e01a8005000e2ebc01482a700160d6406a800316ee0ecc02a8bbf0b3613b419b8189002200c435380230019) (ReplayFast.packedGroup 0 0x143c58003002a00240918000800b005401a8005054e03540008003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39296 : (runProg 6 (evenMask 217) (s39296,get4 s39296 0) p39296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3243,Z7643,(R u1 Z4 1)⟩,⟨(R u86 Z891 86),(R (R Z4485 u48 48) u112 112),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1734 u42 42),Z5986,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,(R Z6931 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z165 68),Z3470,Z7754,(R u68 Z165 68)⟩,⟨(R u86 Z1114 86),Z4690,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1951,Z6258,Z1951,Z1951⟩,⟨(R u117 Z2739 117),(R Z7091 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3750,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1296,(R (R Z5294 u48 48) u112 112),Z1296,Z1296⟩,⟨(R u106 Z2167 106),Z6550,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2903,Z7216,Z2903,Z2903⟩⟩,⟨⟨Z639,Z4100,Z639,Z639⟩,⟨Z1476,Z5583,Z1476,Z1476⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨(R u121 Z3037 121),Z7351,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3301,(R Z7666 u64 64),(R u65 Z22 65)⟩,⟨(R u91 Z952 91),Z4602,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1796 103),Z6058,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,Z6983,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3550,(R Z7796 u64 64),(R u65 Z207 65)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨(R u103 Z2007 103),Z6378,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2756 53),(R Z7119 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z3826,Z493,Z493⟩,⟨(R Z1338 u74 74),Z5336,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2207,Z6622,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z7239,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4236,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5789 u48 48) u112 112),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u106 Z2391 106),Z6821,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3088,Z7501,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3351,(R Z7696 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4644,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z6126 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2694,(R Z7015 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3620,(R Z7839 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1172,Z5030,Z1172,Z1172⟩,⟨(R u103 Z2028 103),Z6442,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2808 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3868,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1386 91),(R (R Z5402 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,(R Z6686 u64 64),Z2235,Z2235⟩,⟨(R u121 Z2943 121),Z7261,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z742,(R (R Z4287 u48 48) u112 112),Z742,Z742⟩,⟨Z1569,Z5823,Z1569,Z1569⟩,⟨(R u103 Z2444 103),(R Z6873 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3104,Z7544,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3388,(R Z7732 u64 64),(R u4 Z145 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4664 u48 48) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1903 117),Z6190,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,(R Z7045 u74 74),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z335 4),Z3692,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1221 86),Z5203,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2072,Z6494,Z2072,Z2072⟩,⟨Z2875,Z7179,Z2875,Z2875⟩⟩,⟨⟨Z613,Z3939,Z613,Z613⟩,⟨(R u91 Z1423 91),Z5528,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6725,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z7286 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4396 u48 48) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5851 u48 48) u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2585,Z6903,Z2585,Z2585⟩,⟨Z3183,(R Z7604 u64 64),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3247,Z7647,(R u1 Z9 1)⟩,⟨(R u86 Z903 86),Z4492,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u106 Z1740 106),Z6006,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2648,(R Z6958 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z169 68),Z3488,Z7760,(R u68 Z169 68)⟩,⟨(R u86 Z1118 86),Z4700,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1963,Z6274,Z1963,Z1963⟩,⟨(R u117 Z2743 117),(R Z7101 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3778,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1303,Z5298,Z1303,Z1303⟩,⟨(R u106 Z2179 106),(R Z6568 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2907,(R Z7226 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z686 78),Z4116,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R (R Z5680 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2344,Z6767,Z2344,Z2344⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7361 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3314 u96 96) u112 112),Z7675,(R u65 Z26 65)⟩,⟨(R u91 Z961 91),Z4614,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1808 103),Z6082,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2675,Z6990,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z214 65),Z3586,(R Z7814 u64 64),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z4930 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u103 Z2012 103),(R Z6398 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2780 117),(R Z7126 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3830,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1370 91),Z5359,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨(R u121 Z2931 121),Z7245,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z711 16),Z4243,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u86 Z1544 86),(R (R Z5798 u48 48) u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨Z3092,(R Z7511 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3357,Z7706,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4650 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z6142 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,(R Z7026 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z302,Z3637,(R Z7845 u64 64),Z302⟩,⟨Z1179,(R (R Z5038 u48 48) u112 112),Z1179,Z1179⟩,⟨Z2046,Z6454,Z2046,Z2046⟩,⟨(R u53 Z2821 53),(R Z7159 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z3876,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1390 91),Z5406,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2239,Z6702,Z2239,Z2239⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z746,Z4298,Z746,Z746⟩,⟨(R u91 Z1592 91),(R (R Z5839 u48 48) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2450 u112 112),(R Z6883 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7556 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,Z7736,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R Z4668 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6210,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2722 53),(R Z7050 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3726,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1242 57),Z5233,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6510,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),Z7185,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z3959,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1435,(R (R Z5559 u48 48) u112 112),Z1435,Z1435⟩,⟨(R Z2293 u112 112),(R Z6734 u74 74),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z2999,(R Z7291 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),Z4404,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5859,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2601,Z6907,Z2601,Z2601⟩,⟨Z3206,(R Z7622 u64 64),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3258,(R Z7651 u64 64),(R u1 Z13 1)⟩,⟨Z924,Z4502,Z924,Z924⟩,⟨(R u106 Z1755 106),(R Z6026 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2660,Z6972,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3498,Z7766,(R u68 Z173 68)⟩,⟨(R u86 Z1122 86),Z4708,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1971,(R Z6292 u64 64),Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z7109 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3787,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5303,Z1313,Z1313⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6594,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2911,Z7230,Z2911,Z2911⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),Z4200,(R (R u78 (R Z699 u74 74) 78) u80 80),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨Z1499,(R (R Z5690 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2348,Z6798,Z2348,Z2348⟩,⟨(R Z3074 u64 64),Z7385,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z7682,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z4621 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z6098 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,Z6998,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3594,(R Z7822 u64 64),Z228⟩,⟨Z1160,(R (R Z4972 u48 48) u112 112),Z1160,Z1160⟩,⟨(R u103 Z2018 103),Z6410,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2784 117),(R Z7131 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3841,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1375 91),(R (R Z5390 u48 48) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2223,(R Z6652 u64 64),Z2223,Z2223⟩,⟨(R u121 Z2935 121),Z7250,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z715 16),Z4251,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1555 32),Z5807,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2420,Z6839,Z2420,Z2420⟩,⟨Z3096,Z7523,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3375,(R Z7717 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4654 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),(R Z6158 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z7034,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z311 103),Z3644,(R Z7851 u64 64),(R u103 Z311 103)⟩,⟨(R u32 Z1190 32),Z5042,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2054 u39 39) u48 48),Z6466,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u117 Z2836 117),(R (R Z7169 u64 64) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z3880,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1394,Z5410,Z1394,Z1394⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6712 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2953 57),(R Z7271 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z750,Z4310,Z750,Z750⟩,⟨(R u91 Z1597 91),(R (R Z5843 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6889 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7576,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3422,(R Z7740 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4674,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z7058 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3732,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1270 121),(R (R Z5278 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6526,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2893,Z7204,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z628 78),Z4068,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1450,(R (R Z5568 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2319,(R Z6742 u74 74),Z2319,Z2319⟩,⟨(R u57 Z3010 57),Z7332,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5869,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6913,Z2607,Z2607⟩,⟨Z3211,(R Z7632 u64 64),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3263,(R Z7659 u64 64),(R u1 Z17 1)⟩,⟨(R Z942 u27 27),Z4512,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1788 u39 39),Z6038,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,Z6979,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3506,(R Z7781 u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1126 86),Z4719,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1975,Z6362,Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R Z7114 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3799,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1329,Z5312,Z1329,Z1329⟩,⟨Z2194,Z6606,Z2194,Z2194⟩,⟨(R u57 Z2918 57),Z7235,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R (R Z4226 u48 48) u112 112),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨Z1507,Z5694,Z1507,Z1507⟩,⟨(R u106 Z2380 106),(R Z6817 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3084,Z7395,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,Z7688,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4628,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z6106 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,Z7007,Z2690,Z2690⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3614,(R Z7832 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨Z1164,(R (R Z5022 u48 48) u112 112),Z1164,Z1164⟩,⟨(R u103 Z2024 103),Z6422,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7143 u74 74),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3860,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1379 91),(R (R Z5398 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,(R Z6670 u64 64),Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z7254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z719,Z4266,Z719,Z719⟩,⟨(R u32 Z1562 32),(R (R Z5819 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2440,Z6857,Z2440,Z2440⟩,⟨Z3100,(R Z7530 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3382,Z7727,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z4658 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u53 Z1877 53),Z6170,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2710,(R Z7039 u74 74),Z2710,Z2710⟩⟩,⟨⟨(R u103 Z323 103),Z3651,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1205 u22 22),Z5048,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u103 Z2059 103),Z6482,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7175,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3884,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1409,Z5416,Z1409,Z1409⟩,⟨(R (R Z2268 u42 42) u48 48),Z6717,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7280,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4388,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1607 32),(R (R Z5847 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,(R Z6898 u74 74),Z2576,Z2576⟩,⟨(R Z3179 u64 64),(R Z7587 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3430,Z7749,(R u68 Z161 68)⟩,⟨(R u86 Z1107 86),Z4682,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1939,Z6242,Z1939,Z1939⟩,⟨(R u53 Z2735 53),(R Z7084 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3738,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5287,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z6536,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2899,Z7209,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4093 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5572,Z1471,Z1471⟩,⟨Z2323,Z6750,Z2323,Z2323⟩,⟨(R u121 Z3027 121),Z7338,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4419,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1700 65),Z5966,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6920,Z2611,Z2611⟩,⟨(R Z3233 u64 64),Z7637,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3244,Z7644,(R u1 Z5 1)⟩,⟨(R u86 Z895 86),(R (R Z4486 u48 48) u112 112),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨Z2639,Z6947,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z166 68),Z3471,Z7756,(R u68 Z166 68)⟩,⟨(R u86 Z1115 86),Z4692,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1954,Z6262,Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R Z7093 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1299,(R (R Z5295 u48 48) u112 112),Z1299,Z1299⟩,⟨(R u106 Z2173 106),Z6562,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2904,Z7219,Z2904,Z2904⟩⟩,⟨⟨Z641,Z4104,Z641,Z641⟩,⟨Z1479,Z5585,Z1479,Z1479⟩,⟨Z2336,Z6761,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7352 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3311 u112 112),Z7671,(R u65 Z23 65)⟩,⟨(R u91 Z954 91),Z4604,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨Z2672,Z6984,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3563,(R Z7802 u64 64),(R u65 Z208 65)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨(R u103 Z2008 103),Z6382,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2758 53),(R Z7120 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3827,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1339 u74 74),Z5338,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2209,(R Z6626 u64 64),Z2209,Z2209⟩,⟨(R u57 Z2928 57),Z7240,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z708 16),Z4238,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u86 Z1535 86),Z5791,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6823,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3089,Z7502,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3352,Z7699,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4646,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z6130 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2696,(R Z7021 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u78 Z269 78),Z3632,(R Z7841 u64 64),(R u78 Z269 78)⟩,⟨Z1176,Z5034,Z1176,Z1176⟩,⟨(R u103 Z2029 103),(R Z6446 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2810 53),(R Z7152 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3873,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2236,(R Z6688 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z743,(R (R Z4288 u48 48) u112 112),Z743,Z743⟩,⟨Z1573,Z5833,Z1573,Z1573⟩,⟨(R u103 Z2445 103),(R Z6877 u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3105,(R Z7545 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3390,Z7733,(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4665 u48 48) u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1905 117),Z6198,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2717,(R Z7047 u74 74),Z2717,Z2717⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3696,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u86 Z1224 86),Z5206,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2082 u112 112),Z6498,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2878,Z7180,Z2878,Z2878⟩⟩,⟨⟨Z615,(R (R Z3947 u48 48) u112 112),Z615,Z615⟩,⟨(R u91 Z1424 91),(R (R Z5552 u48 48) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,Z6728,Z2278,Z2278⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7287,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R u16 (R Z780 u14 14) 16) u48 48),Z4398,(R (R u16 (R Z780 u14 14) 16) u48 48),(R (R u16 (R Z780 u14 14) 16) u48 48)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5852 u48 48) u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2598,Z6904,Z2598,Z2598⟩,⟨Z3197,Z7606,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3254,Z7648,(R u1 Z10 1)⟩,⟨(R u86 Z908 86),Z4496,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u106 Z1743 106),Z6010,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z6961,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3489,(R Z7762 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),Z4702,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1965,Z6282,Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R Z7106 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3780,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5299,Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6570,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2908,Z7227,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z687 78),Z4118,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1496,(R (R Z5687 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2345,Z6776,Z2345,Z2345⟩,⟨Z3052,Z7364,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3315 u96 96) u112 112),Z7676,(R u65 Z27 65)⟩,⟨Z966,Z4616,Z966,Z966⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨Z2677,(R Z6991 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3589,(R Z7816 u64 64),(R u65 Z218 65)⟩,⟨Z1153,Z4936,Z1153,Z1153⟩,⟨(R u103 Z2013 103),(R Z6400 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2781 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z520,Z3833,Z520,Z520⟩,⟨(R u91 Z1372 91),Z5361,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2220,Z6642,Z2220,Z2220⟩,⟨(R u121 Z2932 121),Z7246,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z712 16),Z4246,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u78 Z1545 78),(R (R Z5799 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2413,Z6833,Z2413,Z2413⟩,⟨Z3093,Z7516,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z7710,Z88⟩,⟨(R u68 Z1008 68),(R (R Z4651 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z6146 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,(R Z7030 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R Z303 u39 39),Z3639,(R Z7847 u64 64),(R Z303 u39 39)⟩,⟨Z1180,(R (R Z5039 u48 48) u112 112),Z1180,Z1180⟩,⟨(R (R Z2051 u39 39) u48 48),Z6456,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u117 Z2833 117),(R Z7161 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3877,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1391 91),Z5407,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2240,(R Z6706 u64 64),Z2240,Z2240⟩,⟨(R u57 Z2948 57),Z7266,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z747,Z4303,Z747,Z747⟩,⟨Z1593,(R (R Z5840 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6884 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7566 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,Z7737,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z4670 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6214,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2724 53),(R Z7051 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3727,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),Z5234,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6514,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2884 u64 64),Z7186,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4054,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,Z5564,Z1436,Z1436⟩,⟨Z2299,(R Z6736 u74 74),Z2299,Z2299⟩,⟨(R u57 Z3000 57),(R Z7292 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5861,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2602,Z6908,Z2602,Z2602⟩,⟨Z3207,(R Z7626 u64 64),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3259,Z7654,(R u1 Z14 1)⟩,⟨(R Z938 u27 27),Z4504,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1761,(R Z6028 u64 64),Z1761,Z1761⟩,⟨Z2661,Z6973,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3500,(R Z7767 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1123 86),Z4714,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u117 Z2749 117),(R Z7110 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3789,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1314,Z5304,Z1314,Z1314⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6598 u64 64),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2914 57),Z7232,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4206,(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨Z1500,(R (R Z5691 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2356,Z6800,Z2356,Z2356⟩,⟨(R Z3075 u64 64),Z7386,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R Z7684 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z4622 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z6099 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,(R Z7000 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3595,(R Z7826 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨Z1161,Z4975,Z1161,Z1161⟩,⟨(R u103 Z2021 103),Z6412,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2785 117),(R Z7133 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3854,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1376 91),Z5395,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R u121 Z2936 121),Z7251,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z4252,Z716,Z716⟩,⟨(R u32 Z1556 32),Z5809,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2423 u39 39) u48 48),Z6842,(R (R Z2423 u39 39) u48 48),(R (R Z2423 u39 39) u48 48)⟩,⟨Z3097,Z7525,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3376,Z7720,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4655 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),(R Z6162 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R Z7035 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u103 Z317 103),Z3645,(R Z7852 u64 64),(R u103 Z317 103)⟩,⟨(R u32 Z1191 32),Z5043,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6470,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 Z2843 117),(R (R Z7171 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),Z5411,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6713 u74 74),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z2955 57),Z7275,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z751,Z4312,Z751,Z751⟩,⟨(R u91 Z1598 91),(R (R Z5844 u48 48) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6890 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7577 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3424,Z7742,(R u4 Z158 4)⟩,⟨(R u86 Z1103 86),Z4676,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1929,(R Z6230 u64 64),Z1929,Z1929⟩,⟨(R u53 Z2729 53),(R Z7060 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3733,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5281,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z6530 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,Z7205,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z629 78),Z4076,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1452,(R (R Z5569 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2320,(R Z6746 u74 74),Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z7333,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z859,Z4414,Z859,Z859⟩,⟨(R u65 Z1689 65),Z5954,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6914,Z2608,Z2608⟩,⟨Z3228,Z7633,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3291,Z7660,(R u1 Z18 1)⟩,⟨(R u91 Z945 91),Z4592,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,Z6046,Z1789,Z1789⟩,⟨Z2666,Z6980,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3536,(R Z7786 u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1127 86),Z4722,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1976,Z6366,Z1976,Z1976⟩,⟨Z2753,(R Z7116 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),Z3803,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1335 u74 74),Z5332,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2196,Z6610,Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z7236,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R Z4228 u48 48) u112 112),(R (R u78 (R Z704 u74 74) 78) u80 80),(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨(R u32 Z1513 32),Z5696,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6818,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3085,(R Z7396 u64 64),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7691,Z35⟩,⟨(R u4 Z986 4),Z4630,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z6114 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,(R Z7008 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3615,(R Z7836 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1165,Z5023,Z1165,Z1165⟩,⟨(R u103 Z2025 103),Z6426,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7144 u64 64) u74 74),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3861,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1381 91),(R (R Z5399 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,(R Z6672 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z7255,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z720,Z4284,Z720,Z720⟩,⟨(R u32 Z1563 32),(R (R Z5820 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u103 Z2441 103),(R Z6862 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3101,Z7537,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3384,(R Z7729 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4659 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z6178,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,(R Z7041 u74 74),Z2713,Z2713⟩⟩,⟨⟨(R u103 Z327 103),Z3675,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u86 Z1209 86),Z5053,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u103 Z2060 103),Z6486,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2847 117),Z7176,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z3885,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u32 Z1412 32),Z5417,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u106 Z2270 106),Z6719,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2976 121),Z7281,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z755 u80 80),Z4392,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 Z1608 32),(R (R Z5848 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,(R Z6899 u74 74),Z2581,Z2581⟩,⟨(R Z3180 u64 64),Z7588,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3441,Z7751,(R u68 Z162 68)⟩,⟨(R u86 Z1108 86),Z4683,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1942,Z6246,Z1942,Z1942⟩,⟨(R u53 Z2736 53),(R Z7085 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3739,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6538,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2900,Z7211,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4094 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z5573,Z1472,Z1472⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨(R u121 Z3028 121),Z7340,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4420,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨(R Z3234 u64 64),Z7640,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3245,Z7645,(R u1 Z7 1)⟩,⟨(R u86 Z897 86),(R (R Z4488 u48 48) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1736 u42 42),Z5998,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2646,Z6948,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z167 68),Z3472,Z7757,(R u68 Z167 68)⟩,⟨(R u86 Z1116 86),Z4694,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1961,Z6266,Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R (R Z7094 u64 64) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3775,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5296 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u106 Z2174 106),Z6564,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2905,Z7220,Z2905,Z2905⟩⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,⟨Z1485,Z5586,Z1485,Z1485⟩,⟨Z2339,Z6762,Z2339,Z2339⟩,⟨(R u121 Z3039 121),Z7353,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3312 u96 96),(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨Z956,Z4606,Z956,Z956⟩,⟨(R u103 Z1802 103),Z6074,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2673,Z6988,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3566,Z7806,(R u65 Z212 65)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨(R u103 Z2010 103),Z6390,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2759 53),(R Z7122 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z515,Z3828,Z515,Z515⟩,⟨(R Z1340 u74 74),Z5339,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2212,(R Z6628 u64 64),Z2212,Z2212⟩,⟨(R u57 Z2929 57),Z7242,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z709 16),Z4239,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u78 Z1536 78),(R (R Z5796 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6827,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3090,Z7506,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3353,Z7703,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4648,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z6134 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,Z7024,Z2697,Z2697⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3633,(R Z7842 u64 64),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1177,(R (R Z5036 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2030,(R Z6448 u64 64),Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z7156 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1388 91),Z5404,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2237,(R Z6698 u64 64),Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7263,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z744,Z4290,Z744,Z744⟩,⟨(R u91 Z1590 91),Z5837,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2446,(R Z6880 u64 64),Z2446,Z2446⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7550,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3412,Z7734,(R u4 Z147 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4666 u48 48) u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1907 117),Z6202,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2718,(R Z7048 u74 74),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z340 4),Z3719,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),(R (R Z5228 u48 48) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z7182,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z618,Z3950,Z618,Z618⟩,⟨(R u91 Z1429 91),Z5555,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2282 106),(R Z6730 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2981 121),(R Z7289 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z811,Z4400,Z811,Z811⟩,⟨(R u32 Z1617 32),Z5854,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2599,Z6905,Z2599,Z2599⟩,⟨Z3200,(R Z7611 u64 64),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3256,Z7649,(R u1 Z11 1)⟩,⟨Z914,Z4498,Z914,Z914⟩,⟨Z1744,Z6018,Z1744,Z1744⟩,⟨Z2658,(R Z6970 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3493,Z7763,(R u68 Z171 68)⟩,⟨(R u86 Z1120 86),Z4704,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1966,Z6286,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R Z7107 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,Z5300,Z1310,Z1310⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6582,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨Z2909,Z7228,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z688 78),Z4120,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1497,(R (R Z5688 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2346,(R Z6778 u64 64),Z2346,Z2346⟩,⟨Z3072,Z7368,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3316 u96 96) u112 112),(R Z7677 u64 64),(R u65 Z28 65)⟩,⟨Z970,Z4618,Z970,Z970⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨Z2678,Z6992,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3591,(R Z7817 u64 64),(R u65 Z219 65)⟩,⟨Z1155,(R (R Z4945 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u103 Z2014 103),Z6402,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2782 117),(R Z7128 u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3835,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1373 91),Z5362,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2221,Z6646,Z2221,Z2221⟩,⟨(R u121 Z2933 121),(R Z7247 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4248,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5800 u48 48) u112 112),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,⟨Z3094,Z7520,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3372,(R Z7711 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4652 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z6150 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2701,Z7031,Z2701,Z2701⟩⟩,⟨⟨(R Z304 u39 39),Z3641,(R Z7848 u64 64),(R Z304 u39 39)⟩,⟨Z1181,(R (R Z5040 u48 48) u112 112),Z1181,Z1181⟩,⟨(R (R Z2052 u39 39) u48 48),Z6458,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2834 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3878,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1392 91),Z5408,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2241,(R Z6708 u64 64),Z2241,Z2241⟩,⟨(R u57 Z2950 57),Z7269,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z748,Z4306,Z748,Z748⟩,⟨Z1594,(R (R Z5841 u48 48) u112 112),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6885 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7567,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3418,Z7738,(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R Z4671 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),Z6222,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3729,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5251 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6518,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2885 u64 64),(R Z7187 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4056,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1446 u96 96),(R (R Z5566 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2316,(R Z6740 u74 74),Z2316,Z2316⟩,⟨(R u57 Z3001 57),Z7314,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4407,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5865,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2605,Z6909,Z2605,Z2605⟩,⟨Z3208,(R Z7629 u64 64),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3260,Z7655,(R u1 Z15 1)⟩,⟨Z940,Z4508,Z940,Z940⟩,⟨Z1765,(R Z6030 u74 74),Z1765,Z1765⟩,⟨Z2662,Z6974,Z2662,Z2662⟩⟩,⟨⟨Z175,Z3501,(R Z7768 u64 64),Z175⟩,⟨(R u86 Z1124 86),Z4716,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1973,Z6354,Z1973,Z1973⟩,⟨(R u117 Z2750 117),(R Z7112 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3794,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,Z5310,Z1316,Z1316⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6600 u64 64),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2916 57),Z7233,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),Z4208,(R (R u78 (R Z701 u74 74) 78) u80 80),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R u32 Z1501 32),(R (R Z5692 u48 48) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6804,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3078 u64 64),(R Z7387 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R Z7686 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z4624 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z6100 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,Z7003,Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3596,(R Z7829 u64 64),(R Z250 u14 14)⟩,⟨Z1162,Z4978,Z1162,Z1162⟩,⟨(R u103 Z2022 103),Z6414,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7135 u74 74),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3858,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1377 91),Z5396,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2225,Z6662,Z2225,Z2225⟩,⟨(R u121 Z2937 121),Z7252,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,Z4258,Z717,Z717⟩,⟨(R u32 Z1557 32),(R (R Z5817 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2438 103),(R Z6847 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3098,Z7527,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3378,Z7721,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4656 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R (R Z6166 u64 64) u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,(R Z7036 u64 64),Z2707,Z2707⟩⟩,⟨⟨Z321,Z3647,Z321,Z321⟩,⟨(R u32 Z1200 32),Z5044,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2056 u48 48),Z6474,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7172 u64 64) u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3882,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),Z5412,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2266 u42 42),Z6714,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2973 121),(R Z7277 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4376,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1599,(R (R Z5845 u48 48) u112 112),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6891 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3158,Z7582,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3425,Z7746,(R u68 Z159 68)⟩,⟨(R u86 Z1104 86),Z4678,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1935,(R Z6232 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2731 53),(R (R Z7067 u64 64) u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3735,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5283,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),(R Z6532 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2896,Z7206,Z2896,Z2896⟩⟩,⟨⟨(R u78 Z631 78),Z4088,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,(R (R Z5570 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2321,(R (R Z6747 u64 64) u74 74),Z2321,Z2321⟩,⟨(R u57 Z3013 57),Z7334,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,Z4416,Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5958 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z6915,Z2609,Z2609⟩,⟨Z3230,Z7634,Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3292,Z7661,(R u65 Z20 65)⟩,⟨(R u91 Z948 91),(R (R Z4594 u48 48) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1790 u39 39),Z6050,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2667,(R Z6981 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3540,(R Z7790 u64 64),(R u65 Z202 65)⟩,⟨(R u86 Z1128 86),Z4726,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2004 103),Z6370,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2754 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3806,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1336,(R (R Z5333 u48 48) u112 112),Z1336,Z1336⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R Z7237 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z705,Z4230,Z705,Z705⟩,⟨(R u86 Z1531 86),Z5697,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u78 Z2383 78),Z6819,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3086,(R Z7397 u64 64),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3339,Z7694,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4632,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z6118 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,Z7010,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z263 78),Z3617,Z7837,(R u78 Z263 78)⟩,⟨Z1167,Z5027,Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z6430,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2806,(R Z7146 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z541,Z3862,Z541,Z541⟩,⟨(R u91 Z1384 91),(R (R Z5400 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2232,Z6678,Z2232,Z2232⟩,⟨(R u121 Z2941 121),(R Z7256 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z722,(R (R Z4285 u48 48) u112 112),Z722,Z722⟩,⟨Z1567,(R (R Z5821 u48 48) u112 112),Z1567,Z1567⟩,⟨(R u103 Z2442 103),(R Z6868 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3102,(R Z7538 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3385,Z7730,(R u4 Z143 4)⟩,⟨(R u53 Z1041 53),(R (R Z4660 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1881 53),Z6182,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2714,(R Z7042 u74 74),Z2714,Z2714⟩⟩,⟨⟨Z328,Z3690,Z328,Z328⟩,⟨(R u86 Z1211 86),Z5054,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u103 Z2062 103),(R Z6490 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7177,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,⟨(R Z1418 u27 27),(R (R Z5525 u48 48) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2271 106),Z6720,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2977 121),(R Z7282 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z756 u80 80),(R (R Z4393 u48 48) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5849 u48 48) u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2582,(R (R Z6900 u64 64) u74 74),Z2582,Z2582⟩,⟨(R Z3181 u64 64),Z7593,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3445,Z7752,(R u68 Z163 68)⟩,⟨(R u86 Z1110 86),Z4686,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1945,Z6250,Z1945,Z1945⟩,⟨(R u117 Z2737 117),(R Z7087 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3741,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z5292 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),Z6544,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2901,Z7212,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4095 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z5575,Z1473,Z1473⟩,⟨Z2328,Z6753,Z2328,Z2328⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7341,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z888,Z4478,Z888,Z888⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨Z2623,Z6928,Z2623,Z2623⟩,⟨(R Z3235 u64 64),Z7641,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3246,Z7646,(R u1 Z8 1)⟩,⟨(R u86 Z901 86),Z4490,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1738 u42 42),Z6002,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,Z6957,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z168 68),Z3475,(R Z7758 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1117 86),Z4695,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R Z7096 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5297 u48 48) u112 112),Z1302,Z1302⟩,⟨(R u106 Z2176 106),(R Z6566 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2906,Z7224,Z2906,Z2906⟩⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,⟨Z1487,(R (R Z5673 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2342,(R Z6763 u64 64),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7356,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3313 u96 96) u112 112),Z7674,(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z4607,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1803 103),Z6078,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2674,Z6989,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),Z3585,(R Z7807 u64 64),(R u65 Z213 65)⟩,⟨Z1146,Z4923,Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z6394,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2761 53),(R Z7123 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3829,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z5356 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2216,Z6630,Z2216,Z2216⟩,⟨(R u121 Z2930 121),Z7244,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z710 16),Z4242,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5797 u48 48) u112 112),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u78 Z2394 78),(R Z6828 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3091,Z7510,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3355,(R Z7704 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4649 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z6138 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z7025,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3635,Z7843,Z281⟩,⟨Z1178,(R (R Z5037 u48 48) u112 112),Z1178,Z1178⟩,⟨Z2042,Z6450,Z2042,Z2042⟩,⟨(R u53 Z2819 53),(R (R Z7157 u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3875,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1389 91),Z5405,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2238,(R Z6700 u64 64),Z2238,Z2238⟩,⟨Z2946,(R Z7264 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z745,Z4291,Z745,Z745⟩,⟨(R u91 Z1591 91),(R (R Z5838 u48 48) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2447 103),(R Z6882 u64 64),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7555,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,Z7735,(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4667 u48 48) u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6206,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2721 53),(R Z7049 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3725,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z7184,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z619,Z3954,Z619,Z619⟩,⟨(R u91 Z1430 91),Z5556,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2284 106),(R Z6731 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7290,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4402,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5856,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2600,Z6906,Z2600,Z2600⟩,⟨Z3205,Z7621,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3257,Z7650,(R u1 Z12 1)⟩,⟨Z917,Z4499,Z917,Z917⟩,⟨(R u106 Z1746 106),Z6022,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z6971,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3495,(R Z7765 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1121 86),Z4706,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1968,(R Z6290 u64 64),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z7108 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3786,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,Z5301,Z1311,Z1311⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6590,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2910,Z7229,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z698 78),Z4198,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1498,(R (R Z5689 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2347,Z6795,Z2347,Z2347⟩,⟨(R Z3073 u64 64),(R Z7369 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R Z7681 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4620,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z6097 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z6997,Z2679,Z2679⟩⟩,⟨⟨Z225,Z3593,Z7821,Z225⟩,⟨Z1158,Z4948,Z1158,Z1158⟩,⟨(R u103 Z2016 103),Z6406,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7129 u74 74),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z523,Z3837,Z523,Z523⟩,⟨(R u91 Z1374 91),(R (R Z5383 u48 48) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2222,(R Z6650 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7248,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z714 16),Z4250,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1553,(R (R Z5801 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2417,(R Z6838 u64 64),Z2417,Z2417⟩,⟨Z3095,Z7522,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3373,Z7712,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4653 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R Z6154 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2703,(R Z7033 u64 64),Z2703,Z2703⟩⟩,⟨⟨(R Z306 u39 39),Z3642,(R Z7850 u64 64),(R Z306 u39 39)⟩,⟨Z1182,(R (R Z5041 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z2053 u39 39),Z6462,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7166 u64 64) u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z3879,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1393 91),Z5409,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2242,(R Z6710 u64 64),Z2242,Z2242⟩,⟨(R u57 Z2951 57),Z7270,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,Z4308,Z749,Z749⟩,⟨(R u91 Z1596 91),(R (R Z5842 u48 48) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6887 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7568,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3420,Z7739,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z4672 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z6224,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),(R Z7056 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3730,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1268 121),Z5277,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6522,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2891,Z7203,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z627 78),Z4060,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1447,(R (R Z5567 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2318,(R Z6741 u74 74),Z2318,Z2318⟩,⟨(R u57 Z3002 57),Z7318,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4408,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5867,Z1659,Z1659⟩,⟨Z2606,Z6911,Z2606,Z2606⟩,⟨Z3209,(R Z7631 u64 64),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3261,Z7657,(R u1 Z16 1)⟩,⟨(R Z941 u27 27),Z4510,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,Z6976,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3505,(R Z7775 u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1125 86),Z4718,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1974,Z6358,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z7113 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3795,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1325,Z5311,Z1325,Z1325⟩,⟨Z2189,Z6602,Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z7234,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4224,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u32 Z1504 32),Z5693,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 Z2379 106),(R Z6805 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3083,(R Z7394 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R Z7687 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z6102 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,Z7005,Z2684,Z2684⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3613,(R Z7831 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨Z1163,(R (R Z4995 u48 48) u112 112),Z1163,Z1163⟩,⟨(R u103 Z2023 103),Z6418,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2787 117),(R (R Z7136 u64 64) u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z532,Z3859,Z532,Z532⟩,⟨(R u91 Z1378 91),(R (R Z5397 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,Z6666,Z2226,Z2226⟩,⟨(R u121 Z2938 121),Z7253,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z718,Z4260,Z718,Z718⟩,⟨(R u32 Z1561 32),(R (R Z5818 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2439,(R Z6855 u64 64),Z2439,Z2439⟩,⟨Z3099,Z7529,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3380,(R Z7722 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R (R Z4657 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1871,(R (R Z6168 u64 64) u74 74),Z1871,Z1871⟩,⟨Z2709,(R Z7037 u74 74),Z2709,Z2709⟩⟩,⟨⟨(R u103 Z322 103),Z3649,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u32 Z1202 32),Z5047,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2057 103),Z6478,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2845 117),Z7174,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3883,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),Z5414,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2267 u48 48),Z6715,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2974 121),Z7279,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4386,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R Z1603 u96 96),(R (R Z5846 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,(R Z6897 u74 74),Z2560,Z2560⟩,⟨Z3177,Z7586,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3427,(R Z7747 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1105 86),Z4679,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R Z7083 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3737,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5285 u48 48) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z6534,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z7207,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z632 78),Z4092,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,(R (R Z5571 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2322,Z6748,Z2322,Z2322⟩,⟨(R u121 Z3026 121),Z7337,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z879,Z4418,Z879,Z879⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z6916 u64 64),Z2610,Z2610⟩,⟨(R Z3232 u64 64),Z7635,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,Z7665,(R u65 Z21 65)⟩,⟨Z950,(R (R Z4596 u48 48) u112 112),Z950,Z950⟩,⟨Z1794,Z6054,Z1794,Z1794⟩,⟨Z2668,Z6982,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3548,(R Z7795 u64 64),(R u65 Z206 65)⟩,⟨Z1129,Z4727,Z1129,Z1129⟩,⟨(R u103 Z2005 103),Z6374,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2755 53),(R Z7118 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3823,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u74 74),Z5334,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2204,Z6618,Z2204,Z2204⟩,⟨(R u57 Z2922 57),Z7238,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4234,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u78 Z1532 78),Z5704,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2384 78),Z6820,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3087,Z7499,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3341,Z7695,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4640,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6122 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2693,Z7013,Z2693,Z2693⟩⟩,⟨⟨(R u86 Z264 86),Z3619,Z7838,(R u86 Z264 86)⟩,⟨Z1169,(R (R Z5029 u48 48) u112 112),Z1169,Z1169⟩,⟨(R u103 Z2027 103),Z6438,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2807 53),(R Z7150 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,⟨(R u91 Z1385 91),(R (R Z5401 u48 48) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2233,Z6682,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7259,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z723,(R (R Z4286 u48 48) u112 112),Z723,Z723⟩,⟨Z1568,(R (R Z5822 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2443,Z6872,Z2443,Z2443⟩,⟨Z3103,Z7540,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3386,(R Z7731 u64 64),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R (R Z4662 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6186,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2715,(R Z7043 u74 74),Z2715,Z2715⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨(R u86 Z1212 86),(R (R Z5201 u48 48) u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2066 103),(R Z6492 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2859,Z7178,Z2859,Z2859⟩⟩,⟨⟨Z611,Z3910,Z611,Z611⟩,⟨(R u91 Z1422 91),Z5526,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2272 106),Z6722,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7285,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4394 u48 48) u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u32 Z1611 32),(R (R Z5850 u48 48) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2583,Z6901,Z2583,Z2583⟩,⟨(R Z3182 u64 64),(R Z7596 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3469,(R Z7753 u64 64),(R u68 Z164 68)⟩,⟨(R u86 Z1113 86),Z4688,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1949,Z6254,Z1949,Z1949⟩,⟨(R u117 Z2738 117),(R Z7089 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3743,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5293 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u106 Z2164 106),Z6546,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2902,Z7213,Z2902,Z2902⟩⟩,⟨⟨Z637,(R (R Z4096 u48 48) u112 112),Z637,Z637⟩,⟨Z1474,Z5576,Z1474,Z1474⟩,⟨Z2330,Z6755,Z2330,Z2330⟩,⟨(R u121 Z3036 121),(R Z7342 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4484,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1718,Z5982,Z1718,Z1718⟩,⟨Z2634,Z6929,Z2634,Z2634⟩,⟨Z3237,(R Z7642 u64 64),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39296 ok39296)
