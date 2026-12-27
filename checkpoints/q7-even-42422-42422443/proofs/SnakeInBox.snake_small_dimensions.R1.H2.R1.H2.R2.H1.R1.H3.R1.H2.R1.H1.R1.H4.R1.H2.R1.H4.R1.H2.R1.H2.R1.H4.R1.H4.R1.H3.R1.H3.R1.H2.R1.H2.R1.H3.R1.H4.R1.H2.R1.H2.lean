import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s14299 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140750106083354) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 16712016073) (lf 15301640278)) (node (node (lf 11611021453) (lf 140752387293276) (lf 11611021453) (lf 11611021453)) (lf 11953940561512800755716) (lf 2056403) (lf 1022399588717477908)) (node (lf 5972893719) (lf 52232104501263) (lf 17249050873) (lf 1022431476434206768)) (node (lf 11208532131) (lf 104576584825607806998102042) (lf 3506557) (lf 6789095451536813932558))) (node (node (node (lf 172037) (lf 8560289137286418513952) (lf 172037) (lf 172037)) (lf 12148170899) (lf 7315693613) (lf 17047175254)) (node (lf 2214731789) (lf 5973286983) (lf 16443547829) (lf 1022413882503069718)) (node (lf 6107127827) (lf 8781650092566125297806) (lf 3195157) (lf 15235252316)) (node (lf 10847144904496058220550) (lf 17114587343) (lf 1135020364855738446) (lf 8191327224318187470862))) (node (node (node (lf 598033) (lf 140749300269104) (lf 598033) (lf 598033)) (lf 8120639541) (lf 17114718439) (lf 139654889177174)) (node (lf 7674638256168252850316) (lf 15638143177) (lf 13872496542763149099064) (lf 1022431474957811738)) (node (lf 12684894349) (lf 1712273) (lf 3244369) (lf 1044959922616074328)) (node (lf 11879653543) (lf 140752388227232) (lf 138550008840236) (lf 6789122477532624715798))) (node (node (node (lf 1812045835) (lf 1153043562746331192) (lf 1812045835) (lf 1812045835)) (lf 12685107381) (lf 1071986469257216176) (lf 1022435872064864268)) (node (lf 1243022086067363844) (lf 51132727140365) (lf 2056411) (lf 1022413883442593828)) (node (lf 6375612431) (lf 52232775721031) (lf 3457383) (lf 8191183108030599725068)) (node (lf 1417261) (lf 131407277777095) (lf 138550545711156) (lf 8191327228716233981974)))) (node (node (node (node (lf 1138823) (lf 846777895753285664) (lf 1138823) (lf 1138823)) (lf 1071953480082833550) (lf 1941731) (lf 125358956118106)) (node (lf 1171471) (lf 125907840344261) (lf 1728691) (lf 1022408384810631188)) (node (lf 3825475609) (lf 122609573945543) (lf 3514795) (lf 140754334122032)) (node (lf 1351717) (lf 1126021967331868874) (lf 113261375709262) (lf 720654011879129102))) (node (node (node (lf 1220741) (lf 999889283538714660) (lf 1220741) (lf 1220741)) (lf 31339638464533) (lf 2072813) (lf 1026933971449725006)) (node (lf 5436088337) (lf 5973352521) (lf 8121147479) (lf 1022425977131155478)) (node (lf 14698111115) (lf 12396576851988690042896) (lf 3162391) (lf 17181925564)) (node (lf 1384489) (lf 17248805081) (lf 139653412872294) (lf 8560289127390813863950))) (node (node (node (lf 1253511) (lf 103366441795640) (lf 1253511) (lf 1253511)) (lf 136351858458792) (lf 17248936145) (lf 1144052859253260390)) (node (lf 1812127763) (lf 13758980291) (lf 141303956054201) (lf 1022408385615937568)) (node (lf 103364831690900) (lf 1728707) (lf 3227993) (lf 8191020978444014092300)) (node (lf 12416524453) (lf 1876195) (lf 1144052855360946220) (lf 8560009908611962896406))) (node (node (node (lf 11476770955) (lf 140751985410136) (lf 11476770955) (lf 11476770955)) (lf 1135011022429913260) (lf 974965) (lf 1022399588314824718)) (node (lf 12147957909) (lf 130306155323589) (lf 14020088513050675347548) (lf 1022431475628900388)) (node (lf 6375563287) (lf 103367511432038389123694614) (lf 3252619) (lf 1153035863212032012)) (node (lf 103915728511141) (lf 9076870067985174806694) (lf 8486430114392524308532) (lf 8560289131788860375062)))) (node (node (node (node (lf 1204363) (lf 1153022670414479392) (lf 1204363) (lf 1204363)) (lf 11879702697) (lf 1958091) (lf 138553766936676)) (node (lf 7600842263877932630150) (lf 1630279) (lf 8121131061) (lf 1022424877485293588)) (node (lf 12416393367) (lf 131405666967695) (lf 3260681) (lf 1022435875017654328)) (node (lf 125905692565667) (lf 68725718605901) (lf 138550143148156) (lf 1153018271159943182))) (node (node (node (lf 122887) (lf 1153022671488221232) (lf 122887) (lf 122887)) (lf 103916265447573) (lf 15906676909) (lf 1144034165944696910)) (node (lf 11879456911) (lf 14027399367) (lf 17114783975) (lf 1044959918186889238)) (node (lf 10805797013) (lf 14027448525) (lf 3326247) (lf 1022435875957178438)) (node (lf 7046766631) (lf 17248805025) (lf 12483657772) (lf 8191291198819703324692))) (node (node (node (lf 1384593) (lf 882806688208945208) (lf 1384593) (lf 1384593)) (lf 1116994424494424216) (lf 17248919729) (lf 1022401787203895308)) (node (lf 12013723795) (lf 14698537163) (lf 9445854497302812229816) (lf 1022424878290599968)) (node (lf 2214813719) (lf 14564352197) (lf 3391835) (lf 846764700271378444)) (node (lf 15637881001) (lf 107598678076773038304280644) (lf 2080942) (lf 7674674279463350894614))) (node (node (node (lf 13624270987) (lf 1153035866970128452) (lf 13624270987) (lf 13624270987)) (lf 3825606689) (lf 2023669) (lf 1022418280012775438)) (node (lf 1237015) (lf 1062963875027697860) (lf 1153061709118619886) (lf 1022413883576811558)) (node (lf 188431) (lf 1549304248486395928) (lf 3473785) (lf 5903633721598635327502)) (node (lf 8707709976289488486564) (lf 66527500738601) (lf 13691732044) (lf 1153009475872096282)))) (node (node (node (node (lf 1597587) (lf 140750106132512) (lf 1597587) (lf 1597587)) (lf 797232803100295312) (lf 2056363) (lf 138555109113976)) (node (lf 1140973581) (lf 8486430125394151096454) (lf 16712114405) (lf 140752723279892)) (node (lf 14563877013) (lf 131406606491791) (lf 3260685) (lf 124807724630084)) (node (lf 8412526037914533249156) (lf 6376087631) (lf 2080901) (lf 999902480899489806))) (node (node (node (lf 1171591) (lf 1153029268558086192) (lf 1171591) (lf 1171591)) (lf 9002857885867424759956) (lf 1958119) (lf 139653278367830)) (node (lf 14026940557) (lf 14564270277) (lf 13872496543863466164312) (lf 1022418280818081818)) (node (lf 12684845205) (lf 1712333) (lf 3260741) (lf 1022435876628267088)) (node (lf 3825606697) (lf 17248690337) (lf 119858310889516) (lf 6789095455934860443670))) (node (node (node (lf 1646761) (lf 972878680756518968) (lf 1646761) (lf 1646761)) (lf 1126003273486385306) (lf 15638077617) (lf 1022418279878557708)) (node (lf 1220629) (lf 8043708269824413548682) (lf 1024123) (lf 124805307924512)) (node (lf 2214780943) (lf 134154915823764) (lf 3391845) (lf 846777894411108364)) (node (lf 11745452195) (lf 9003074085041039229124) (lf 12080300084) (lf 999902481436360726))) (node (node (node (lf 9887797105876965343236) (lf 140751447752784) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 14161633475) (lf 2007219) (lf 1022431474152505358)) (node (lf 10201784454) (lf 1062963875027648652) (lf 17249067261) (lf 1022435873809694758)) (node (lf 1318945) (lf 16711885001) (lf 3391869) (lf 675618015605342222)) (node (lf 97318524510375) (lf 15638257833) (lf 125358016593996) (lf 828747000005984282))))) (node (node (node (node (node (lf 155659) (lf 1153043560733065242) (lf 155659) (lf 155659)) (lf 1071953480082866342) (lf 16712016041) (lf 15435874390)) (node (lf 13758505101) (lf 13758931139) (lf 2056371) (lf 1022401787740766228)) (node (lf 2214797333) (lf 100949364644899552838074382) (lf 2105597) (lf 1022435874480783408)) (node (lf 11476967587) (lf 122610245066907) (lf 3383707) (lf 1153006176531857422))) (node (node (node (lf 303109) (lf 1153043561135718432) (lf 303109) (lf 303109)) (lf 12550824099) (lf 8389501005) (lf 139653279072356)) (node (lf 3288473613) (lf 7047028807) (lf 2007221) (lf 1022418280549646358)) (node (lf 12550627475) (lf 8781650092566125265038) (lf 3227925) (lf 124809469460574)) (node (lf 783718705347707014) (lf 140202699612367) (lf 139651802259534) (lf 1153040261392826382))) (node (node (node (lf 598057) (lf 1153043562209460272) (lf 598057) (lf 598057)) (lf 136901614280873) (lf 17114718415) (lf 9150621013826612281444)) (node (lf 1204243) (lf 6107537483) (lf 141303956299961) (lf 1022435873004388378)) (node (lf 12684796045) (lf 6107619411) (lf 3260753) (lf 140752723837016)) (node (lf 12416524455) (lf 140751985574048) (lf 17047060524) (lf 7969714098252183502870))) (node (node (node (lf 1812062219) (lf 140750643232836) (lf 1812062219) (lf 1812062219)) (lf 12685107373) (lf 1153052362329948336) (lf 1022439170599796748)) (node (lf 10268876947) (lf 51132458639373) (lf 2056379) (lf 1022418281489170468)) (node (lf 778273) (lf 52232775720983) (lf 3506535) (lf 1153022669072302092)) (node (lf 26941055082509) (lf 128108608413863) (lf 17047126068) (lf 1153040261929697302)))) (node (node (node (node (lf 1204359) (lf 7674674284960909033504) (lf 1204359) (lf 1204359)) (lf 1071952929991475342) (lf 1941707) (lf 136354072559706)) (node (lf 9961593089371192508422) (lf 15369576645) (lf 9224480056518695862450) (lf 1022413882368851988)) (node (lf 5972959257) (lf 131405666967751) (lf 3178761) (lf 124807187726392)) (node (lf 55528894341157) (lf 1126021967331868826) (lf 11678048342) (lf 8191075022739054264334))) (node (node (node (lf 1351813) (lf 1153043561404153892) (lf 1351813) (lf 1351813)) (lf 11363716797751741530148) (lf 1941709) (lf 1035941170838683726)) (node (lf 5436219409) (lf 7047094345) (lf 7986798679) (lf 1022431474689376278)) (node (lf 14698373275) (lf 12396576851988690042896) (lf 3260709) (lf 1022439174357893188)) (node (lf 2751782949) (lf 14967054497) (lf 139654620831864) (lf 1153043559927758862))) (node (node (node (lf 1384583) (lf 999902483718062136) (lf 1384583) (lf 1384583)) (lf 136351858458776) (lf 16040730801) (lf 1022395190134030348)) (node (lf 10134659219) (lf 14698520779) (lf 136904835801273) (lf 1022413883174158368)) (node (lf 103364831690892) (lf 1728659) (lf 3277145) (lf 6789077436038792790028)) (node (lf 15637749925) (lf 1892579) (lf 12081020980) (lf 1153009475603660822))) (node (node (node (lf 13624254603) (lf 17181409372) (lf 13624254603) (lf 13624254603)) (lf 466993) (lf 974931) (lf 1022401787338113038)) (node (lf 1253525) (lf 114912724033677) (lf 1153060609606975724) (lf 1022435873675477028)) (node (lf 221199) (lf 1777753) (lf 3408249) (lf 140746884349964)) (node (lf 97318390243469) (lf 1908841) (lf 139650057027636) (lf 1153043560464629782)))) (node (node (node (node (lf 1335435) (lf 936852087324147744) (lf 1335435) (lf 1335435)) (lf 11879702673) (lf 1958059) (lf 17047519332)) (node (lf 927837190414786694) (lf 56630687948871) (lf 8389566565) (lf 1022425976996937748)) (node (lf 14563877015) (lf 122609439695047) (lf 3178765) (lf 124806918537272)) (node (lf 125906229502117) (lf 191321265094732) (lf 13691314252) (lf 828740402936217614))) (node (node (node (lf 188423) (lf 936852088397889584) (lf 188423) (lf 188423)) (lf 101716973625493) (lf 16980484269) (lf 9298276019115222040654)) (node (lf 14026940559) (lf 14564270279) (lf 139654621749478) (lf 1022405086678351898)) (node (lf 10805797005) (lf 14027448525) (lf 3424565) (lf 1022439174492110918)) (node (lf 3288670245) (lf 17248755921) (lf 112161729380396) (lf 999880487445692436))) (node (node (node (lf 1646737) (lf 936849883737489464) (lf 1646737) (lf 1646737)) (lf 103916399648939) (lf 15906513073) (lf 1022405085738827788)) (node (lf 14161207443) (lf 13893197963) (lf 9187586568371679461560) (lf 1022425977802244128)) (node (lf 2214813711) (lf 14564237461) (lf 3490139) (lf 8191093036038052151308)) (node (lf 11745468587) (lf 107598678076773038304280612) (lf 17047175342) (lf 828744800982728726))) (node (node (node (lf 11476885643) (lf 140750642446404) (lf 11476885643) (lf 11476885643)) (lf 13356277955) (lf 2056437) (lf 124807187382286)) (node (lf 10256777027746147745798) (lf 936861435992506508) (lf 1153061709118619870) (lf 1022418281623388198)) (node (lf 6375530511) (lf 1777865) (lf 3187075) (lf 6789077437138304417806)) (node (lf 8707655931444491223180) (lf 15638257893) (lf 15302344804) (lf 1153018271965249562)))) (node (node (node (node (lf 1597603) (lf 8191327234213792120864) (lf 1597603) (lf 1597603)) (lf 3557187603) (lf 1663147) (lf 17047683192)) (node (lf 2214731791) (lf 1035937878814244998) (lf 2040053) (lf 1022401787874983958)) (node (lf 12416458905) (lf 8781650092566125297862) (lf 3162383) (lf 124807858847814)) (node (lf 8412526040113556504708) (lf 6376054863) (lf 2080903) (lf 140750105985038))) (node (node (node (lf 1237127) (lf 1153030368069730352) (lf 1237127) (lf 1237127)) (lf 9002839869819446395028) (lf 2089199) (lf 139653412601942)) (node (lf 11879587985) (lf 15638012101) (lf 13872496543863466164280) (lf 124807187480602)) (node (lf 12684845197) (lf 14027432081) (lf 3342663) (lf 1022439175163199568)) (node (lf 7046832169) (lf 140752388292816) (lf 125355869110316) (lf 846761402407534614))) (node (node (node (lf 7379454317793767374980) (lf 999900278654992440) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 9224218816401005428890) (lf 17248690353) (lf 124807187365900)) (node (lf 1243006692703223812) (lf 1679437) (lf 1007707) (lf 1044959918857977888)) (node (lf 270359) (lf 1098997070428668052) (lf 3424613) (lf 7231952416195958210572)) (node (lf 12550791339) (lf 9003074085041039229092) (lf 119858847760436) (lf 140750106050582))) (node (node (node (lf 9887797121270128132100) (lf 1153043564356943952) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 8338874188302428700867) (lf 2023651) (lf 1022435872199081998)) (node (lf 10134634630) (lf 1695823) (lf 17249067257) (lf 1044959919260631078)) (node (lf 1319065) (lf 16711885001) (lf 3416479) (lf 8191029986742780477454)) (node (lf 97318524510351) (lf 16712016101) (lf 136353133035596) (lf 8191183115727181119514))))) (node (node (node (node (node (lf 286731) (lf 846773497706709024) (lf 286731) (lf 286731)) (lf 8781442908838841073806) (lf 9150634525732254580904) (lf 16643981398)) (node (lf 13758734477) (lf 125907840311491) (lf 1859795) (lf 1022405086275698708)) (node (lf 3825410069) (lf 122609573945547) (lf 2105593) (lf 1044959919931719728)) (node (lf 12013838499) (lf 122610245001371) (lf 1425541) (lf 6789122473134578204686))) (node (node (node (lf 565253) (lf 846777896021721124) (lf 565253) (lf 565253)) (lf 12550824083) (lf 8389500973) (lf 139654889685116)) (node (lf 5435957261) (lf 5436416069) (lf 2023543) (lf 124807187447830)) (node (lf 14698111123) (lf 1712209) (lf 3277077) (lf 127558584074344)) (node (lf 8486285992611741450374) (lf 139652943790286) (lf 17046757462) (lf 999877188910809102))) (node (node (node (lf 79791760605869320014184452) (lf 1153049059767681072) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 136901614280857) (lf 17114718383) (lf 1144052859119042660)) (node (lf 1543675923) (lf 6107553867) (lf 141303956185305) (lf 1044959918455324698)) (node (lf 846764701211852940) (lf 6107586579) (lf 3490135) (lf 140753059471464)) (node (lf 15637749927) (lf 827491) (lf 1144026467081486380) (lf 720658409925640214))) (node (node (node (lf 9597722763) (lf 140750777450566) (lf 9597722763) (lf 9597722763)) (lf 16980091061) (lf 1153052362061512880) (lf 1044959917515800588)) (node (lf 1220755) (lf 114912724082829) (lf 1711436586065756268) (lf 124807187562532)) (node (lf 1812127759) (lf 48934106488855) (lf 3285391) (lf 140750105968652)) (node (lf 97318390292621) (lf 9076870068535266394310) (lf 139650460450868) (lf 999881586957320214)))) (node (node (node (node (lf 1335431) (lf 828750298540867616) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 1941675) (lf 17047437402)) (node (lf 783705509597364358) (lf 15369609413) (lf 8389599349) (lf 1022418280415428628)) (node (lf 5973155865) (lf 114912858267791) (lf 3211529) (lf 1022425979412856888)) (node (lf 88253503491431971867082756) (lf 1126021967331803290) (lf 126455515242598) (lf 8560009904213916385294))) (node (node (node (lf 1613957) (lf 140750106181670) (lf 1613957) (lf 1613957)) (lf 11363716797751741530132) (lf 1941677) (lf 1117005965339312206)) (node (lf 9731956877) (lf 7047159881) (lf 17114800375) (lf 1022435872735952918)) (node (lf 120409073868947) (lf 1513254010252525584) (lf 3162407) (lf 140752723673156)) (node (lf 3288670247) (lf 17248805073) (lf 139654889267324) (lf 1153018271562596372))) (node (node (node (lf 1646727) (lf 140750106329144) (lf 1646727) (lf 1646727)) (lf 1116994424494424216) (lf 15906709681) (lf 1022398488668962828)) (node (lf 10403094675) (lf 13758980235) (lf 9445854497302812360920) (lf 1022418281220735008)) (node (lf 103364428988556) (lf 14698569923) (lf 3342681) (lf 6789095450437302304780)) (node (lf 12416589993) (lf 1859779) (lf 1523886) (lf 846773497035620374))) (node (node (node (lf 10403045515) (lf 140752388063326) (lf 10403045515) (lf 10403045515)) (lf 466977) (lf 974899) (lf 1022405085873045518)) (node (lf 12147957909) (lf 130306155323533) (lf 1139548161054703804) (lf 1044959919126413348)) (node (lf 6375563279) (lf 1549287205854838808) (lf 3424633) (lf 1153043559793541132)) (node (lf 103915728511117) (lf 66527500755045) (lf 9150620987438333214772) (lf 6789122479731647971354)))) (node (node (node (node (lf 1597579) (lf 103364831182880) (lf 1597579) (lf 1597579)) (lf 11879686313) (lf 1859787) (lf 136354877866086)) (node (lf 927837190347636870) (lf 98531217821735768226848774) (lf 8389566517) (lf 1022431474555158548)) (node (lf 10805780629) (lf 122609439694991) (lf 3195149) (lf 1044959920468590648)) (node (lf 6641602578041397330052) (lf 1826911) (lf 13825531982) (lf 8191183109130111352846))) (node (node (node (lf 319495) (lf 999902483181191216) (lf 319495) (lf 319495)) (lf 103915996881045) (lf 15906480301) (lf 1144052857642647630)) (node (lf 10805715085) (lf 15638012103) (lf 2039929) (lf 1022407285701640218)) (node (lf 12684894363) (lf 1712335) (lf 3350935) (lf 1044959921408114758)) (node (lf 3825541157) (lf 14564335777) (lf 113261241024556) (lf 1153043560330412052))) (node (node (node (lf 1384601) (lf 8191291218610912624696) (lf 1384601) (lf 1384601)) (lf 1126003273486450858) (lf 17248886993) (lf 1022407284762116108)) (node (lf 14161240211) (lf 14698504387) (lf 9445854497302006923448) (lf 1022431475360464928)) (node (lf 270363) (lf 134154915823812) (lf 3195229) (lf 846773496364531724)) (node (lf 11611234467) (lf 130307766132933) (lf 1035941175670653006) (lf 8191183113528157863958))) (node (node (node (lf 13624369291) (lf 140750776664134) (lf 13624369291) (lf 13624369291)) (lf 13624713411) (lf 2007267) (lf 1022424877082640398)) (node (lf 83573018345606) (lf 1062963875027697804) (lf 1153061709118554334) (lf 1022425978204897318)) (node (lf 778263) (lf 2040025) (lf 3219847) (lf 846759202847375374)) (node (lf 8707709976289488486540) (lf 16712016103) (lf 2080954) (lf 846777895350632474)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153040262600785952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550840499) (lf 9224444023323630321834) (lf 17047715964)) (node (lf 3288473615) (lf 1035941177416278150) (lf 2072821) (lf 1022405086409916438)) (node (lf 14563942553) (lf 8191291231262545068174) (lf 3211535) (lf 124808529936464)) (node (lf 8412526040113757855876) (lf 14967070927) (lf 17047175303) (lf 1153030365788028942))) (node (node (node (lf 1368199) (lf 1153035865627951152) (lf 1368199) (lf 1368199)) (lf 9002857884217955877012) (lf 1958095) (lf 1135043453861691478)) (node (lf 14027071633) (lf 14564335817) (lf 13872496543863466033208) (lf 1022424877887946778)) (node (lf 10805747853) (lf 14027432081) (lf 3490127) (lf 1044959922079203408)) (node (lf 7046897705) (lf 122060287901856) (lf 126455380754476) (lf 8191048005539336503318))) (node (node (node (lf 1138699) (lf 1044936275599786040) (lf 1138699) (lf 1138699)) (lf 1126002723126591642) (lf 1153052362330144976) (lf 1022425976460066828)) (node (lf 10182836929063844724740) (lf 51132727140421) (lf 2072827) (lf 140752723378208)) (node (lf 6375612439) (lf 134154513055892) (lf 3457381) (lf 7674674273965792755724)) (node (lf 12550758563) (lf 57731273252903) (lf 125356405981236) (lf 1153030366324899862))) (node (node (node (lf 9887797121270329483268) (lf 140751984623704) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1613893) (lf 2023635) (lf 1044959917650018318)) (node (lf 1677910037) (lf 44535523106831) (lf 17249067257) (lf 1022418282294476848)) (node (lf 1319057) (lf 16711884953) (lf 3441021) (lf 8559964868217642598414)) (node (lf 97318524477583) (lf 15638241481) (lf 17047322700) (lf 1153022670011826202))))) (node (node (node (node (node (lf 548875) (lf 1153018272367902752) (lf 548875) (lf 548875)) (lf 1071953480082866318) (lf 1958125) (lf 2080854)) (node (lf 7527046280383705464964) (lf 13758963909) (lf 1859763) (lf 1022407285298987028)) (node (lf 5972893717) (lf 114912858300559) (lf 3416479) (lf 140752723509296)) (node (lf 8338730055520019054755) (lf 120410684874907) (lf 112161864081484) (lf 7969714093854136991758))) (node (node (node (lf 1155205) (lf 8191291207615796346916) (lf 1155205) (lf 1155205)) (lf 1482805) (lf 1941733) (lf 1144034165810479180)) (node (lf 3288604689) (lf 5973286981) (lf 8121147495) (lf 1022424877619511318)) (node (lf 12550627467) (lf 1513254010252525640) (lf 3326229) (lf 17181728956)) (node (lf 1035920284480454790) (lf 14967054545) (lf 139652607565914) (lf 140747018567694))) (node (node (node (lf 1187975) (lf 936852088934760504) (lf 1187975) (lf 1187975)) (lf 101716906541208) (lf 16040927409) (lf 9298276032309361573990)) (node (lf 1812111379) (lf 13893214411) (lf 141303956185273) (lf 1022407286104293408)) (node (lf 87971266199692) (lf 1794259) (lf 3211609) (lf 6789041407241773760524)) (node (lf 11879653541) (lf 843875) (lf 139649520156716) (lf 8191075027137100775446))) (node (node (node (lf 10403029131) (lf 140751448539216) (lf 10403029131) (lf 10403029131)) (lf 16980091053) (lf 1153051262549885104) (lf 1022398488803180558)) (node (lf 12147925139) (lf 112713566560397) (lf 1711436586065690716) (lf 1022425978070679588)) (node (lf 221207) (lf 52232641372183) (lf 3482023) (lf 1153029266142167052)) (node (lf 103915460059277) (lf 9076870068535266394278) (lf 8412634130898297126964) (lf 140747555438614)))) (node (node (node (node (lf 1597575) (lf 8191183119025716002848) (lf 1597575) (lf 1597575)) (lf 11879702701) (lf 1958115) (lf 136354743648356)) (node (lf 927820697673220230) (lf 8412634141899923931268) (lf 8121131109) (lf 124807187431444)) (node (lf 10805780631) (lf 122609573945487) (lf 3227913) (lf 1022431476971077688)) (node (lf 99517413499043) (lf 1126020317460381850) (lf 136351119892600) (lf 1153009475066789902))) (node (node (node (lf 1105927) (lf 846777896827027504) (lf 1105927) (lf 1105927)) (lf 11363716797751741415444) (lf 15906676941) (lf 139651801858126)) (node (lf 10805715087) (lf 13490512069) (lf 16712130791) (lf 1022439171270885398)) (node (lf 981886983751221386) (lf 1513254010118275088) (lf 3227943) (lf 1022431477910601798)) (node (lf 3825541159) (lf 14966988961) (lf 98967589650476) (lf 140750106034196))) (node (node (node (lf 1253521) (lf 7674728341350577111096) (lf 1253521) (lf 1253521)) (lf 136351858360472) (lf 17248919761) (lf 1022399588180606988)) (node (lf 10403111059) (lf 13893198019) (lf 9445854497302812360888) (lf 124807187529760)) (node (lf 103364831641740) (lf 14698569875) (lf 3359067) (lf 6789122472035066576908)) (node (lf 15637815465) (lf 1859747) (lf 16644423800) (lf 1153018271696814102))) (node (node (node (lf 11476787339) (lf 140753059151976) (lf 11476787339) (lf 11476787339)) (lf 401441) (lf 679987) (lf 1022407284896333838)) (node (lf 1482901) (lf 130305886822541) (lf 9445881521099734106334) (lf 140752723410980)) (node (lf 778267) (lf 12691900403601495359512) (lf 3449251) (lf 1153002877996924942)) (node (lf 130304007577741) (lf 66527500738633) (lf 1144052855897817140) (lf 8191075029336124031002)))) (node (node (node (node (lf 1335443) (lf 999902482107449376) (lf 1335443) (lf 1335443)) (lf 11879686289) (lf 1859755) (lf 17047535718)) (node (lf 1187857) (lf 927851487757353094) (lf 7852564533) (lf 1044959918052671508)) (node (lf 12416393365) (lf 122609439662223) (lf 3244301) (lf 140752723574840)) (node (lf 8412490009117514285188) (lf 6376087639) (lf 14630838362) (lf 1153022669206519822))) (node (node (node (lf 581639) (lf 140750106263600) (lf 581639) (lf 581639)) (lf 9002857885867424759972) (lf 7449927759) (lf 139652607197270)) (node (lf 11879456909) (lf 14027399365) (lf 66527500640313) (lf 1022408385213284378)) (node (lf 10403094669) (lf 14027432137) (lf 3195205) (lf 140752723689542)) (node (lf 7046766629) (lf 17248755873) (lf 11543429164) (lf 5903651740395191353366))) (node (node (node (lf 1646745) (lf 1153035866164822072) (lf 1646745) (lf 1646745)) (lf 1126003273486450842) (lf 17248886961) (lf 1022413881831981068)) (node (lf 7748434236364146507923) (lf 14698504331) (lf 9445854496202495295672) (lf 1022435873407041568)) (node (lf 6375612443) (lf 118761350267028) (lf 3514795) (lf 1153018271025725452)) (node (lf 12550774955) (lf 128108474179749) (lf 139654889586812) (lf 1153022669743390742))) (node (node (node (lf 7453250302387237781643) (lf 1153043563685855302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 13624729795) (lf 2007251) (lf 1022425976594284558)) (node (lf 83573018345606) (lf 1062962225558880396) (lf 1148555360443678942) (lf 1022431475763118118)) (node (lf 778255) (lf 1777817) (lf 3375485) (lf 7969669057857863204878)) (node (lf 8707709974640019669132) (lf 15638257865) (lf 13690912844) (lf 7674674281662374150170)))) (node (node (node (node (lf 106501) (lf 999887084515459104) (lf 106501) (lf 106501)) (lf 12148170915) (lf 8389501029) (lf 139651668459596)) (node (lf 5435957263) (lf 5436416071) (lf 2007269) (lf 1022407285433204758)) (node (lf 14564139161) (lf 8781587041621250719886) (lf 3178773) (lf 124809066807384)) (node (lf 1324080283297005574) (lf 17114587355) (lf 139651668041804) (lf 1153035863346249742))) (node (node (node (lf 1630343) (lf 1153040263674527792) (lf 1630343) (lf 1630343)) (lf 1515577) (lf 1958063) (lf 139654620708950)) (node (lf 14027202705) (lf 15638077641) (lf 13872496543862660726840) (lf 1022425977399590938)) (node (lf 12684894357) (lf 1712329) (lf 3211601) (lf 1022439175700070488)) (node (lf 11342766245) (lf 140752388292768) (lf 136350985551916) (lf 1153006177068728342))) (node (node (node (lf 1006739467) (lf 140749837140024) (lf 1006739467) (lf 1006739467)) (lf 103916399665325) (lf 1153052362330144944) (lf 1022431474018287628)) (node (lf 1243022085866012676) (lf 44535388872717) (lf 2089211) (lf 1022408385884373028)) (node (lf 270351) (lf 134154915709076) (lf 3408231) (lf 828739303424589836)) (node (lf 12550758539) (lf 108203214782563847118798918) (lf 136351522422836) (lf 1153035863883120662))) (node (node (node (lf 13758472331) (lf 1153043564893814872) (lf 13758472331) (lf 13758472331)) (lf 11953832472922519257092) (lf 2023603) (lf 140752723230734)) (node (lf 2214797335) (lf 52232238784527) (lf 2105599) (lf 1022425978875985968)) (node (lf 2617548835) (lf 104576584825608357357961290) (lf 3473789) (lf 1153003977508569102)) (node (lf 131403519221903) (lf 15638241449) (lf 125358150811726) (lf 999902481704796186))))))
set_option maxRecDepth 524288 in
private def p14299 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x46c12747e1843a08e21a1c26306851e863f081590f41249e08780f4924b04ac44348df8596245a446c12b11190cae46f832a924703ac29e492180de025248fc1d7113d24760ee834b83be0d2a48dc0ef06ad246616584ea922f10d404282f4922b1094272491382620d62488c34706a9158e1398296850703bc10f828306b9157e0be83c28aa30a3c1aa4289885e0a241ec454580da023229ec0cb01e9123e283856a8703044407a4369891e0fb425d434383ae096a181c26104b50b1616283430abe158c2a8853d0a8a0e04181816506d10766103820903b2069a487c1db04a92436036809489af135c42148bb86620b1c21788ba921701b4466490780da023a47ec44509e923d621184e8915710bc45548ed891a2296211839111c6229427448e386860dfe1c882c385860dfa470c443074213ba461c78f02b61dfa45ac0cf01e922ae24f828d07b1222605880928af70dd41e1431d88220c722bac2730535136600f88ec831313640c445738072241a2b7c0a911c10f7e25583de8adb137c461456989c623d22b2c1cd11c51566088824681ef00ec07b4557886a22aa1e8c4df11690f161e283d0831b008c0c6427f804a09fa03dc01f00f501e600f807880fb007c03e40f3806603ca06ec02101b9022e018808a834300d40d0419f806a067a070c02101c10a06012828081bf008406f40db8042036a14ac037052915562bd85588a73159429c452b8aca14aa28cc5650a31150e2b285428a5f15a429745238ad2148a2a2c5570a8915362b7856c8a6715bc29945358a6a153229dc5350a7514de2ba85548a5b15d429b450d8ae614b2022c50d0089142e285804489d3136427444e789b2139a26dc4d911110e0626d838086ff136c1bf43d3878a0f4a24cc039093122a601d88a891e7137c47e48f189be23ca466c039119923661e588f091a3074c46c48b989be22e2450c03f114122de01d88b6913f138c44f4277807e09da44dc1bf1135068e01e81a2834b00f40d241a7807a069a14dc03f05350a6601f8298852f00fc14b429d807e0a72279c4df09e513c626f84f089eb137c27a44ef89be13ba27bc4df09ed065e0158196871b13841c6438b89c20e2a12ec4e304b90e262708388871f13841c744eb89c223420c3c3cf030d09ee1e6827a812300e40484095807202521f4c3cb07d103ee01d80fa81f300ec07c40938072024a046c0390119023e01c808e810f009c04340f5807603d21edc3c907b50f9e1e583e687cb0f2c1f24195805606520cec02b033906660158198833700ac0cd428f805a0a3a12ac4e304a9095e271825684b3138c12c425b89c6096a125c4d90495137626e84ea920300e4480488589c22212006c02b0019232e27088ca8aa700f42a9490986ea0df2483c08d00de01c420e4077882e105403b88ae920b20644268271106d240e0a7814900ce021a480c0b3060e1262475c47508f6133224cc071011d0fee24c83fb0999135e43082711045135624d88ea86fb135423884d686f70f0c1bd837c801b012c006819891ff124c20f84e589b2139247ec4ad11e523ee014802d06ea0d5a372c68f0dca08a438548f98826118a47bc1ab0df523d60fd825c91db0114476807c91e710ec27848f188720f9a2b3c375099915762b3855c91d70dd41ad450f8ad2143c02248df91be01120c4c493083e0f1411d818911d60f4a2adc55b0ade15f2294c5730a510df61be805a91c7046c47145118a2201122a3c5470a4315d429048ef854e0dc2476c5150a1923ae2ad856f0afa1392474c34100b515262b485488a3715cc28d48e78a7e14562ba851491cb0474471c0bb00b511ce240847306b1144628880db0aca1492451c0451146152a46fc8df0a1d2386154810b06e20cbc2a488df8ad2150246ec0b300b5236e08f805a91b3083c1afc43f040d0d5e1ab847706bd235e11282231161235626f844509e1234e26f84b1088213c224ec4dd0939230e46184f091a30d1c1c4453d8aae14f22b0c5670ac1233e1498736919b02c404748cb882a12141c743df85260f7a141c283003923260e6825086670ccc18f48c7858e0bc2459c2bb00b522161658884910f138c441825b110e088c11288b2918b228c022488389c6106c0ee81df1105230e23f8254918310fc10145798256223a283c5070af1223e271888e917f0ce417a48bd83b6107245dc28d05e1160e23c848906b1153e2c1854e917310ec27a48b7819e03ea1a5c34906960072167c2d3059e007245ac4f909e1154e1e583cf0349142628485528aa315ec2a848b385ae0b5400e48b1859a0b2400e40d580ea09e406a801c915f0f341e7801c915b076c10348ab810a07da454c11301e9127624e84ea914f047c12848a58a9e160c2bb40f7812a024c008804f01ed228e2b28510914309cc14c44c38986093a44fc21d04a92276014811700b5226e0c081969133128c11c43138da60a7c36a4277862609dc14b489789c6075c20e4895807a070c02d4893807e0ad402d4891826204d411e47f591161fd409987589117050409a874c89db0afc02d439d868e13841ce888a84cf137413384ec87b30f241ec488f868e0e2a446c4e105960e3a445c2d10711092e24a842509c90926125805504912226246842309c912f624882410979221e1c7848904b522161a3838e91070e3c1a6834f0039) (q (ReplayFast.packedGroup 6 0x237a0c0c1d3128227c44b0818103e5208621587c985960bd23aec75d00f10c0e10e83028f1b00f401f83e88ebb239c194475b84c62492250c26112490a262508288843f1d7416e875a830f087c0c343d58a1e0f52162c293058a0f1a0eac8210f1a05cc3e4418783aa061a4fec33113f70b1c17a493d894224f23afc85305be1d7a40fc055009e08623e2c0b7010d07de09b81f68f87073410c47878f8605cc3c3427584ea0b623c4c7890f8a05cc40f49eb93d6203c3e081730f0927ae4f587d502c21dca48fc25f123d1866028804f049d17862f0861885df0e2c1c684890836096a173c2e705de10724fcc41105e127de0e6824e93eb186c4f9c2410bc527c610188cd041527be00a808e8bc309042f04979885a118a27ec1530f350d3e1c4812907160e341a782d700390e261a682d50711061e0c78186868708741a144f189fa12b4278495f83a610b420e4297856a0a5a196c3310659114e21a845312be07d21bec37d076a1192474c33f11d10636200818c86a30d444bc43d3892e0f4a162c3990589001e0508006939f0ab44e749e1820a27824c7c42d131d27b608180da8a6306c429840d3836a034a2b3c4fd0acd270e0e589c285d30afc1744299856a0a62126c1d10499260e15d89828867102421943c7886e0f1a4abc1c712ad0f4621d83d09143140c1044091815a02422b1c2af0ac5226e15788a0805700ac44d49eb82b205743ca49df8442277a46dc8b111ae048c12d428987fa0a22184c1cd11b50ac615883090539270e15d89c2926f00cc080850e832b065449b819693d302cc187890693cf10f423089e588160c824f1c42d08c1273e08689ce8a8b02c42a249e1845203820f8c407082607c24ebc0b913ad13b60e784ec87c301d4039841c8617127c4ec429987c20c2c14c49df843e00724eec43d058e10ac20e412d825a00721b4c24111fe123c1b4463183f602c42b9462f88ee11f4268449d893a18bc1cc8636893b0e6c1cb8630841310a424e42018412104c10049db815e241a1f2c43907c925a607e896893b3109c1ed49d785d6021a4eac0c301b50a5604782fb0529274e17089d180be026403c49cf896e0dc24e6c2b1061a0a5a4e5c31712c1271605989c493930c1c4b049c7861e02cc04749c5861a023a4e1c3d70809093608f824c92c70ac44b149c1823e093a4dfc06100f126f60e8805a91e70d1c1c7452d80b2093a27dc4fb11e5001e28a852d000d26ee1a3838a8887110c27a427f83a20942003c2e304fe001c03c406b84ea0a3a034c06900d61072000c50f0002036a4c1c3d7051d06fe0df89828a23008428849b98042041c15485108623009c05a805a860f0c1c188841c936f123427241fb83f607fc20e49b581720b9403580868a8f031c1b6c10701b6151c1b649b3862e0a5a4d8c1d103920f6a4d7c317120d26b615783170ac513b605f84ec804b009415388c493570d9435849a980da22ba219c4170865268e04d8678886707dc4d281f484cf10cc23a82668bd30f742f448f7934623dc37649a7815a019404649a587920f3c4af495b8492256c12749a3836e06c436f49a184662622048c06501211bee4d08705035a1bea4d0c1bb03621bc2159c2b31325267e04c88c493130f241e78988933b1ae435a82290d05266e01b80330d5126661e483cf039606624cbc1cb03e52656187896093270f2c1e6829a93230adc147498f842a074422f498d8dda1a5c114871493171c541388704931307240cc473f8d9a1b1c11486848e0f1b7438b82710e0d1abe399873f06ca1aba4c3c20f08bd04a609481250039228e451836c840f101c2068206930b070c0d3498383020652233c22303ba0952229c43503ed112e229844b08391196233840708c90f7e215833908b90f1e1e383de870712241c1888304b9260608880f892ff0e0c44343d3884209040c583d292fb071c10c497b873e13ba0cec1cb033925e623e8349099a0aec14748c783a2093a1a5c4890a760d2c12d45558662231a1e9c3d3097615542b5450b81de0d7217cc347125d063620188fb00b5034e114818c81a3034c068848a833f067c28542f385f2102c179453b8446077412d453187ba06821eac0a90a820ca417d8960852b0f740d082950a7614c20cfc50d033d0ba61ea82e9051d25de206841b05e925ae15d842b12d50c8e2138404863b0c741914975856a0a724b9c47108fa0d624b8c40708220bd24b7c10712c925b606788a892d70f5414743c5815a0f124b4c0c501b50936265824c92cf252c06d4965818e036a4b1c309052d258603280ad011d257e0e381989167128c0778239047a07240cb455b805a22ca1e2c065010d0cb61638916864f156c1e24231822e08c41284041864e0104196495d85521cf2195c1ab0655256e08b823c92b3015c1274575855e15d24abc1eb032d255608780f8812702bc04949538a6608b24a8c25d044a03ea4a7c1db11aa11fc12e494d84ae096423f841309e1252e28c85249293076c12e44e78846139a4a3c1d704c609524a2c41304b9250e0c5849707a525060e98206927f062c1154567895a159a27bc44509ed24f60c9823c926b098449a493b81de226249cc2cf083924c627984f508fe24c249bc4a107b124d610e82569267044c07c493188260952497c4a301de0d62496c35906ae24ae24f828e9253) (ReplayFast.packedGroup 6 0x1d720a1c13b0d9d04860448121090a0f341e482db08ea0a3c15c8359009a00b452580e5099e1b3a090c29f013e018c194816d0a7e145403c81650a6e15042918089064a04840a186a50e3e25bc491868e8287121423a814314aa194a0a1c1410dae25bc0a18684824310541e48409079a0d4c15c828f05ea0e4c09085530282099434280db13020d9a2a9c6cf07561c8a1b3c1050d990d861e5857485d70f241e682b705d50c0639d82fd0e650bfe357811982320d841b186a882331cc41b386ac821f043c45a40278076033c01340d985fe0c04397406d81b21a4408c86bd00da04c4368406d8aa61cac03681610ce9154e08c86bd00da19d426a83ab12da1b440ac86a68233135408c806d0cea05b4395411987521cb2036c1190d4e00e406c869100da1af40a885530da1046606c8691023213522a9c0d90d2204fc38c4067807201b2013c3cf079a009c03341fd838207f42a940d981b229422a8c1d1099629020d8c0350362011211cc48708ea07a411c89a489bb09b438544cf805229321f6c0291495099e0ac866a84cb16a4127c15102a619a20c4c24f04ca18741e48613092615442e88267041e170c48a857d0a9a29741e586170a0a186c1f684a7097627cc077818884cf154422b824f84ca103c20b8551119e1744105859b0792184c127848708ea083c2e18a5d0e2e1bbc393826d03161b742f18a57047601b412e42658aa2099422b84dc84cb133c2a8826714ba170c1e486130dda062c1328724899f0f2c30b83c90c26093c23d847507d60fb430d8501099d15464c6824f0aa21c541358704931b103c20b837b04061742132c2650bc506261e48613049e121c23a898d0312178a467c3cb079e07040d3455187d615422d4c69d02ca19b22a8c40f0812118419f855080db00a41e783cd00da033400e437b87960f3c0e281a6849f0dec20783c9079a233c12783df0b52299c02b828e8a5b015c296424f849e141412442f780ae0164123424f86f6233c12784c914c5093e016848507920f3430c85a905ee093c02b804901da0a3a4c2c9850e5d25664ac86d294cf103c20488eb13ee117a4aec95d055a0aac39c495d92ba1d02532c2a305421d02531c485125d261639e83dd0ded256636483dd0db523ee1e583cf1309233e26a837b0b53047c207840906ea27dc22f83b308c11356242847506a90dee4ac84c709aa11641bd840f082a0f2c01c803f0b520c7c2d188cf0b490dee26a845912b2132c263837b01760f0a1bdc4d508b2256426381d1031a23ec08d837a89ab256420084c703a2103c24283c908120f3423189ff06820a3c2cd889d09a925661e581d1079225642024a618582297e0e78a3c94bb0f241e78a4885ef103c1e483cd00b2073417b828e94b70f241e581d10576101252cc6530d96078c3634369894e0da20d2c1c50349295e243847504d204fc11d4a55827e0d62529c1b503721b82379c6f307ba1c32175c2eb051d2946242847506b91546204840f08be118424283c9079a11d417b83b30aa1293e242847506b1232624284751192047c08b8358949b04f4098807691970c5c44d4129879e0f3409444dd881211d426e41298252232a525c13901ca050c03b41e987920f3c0f48a49838e065a523c48508ea291615c835893db000c4f649a9819e26a2521c3ed0e89290615f8a3c91bb1034209845e857b0af446e49e5884a26da4a9c40713c913a64a984e88f1b0e6c43b42c7887a00fc01c82c688831104258878c947f10f4205830508b915ce0fd85728a7b0d841b287ea8233046429e433384fa03641ab42c7858e0cca47ac39111e928f61e583c9080928ee0e5819692b7088c0ee825c838708dc0e1895a847b128c11e8239039224a251cc7db02b21e6a033c067003928de3cb87d702b22042178c4ff11e10b2e215833905960bc2500c43d06350c0e0958a01060528ce27f8a3291c313fc47044ab86720f0a0f8c42d03e2118a162c4ab058928d61cb88e2889b113420e4a33887625ea45ec42b117913461ba849b09a128c609b835c945f004407a4a2d81d60d5a3efc2fd0fbd28ae450826894530ce417949bd857e26f2513c7ab02b21faa248c241092212ea1edc49f07b5236e15c802d007202c41844435844a097217bc42b067211820c8c43503ae098c2ab8085051a064446d82f6944b128c11e4a23872e2292510c261143f03bc3f0c4a30fc127fe2158a1e931f031428845ef914217ba4a1c215131d22f627188bc8acf109c4ff44218842250a23cc49b0acd067e01a819e850711e4141429583620a520c0c20f0301287e19c846294230ce416683bb1422239250ec20f13c5286e139828e930f10b421f8986943310f418f49ff887227fa49cc43d127103b6251835506b20a1c0764a1786e60a3a50ac28f06b9284e15c835c942310ac19c89f985820ae44fc83de85a70f143e282d3064103b6076805a941f102c208845e859b0ce41e0407f80fe0b3417a4285885e22c400e828505e128360eb82189417073444e495392a615f21e8c47107a1263e0e481f1131d282606880fa83b308040e281d887b3109c1ec4a07885a07ca502c28504f5280e057808e89f321a443784b7109910a621484f909b9280620d838e867b0cf444a48bd887e22f24afc43f12bd27fe1f9846093e310ac4fe4941843a098448748df8672))) (q (ReplayFast.packedGroup 6 0xf2420483cd08ea0a3c1ac807f01ca22ba001c07d000600ac0028115027e019c07280f50d4a059c35d407b8d861b1425b86b880bf1b140b386b08057000c03e806d000a0ee402f4005876e293a001c07d000601b424284750cda00140158457011601ec04c83588117131c52d407b80da01f4001866d0056001415d848508ea01ec51e84c506b101ee36686cb03721b540558685020a00841e683c905760a3c01c802d082a10241e781c503961b2439f803505ea019400e80c301ba14944628993062500ae1e483cd000a0aec1478039005a105420483cf06a61b5c01586d505ea0aa40568065003a032c07180e70d3a156c4cc8101035207140e786c70d921b2c011817f0156067a015c455000b00e404582b70166001404e8a0b06a61b5c1e580d9000a07f44ac802b0d8e1b6c23d83c908ea1b3426984b700f6190c0c580ef0bd90276045848508ea0ecc1ac4005856e0bac01586c7090a11d452c809d000a0d6204ec2eb0ca61b2c051802b14b21b6c1e580d907920f3415b828f05b602cc36381b7005a0d4c033807b0d661b34030811700f2225428b86c912b214bc0bf81a08117103c204846101160d4c36b86db08f60f2c23a81fd013a1b3426984b70c2a0ef44658958813b022c01c83cd079e00b436a809d014a194c032801d01961a741a986d700561b1c0fe86c902fe02c436d82ab039a227415786d306ca0a5204ec02b03fa022c364803506a61b5c36d86d505561b1c0db802301a623142a5809d139e1b32069c3530dae0434366809d81de1414464408b8db61b5415586850116194c052809d01a6041408386cd11b61b5a069c02b0d8e07f4364817f0db606dc01181fd033e1b22045c685081e10240458105020e1b3436b88db08c1022e01c83cd079e00b4032801d01861a1436a86db00561b1c243808b01561b2c0fe86c902fe269c06989a90ad2038406e851f0a1a14c406f40e1844e1cfc36781cd022207b4128850104d1034e24284870286035a045c6db00561b1c0db86d50556022c01c83cd079e00b4032801d01861444342408b806e037a015c6db081e1024015808b01a608e423040d38db600ac1e483cf00ce02744ab81e90295022e36d802b07920f3c0e489a1032e105448b8392805700e4016848507920f3415b80b3051e00ac0e4898900b6047c076402b8796036436982a305d6194c00f83c9079e1b3404581e114ba066c01586cb044e1b2405186cf046a1a1408280e10a4206c2045c6cd037a0f2c06c86d3054600dc1e483cd056e0a3c16d82eb0ca601ec1a986850472041436580a309b101ee1e483cd056e0a3c16d82eb0ca6121423a86d706b2019c359806100f6145c2a489ce80fb000c04586dc800b0d4c34283c9079a0a3c16d8653005a099429285190a5601f403d80a3000a1b2c06988db0d990996342803912d21a744d4814683eb074444e409985d60adc22c80990ca61b2c05183c9079a0a3c16d83530aa21a14366810500fa145c29180e1044e266439f409987920f3c0f08a3b14b1022e036808b076a026206cc30d113502661a98393081e105420483cb05ea0eac2ba831b03e9022e036808b01320aec06c408b80da099404542ff8812103c22e40d9882a12141e48409079a11d406c426591d601b41328485079210241e583cd08ea0adc175828f06b227f41d7889b12460bfc314862b148618b2132c26508f6103c1d7829189de0622132c2fb082a1024045835307260bd40fac9610cfd0486207840914be118a045c415090a0f2420483cd08ea022c06cc28f06b204f417a408b8812103c15d845c800701b4001808b00da0224090805f090a11d41ac83cb05f6226c06c83ab06010486036809987920f3415b851281170f2c17d889b0da60bf436a83c9079a0adc14782db05d6194c4e885170a46121423a808b0d0a0d640a3896912da1a72045c54905d6194c04c801f056e00b41e483cf06a603bc36b82a101161a741b28937020206a41b78199096a1b1c51e81b70db5022e07280eb011200ec45a8076800701b4001808b01bf0d84369408b80da0f241e680df056e0bac14782db02421974044848508ea07d4354803b0652022a0fac9d10a2e148c0b289690d7e04c4349412187920f3415b828f07960cc444d40df80da022402f80df099e050438d40df890a11d41598358800701b409080030649017e09e83668007000c02f84150522103c044831f082e0f2c04e88cf130a082c2ea409d881e1024230405f80be0f241e682b704ca0a3a045c3b506b1018e07e898e80bf0bac02f865102da0ebc331405f890a11d41da89128007000c04c809d0a360bac22c865680070f241e682bb051e0b6c001851713a216a2001c52307920224242841708120f3c23a85530116000c02f80630a360bac3288131026a0d6432681f50aa2037c51d86e481170f241e682bb051e0b6c045851d0a2a01e42d4c3390a37146c32f455388b20d9c28dc1410e39144e19c828e864b0f241e686d5056e0bac147865304cb0b6c02f809900f2144c28d808a8243099409086d884cb04840368089064a09941b34537834e23da267c08906cd09960a0872082430224192829f00da048413283670266050435d4393890a0f241e68475148a0a3a1b3c415079210241e682f5051e0134523832981ca133a132c6b30286027c329805f05c2) (q (ReplayFast.packedGroup 6 0x201ac005023e102403b804100da0d4c1c9841505ea0ae401683cb0e021cf40dd8083112a1bdc01a8099054615d43974099800601b40028353011210241c9841505ea01f4081802300c61b0401386aa8083001403680410996296a020c089000601f4081802100ee01b400282b9081e0f2420483cb08c613144e18405009606a40e280411136032c04c85230a1e027414f870f13c21ba204ec07d0dce278438640998112000c03b806d000a0d4c1c982db0a8200ac197829f0dfe09c4386402b800601dc015408980ee000c05480a70e010106001807700da00141a9839305b60bec0448541008200aa044c40900da00141a98393082a0bd4001807d020600b420785230116022418f408b85660012044c06513aa22ba03ec06d079615d4036800506a6000c349807d00ee1a2c204840f04e21a3434c808b08c101f6001807700da00141a9868b00fa1a5c2a882710d1901f6036800506a60e4c044868d067601f2044c07700da00141a9868b04e2000a03ec2a300ee01b400283530d1606ec175864d000600dc053839305b605e4016811f00fa199c01c82bd03921a1c0f184d9028e03fc4d4868080fb01b400283530572047c01688950d120f74326807707260b6c2078417079602244e882050a2e1634297805b0a6207240bf868680ef01b4002840906a60e4c20a8077117d01ee4a589be80ef01dc09d806d05d600141a98003005a1214243807b013a01f203dc077027601b4002835300060264341807b02a6199a03dc3cf0792255c036800506a6026434382eb0d2a01ec1c982db0572000c0fe88db0d121a3401a81ab0212264c349829f07a9026603b813b00da00141a9802d090a121c04c809d80720194457893301ad026603b813b016e0f3c1e4895700da0bac00282b9000600b404c8309013a034c0a9869b079e0f244ab806d000a0d4c05b802d05720c2403b813b133a0bac360848708ea08ec20784150796044c4c9805b063e073c0e086b70d7e1b1417e85e881a7000c081806d000a0ae4338866b0cf219bc0da89930cee00dc14f8022813b000c078809c8133000c01d8099013b093c1334099800619a40a9869a80ef02dc0368005057200b403b88db061200ec352800302b219ca03bc4dd0005019e1e483cf0df6255c47b405f93da01e2017c8fb0195008e0638510801b07442ad4005800601b4016848507920f3423a800d05760a3c1ac892f01d60b6c4cc805f05d604dc04180d3000a28f4449803b007200bc01e84b501c201f403387390dd61cc433d86f9053e008c17e832a80cf15bc36081510d55017e0068485079a01b41e4892f133211d41ac80e501d60aec1478003082a102417a809d08b2039c02f87030dc2042c1bd806703561bc2033c4590e060f2c1bd80f50de21a8401a857500ee1bfa02fc48508ea0d6407280eb01ea01b4016800d05760f241e6828f090a11d41ac80eb125e2664204841505ea026402f800308b2039c04e82db079603842ba806708aa1d0a04cc45914a606cc0d686e3067a1b7a033c99b00ce078c34f80770dcd019e4cd84d905421aa40a886bf02b2019c09c867280bf000c006806d057610241e483cd051e105417a845901ce12144978999013a11d41ac80eb0796198432b8655021606cc02f864f0aea00cc32e80778542026202fc03b00be0fb432d405f800601b422c86570166156c0e8805d84e21962006c48508ea0d6407580e501ea01b402f82b7090a11d41ac892f07920f3414782eb005a105c1e7805d011201dc0cd800d1496114a03bc00301360f2c036857501c603844cd82eb013a01dc33286610c9e197432a8365036e228a03bc06d05d60274001809b07920f3415b828f05b60f2c1e789d10a2e143c0d4853680bb0f2c036805f0aea121423a835901ca03ac49782eb00060f241e7805d00ce04e406c843303350176001806d05d6121423a8359079615d407180dd005a0f2402e80d9001a01da02ec0030142007c1e5806d056e15d44cd83c9079a0a3c16d82eb005a0f3c01c80b3003a016c02e81a901bd0376325864f00ce0372073c0a70142195a06fc0e101bd038e5328731055a1cd2070c10b01fe1ab206fc0450a2a01e432780dd82a2194206cc09d133619f433d866f0c9619a433b82ad021606dc050809986ca228a02fc00300da017c04c80d901ba056c33440dd81a61214497855881b3057c00140cb806e00d437a409980da00e4002805f090a24bc17b405f80da034c065800302f2026402f83c281a701640258004819712141e483cf125e066204cca4f000602640658673027219aa065c923049d0266527800300fa032c4ae80310132034c06c86c30d8a1ad40de8023118a152c4e740d992ba000c065807d149e02640698031027204dc392809d037a23142a589cf0e3d034e018870f0e261c5435c86e3036e04dc01180450cb214544e940cb82160424388409d8046007c32a409982a6000a03ec0a9134501ee01080230d0d017e0368039000a291c033806d0072001402c8361005a04a4001848507960f3c49782871246069c02f807b0e8226ac39a407b823211ec23a84d307920f2c03d85fb0c2a177c307860b0de6125c45285030bc101ee03d807d096e1c341b286a280fb0544356405f88f611d426983cb00be180c2ec860504821bca015c70104e21c3a002c02d090a) (ReplayFast.packedGroup 6 0xf460a981510ee50f3e271836108a210721e6c3d108510c8e232832308c50d6e1a3892c85cf11c41ad400380060b9a1e5c40d11f106961f181a485eb0cec45540e792ee0bd4073825c8793172c12085ce872713244534383868e0d62173c2e706ad0a6e12086048037006c14d437d86fa176a1c0c33908560bd21bec2410c150d6e23e835a86f7123425c436f8a121604273436390d21f6c1b1886c86cf23fc27284250b750d860ed8a0c86bb10fc107897886970d2c40b43518816104422e434f947e28621a5c84b04e220d219ec16f02ea1eda123c0eb01de091a085c10b071d0cee1ff83fd00b50c9e1938784866f102c2088460863f0cdc18f42f788560bda19bc15502b6058c3de432b881a104c23043298fe205ac3c7432782d61fb2135c26b10110a161428754819b033400e432590fa1f9c1b28874863f1fbc0b387c6862f11f41aa431388ee11f4266430d831a133205cc0b900d10c263c581710f8d0bf622482fc8603102c20884628243103c204812108b90bf6227841c85f7007c2b3889a81ff10ac03f80fe83b310fc0ec845e84a71ee43c081590fd905fe112825302fd084e108821300b5085610a821700b50bde4b8846085e712640fd41ff83fe2222167c789059e1f940ac87a483c7078c0b3816b0efd078e3c181710f7d07860f181e1144d0bae3f381710f4d0266009809883ef107c0fb40f381fa03ca164c2c9140903fe24480fe808b10c402242e3892a13a2167c15d02c21de2114c7b50452218211bc037046d08a6114882a80f7259417080a500f5087e10f82e105c6213a101c407081a080a060c0c1059d07860b0815d0efd02ae04f80ab0f2107560f081d483c71f2c0f188228147028c052883c85bf13cc27a847f12890b3e4cb805a858b28e440c42bd82b61f3a159c2b30fe2059c3e542b382aa056c3df42af862a15ca14ac961028d08ee11d82950f0605643df429582a605443bf41e183c20a543be42a3906a20140ae87cc84d709ac402429582ba1ea2142c2710eb1097e12f881285070d1c1c489191429099e25f846909810996038809483db051c0f6814884bf211c1388832849f056c3b9423b8fe21e3c0b287ca80bf071c0e6805e83d303bc0f4893a847305ec0be805a846f20c41368806846b05a442141fd823e231a0fbc8ff09260c9a0f9c03f055e016a0f4c1c91449078e0b9878e81e7031407941e182c205643f441dd8fb607460ae886c838303141b1836c804712341208023136d06f60de81c10ed60b743b341c185be0b8443941bd90e21da41718878817b0e84221405d823602f402e41b7815e26cc18b89ee8367153424841b1836206cc0da82290f620b843d941b590b60b8442a41b3904e0b8441441b18e921d841148752835b05d43df41918a0a0dd40c88197125e0634122862e8357072c0e8805e834f0fcc1ec41a194260d620cfc0a5137d06660e3809c80d301a4043419186ea06420c9c25f0686075c10e893d0862064c0fb41978682157a0c8c02b08fa24ba014c029032106060148a1082ff00a449c417980520a120a1c0290eb504b601484a0825300a41a7411980522492089c02911d1044601489de821b00a4276410b80520e0a084c0291239040e014834a820300a44bf40ff80520a0a078c0291205035601480d481db00a42b240e78052235a072c0291105038e014888681c300a416740df805222c206ec029112903660148892803b00a400e405b8052016a03ac07505b1035e242847d090211dc50440d3918605c40af87ca813310b404c406780e6019a065c4370589030e2518890813b128c11b4099887e0602045c50506f9022623b835080fb00a416081cf11c901de40c826d109901b60af815b0ef5019e01481dd0259018e18c83150839017e251823a80bb00a44de404592ee25c417981f307ae278a020c49b06b100de137826b102100d62158439066e0fdc22e402980521612018c497127d00be25783f5005500b601980628057126c1ba8505099900a62cc8029005a0d5c01588d5075213da015c029005a11c423e835c804f090442f4023891e1302010c03d0072106c208820a803f0abc50d4005803e00c44cf4001800209f426a4003800209f45284001800601b4002835300020bac03b80e700fa040c1c982db0042148401180db12d200ac06183810c9d0086001807d020601b4002800105d601dc073808b004e0fac010803511f61bec017804505460ecc39b403580020014001817900ee0ecc383402b80ee000c02e8656804f000c000807702f2009c01584550e0d00ae013800300ee262a013c005000215441d9874480471454290805e800301dc036800506a60e4c20a840905ea0224020802700021cf4382802303721c52000c02700ee00ac00081bd03761bf2015c027055600aa000c027081e102403b806d000a0d4c1c9841505ea000c0bc83cb0e0e000401b8031075215d418d89610ced000603e806d000a022400183530726040c16d80010131009e2048041011201b400283530726105417a8035004e019c011c09d006e0a7c011402780ee0f2c1e781a9034e1bea011c00300fa040c01180630d8a009c3584067806a001408f84090082022403683530726105417a800300fa040c16d82b9005a020c44a80670001027603680050572264c39a400180420aac19785410a46)))) (q (q (ReplayFast.packedGroup 6 0x83c0e98a0683ab077c09382588383125451141a584ea0b6413c835481130d64044835681af248c49980fb01f2035c1ac83570032015c495419181de128c1cf82f906e60a0a088c3cb00ba2372004c00902210036004800c80530024014418d8012110a02ec00900b9039e00480e68303002417a417f80120cea085c009021505e60048a0a82e70024186415d801205fa0acc009042503fe00480fe8287002410a40c180120302097c009047104b6004819080cf0024033407d801201f2094c00903e90466004818c82270024096410d80120602084c00902f1040e00481428203002409440ed80120462072c0090225038e004831081c3002408640df8012042206ac00902050336004810080f300242ad40738012035202dc00901d9013600480e480970024071404980120382023c00901bd00fe004889c803b002400e403d8012016a01dc4ff0073098401c843b13fd00e610e890f087613ec45c88f1123e234c4a6856d08ce11f403983a10012111c40f828913ee0a7444c82c90199008621d8406801f21fc29e887680170cd41d24009804200e401d8009075a0ee4007800b059d003e19c80208017002c004859f001e169c1c885030b59003e0048021075a0ee401c803b07660124025800b02ba115428281d50b5612dc17c825113d5002e27f8009807e008419a807900120e7c519800b076a0682005c049061d002603c802106720cd41e684df008e002c004800f00960b640978433007a13ec026403d807a00e41004079917200841d78039007608ea026c5970b22161c2c483990b1623b42c7403f807e008401c803b00f201340b983a70fc6056440e4173807e013401c803b03c1013601c8079004200ec1d783b50fc605cc43f403f804200fc01d83350672168c2cf804d075e169429e878c809b075c01c836b0076169402683910b4e08ec095859c809b00fc01d8324804306941058021041208d445c804d0b2a0e8c0058009025e00e401d81e2809b23c423f804b09f61104026843b0646251c0e04235807e00e401d85a314320b442d3839105d5082610482c70b25082610585948043082c0d28209007200fc2d08a1900421642105c1a5007e00e401d807902e21f7c3ee41c1808e012c1b081c10431075e10485ac838300f401c843f0415069627f859a834304c44b94111894604441ff419f873e0e341c5841108fa25ea06cc9230299032651a839106dd02d61bb8a2c801b126c1bc81a106ae0c4c006862e815711c418b407980f200ec06940a385420db203cc03f0f3a1e6c09a878300761dfc09f876f02d21eac1d783ab0f3e1e8c14f83650a8d006e15a81a507c6006a016c1d7005a25543e7402d805a075a030c06100f100b60e08299108208d441f802d0f5a20f415487f3027a1d5c051806105c201e61488078805b0a643f9884101fa03240e0883d01b6149428c8235107e0eec154836d06ca20ec153883905ba067c3ab80b5139602ac06c802c854f26b40b28790846b0a643f983ab04690a6609a883684e7259c4e941c1875e0ed4421883f038220e4153832e83830ebc42183b5107e1c241f88273089a1eb40b481c10fe60ab442282e905320f840b989c50f2111361f88273139a1e4409881650fe50fc61d78843076a20fc41d82a1065f07043d6816902621fca0ebc1d7100d0af629f832e83af075c15e428184e6258a0ebc0fb019e05543f940d98092015402b8238805b03f4062802d01b606a4292852701b207cc29c8535108a20e414083f111dd0616491814e805300a40eb82630aae06144a3402983ae098c042802908a50a161cb85f682670dd427d8285089a100420183390a0a0f0c1dd823902660b1c44283a4850b13ec282833906ea0eec410842b13f60e9205bc0b705091136226850506720d441c0802b06ea04f44b9444d8a0a0ce42bd42c5903213f440088b70589034606888a888970cd41d083c086430fcc46c81bf13b10c7e21e832085370a6c18f4409885a1022223c81f149227dc04e4443884e0cec22e443786ba107448088d088670d84207430f861e22d40f0430f8166241a000c001061d0f5600083d480c7000403143cf80020f3a05cc00101710bf600082fc82ff00040bf42af80020aba034c00100d110c600088bc8853000431843e180020f8220ec00112bd105e00089dc860f000418341fb800207ea20ac0011391103e000844a81a3000406844098002225a203c00108390ffe000848a87fb109421185c487db1034209845c869f05d43e042938c8e0a4c31e433d887e287218ec8b701a50bfe24a84930bcd0bce444800101620bca0aec2ff0f0e05840ae877685ff1e8440d429b82c60cf20c4c29b0bb104861a7831c8217042c44740018312103c204812100010a46473832e82430edc1da845d07da06241db83b5058204820c4c00103120ecc1d3840f08f60a420c4c3fd031200041d482fe831300041f6840f081229840c4846287fb0f040c4c4ff03110fd616e832e8463073411843ed86ea00021eec1cb01390a160f5897c840f0a143a841d9840e07621ebc43b0645018e21d842b061e2484031431586022862187c315087a0c3c318846287ab111c2264329884e10ac4b5899108c90996194815f02aa1e0a031c41d00c609921e8c3d102ce056c3f643d18f8205543dc425384a60f443c281650f81) (q (ReplayFast.packedGroup 6 0x16f401c84b1006a16bc12488d5003204bc1208a36804f170c2d8802709fe006a013c8a109fe02442dc85b7072e170413085af092a22942d981330b7e0924013409189fe04ac0cf407591420242039c8a10c390196135826d00c901ae40a82711091018e03187c102e21e12033c85f10ae0b843b1404387820eec1808351023a010a02ac21f0ebe2142029c923028d006607c80fb00aa006400b81a300a500ae01580d880430984098802080cb09ac137882e80c7057c127404f809e22d202cc0590f021fec0b087ec80b301643c281570f2901660a9816d101d008610e823c802b180400a8613004213ec307403f89fe10ec1cf84f48043184c27f8021032218241cb88ed0bf200e42f94021896a184c27f84df0bba0924120801b0042255409a87d7033e1ff4304816902ca23b42f988610f2e17e44a780628043184c27f843b09be01942ff839b10c20e7c30488ed0bf212ac21589ff12660bcc51b401591421842005c00b002a0f2c44f401581de0874512801504b6076c05b8144802b087444c8015023e28940058127029e07ac05b87c50042056200ac3c3001700ec01f8015014e0efc00580cd060500fe01d821d067e04bc05280ad04b6237408883dc80770eb422d83b9007600541a58335007e127201dc0a7043a095c19c8455094600ec1c48383122208cc0f3403b8892113c27183e106720cd425181a505fa037c497401589fe03bc10e8015087600ec05480a7113214b402c8193081201ac17340598152005410e88990c3228944878067096211f43e180590562227c233841b03be23744e1827b0246007202cc059014e0efa033c059043a10ec01d80a909c60d0c12d840d0156237405c82bf120a1864094814480b3005421d80a9043a08f409880e904b614ec0558343081a044446e805907ba04ba00ac21d0076029c25184e307fe019c06a80df069213fc2798075002a103c194807302620d5a03ac30500e901ce05484e3094608741ff803b01aa10ec03984ff013a0834482861901de03c204ec21d121e138c25183ff01aa02a421d807309fe03bc51280a10059019e066834d09e60bbc033844f070e0052039c21d09461024039818f0386061a02cc059057e0adc22f819509860272056c1310186072444c40ab843a02fc0528360815302a412280e90fc102a60728243143d029e10e80ef1132289408f81c901c902960e68198814302fc4be408b82321192044c14312f1016e09a825c808324641ad403f82560bba017c2850c4d00ae0878184804310ac4fc401589be0082006c505002a00342bd4015802a022c1ba850506820cfc22c817906260102006c08b002a0734282805b0236091c0064015802a028401f801506ea00bc282802b08f2237423f8973026204fc12d81d90ba500fe045801502360dd424d8505026602bc08c817308ca02ac19f8335014a27bc147401581160dd424d850502660f0c1df8341067e0cd40528089022e04a401f817301ba11e418988dd01560a3c00a80a7087e271c10240a7941e029c09c838f0749029e4a189d70296174c09583a4814b126c21383fb136200fc4b9408b86ea1414268890912e6100c04580eb01c9022e052850512121004045857a814b0dd428284d112e6242422c857b0176045408c408b825e100c04540a18802100c097409f84c2087451081e9138224a41de409b89fe27fa04bc1cf032e12ac10c812f010a0aec514409184d2006a029c3e9052e0f9a006c053001901f6241815c80ef088407f40618632018202ec49f00b901a6206806880cb13fc225400388e6000a030c0b1055d0176145817f07b1010e03e80e1077500ce01987d902ce1ffa019c16f02ea1eea012c17502ee1dd200dc0770fb6006c0128819015a0742012c01b012e018443480770fb600941b1836510ca010c3cd89af139600ca021c06100ee00941b1809f003500ce003814c8037006c012c0770fb6001c3d780c501fa036c28f852901e5006e030886900ee1f6c00387af018a03f4019836306ca219406d8525003626e401280a710cd006e03b87db000e1ebc06280fd01b6149c29a85250a860184434836510ca0d8c394804306e2019440c805d109a13e40dc81af056a20dc4168277003607e41ea405d808606a408d805d10de06ec41b80bb03e60ebc431886707ea21aa02ec11b00ee1f6c00387af018a03f402e82b510ce06dc071879b0eca09cc435406180c22064032c07702b61f6a030c0770fb60eac0ba886c800f001c048800700c2219c03b87db02d20ebc436406180c2001c1d580770141018643482a90136200443580650eca0b840528060814321b400387db026205a4400409b8262001a048c1311001019609e800781222064032886b01361d940508353074e218c0de8867054a001c15e40a1903201dc3ed83c3058a27a405040a78502218a050c1511001026e04d881900ee05443ed409b826e2002048c81900ee0772032c0a910ce029c050809b00ca20dc3b2879b06620792032c729014e028404d88370eca1e6c032809105ca0bb40fd409f813e0ebc433407792aa260403b40ad8152028404d88670eca26543cd406580ca02b404683c5085a0f140e98729082907961e2872903ca07bc183820f0121079e185899080d3104c0f3806880f3073c03c41f5864e05540af878083c3124424784da83af) (ReplayFast.packedGroup 6 0x16c2fe400380b6000a012c80d02b61f4a00dc335063d002e45a8062800b22dc4a84001802e000400680c0800305f40bd8005075e006c21e800b001a004c000839500b6092404f401b800a004c007c05b074900160bd817d0026016c01283b5066a03940d4801b028204d409f8357093a158c43f876d10061ed443b896f018e041c15085250146001400780b70f5500960bd817d0026016c1dd8043010602ac00d8141026a009444087b510f621843b68803020a01ea012c49d005e10f450080cb03790006077817d00b60ebc1d583a5125e246c2398583069201e40208001017a0864194401380b6004c0128103004e261c2e94027804a040c009800900b60eb419e85d2804b0024012803100260094013802d024a00241ce82f9074e22a4232890b01a5009e00483b1004d00b60128009005a00c61d482f8805b0acc1ce8923028e25841324025801a005c09588f3002e04ac009800909c20b5c0128a0f06a2030c3e283af00a608ea012c2d7081604ac025800909c2016c1d683b1066e033c1188061124627d4129401780b617d2009c00d00b6186c00982f907d6016c00b81030c42013425485e503c217c200bc01305f20fac02d80170bee02442e385eb03c200c425284a70c7202a431d401787d60e7402d84a9002e123401d857d0a9a27d425d401789520fac01c80350bde12441e98571014215841f983c7007d004e02d860700b60dd400483a70112186c1b583eb0952004c00b8571097a099c2f7823f1442013200bc05b00120e7401c82c106ea0ddc1d583a907d615841e3809b007e05641fc802d138200da009c3fd09520dec24789b6801300240808017124e00241ce81010026280c4dd81350049010602f81ab08c900261ce80090202004c020809500d9002602b839d0202004c04780b3078213fc1de88cd12c20e2402084e1068e15e4275837512320cdc0288353142e260c2b3800900ed01461a380510946142a028c9190af2004c04780b300a223341c9806b013228aa035c961054601ac30f405780da01064918101002e03d44548057008101762a2806c806327942be85330afe15742468241031600c4210805d045e086c1f7836c807b0fe41fb803c817f0f0c068823a80db02fc03640d5945603c2067c14703da1f12061c40b00c2030a065c00b003d022e1dc808b02de06b2057c0af03b6032a061c9010601025e0618096819b1e540b587fa80d7081c12f82e100d5032e0878435124d03260bb81750ee503160b1834e8183247c06040c386e60ddc0a140c180b601cc13180c3020618341c880a50181030e01485fc818309244244089868e0ea41b9837506ee030406180c50112050c23281f10872072c20289c3093e28c2060c3ab06ee0dcc1d4839d09c203241c280c081930ea41b9837711e6104404440c1811210b420e814308ca104c48680c0818b04ec061c39d12c20eac1d48933047501b60368308804b00943ec81710f3102fe0ba816302ee1dc202ec2410a661534115846d0979002e02e842702fe00f41ed81c708c1000e48f812d0006002a03fc1d508ce01fc112810880ff10bc03f846704ae048c08440a580b627d203cc33502f605f421e818d00f2007c18a4079887a063403c801f0241027e00d8141013e019c052837c813f17dc03982ff06ce15dc2a7809e814b019c0c480c9014902f619a83c308e60eec000835712e623842c18329017a15a42fa40bd826a006a020c389008101f6111807c80d31064034405d80ae0172023c047086102be057808d0177004449340b9819e043c45483bc813f183447185fc80c30184179408b9006059c3f5400989660022041c375023a0ed41db89f70c32119404581fc80ef053c0eb8a2a8007044c1308002804f0be41da83ab004d00ee4f28018803b04ac00e4021851a28a405a80830301000e01d8935024e00840778a21013e053c30c80030749002e061800a8007021c077833900ee28940f4842b087a22ec4f885551166020c1438183007a0ddc00140b7945e023a056c05b0c7d02a624f832080b702a427f84df086e235402d807508fa23f449783a706e60ddc0ac80a9088a13c427f88d308c60f5c23281c5040502a627f80a911720bc405680f7121a024c15940ad89fe02ec1d584ff015a068405d4071815a22dc05b405b815213fc23f805b088a252403880bd017222b205ec9db121608da038c05b095a2504124405b88fe02a403884ff00b602ee18e826480b702fc27f847f017a0ebc05d89470432073c1f6805b04a902f605e82de817f13fc05f823712aa11fc0548071095a031411b8955079202da062c02103c502fe23f80a900e212b41248981017e030e0108934817f13fc06940bd826a24c205cc4ff116e11fc48780a9121604d406940b78f2e05c43eb40ad84ca25540f1400b84c2002a055c007077502a627f80bc80e302a4486825c80df02ac03780711182280404940ab811a280c460841b1401001e09f83b7000d02a60ed8920814f228414940a591421782050c8a10c8902764508632813722842eb409191421902026c8a10c4900fe45086488073228431a40359142172200ec04d12b6042c12e82d505ae089400e4027808613aa00cc5c311421704013800d0b7e16dc27f843b007e16e41c885b3067210ac04d83df00fe0fac0e7810d074216d446680cb0b62))) (q (q (ReplayFast.packedGroup 5 0x2c44b08499119a07fc444838100220844013805500460a6c097801705720f3c1dd40239246249c0a3401b80120294124801b014a0924010c02101720322010c79502e2057c3ea810f101d007e004801b80960332009c001000e10f4009801b0002089c0528249000e005c21e84e30182105c013801f00aa0b4c1e289e6803f138c091801f066e01242338135077a22a415c83770059007e20b843d0636101c213801e803710f40008227014a092400b84e30182256c00d825904ba105c112807d004e012421389530636007c1e280548037005c00380010836077c19581db003602c40464013881a106420d832b0852006a000c01307720ce4000401380260d0419a8227014a092401083ad120e01c2010c01306720d0419a8227014a092448380d713d5004e19a8227014a092400983b9075e01c450180bb0115004e19a8227014a0924009829b12460a5402c401386720d041138249075a00844918149028e01a401180d5136a138c0094023844e09240f682368043089c052824907a1004e2078236800f001c1f58021002604cc46f82cb015a09f401b803b03ee15f4018854d07e600ba010c037000e0fac0108341005202b401183f3005e15ac283803b09b6085c0408045004d00be02b84908047001c0108029015a090424a83eb004600bc272857d0a661534248803108da07dc199822c80470fac1b58023005f107c018402982fa0d04282857a804300fc0258007007e0fac0148505015a00d41bb80eb016a25cc13e81f700620084017802700b6010201ac17f007a00c41b480408053001c01f83eb005204cc02880ad06d6008c20f8021006100a624a800707d6009c21184e50aee153c00680ad03c211ac1bf8038800f00fc1138029000e004c007804b006a0f0422c83bf049a135a01ac03f000e004c025800f004e00a4113817b02fa046413f803d10c225d41208877006a029c04e4035892a22940264007805200fc113803500ea001c271833908561f24076812b111a25840a0847708fa02fa003c051049a00fc113800f00960b340108007033a08a2028c339001e0eea01ac3390052245c1ae8097060100a60148037004e14141f5805109520782014c03708ae115428283eb00a212a411384910ad6141c01d88ff005202140228034807f0174013832d007e0fac01b813300a20064254824b036615f202ec39d009a00fc0e0803680b7129c0f040038006005a02bc4a70081014602d861a809b016c306404b80b61272021c05b0bc5010602d863a807f016c303403980b618da01bc05b00e500d602d86228063016c31c402f893e0fcc0d3856307c900b60ac805c804f) (ReplayFast.packedGroup 4 0x9240be83b1010e019a007c0170182089c00384670002009c03f819b014a092400c882503160052005c0070002089c0528249108d001e00280170182000411380a50492001c0078027001604ec0a08011934e07d2007c017003a00dc24a80c1003210940268009072a000411380a50492001c1c888f5114a214c42e85770556153c161846f068a0b8c1b688590752217a005c42b13e20bdc073890d103e04d40054005802e076c00e80c109c600240008227014a09240028417001d001600881db004e004c00d801f00420014012402180421e4c09a80af0ff2059c3e9402182d6057c3fc81351019007e170801f101605540ad87f7116e1f4200fc3b110ad006e00d8747003e1d3c05787f502ce1d2a00fc15502b61d3445b874a803705ac0af888b0e9d004e1e2813b028207d2008c1db04b2119c0ea8849108e048c023802705c21d641e287c506bd00260008227014a092400980090042007a004c029000e000400d80130012089c052824912c20bdc013805505f600b40be8a03012601bc008833d037e008c019813f009606c2016c053053500a600d80130002089c0528249000e276c1de80290246258445482f7018a009c0da87608053173400082270492001c19e8a2b00c9006e0098001044e006c48582270002004c00d80a50492)) (q (ReplayFast.packedGroup 1 0x1c0ea800b001e000416d80a5049200241e280870022013c0314009814a0924015802505c21d62000c00f05b6005c00381d5018200240008227014a) (ReplayFast.packedGroup 0 0x18043001a089c00b80c1000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14299 : (runProg 6 (evenMask 217) (s14299,get4 s14299 0) p14299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h64 h78 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14299 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7361 u30 30) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1176 u95 95),(R u120 Z2709 120),(R (R (R Z5475 u27 27) u91 91) u107 107)⟩,⟨⟨(R u78 Z268 78),(R (R Z7850 u64 64) u110 110),(R u78 Z268 78),(R u78 Z268 78)⟩,(R Z1738 u42 42),(R u121 Z2940 121),Z6102⟩,⟨(R u4 Z555 4),Z1995,(R u120 Z3301 120),Z6470⟩,⟨(R u65 Z840 65),Z2321,Z3878,Z6921⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7486,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u121 Z1271 121),(R u53 Z2760 53),(R (R (R Z5558 u29 29) u63 63) u107 107)⟩,⟨(R u4 Z345 4),(R u4 Z1827 4),(R u121 Z2981 121),Z6186⟩,⟨(R u15 Z612 15),Z2027,Z3413,(R (R Z6554 u30 30) u110 110)⟩,⟨(R Z940 u23 23),(R u112 Z2435 112),Z4548,Z7028⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z7684 u64 64) u110 110),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u32 Z1407 32),(R u117 Z2843 117),(R (R Z5816 u63 63) u107 107)⟩,⟨Z384,(R u68 Z1864 68),(R Z3078 u64 64),Z6270⟩,⟨(R u78 Z692 78),(R u120 (R u112 Z2076 112) 120),Z3691,Z6682⟩,⟨(R u68 Z1002 68),(R u112 (R Z2504 u110 110) 112),(R (R Z5100 u27 27) u91 91),Z7191⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7731 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u78 Z1532 78),(R u120 Z2908 120),Z6010⟩,⟨(R (R Z466 u14 14) u42 42),Z1939,(R u121 (R u117 Z3148 117) 121),Z6354⟩,⟨(R u15 Z714 15),Z2194,Z3789,Z6836⟩,⟨Z1076,Z2645,(R (R Z5325 u27 27) u91 91),Z7284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7434 u30 30),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1180 u95 95),(R u117 Z2738 117),(R (R Z5482 u27 27) u91 91)⟩,⟨Z281,Z1750,(R u121 Z2944 121),Z6118⟩,⟨(R u4 Z563 4),Z2008,Z3337,(R Z6492 u64 64)⟩,⟨Z864,(R Z2342 u110 110),(R Z4212 u23 23),(R Z6942 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7561 u110 110),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1302,(R u120 (R u117 Z2781 117) 120),(R Z5719 u107 107)⟩,⟨(R u4 Z352 4),(R u4 Z1836 4),(R u57 Z3002 57),Z6206⟩,⟨(R u78 Z634 78),(R Z2052 u48 48),Z3422,(R (R Z6568 u30 30) u64 64)⟩,⟨Z970,(R u112 Z2486 112),(R Z4708 u63 63),Z7034⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7693 u30 30) u110 110),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1442 u91 91) u96 96),(R u120 Z2893 120),(R Z5868 u63 63)⟩,⟨(R u1 Z398 1),(R u117 Z1903 117),Z3097,Z6298⟩,⟨(R (R u78 Z701 78) u110 110),(R u121 (R u106 Z2117 106) 121),Z3727,Z6745⟩,⟨(R u68 Z1010 68),(R u121 (R u117 Z2538 117) 121),(R Z5192 u63 63),Z7200⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7762 u30 30) u64 64),(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1548 u96 96),(R u57 Z2914 57),Z6034⟩,⟨(R u78 Z478 78),Z1962,(R Z3183 u30 30),Z6378⟩,⟨(R u15 Z718 15),Z2215,Z3854,(R Z6873 u64 64)⟩,⟨Z1113,Z2665,Z5368,Z7290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7443 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u120 Z1215 120),(R u117 Z2744 117),(R (R Z5497 u27 27) u91 91)⟩,⟨Z330,Z1765,(R u57 Z2950 57),Z6138⟩,⟨(R u68 Z580 68),Z2013,Z3355,Z6514⟩,⟨Z897,Z2356,(R Z4248 u23 23),(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7642 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1326,(R u117 Z2786 117),(R Z5731 u63 63)⟩,⟨(R u68 Z366 68),(R u68 Z1851 68),(R u121 Z3036 121),Z6226⟩,⟨(R u78 Z679 78),(R u112 Z2058 112),Z3506,Z6634⟩,⟨(R u4 Z980 4),(R u112 Z2490 112),(R (R (R Z5088 u27 27) u29 29) u91 91),Z7160⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7708 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1446 u96 96),(R u120 Z2900 120),Z5966⟩,⟨(R u65 Z427 65),(R u117 Z1911 117),Z3101,Z6318⟩,⟨(R u15 Z706 15),(R u106 Z2164 106),Z3735,(R Z6783 u30 30)⟩,⟨(R u68 Z1016 68),Z2581,(R (R (R (R Z5221 u23 23) u27 27) u63 63) u91 91),Z7242⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7807 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u32 Z1623 32),(R u121 Z2930 121),Z6058⟩,⟨Z493,(R Z1971 u110 110),(R Z3259 u95 95),Z6402⟩,⟨(R u31 (R u15 Z722 15) 31),(R (R Z2268 u42 42) u48 48),Z3862,Z6902⟩,⟨Z1124,Z2681,(R (R (R Z5419 u27 27) u29 29) u91 91),(R Z7306 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7452 u30 30) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1229 u96 96),(R u117 Z2750 117),(R (R Z5506 u27 27) u91 91)⟩,⟨(R u4 Z335 4),Z1814,(R u121 Z2974 121),(R Z6166 u64 64)⟩,⟨(R u68 Z587 68),Z2023,Z3376,(R Z6538 u30 30)⟩,⟨Z914,(R u15 Z2416 15),(R (R (R Z4366 u27 27) u63 63) u91 91),(R Z6998 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7666 u64 64),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1337,(R u120 (R u117 Z2833 117) 120),(R (R Z5806 u63 63) u107 107)⟩,⟨(R u68 Z373 68),(R u68 Z1859 68),(R Z3073 u64 64),Z6250⟩,⟨(R u78 Z684 78),(R u120 (R u112 Z2070 112) 120),Z3637,Z6654⟩,⟨(R u4 Z987 4),(R u112 Z2500 112),(R (R Z5094 u27 27) u91 91),Z7177⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7723 u110 110),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1497 u95 95),(R u120 Z2904 120),Z5986⟩,⟨Z440,Z1919,(R u57 (R u53 Z3110 53) 57),(R Z6334 u110 110)⟩,⟨(R u15 Z710 15),(R (R u106 Z2185 106) u110 110),Z3776,(R Z6829 u30 30)⟩,⟨(R u117 Z1062 117),Z2607,(R (R (R Z5318 u27 27) u91 91) u107 107),(R Z7254 u30 30)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z7839 u64 64) u110 110),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u65 Z1703 65),(R u121 Z2934 121),Z6078⟩,⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z1976 u110 110),(R u120 Z3292 120),Z6430⟩,⟨Z758,(R u106 Z2282 106),Z3874,(R Z6913 u110 110)⟩,⟨Z1156,(R u120 Z2699 120),(R (R Z5448 u27 27) u91 91),(R Z7349 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7396 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1177 u95 95),(R u120 Z2710 120),(R (R (R Z5476 u27 27) u91 91) u107 107)⟩,⟨(R u78 Z269 78),(R u106 Z1743 106),(R u121 Z2941 121),Z6106⟩,⟨(R u4 Z557 4),Z2003,(R u120 (R u112 Z3304 112) 120),Z6474⟩,⟨(R u65 Z843 65),Z2334,Z3881,(R Z6931 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7487 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u121 Z1279 121),(R u53 Z2761 53),(R (R Z5576 u29 29) u63 63)⟩,⟨(R u4 Z346 4),(R u4 Z1828 4),(R u121 (R u106 Z2982 106) 121),Z6190⟩,⟨(R u78 Z631 78),Z2028,Z3415,(R Z6558 u30 30)⟩,⟨(R Z964 u91 91),Z2441,(R Z4552 u63 63),(R Z7030 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z7686 u64 64),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1435,(R u117 Z2846 117),Z5854⟩,⟨Z387,(R u53 Z1879 53),Z3085,Z6274⟩,⟨(R u78 Z695 78),(R u57 Z2095 57),Z3692,(R Z6686 u64 64)⟩,⟨(R u68 Z1004 68),(R u112 (R Z2506 u110 110) 112),(R (R (R Z5101 u27 27) u63 63) u91 91),Z7197⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7747 u30 30) u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u78 Z1534 78),(R u120 Z2909 120),Z6018⟩,⟨(R u106 Z470 106),Z1942,(R u121 (R u117 Z3149 117) 121),Z6358⟩,⟨(R u31 (R u15 Z715 15) 31),Z2196,Z3791,(R Z6838 u64 64)⟩,⟨Z1088,Z2649,(R (R (R Z5326 u27 27) u63 63) u91 91),(R Z7286 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7438,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1181 u95 95),(R u117 Z2740 117),(R (R Z5485 u27 27) u91 91)⟩,⟨(R Z304 u23 23),(R u106 Z1752 106),(R u121 Z2945 121),Z6122⟩,⟨(R u4 Z564 4),Z2009,Z3351,(R Z6494 u30 30)⟩,⟨Z882,(R Z2344 u110 110),(R (R Z4220 u23 23) u107 107),Z6943⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7565 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1310 u30 30),(R u120 (R u117 Z2782 117) 120),(R Z5720 u107 107)⟩,⟨(R u4 Z353 4),(R u4 Z1837 4),(R u57 Z3013 57),Z6210⟩,⟨(R u78 Z635 78),(R Z2053 u56 56),Z3493,Z6618⟩,⟨(R u4 Z973 4),(R u112 Z2487 112),(R Z4728 u63 63),(R Z7035 u64 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7694 u30 30),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1443 u91 91) u96 96),(R u120 Z2895 120),Z5954⟩,⟨(R u65 Z415 65),(R u117 Z1905 117),Z3098,Z6302⟩,⟨(R (R u78 Z702 78) u110 110),(R u121 (R u106 Z2119 106) 121),Z3729,Z6753⟩,⟨(R u68 Z1012 68),(R u121 (R u117 Z2544 117) 121),(R (R (R Z5193 u23 23) u27 27) u91 91),(R Z7201 u64 64)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 (R u31 Z1611 31) 32),(R u57 Z2921 57),Z6038⟩,⟨(R u106 (R u78 Z479 78) 106),Z1963,(R Z3205 u110 110),Z6382⟩,⟨(R u31 (R u15 Z719 15) 31),Z2242,Z3859,(R (R Z6880 u64 64) u110 110)⟩,⟨Z1114,Z2666,(R (R Z5389 u63 63) u107 107),(R Z7291 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7447 u30 30),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u120 Z1218 120),(R u117 Z2745 117),(R (R (R Z5498 u27 27) u63 63) u91 91)⟩,⟨(R Z332 u79 79),Z1782,(R u57 Z2951 57),Z6142⟩,⟨(R u68 Z581 68),Z2014,Z3372,(R Z6518 u110 110)⟩,⟨Z908,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z4324 u27 27) u91 91),(R Z6988 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7646 u30 30),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1328,(R u117 Z2788 117),Z5750⟩,⟨(R u68 Z367 68),(R u68 Z1853 68),(R (R Z3050 u91 91) u107 107),Z6234⟩,⟨(R u78 Z680 78),(R u120 Z2059 120),Z3566,Z6642⟩,⟨(R u4 Z982 4),(R u112 Z2497 112),(R (R Z5090 u27 27) u91 91),(R Z7167 u110 110)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7719 u110 110),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1478,(R u120 Z2901 120),Z5970⟩,⟨(R u65 Z428 65),(R u117 Z1913 117),Z3102,Z6322⟩,⟨(R u15 Z707 15),(R u106 Z2177 106),Z3739,Z6803⟩,⟨(R u117 Z1053 117),Z2582,(R (R (R Z5234 u23 23) u29 29) u63 63),(R Z7244 u110 110)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7814 u64 64) u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u65 Z1689 65),(R u121 Z2931 121),(R Z6062 u30 30)⟩,⟨(R Z517 u27 27),(R Z1972 u110 110),(R Z3260 u95 95),Z6406⟩,⟨(R u15 Z723 15),(R u112 (R u106 Z2279 106) 112),Z3866,Z6906⟩,⟨Z1125,(R u120 Z2693 120),(R (R (R Z5425 u27 27) u29 29) u91 91),(R Z7342 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7480,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1245 57),(R u117 Z2751 117),(R (R (R Z5507 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z339 4),(R Z1815 u107 107),(R u121 (R u106 Z2975 106) 121),Z6170⟩,⟨(R u68 Z589 68),Z2024,Z3382,(R Z6542 u30 30)⟩,⟨Z915,(R u15 Z2419 15),(R (R (R Z4368 u27 27) u63 63) u91 91),(R (R Z7000 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7672 u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1338,(R u120 (R u117 Z2834 117) 120),(R (R Z5810 u63 63) u107 107)⟩,⟨(R u68 Z377 68),(R u68 Z1860 68),(R Z3074 u64 64),(R Z6254 u30 30)⟩,⟨(R u78 Z686 78),(R u112 Z2071 112),Z3651,Z6662⟩,⟨(R u4 Z989 4),(R u112 (R Z2501 u110 110) 112),(R (R Z5096 u27 27) u91 91),(R Z7178 u30 30)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7727 u110 110),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1498,(R u120 Z2905 120),(R Z5990 u30 30)⟩,⟨(R (R Z462 u14 14) u42 42),Z1924,(R u57 (R u53 Z3122 53) 57),Z6342⟩,⟨(R u31 (R u15 Z711 15) 31),(R u106 Z2186 106),Z3778,Z6831⟩,⟨(R u117 Z1064 117),Z2608,(R (R Z5319 u27 27) u91 91),(R (R Z7256 u30 30) u64 64)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z7841 u64 64),(R Z253 u14 14),(R Z253 u14 14)⟩,Z1706,(R u121 Z2936 121),Z6082⟩,⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z1977,(R u120 Z3295 120),Z6442⟩,⟨(R u112 (R u78 Z797 78) 112),(R u112 Z2285 112),Z3875,Z6914⟩,⟨Z1158,(R u120 Z2703 120),(R (R Z5451 u27 27) u91 91),Z7350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7424 u30 30),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1178,Z2716,(R (R (R Z5478 u27 27) u91 91) u107 107)⟩,⟨(R u78 Z274 78),Z1744,(R u121 Z2942 121),Z6110⟩,⟨(R u4 Z560 4),Z2005,(R u120 (R u112 Z3307 112) 120),Z6486⟩,⟨(R u65 Z845 65),Z2336,(R (R (R Z4194 u23 23) u27 27) u91 91),Z6935⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7512 u30 30),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u121 Z1280 121),(R u53 Z2762 53),(R (R Z5586 u29 29) u63 63)⟩,⟨(R u4 Z347 4),(R u4 Z1831 4),Z2999,(R Z6194 u30 30)⟩,⟨(R u78 Z632 78),Z2030,Z3417,(R Z6562 u30 30)⟩,⟨Z966,(R (R Z2453 u79 79) u107 107),(R (R Z4620 u63 63) u107 107),(R Z7031 u110 110)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7687 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1436,(R u117 Z2847 117),(R Z5862 u63 63)⟩,⟨(R u1 Z389 1),(R u53 Z1885 53),Z3095,Z6286⟩,⟨(R u78 Z699 78),(R u57 Z2102 57),Z3722,(R Z6710 u64 64)⟩,⟨(R u68 Z1006 68),(R u57 (R u53 Z2512 53) 57),(R Z5137 u63 63),(R Z7198 u110 110)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7753 u30 30) u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u78 Z1545 78),(R u120 Z2910 120),Z6022⟩,⟨(R u106 (R u78 Z473 78) 106),Z1954,(R (R Z3180 u30 30) u64 64),(R Z6362 u30 30)⟩,⟨(R u15 Z716 15),Z2198,Z3823,(R (R Z6847 u30 30) u64 64)⟩,⟨Z1105,Z2660,(R (R Z5339 u29 29) u63 63),(R Z7287 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7440 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u117 Z2741 117),(R (R (R Z5487 u27 27) u63 63) u91 91)⟩,⟨(R Z328 u79 79),(R u106 Z1755 106),(R u57 Z2947 57),Z6126⟩,⟨(R u4 Z566 4),Z2010,Z3352,Z6506⟩,⟨Z885,(R Z2345 u110 110),(R Z4236 u23 23),Z6944⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7596 u30 30) u64 64),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1311 u30 30),(R u120 (R u117 Z2783 117) 120),(R Z5722 u107 107)⟩,⟨(R u68 Z361 68),(R u4 Z1838 4),(R u121 Z3026 121),Z6214⟩,⟨Z644,(R (R Z2054 u48 48) u56 56),Z3498,(R Z6626 u64 64)⟩,⟨(R u4 Z976 4),(R u112 Z2488 112),(R Z4732 u63 63),(R Z7117 u64 64)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7696 u30 30) u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1444 u91 91),(R u120 Z2898 120),Z5958⟩,⟨(R u65 Z418 65),(R u117 Z1907 117),Z3099,Z6306⟩,⟨(R (R u78 Z703 78) u110 110),(R u121 Z2126 121),Z3732,Z6768⟩,⟨(R u68 Z1013 68),(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z5208 u23 23) u27 27) u29 29) u91 91),(R Z7228 u30 30)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7767 u30 30) u64 64),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 (R u31 Z1612 31) 32),(R u57 Z2922 57),Z6042⟩,⟨(R u106 Z482 106),Z1966,(R Z3209 u110 110),Z6394⟩,⟨(R u15 Z720 15),(R (R Z2264 u42 42) u48 48),Z3860,(R Z6882 u64 64)⟩,⟨Z1116,Z2668,Z5409,Z7296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7449 u30 30) u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u120 Z1221 120),(R u117 Z2747 117),(R (R Z5500 u27 27) u91 91)⟩,⟨(R Z333 u79 79),Z1790,(R u57 Z2953 57),Z6146⟩,⟨(R u68 Z583 68),Z2018,Z3373,Z6526⟩,⟨Z911,Z2401,(R (R Z4328 u27 27) u91 91),Z6989⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7649 u30 30),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1331,(R u117 Z2789 117),(R Z5752 u63 63)⟩,⟨(R u68 Z371 68),(R u68 Z1854 68),Z3052,Z6238⟩,⟨(R u78 Z681 78),(R u120 (R u112 Z2064 112) 120),Z3613,Z6646⟩,⟨(R u4 Z984 4),(R u112 Z2498 112),(R (R Z5091 u27 27) u91 91),(R Z7171 u64 64)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7720,(R u68 Z171 68),(R u68 Z171 68)⟩,(R Z1495 u95 95),(R u120 Z2902 120),Z5974⟩,⟨(R u65 Z431 65),(R u117 Z1914 117),Z3103,Z6326⟩,⟨(R u31 (R u15 Z708 15) 31),(R (R u106 Z2183 106) u110 110),Z3743,(R Z6819 u30 30)⟩,⟨(R u117 Z1056 117),Z2598,(R Z5263 u23 23),Z7245⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z7829 u64 64) u110 110),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u65 Z1692 65),(R u121 Z2932 121),Z6070⟩,⟨(R (R Z540 u79 79) u91 91),(R Z1974 u110 110),(R Z3261 u95 95),Z6422⟩,⟨(R u31 (R u15 Z724 15) 31),(R u112 (R u106 Z2280 106) 112),Z3868,(R Z6907 u30 30)⟩,⟨Z1126,(R u120 Z2697 120),(R (R (R (R Z5430 u27 27) u29 29) u63 63) u91 91),(R Z7343 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7482 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1268 121),(R u117 Z2752 117),(R (R (R Z5508 u27 27) u63 63) u91 91)⟩,⟨(R u4 Z340 4),(R Z1816 u107 107),(R u121 (R u106 Z2978 106) 121),Z6174⟩,⟨(R u68 Z590 68),Z2025,Z3384,(R Z6546 u30 30)⟩,⟨Z916,(R u112 Z2429 112),(R (R Z4420 u29 29) u63 63),(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7677 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1339,(R u120 (R u117 Z2835 117) 120),(R Z5814 u107 107)⟩,⟨(R u68 Z378 68),(R u68 Z1862 68),(R Z3075 u64 64),Z6262⟩,⟨(R u78 Z689 78),(R u120 Z2072 120),Z3686,Z6666⟩,⟨(R u4 Z990 4),(R u112 (R Z2502 u110 110) 112),(R (R Z5097 u27 27) u91 91),Z7185⟩⟩,⟨⟨⟨Z175,(R Z7728 u110 110),Z175,Z175⟩,(R Z1499 u95 95),(R u120 Z2906 120),Z6002⟩,⟨(R Z464 u42 42),Z1935,(R u121 (R u117 Z3136 117) 121),(R Z6346 u64 64)⟩,⟨(R u15 Z712 15),(R (R u106 Z2187 106) u110 110),Z3780,Z6833⟩,⟨(R u117 Z1067 117),Z2623,(R (R Z5321 u27 27) u91 91),(R Z7277 u64 64)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z7845 u64 64) u110 110),(R Z254 u14 14),(R Z254 u14 14)⟩,Z1712,(R u121 Z2937 121),Z6094⟩,⟨(R u4 Z548 4),Z1984,(R u112 Z3296 112),Z6450⟩,⟨(R u112 (R u78 Z799 78) 112),(R u112 Z2287 112),Z3876,Z6915⟩,⟨Z1161,(R u120 Z2704 120),(R (R (R Z5453 u27 27) u63 63) u91 91),(R Z7352 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7433 u64 64),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1179 u95 95),(R u117 Z2737 117),(R (R (R (R Z5480 u27 27) u63 63) u91 91) u107 107)⟩,⟨Z277,(R u106 Z1749 106),(R u121 Z2943 121),Z6114⟩,⟨(R u4 Z561 4),Z2007,Z3331,(R Z6490 u64 64)⟩,⟨Z859,Z2339,(R Z4208 u23 23),Z6941⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7554,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1288,(R u120 (R u117 Z2780 117) 120),(R Z5686 u63 63)⟩,⟨(R u4 Z351 4),(R u4 Z1833 4),(R u57 Z3001 57),Z6202⟩,⟨(R u78 Z633 78),(R (R Z2051 u48 48) u56 56),Z3420,(R (R Z6566 u30 30) u64 64)⟩,⟨(R Z967 u91 91),(R u112 Z2485 112),(R Z4648 u63 63),(R (R Z7033 u64 64) u110 110)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7691 u30 30),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1441 u91 91) u96 96),(R u120 Z2892 120),Z5866⟩,⟨(R u1 Z392 1),(R u117 Z1900 117),Z3096,Z6294⟩,⟨(R (R u78 Z700 78) u110 110),(R u121 (R u106 Z2115 106) 121),Z3726,Z6720⟩,⟨(R u68 Z1008 68),(R u57 (R u53 Z2518 53) 57),(R (R Z5164 u63 63) u107 107),Z7199⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7758 u30 30) u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u78 Z1546 78),(R u120 Z2911 120),Z6030⟩,⟨(R u106 Z476 106),Z1957,(R (R Z3182 u30 30) u64 64),Z6374⟩,⟨(R u31 (R u15 Z717 15) 31),Z2207,Z3830,(R Z6862 u64 64)⟩,⟨Z1110,Z2661,Z5357,(R (R Z7289 u64 64) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7441,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1212 120),(R u117 Z2742 117),(R (R Z5496 u27 27) u91 91)⟩,⟨(R Z329 u79 79),Z1761,(R u57 Z2948 57),(R Z6130 u30 30)⟩,⟨(R u68 Z577 68),Z2012,Z3353,Z6510⟩,⟨Z895,(R Z2346 u110 110),(R Z4244 u23 23),(R Z6945 u64 64)⟩⟩,⟨⟨⟨Z88,(R Z7633 u30 30),Z88,Z88⟩,(R Z1314 u30 30),(R u117 Z2785 117),(R (R Z5724 u63 63) u107 107)⟩,⟨(R u68 Z365 68),(R u68 Z1848 68),(R u121 Z3027 121),Z6222⟩,⟨(R Z651 u79 79),(R (R Z2056 u48 48) u56 56),Z3501,Z6630⟩,⟨(R u4 Z978 4),(R u112 Z2489 112),(R (R Z5073 u27 27) u91 91),(R (R Z7136 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7706,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1445 u91 91) u96 96),(R u120 Z2899 120),Z5962⟩,⟨(R u65 Z424 65),(R u117 Z1909 117),Z3100,(R Z6310 u30 30)⟩,⟨(R (R u78 Z704 78) u110 110),(R u121 Z2128 121),Z3733,Z6782⟩,⟨(R u68 Z1015 68),(R u121 (R u117 Z2551 117) 121),(R (R (R Z5219 u23 23) u27 27) u91 91),(R Z7237 u64 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7768 u30 30) u64 64),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 (R u31 Z1614 31) 32),(R u57 Z2928 57),Z6046⟩,⟨(R u106 (R u78 Z485 78) 106),Z1969,Z3258,(R Z6398 u64 64)⟩,⟨(R u31 (R u15 Z721 15) 31),(R Z2266 u42 42),Z3861,(R Z6900 u64 64)⟩,⟨Z1118,Z2680,(R Z5417 u63 63),Z7304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7450 u30 30),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1224 120),(R u117 Z2748 117),(R (R (R Z5502 u27 27) u63 63) u91 91)⟩,⟨Z334,(R Z1813 u107 107),(R u57 Z2955 57),Z6162⟩,⟨(R u68 Z586 68),Z2021,Z3375,(R Z6530 u64 64)⟩,⟨Z913,(R u15 Z2414 15),(R (R Z4340 u27 27) u91 91),(R Z6991 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1336,(R u53 Z2818 53),(R (R Z5795 u63 63) u107 107)⟩,⟨(R u68 Z372 68),(R u68 Z1857 68),Z3072,Z6242⟩,⟨(R u78 Z683 78),(R u120 Z2068 120),Z3633,(R Z6650 u64 64)⟩,⟨(R u4 Z986 4),(R u112 Z2499 112),(R (R (R Z5093 u27 27) u91 91) u107 107),Z7173⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7722 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1496 u95 95),(R u120 Z2903 120),Z5982⟩,⟨Z436,(R u117 Z1917 117),Z3104,Z6330⟩,⟨(R u15 Z709 15),(R (R u106 Z2184 106) u110 110),Z3763,(R Z6828 u64 64)⟩,⟨(R u117 Z1058 117),Z2602,(R (R Z5312 u23 23) u63 63),(R Z7247 u64 64)⟩⟩,⟨⟨⟨Z225,(R Z7831 u64 64),Z225,Z225⟩,(R u65 Z1698 65),(R u121 Z2933 121),Z6074⟩,⟨(R (R Z541 u79 79) u107 107),(R Z1975 u110 110),(R Z3263 u95 95),Z6426⟩,⟨(R u31 (R u15 Z725 15) 31),(R u112 (R u106 Z2281 106) 112),Z3873,Z6912⟩,⟨Z1127,(R u120 Z2698 120),(R (R (R Z5445 u27 27) u91 91) u107 107),Z7347⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7483 u110 110),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u121 Z1270 121),(R u53 Z2758 53),(R (R Z5531 u29 29) u63 63)⟩,⟨(R u4 Z341 4),(R u4 Z1825 4),(R u121 (R u106 Z2980 106) 121),Z6178⟩,⟨(R u68 Z592 68),Z2026,Z3412,(R Z6550 u30 30)⟩,⟨(R (R Z938 u23 23) u27 27),(R u112 Z2430 112),(R Z4512 u63 63),(R Z7026 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7681 u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1394,(R u120 (R u117 Z2836 117) 120),(R (R Z5815 u63 63) u107 107)⟩,⟨(R u68 Z379 68),(R u68 Z1863 68),(R Z3077 u64 64),Z6266⟩,⟨(R u78 Z690 78),(R u120 (R u112 Z2073 112) 120),Z3690,Z6678⟩,⟨(R u68 Z999 68),(R u112 (R Z2503 u110 110) 112),(R (R Z5099 u27 27) u91 91),(R Z7187 u64 64)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7729 u64 64) u110 110),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1531,(R u120 Z2907 120),Z6006⟩,⟨(R (R Z465 u14 14) u42 42),Z1937,(R u121 (R u117 Z3142 117) 121),Z6350⟩,⟨(R u31 (R u15 Z713 15) 31),(R (R u106 Z2188 106) u110 110),Z3786,(R Z6835 u110 110)⟩,⟨(R u117 Z1069 117),Z2634,(R (R Z5324 u27 27) u91 91),(R Z7282 u64 64)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z7847 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,(R Z1734 u42 42),(R u121 Z2938 121),(R Z6098 u64 64)⟩,⟨(R u4 Z551 4),Z1986,(R u120 (R u112 Z3298 112) 120),Z6466⟩,⟨(R u1 Z814 1),Z2316,Z3877,(R Z6916 u64 64)⟩,⟨Z1165,(R u120 Z2705 120),(R (R Z5458 u27 27) u91 91),(R Z7359 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14299 ok14299)
