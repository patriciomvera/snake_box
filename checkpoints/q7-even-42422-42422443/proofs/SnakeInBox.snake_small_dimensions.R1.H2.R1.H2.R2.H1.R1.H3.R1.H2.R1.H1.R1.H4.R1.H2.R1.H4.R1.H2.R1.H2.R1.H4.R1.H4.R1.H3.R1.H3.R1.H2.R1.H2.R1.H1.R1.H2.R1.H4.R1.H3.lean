import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s42526 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249050865) (lf 7010591500505180471332) (lf 90117)) (node (lf 15100813457) (lf 125351037140999) (lf 15100813457) (lf 15100813457)) (node (lf 4094042145) (lf 138553900974164) (lf 4094042145) (lf 4094042145)) (node (lf 53332690018337) (lf 855780690384781324) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1253521) (lf 3359023) (lf 8191237171017337569328) (lf 1253521)) (node (lf 8560118009301034123428) (lf 1035926880945750068) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1022405085873045518) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7231916388498450808846) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3490139) (lf 1153030369411907652) (lf 12013756563)) (node (lf 93089501971846011145191444) (lf 1144031961552699438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 1022425977802244128) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718439) (lf 8560145015501272629268) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 16912728199) (lf 12550660251) (lf 12550660251)) (node (lf 12416639145) (lf 9371972910223507357750) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 1044959921273897028) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023607) (lf 1153030366593335322) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1138823) (lf 3211529) (lf 7010555472807673069606) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1035947770123173978) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 9372026971011221946454) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305049) (lf 972881979022753804) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624369291) (lf 3277113) (lf 1153024871048380472) (lf 13624369291)) (node (lf 11812552868) (lf 1035941174596911182) (lf 11812552868) (lf 11812552868)) (node (lf 14765605060) (lf 1022413882368851988) (lf 14765605060) (lf 14765605060)) (node (lf 16175145191) (lf 1153029266276384782) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256632912558071889926) (lf 3424615) (lf 1153049062720471132) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 8264979113515059462196) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1022418281623388198) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175145137) (lf 6936696430122569564182) (lf 16175145137) (lf 16175145137))) (node (node (lf 12684845205) (lf 139647037456430) (lf 12684845205) (lf 12684845205)) (node (lf 103916399648923) (lf 9371909862027747311674) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 140754334498910) (lf 15101305051) (lf 15101305051)) (node (lf 16443580601) (lf 6936768493214165762080) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1220741) (lf 3178773) (lf 1153029267886997542) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1135033565236215908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 7231790287708884205582) (lf 1859747) (lf 1859747))) (node (node (lf 113810124955787) (lf 3195205) (lf 7969849227131725791292) (lf 113810124955787)) (node (lf 62125695688745) (lf 138553498779744) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609439662223) (lf 1022408384944848918) (lf 122609439662223) (lf 122609439662223)) (node (lf 909411) (lf 7010483405318030360596) (lf 909411) (lf 909411))) (node (node (lf 7896026205551489900678) (lf 3424627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 8855446060660679245876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 1022435874480783408) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056439) (lf 6936804516513626652694) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326811) (lf 138550545801268) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548469) (lf 8043744299713359953998) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 1044916484389896204) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072827) (lf 7231970441589584003104) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3178785) (lf 7305757426680649449520) (lf 204817)) (node (lf 3288670245) (lf 139654889193477) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 124805710135308) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 7010483402019495477262) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879587985) (lf 3490133) (lf 1153043563014766652) (lf 11879587985)) (node (lf 12550840499) (lf 1008908577555300398) (lf 12550840499) (lf 12550840499)) (node (lf 16175079625) (lf 1022425977399590938) (lf 16175079625) (lf 16175079625)) (node (lf 1126030763894587562) (lf 7969786154746709934100) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 14563877015) (lf 3506559) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 9371873831031705026614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 1130512370738184252) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007269) (lf 1153042460952985622) (lf 2007269) (lf 2007269))) (node (node (lf 122608365592719) (lf 1035930177937129530) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866551) (lf 9371981930616901648462) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245099679) (lf 882793492458504204) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358953183) (lf 1153029267484344352) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 1153024869706203172) (lf 548871)) (node (lf 11208532131) (lf 16912539732) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010400) (lf 139654889193556) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1585320401457348640) (lf 140749299908620) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 1646745) (lf 3522863) (lf 8560181059691454447664) (lf 1646745)) (node (lf 3959775267) (lf 1035927980457377846) (lf 3959775267) (lf 3959775267)) (node (lf 1695947) (lf 1022418280012775438) (lf 1695947) (lf 1695947)) (node (lf 1908841) (lf 1153018271159943182) (lf 1908841) (lf 1908841))) (node (node (lf 46732801122323) (lf 3318163) (lf 1153043563551637572) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 1080987063388209198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 140752723378208) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1153029266679037972) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 102263641554990) (lf 12550627467) (lf 12550627467)) (node (lf 833265998702641304) (lf 927843783457488954) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 1022439174492110918) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781975) (lf 1153049058291286042) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3326217) (lf 6936804525309719674918) (lf 1204363)) (node (lf 125906229436579) (lf 138553095569415) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 9371954915616207143002) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304993) (lf 891820483057057804) (lf 15101304993) (lf 15101304993))) (node (node (lf 147335430619140) (lf 3440955) (lf 1153025970560024632) (lf 147335430619140)) (node (lf 26941189349391) (lf 123155906297940) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 1022424877485293588) (lf 52232104501263) (lf 52232104501263)) (node (lf 15638257833) (lf 1153042460416114702) (lf 15638257833) (lf 15638257833))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 9371873829932193398836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007735) (lf 1153009475603660822) (lf 1007735) (lf 1007735))) (node (node (lf 14832378005) (lf 963869285364187188) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 8855446063959214129210) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843421) (lf 738668406630367244) (lf 1843421) (lf 1843421)) (node (lf 17248755897) (lf 7969786161343779700768) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 122887) (lf 3293461) (lf 8191345251910836518950) (lf 122887)) (node (lf 127005875314855) (lf 1144039658604183652) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 1144052859119059044) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162274341) (lf 6124994650483552600078) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 927828394321764486) (lf 3162439) (lf 1153025970828460092) (lf 927828394321764486)) (node (lf 7583703057) (lf 138553901432934) (lf 7583703057) (lf 7583703057)) (node (lf 1974479) (lf 1022424877619511318) (lf 1974479) (lf 1974479)) (node (lf 811051) (lf 1153009475469443092) (lf 811051) (lf 811051))) (node (node (lf 2214797335) (lf 3252619) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 9371972909123995729972) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 140749300523056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056419) (lf 7010609507207108591638) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282383) (lf 1035927978913873974) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 8265123242996786741326) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668993614) (lf 792716001010696204) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 141304224522429) (lf 8191201133424225517600) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 598041) (lf 3293473) (lf 8560136023695180660784) (lf 598041)) (node (lf 7046832169) (lf 100066161770542) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 124807320944652) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 8560009904213916385294) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1543675923) (lf 3424599) (lf 1153029269497610302) (lf 1543675923)) (node (lf 12282388643) (lf 1144016568389681198) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 140752723329050) (lf 5839167571) (lf 5839167571)) (node (lf 8523751535) (lf 7010591491709087449108) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 16912523271) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 1144014369366638646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 140754334220348) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 6493974574551758274586) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 138550947823623) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650796044470) (lf 1008923970718318676) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699579599) (lf 747687700647411724) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358756543) (lf 1153040262600785952) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 8560172045895129923620) (lf 286739)) (node (lf 12013854883) (lf 1035945570965700694) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1135030265761759318) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 891813885987192844) (lf 15101321437) (lf 15101321437))) (node (node (lf 1006739467) (lf 3473717) (lf 1153040263674527792) (lf 1006739467)) (node (lf 1400971) (lf 1008908581716361274) (lf 1400971) (lf 1400971)) (node (lf 13893198019) (lf 1022438071222370318) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243913) (lf 1153022669206519822) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 1153043563685855302) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 138553766740014) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 1022418281489170468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138928) (lf 8560289130689348747284) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 120407194820755) (lf 123154362794030) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064422427) (lf 1135020368277913658) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 1022438076188426328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249001657) (lf 1153011675298037792) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1597587) (lf 3260685) (lf 8560118003799113007142) (lf 1597587)) (node (lf 15369412773) (lf 1035951066443415557) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 1144052858447970394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345441441) (lf 1044953867785797644) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 43433863536651) (lf 3309885) (lf 1153040264211398712) (lf 43433863536651)) (node (lf 34637770711055) (lf 1080981568917209174) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197967) (lf 1022438071625023508) (lf 13893197967) (lf 13893197967)) (node (lf 16175145161) (lf 6493929535256949604372) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782161559) (lf 3539307) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 140754334040102) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 120957017735316) (lf 1026919677798285319) (lf 120957017735316) (lf 120957017735316)) (node (lf 1548349) (lf 8855473085556978401338) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 999877188910170124) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153056760913395896) (lf 1153018272367902752) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1171591) (lf 3227927) (lf 7010591507102250238000) (lf 1171591)) (node (lf 8486322021408760414342) (lf 138553901228134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 1144052859924365424) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598382910851810972958756) (lf 1153003977508569102) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2214731791) (lf 3342663) (lf 8191246184813662093372) (lf 2214731791)) (node (lf 131953274978448) (lf 138550545121326) (lf 131953274978448) (lf 131953274978448)) (node (lf 16175079631) (lf 1044959918186889238) (lf 16175079631) (lf 16175079631)) (node (lf 2056431) (lf 8560027921910960783380) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 3187075) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 1144052855897833524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1022424879901212728) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 1153024868766679062) (lf 1859763) (lf 1859763))) (node (node (lf 105014032031895) (lf 1144014369836744758) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309039) (lf 8412724217184495861838) (lf 4228309039) (lf 4228309039)) (node (lf 123710025162959) (lf 792718200033984524) (lf 123710025162959) (lf 123710025162959)) (node (lf 1153060609606779068) (lf 7305766425083811184672) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1187975) (lf 3260709) (lf 7969849220534656024624) (lf 1187975)) (node (lf 12416524455) (lf 123155906297902) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 124809065988108) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 8560027918612425900046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3422773267) (lf 3227993) (lf 8117540274411494113342) (lf 3422773267)) (node (lf 6863008549520194945170) (lf 138552290164782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1022413883174158368) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 7010609506107596963860) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 113260301967438) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 8486484158687564480566) (lf 3825655849) (lf 3825655849)) (node (lf 52233044189211) (lf 1130525565012131902) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800631) (lf 7010555466210603302938) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509830169) (lf 981897977524863054) (lf 6509830169) (lf 6509830169)) (node (lf 4228358201) (lf 1026943867054456916) (lf 4228358201) (lf 4228358201)) (node (lf 9371954918371161194702) (lf 882795691481792524) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099733975230) (lf 1153049058693939232) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8560262117887677497380) (lf 1138821)) (node (lf 55528894275619) (lf 1008926172358901850) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8855473100950141190230) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 855787287454646284) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403045515) (lf 3424567) (lf 1153043562209460272) (lf 10403045515)) (node (lf 12685025451) (lf 113260301549646) (lf 12685025451) (lf 12685025451)) (node (lf 14698504331) (lf 140754333843470) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960214593576) (lf 8117423154432903200782) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12147925139) (lf 3391845) (lf 8560289168072744091736) (lf 12147925139)) (node (lf 103916265447573) (lf 138554572144686) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1022435873675477028) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363505) (lf 7010456384819777716246) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043618172539877081226) (lf 16912523310) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124557991190806554) (lf 138550948036666) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817045) (lf 140754334449752) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248985321) (lf 7969741125347505913888) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 106501) (lf 3211535) (lf 7231979452087373643814) (lf 106501)) (node (lf 30239724199971) (lf 138553498271751) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 1135033564967780448) (lf 56630687899719) (lf 56630687899719)) (node (lf 843875) (lf 140752387293196) (lf 843875) (lf 843875))) (node (node (lf 9961593105863934074886) (lf 3473729) (lf 8560289150480558047288) (lf 9961593105863934074886)) (node (lf 91277957943850287122137102) (lf 138553096126554) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 140752723279892) (lf 16040845519) (lf 16040845519)) (node (lf 893027) (lf 1153006176934510612) (lf 893027) (lf 893027))) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 9371909858729212428340) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1022421580829409328) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 7010555464011580047382) (lf 2056437) (lf 2056437))) (node (node (lf 120958896832660) (lf 1035926879402246196) (lf 120958896832660) (lf 120958896832660)) (node (lf 12685107381) (lf 1144052856300486714) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 792714901499052044) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 8191183119025716002848) (lf 2056315) (lf 2056315)))) (node (node (node (lf 139271) (lf 3162395) (lf 8560118009296671146032) (lf 139271)) (node (lf 2751782949) (lf 138554572144645) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 124804904730636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 6051252710184853962766) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 3490127) (lf 1153040264479834172) (lf 3288604689)) (node (lf 3557187619) (lf 138550679355438) (lf 3557187619) (lf 3557187619)) (node (lf 1974473) (lf 1022413882771505178) (lf 1974473) (lf 1974473)) (node (lf 1859755) (lf 6936768486617095995412) (lf 1859755) (lf 1859755))) (node (node (lf 5973155865) (lf 3383707) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 140752723574840) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852564565) (lf 8191246163922941165590) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 963872583899070522) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705591) (lf 9371954909019137376334) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025097375) (lf 792721498568917004) (lf 123710025097375) (lf 123710025097375)) (node (lf 14093884496544902529086) (lf 8560145022098342395936) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3227943) (lf 1153025970023153712) (lf 1187973)) (node (lf 15637749925) (lf 139648580960302) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 17181925388) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 1153012773601722382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 3359067) (lf 1153042463637340222) (lf 14161191059)) (node (lf 33538930286613) (lf 16912121902) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1130506871300915232) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 1153024868632461332) (lf 7449731119) (lf 7449731119))) (node (node (lf 1270064576834265106) (lf 123155906617440) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11511025036863824265240) (lf 1135030263614275638) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 1022425980218163268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13798732086115580952630) (lf 1153024869035114522) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10805829777) (lf 138552290631758) (lf 10805829777) (lf 10805829777)) (node (lf 4228325409) (lf 1144037459110920276) (lf 4228325409) (lf 4228325409)) (node (lf 9371954918370892693662) (lf 792724797103849484) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002353) (lf 6789194542823244169252) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 90119) (lf 17249050849) (lf 8560118002699601379364) (lf 90119)) (node (lf 1008894837821472912) (lf 126450682986501) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 3825606689) (lf 1144040757645852756) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800609) (lf 882802288551657484) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1384593) (lf 3408175) (lf 8560172052492199690288) (lf 1384593)) (node (lf 1400875) (lf 138550545989684) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1022407284896333838) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 7969786151448175050766) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 3539291) (lf 8191327254005001420868) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1008926169741606958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076869) (lf 1022435873407041568) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911055) (lf 1153025968144105492) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698143899) (lf 98965106622510) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 1135033562149208118) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 140752723673156) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114783975) (lf 8117540254620284813338) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204359) (lf 3227913) (lf 8191147093527231856678) (lf 1204359)) (node (lf 11342749859) (lf 1080983766396960858) (lf 11342749859) (lf 11342749859)) (node (lf 55531042054213) (lf 1144052858179534934) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474265) (lf 990896377800671244) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 909820593553129611) (lf 3309881) (lf 7231979461982978293816) (lf 909820593553129611)) (node (lf 12617908394) (lf 1080977170870698062) (lf 12617908394) (lf 12617908394)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 1153030365788028942) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10256777027746147745798) (lf 3457383) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 1135009372758818868) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1022420480646676518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952497) (lf 7010483406417541988374) (lf 17248952497) (lf 17248952497))) (node (node (lf 14832328853) (lf 819754097153851444) (lf 14832328853) (lf 14832328853)) (node (lf 105015911276715) (lf 8486484160886587736122) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353243) (lf 140753059471464) (lf 16980353243) (lf 16980353243)) (node (lf 16443449529) (lf 7010555469509138186272) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1153030367398641702) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 138553766739973) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9371981942711529554020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 8559955861018387841038) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 3227973) (lf 8117423179721670639676) (lf 711647915559436422)) (node (lf 3288719377) (lf 1144037461258649696) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 1022418280549646358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909387) (lf 7231844334202947633172) (lf 909387) (lf 909387))) (node (node (lf 7896026205551422750854) (lf 3473779) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 1135030263480057908) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 1044959919931719728) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 8117396137233185439766) (lf 2023651) (lf 2023651))) (node (node (lf 88521357582479) (lf 837769595309211702) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 8265105228598277226574) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418639) (lf 140747420631052) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089211) (lf 7305757417884556427296) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3211553) (lf 7969840213335401267248) (lf 335889)) (node (lf 3825541157) (lf 139654889250942) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 124806381305868) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 7231844330904412749838) (lf 1892455) (lf 1892455))) (node (node (lf 1319057) (lf 3539285) (lf 1153049060572987452) (lf 1319057)) (node (lf 12148170915) (lf 1035930175722176558) (lf 12148170915) (lf 12148170915)) (node (lf 16175079569) (lf 1022435873004388378) (lf 16175079569) (lf 16175079569)) (node (lf 7584194661) (lf 8117360107336654782484) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780629) (lf 3539327) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 1008906378532257846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1022439173821022268) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 8560289131788860375062) (lf 2007221) (lf 2007221))) (node (node (lf 7010483411371519295630) (lf 1080966174210916410) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866527) (lf 1135039061318041678) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612367) (lf 990879885126008844) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 8117459193125526880288) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 7231979450987862016036) (lf 155659)) (node (lf 11476967587) (lf 139646903238740) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969645944864) (lf 8265123247394833252438) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1585320401457315872) (lf 846777889042399244) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1646761) (lf 3309873) (lf 1153030368069730352) (lf 1646761)) (node (lf 3959775243) (lf 138550680207414) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 1022424877082640398) (lf 1663171) (lf 1663171)) (node (lf 62129454243941) (lf 6936804512115580141582) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801155093) (lf 3375457) (lf 1153049061109858372) (lf 46732801155093)) (node (lf 103916265447603) (lf 138553498271790) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995510293) (lf 140754333990944) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792662171752) (lf 8560181044298291658772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14698111115) (lf 113258757996590) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 8265069188806141919290) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1044959921408114758) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 6493992592248802672672) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3178765) (lf 7010591501604692099110) (lf 1335435)) (node (lf 12148088997) (lf 138553095938138) (lf 12148088997) (lf 12148088997)) (node (lf 125907571876035) (lf 1135032465053483098) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345474209) (lf 990899676335603724) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 147335631970308) (lf 3473723) (lf 1153029269094957112) (lf 147335631970308)) (node (lf 34637904994343) (lf 16912728148) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339946054) (lf 882786899080019988) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175145189) (lf 1153043559927758862) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 1008905279020630068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022425978204897318) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 6493992586751244533782) (lf 974947) (lf 974947))) (node (node (lf 14832607393) (lf 981883683873701940) (lf 14832607393) (lf 14832607393)) (node (lf 9224227824150619963546) (lf 1135030263882711098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 792711602964119564) (lf 16980386013) (lf 16980386013)) (node (lf 15638143161) (lf 8117360113933724549152) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 188423) (lf 3326229) (lf 1153042462026727462) (lf 188423)) (node (lf 127005875298467) (lf 1144039658134208519) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 1135039062928654438) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328208785445) (lf 6493929531958414721038) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 927828394254614662) (lf 3211591) (lf 8191237177614407335996) (lf 927828394254614662)) (node (lf 11216124826914795094032) (lf 1144040759793533030) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1695889) (lf 1022425977131155478) (lf 1695889) (lf 1695889)) (node (lf 614443) (lf 6125057704176870785044) (lf 614443) (lf 614443))) (node (node (lf 3825410071) (lf 3277175) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 1135033562014990388) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 140754334122032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 7305757412386998288406) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 138550679355397) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341815) (lf 8855419053356566134862) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 882787994900283404) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606975708) (lf 8560136014899087638560) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 598057) (lf 3178789) (lf 1153024870511509552) (lf 598057)) (node (lf 7046897705) (lf 102265185058862) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 124807723646988) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 1153009475066789902) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3473751) (lf 8117459209618201296958) (lf 1812111379)) (node (lf 12282388627) (lf 1008919572671741998) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 140754333941786) (lf 6107603027) (lf 6107603027)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 10604306478) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 1135024766056054838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1022424880303865918) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 7010483408616565243930) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 138550948454458) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1144019321196298398) (lf 138552827101268) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 122609976598687) (lf 792723697592205324) (lf 122609976598687) (lf 122609976598687)) (node (lf 140204310257855) (lf 8191345248612301635616) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 1153029267752779812) (lf 548883)) (node (lf 12013887651) (lf 138552827101189) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9371954913417183887446) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490653) (lf 999900278654697484) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1812045835) (lf 3506485) (lf 8191345257408394657840) (lf 1812045835)) (node (lf 12550758563) (lf 1035930179480633402) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1022439170734014478) (lf 14698537163) (lf 14698537163)) (node (lf 62129454227529) (lf 7010609502809062080526) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981059645284720644) (lf 3490145) (lf 1153049061244076102) (lf 10182981059645284720644)) (node (lf 103915996995733) (lf 1144039658134208558) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974708232082422267924) (lf 1022420480512458788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527921200) (lf 1153043560330412052) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 102815008776331) (lf 126450682675207) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 9371873833230728282170) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224362949183415074970) (lf 1022439175700070488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577798361) (lf 6494001599448057430048) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1597603) (lf 3293453) (lf 1153022670817132582) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1035951068658057312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1135032465456136288) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 140751984590860) (lf 17248821409) (lf 17248821409))) (node (node (lf 9961448974183116652550) (lf 3350935) (lf 8191345261806441168952) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 138552827691094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966972615) (lf 1022439171136667668) (lf 14966972615) (lf 14966972615)) (node (lf 16175145129) (lf 6789077440436839301140) (lf 16175145129) (lf 16175145129))) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 8265105214304626065460) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1022418282294476848) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 990895282853200020) (lf 1026919680147488820) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094124085) (lf 1135033562417643578) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034767) (lf 140747017928716) (lf 53332690034767) (lf 53332690034767)) (node (lf 1108019664322756792) (lf 6936804522011184791584) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1237127) (lf 3277079) (lf 7969822198936891752496) (lf 1237127)) (node (lf 1035927981128999046) (lf 138553901244518) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023109831) (lf 124804099325964) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 6493947546356924235790) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 3288473615) (lf 3408207) (lf 1153030368875036732) (lf 3288473615)) (node (lf 1466419) (lf 837769590141796398) (lf 1466419) (lf 1466419)) (node (lf 15101190289) (lf 140752723296278) (lf 15101190289) (lf 15101190289)) (node (lf 1958091) (lf 1153011674492731412) (lf 1958091) (lf 1958091))) (node (node (lf 5972893717) (lf 3219847) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669463) (lf 8264979114614571089974) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1022425979412856888) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 8117423158830949711894) (lf 1728691) (lf 1728691))) (node (node (lf 122606218076311) (lf 1144014369970962486) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341879) (lf 8486511193479468286030) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862871) (lf 140747823333388) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054572732) (lf 7969849211738563002400) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253511) (lf 3309861) (lf 8117423173124600873008) (lf 1253511)) (node (lf 15637749927) (lf 126454441230382) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 124809468690444) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 1153011674090078222) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3277145) (lf 8191327250706466537534) (lf 10134659219)) (node (lf 1482805) (lf 1144027563506122798) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1130500274231050272) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 7231970434992514236436) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707979) (lf 10604306516) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655833) (lf 1135026965079343158) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961290) (lf 140752723623998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 1153018271965249562) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830161) (lf 1008919575289135182) (lf 6509830161) (lf 6509830161)) (node (lf 4228358193) (lf 1035951066443415636) (lf 4228358193) (lf 4228358193)) (node (lf 8265145767599913156766) (lf 891802890870751244) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099197104318) (lf 6789149506826970382372) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1153043561404153892) (lf 1204357)) (node (lf 55528894308389) (lf 1026940570734198874) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 1135033564296691798) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 882808885621522444) (lf 17248821471) (lf 17248821471))) (node (node (lf 11476787339) (lf 3473719) (lf 1153049059767681072) (lf 11476787339)) (node (lf 12684976293) (lf 963883580558852174) (lf 12684976293) (lf 12684976293)) (node (lf 1663173) (lf 1022399588717477908) (lf 1663173) (lf 1663173)) (node (lf 132506789404901) (lf 8191210130727875624974) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12147957909) (lf 3457381) (lf 1153043564893814872) (lf 12147957909)) (node (lf 101716973625493) (lf 139654889193518) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1044959919126413348) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194289) (lf 1153006177068728342) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805797013) (lf 16911810567) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559987) (lf 8265105217603160948794) (lf 105016045559987) (lf 105016045559987)) (node (lf 191321265094740) (lf 140754334482524) (lf 191321265094740) (lf 191321265094740)) (node (lf 17248985305) (lf 8560036935707285307424) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 172037) (lf 3244303) (lf 8191210143922015158310) (lf 172037)) (node (lf 56628003266595) (lf 138553498591328) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630151012419) (lf 9371981940512506298464) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876195) (lf 140753058463756) (lf 1876195) (lf 1876195))) (node (node (lf 9961593105863866925062) (lf 3522881) (lf 1153043562746331192) (lf 9961593105863866925062)) (node (lf 91277957943849737030778894) (lf 1144034162723766362) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966972559) (lf 140754333892628) (lf 14966972559) (lf 14966972559)) (node (lf 1007725) (lf 6493974571253223391252) (lf 1007725) (lf 1007725))) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1130507971886301232) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 8117360108436166410262) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615255) (lf 138550545121285) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548475) (lf 1008919572671791182) (lf 1548475) (lf 1548475)) (node (lf 69825498701903) (lf 882786895388639244) (lf 69825498701903) (lf 69825498701903)) (node (lf 1040507) (lf 8560118000500578123808) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3195163) (lf 1153022671488221232) (lf 204807)) (node (lf 3288670247) (lf 138554572316784) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 124805307432972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705543946405) (lf 6125039686479826386958) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10805715087) (lf 3375445) (lf 8191345264005464424508) (lf 10805715087)) (node (lf 3959873587) (lf 1144014369366392878) (lf 3959873587) (lf 3959873587)) (node (lf 1974497) (lf 1022418280818081818) (lf 1974497) (lf 1974497)) (node (lf 2056395) (lf 7010555462912068419604) (lf 2056395) (lf 2056395))) (node (node (lf 10268893333) (lf 3408255) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 8265069186607118663734) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 140754334187576) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 8560181045397803286550) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014031999119) (lf 981886982408585274) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 1135032464248176718) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 828750296124751884) (lf 140202833862815) (lf 140202833862815)) (node (lf 14093884496544902398014) (lf 1153025968949411872) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1253509) (lf 3260711) (lf 7305793455477668479024) (lf 1253509)) (node (lf 12416589993) (lf 819754098831573044) (lf 12416589993) (lf 12416589993)) (node (lf 1777865) (lf 1022398488803180558) (lf 1777865) (lf 1777865)) (node (lf 131407143297191) (lf 6789194530728616263694) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3391835) (lf 8560289153779092930622) (lf 10403111059)) (node (lf 31339638464533) (lf 139646433132590) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1022421579755667488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194343) (lf 7231979442191768993812) (lf 16175194343) (lf 16175194343))) (node (node (lf 1270064576834265098) (lf 131951999639664) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717107974313) (lf 9371954895824997842998) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610379350227) (lf 1022435875822960708) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089207) (lf 7305766421785276301338) (lf 2089207) (lf 2089207))) (node (node (lf 15100813471) (lf 1144027564110495822) (lf 15100813471) (lf 15100813471)) (node (lf 4228259873) (lf 1035953265466703956) (lf 4228259873) (lf 4228259873)) (node (lf 1843297) (lf 140748628738060) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 6936768495413189017636) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 155655) (lf 17248952545) (lf 1153022670682914852) (lf 155655)) (node (lf 1335331) (lf 16912121861) (lf 1335331) (lf 1335331)) (node (lf 11806195463340117327904) (lf 138554572144724) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1585320401457348696) (lf 891809487940616204) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1646737) (lf 3440943) (lf 1153029268558086192) (lf 1646737)) (node (lf 3959808043) (lf 837769596852715574) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 1022408384407977998) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 8117360104038119899150) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 1153040265016705092) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 138553095569454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672078421) (lf 1022439171941974048) (lf 64327672078421) (lf 64327672078421)) (node (lf 17114718415) (lf 7305793440084505690132) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 100064618266670) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 1135039059707428918) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 140754334285892) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783959) (lf 1153042461221421082) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335431) (lf 3260681) (lf 8560081975002093977638) (lf 1335431)) (node (lf 12148056227) (lf 138553095569413) (lf 12148056227) (lf 12148056227)) (node (lf 11953868501719538221060) (lf 8855446081551400173658) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123709890961569) (lf 999903577189629964) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1206973497100812292) (lf 3359035) (lf 8191210153817619808312) (lf 1206973497100812292)) (node (lf 12617859236) (lf 138552290820174) (lf 12617859236) (lf 12617859236)) (node (lf 43435743043599) (lf 1022420479438716948) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404841) (lf 1153040261392826382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84023517546404981246148614) (lf 3539303) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 8265069185507607035956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130506871703568422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731804336) (lf 7969714098252183502870) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14832607387) (lf 819754097288069172) (lf 14832607387) (lf 14832607387)) (node (lf 105015911276699) (lf 1135026965347778618) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 140754334580840) (lf 1810651) (lf 1810651)) (node (lf 17248887001) (lf 7231916398394055458848) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1613957) (lf 3227925) (lf 8191327237512327004198) (lf 1613957)) (node (lf 100616656707747) (lf 138553767010404) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768226848774) (lf 1135039062794436708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930430971941) (lf 1153002877996924942) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7600770206283894702214) (lf 3260741) (lf 8191210156016643063868) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 1035953269224816740) (lf 7583703087) (lf 7583703087)) (node (lf 1695945) (lf 1130504671606538262) (lf 1695945) (lf 1695945)) (node (lf 909355) (lf 8117288049742616723476) (lf 909355) (lf 909355))) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 9371954894725486215220) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 140749300326448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 8191183113528157863958) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282391) (lf 1026920779524898870) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091061) (lf 1135024767666667598) (lf 16980091061) (lf 16980091061)) (node (lf 12913153249393756520526) (lf 720658405899026444) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2056411) (lf 7969840204539308245024) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3244321) (lf 8117414165925346115632) (lf 598033)) (node (lf 7046766629) (lf 139654889193479) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 124806918242316) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127239) (lf 7969714093854136991758) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1450129) (lf 3359063) (lf 8191237178713918963774) (lf 1450129)) (node (lf 12148170899) (lf 1080966172666970158) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069697294480) (lf 1022439171539320858) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1957999) (lf 8191147083631627206676) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 8926167047) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1080963973643927606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 1130531062436134972) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 1153043560464629782) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 138550947823621) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 9372026966613175435342) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245034143) (lf 1044923081459761164) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304358887647) (lf 8560181050895361425440) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286731) (lf 3227907) (lf 8191210142822503530532) (lf 286731)) (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969377509408) (lf 1135026967226826838) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1585320401323098144) (lf 855785088431357964) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 7379454317793767374980) (lf 3375413) (lf 8117540266714912718896) (lf 7379454317793767374980)) (node (lf 1400995) (lf 1144014371514466358) (lf 1400995) (lf 1400995)) (node (lf 1794251) (lf 1022425976594284558) (lf 1794251) (lf 1794251)) (node (lf 57731273498697) (lf 8117396132835138928654) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 3408225) (lf 1153040265150922822) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 1144037459110920238) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045589) (lf 1022408385884373028) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488510992432) (lf 1153030366190682132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698373275) (lf 117656804573230) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 8486430117691059191866) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 140752723689542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 6936714450018637217824) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3195149) (lf 7231952430489609371686) (lf 1597579)) (node (lf 15369314469) (lf 1026943869269082208) (lf 15369314469) (lf 15369314469)) (node (lf 15369543875) (lf 1135033564565127258) (lf 15369543875) (lf 15369543875)) (node (lf 17248821465) (lf 140750642249740) (lf 17248821465) (lf 17248821465))) (node (node (lf 1171471) (lf 3506491) (lf 8117459206319666413624) (lf 1171471)) (node (lf 26941189316623) (lf 981902377114878038) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 1022425976996937748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15638241481) (lf 1153049057485979662) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 138550545383476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1044959919260631078) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 6494001593950499291158) (lf 974931) (lf 974931))) (node (node (lf 14832607381) (lf 1008905281637974068) (lf 14832607381) (lf 14832607381)) (node (lf 9224218816401005428890) (lf 9371954898024021098554) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2072797) (lf 846754799297871884) (lf 2072797) (lf 2072797)) (node (lf 1153056760913527000) (lf 8191147090228696973344) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 319495) (lf 3162391) (lf 1153049059096592422) (lf 319495)) (node (lf 819747502366670982) (lf 1144039658738401380) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 118211393151171) (lf 9372026979807314968678) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 6789077437138304417806) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187857) (lf 3227975) (lf 1153029269363392572) (lf 1187857)) (node (lf 16174686377) (lf 138554572521584) (lf 16174686377) (lf 16174686377)) (node (lf 15101190345) (lf 1022435872735952918) (lf 15101190345) (lf 15101190345)) (node (lf 109412288176133264657432618) (lf 7010501419716539875348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893719) (lf 3309943) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 9371981916323250487348) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 1022420481854636088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056371) (lf 7969840199041750106134) (lf 2056371) (lf 2056371))) (node (node (lf 122608365609119) (lf 138550680002614) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 1135026966689955918) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 140747554865164) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606975676) (lf 1153024869437767712) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 79791760605869320014184452) (lf 3195173) (lf 7231979457584931782704) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 113260301500462) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 107760394469388) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 6493992582353198022670) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 3178841) (lf 8191246185913173721150) (lf 5570207763)) (node (lf 12550824099) (lf 1035941170838618158) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1022407286104293408) (lf 5704933395) (lf 5704933395)) (node (lf 7584210991) (lf 8560117993903508357140) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 98966650806324) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9371909859828724056118) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1022435875420307518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800679) (lf 1153009475872096282) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140077751713934) (lf 1144016568994218042) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650796044446) (lf 1008926169741606996) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699579551) (lf 828752495148040204) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 1153042461624074272) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 1153030367264423972) (lf 548899)) (node (lf 8338730055520019054755) (lf 138552827486294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 1044936275599491084) (lf 15101321433) (lf 15101321433))) (node (node (lf 5033271307) (lf 3522869) (lf 1153042462697816112) (lf 5033271307)) (node (lf 12550758539) (lf 138550948642874) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1044959917650018318) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227497) (lf 8117414147233648443406) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268876947) (lf 3514795) (lf 8191345279398627213400) (lf 10268876947)) (node (lf 99517816152213) (lf 138553900974126) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 1022424878559035428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194345) (lf 1153049057888632852) (lf 16175194345) (lf 16175194345))) (node (node (lf 120407194820747) (lf 131950321729582) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550665754) (lf 1008908577555513402) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 1044959922616074328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577798329) (lf 6936723457217891975200) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7010609516003201613862) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138553498271749) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9371972933313251541088) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005191840) (lf 999920069864292364) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9961593089371192508422) (lf 3375425) (lf 8560280143281303289912) (lf 9961593089371192508422)) (node (lf 91277957880799342247591950) (lf 1144031963700510806) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040714439) (lf 1044959918052671508) (lf 16040714439) (lf 16040714439)) (node (lf 8855486620552901755048) (lf 1153003977911222292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930775) (lf 8412679166894570913844) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 1022420481317765168) (lf 135804250415303) (lf 135804250415303)) (node (lf 111830139851395718072385586) (lf 6789194535126662774806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120958896832666) (lf 1035926877187244037) (lf 120958896832666) (lf 120958896832666)) (node (lf 173726931304500) (lf 9371981919621785370682) (lf 173726931304500) (lf 173726931304500)) (node (lf 69825498701915) (lf 720657306387382284) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153056760108089528) (lf 7010591498306157215776) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1368199) (lf 3293463) (lf 8117396151526836600880) (lf 1368199)) (node (lf 1035927981061849222) (lf 1144040758115811430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7896134315035445444742) (lf 124804502028300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 8559982882616152113166) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731789) (lf 3440975) (lf 8117540273311982485564) (lf 2214731789)) (node (lf 3691421747) (lf 981884780365135918) (lf 3691421747) (lf 3691421747)) (node (lf 16174932113) (lf 140754333909014) (lf 16174932113) (lf 16174932113)) (node (lf 1958059) (lf 1153012774004375572) (lf 1958059) (lf 1958059))) (node (node (lf 3825475609) (lf 3416479) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841255) (lf 8486340043499488362550) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1022439173552586808) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056518695862450) (lf 8191210135125922136086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 927843786880041018) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 8855446074954330406990) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162911) (lf 738678302235164684) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 8117423164328507850784) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3162407) (lf 8191210149419573297200) (lf 1384583)) (node (lf 11879653541) (lf 131951999451182) (lf 11879653541) (lf 11879653541)) (node (lf 1646789) (lf 127558583386124) (lf 1646789) (lf 1646789)) (node (lf 135805324288199) (lf 6936723447322287325198) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403094675) (lf 3293529) (lf 1153040264614051902) (lf 10403094675)) (node (lf 33538661834773) (lf 123151745450030) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 8191201126827155750932) (lf 8523735119) (lf 8523735119))) (node (node (lf 1270046982567772170) (lf 117658348478550) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825639465) (lf 9371927874227233570870) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 140750240047166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 8191183115727181119514) (lf 7986798647) (lf 7986798647))) (node (node (lf 1297089471455625232) (lf 138552290164741) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228358177) (lf 1080987063388209236) (lf 4228358177) (lf 4228358177)) (node (lf 9371954918371161194654) (lf 1044925280483049484) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9408965512754617893054) (lf 7305658340891777351716) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 6789194543922755797030) (lf 1335429)) (node (lf 10773132748219717271556) (lf 1026940570868416602) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8338874188302428700867) (lf 9371981935014948159574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 140750105313292) (lf 15101321377) (lf 15101321377))) (node (node (lf 13624270987) (lf 3522871) (lf 7010609525898806263864) (lf 13624270987)) (node (lf 12685025445) (lf 981897979068366926) (lf 12685025445) (lf 12685025445)) (node (lf 1810635) (lf 1022405086275698708) (lf 1810635) (lf 1810635)) (node (lf 15638257893) (lf 1153025967741452302) (lf 15638257893) (lf 15638257893))) (node (node (lf 810731505810817156) (lf 3359079) (lf 1153049062452035672) (lf 810731505810817156)) (node (lf 134702591025317) (lf 8486322028001467220020) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 140752723410980) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952553) (lf 6493974572352735019030) (lf 17248952553) (lf 17248952553))) (node (node (lf 12684894363) (lf 16912539694) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559979) (lf 8486466146488078221370) (lf 105016045559979) (lf 105016045559979)) (node (lf 191321466445908) (lf 1044959923018727518) (lf 191321466445908) (lf 191321466445908)) (node (lf 17248985273) (lf 1153012774809681952) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 303109) (lf 3260687) (lf 1153025969352065062) (lf 303109)) (node (lf 56628540203047) (lf 1035953265466703877) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 1135039062526001248) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 6051198666989325418510) (lf 1892579) (lf 1892579))) (node (node (lf 87420906365067) (lf 3547567) (lf 1153049060304551992) (lf 87420906365067)) (node (lf 1450033) (lf 1035951070201561184) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1022405086409916438) (lf 16040714383) (lf 16040714383)) (node (lf 893003) (lf 6789122476433113088020) (lf 893003) (lf 893003))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 1135026964945125428) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1022424879364341808) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 8191147084731138834454) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615247) (lf 138550545784884) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091067) (lf 1080977167783460942) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 990873288056143884) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007707) (lf 1153022670414479392) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598023) (lf 3244315) (lf 7010609521500759752752) (lf 598023)) (node (lf 3825541159) (lf 138554572144647) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 124805575901196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004484) (lf 6493974567954688507918) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11879456911) (lf 3424597) (lf 1153042463503122492) (lf 11879456911)) (node (lf 3959840787) (lf 927843783054671918) (lf 3959840787) (lf 3959840787)) (node (lf 1843345) (lf 1022421579353014298) (lf 1843345) (lf 1843345)) (node (lf 2056363) (lf 7231916391796985692180) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 3441023) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 8855364996966898057270) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 1130507972691607612) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852433461) (lf 1153030366324899862) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218043535) (lf 1008908580172857402) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216672815) (lf 9371972923417646891086) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245099727) (lf 846764694902669324) (lf 122610245099727) (lf 122610245099727)) (node (lf 14093884496544365527102) (lf 7305793446681575456800) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1384581) (lf 3309863) (lf 7969876242132420296752) (lf 1384581)) (node (lf 15637815465) (lf 98966650388532) (lf 15637815465) (lf 15637815465)) (node (lf 1908937) (lf 1022399588314824718) (lf 1908937) (lf 1908937)) (node (lf 135805189808295) (lf 6936768483318561112078) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013723795) (lf 3440987) (lf 1153043563148984382) (lf 12013723795)) (node (lf 33538661720085) (lf 1080981565829988398) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995625029) (lf 1130507970812559392) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114734831) (lf 8117423157731438084116) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579283) (lf 16912728069) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974297) (lf 8486529194683838267446) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350219) (lf 1022438074846249028) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023655) (lf 8191210137324945391642) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954577) (lf 119855693643860) (lf 123705863954577) (lf 123705863954577)) (node (lf 4094107697) (lf 138553766740052) (lf 4094107697) (lf 4094107697)) (node (lf 53332690051161) (lf 828759092217905164) (lf 53332690051161) (lf 53332690051161)) (node (lf 17249067233) (lf 8560081973902582349860) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 286727) (lf 1157564759124345056) (lf 7010609514903689986084) (lf 286727)) (node (lf 2617548835) (lf 16912523348) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 1144046255204073556) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12986944728738600517664) (lf 990888681219162124) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1384601) (lf 3457327) (lf 8117459201921619902512) (lf 1384601)) (node (lf 3154468875) (lf 1026920781202620470) (lf 3154468875) (lf 3154468875)) (node (lf 6107521035) (lf 1022413881966198798) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 8560081961807954444302) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3162463) (lf 1153042464039993412) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1144034160575987758) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133264076821) (lf 1044959918857977888) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144046262788341966) (lf 8560172037099036901396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14698111123) (lf 102263507337262) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 1144052856032051254) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 1022435875957178438) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783927) (lf 1153043560733065242) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597575) (lf 3293449) (lf 1153018272770555942) (lf 1597575)) (node (lf 15369281699) (lf 138553095921754) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 1135030266030194778) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248821469) (lf 140750239547404) (lf 17248821469) (lf 17248821469))) (node (node (lf 1206973497100812292) (lf 3391803) (lf 8560145035292481929272) (lf 1206973497100812292)) (node (lf 12617908388) (lf 1144027565653999694) (lf 12617908388) (lf 12617908388)) (node (lf 52232104534031) (lf 1022421578950361108) (lf 52232104534031) (lf 52232104534031)) (node (lf 15638257865) (lf 8191345238716696985614) (lf 15638257865) (lf 15638257865))) (node (node (lf 10256777044238889312262) (lf 3211625) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 1135020367875260468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1022421580158320678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 8117288050842128351254) (lf 958515) (lf 958515))) (node (node (lf 12684894357) (lf 98961684070407) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 8486511182484352008250) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 720654007852449804) (lf 16980353243) (lf 16980353243)) (node (lf 17248886969) (lf 7305703374689027883040) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1153040263003439142) (lf 1105927)) (node (lf 127004935774371) (lf 138553767026788) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393167559) (lf 9372026978707803340900) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 5903633721598635327502) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927820697673220230) (lf 3342661) (lf 8560145037491505184828) (lf 927820697673220230)) (node (lf 7583703081) (lf 138553767215204) (lf 7583703081) (lf 7583703081)) (node (lf 1843407) (lf 1022421579084578838) (lf 1843407) (lf 1843407)) (node (lf 811083) (lf 8560009907512451268628) (lf 811083) (lf 811083))) (node (node (lf 1677910037) (lf 3539315) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 1135032462503346228) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 140752723509296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 8560117995003019984918) (lf 2023603) (lf 2023603))) (node (node (lf 122606352326807) (lf 1035927978779656246) (lf 122606352326807) (lf 122606352326807)) (node (lf 2072765) (lf 9371909873022863589454) (lf 2072765) (lf 2072765)) (node (lf 12913288357932669026382) (lf 738672804676943884) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 2056379) (lf 8117414157129253093408) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3277089) (lf 8191201142220318539824) (lf 335897)) (node (lf 3825606697) (lf 139654889267326) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 124807186710540) (lf 5973286981) (lf 5973286981)) (node (lf 65427989127207) (lf 8117288046444081840142) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1204243) (lf 3408215) (lf 8560172060188781084734) (lf 1204243)) (node (lf 12550856883) (lf 138550947823662) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1044959918455324698) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1153018271562596372) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 16912539653) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 138550679601206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 140752723607612) (lf 14564384921) (lf 14564384921)) (node (lf 16980549813) (lf 1153049058022850582) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104918) (lf 138550948438074) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 1144052857642664014) (lf 105015844192414) (lf 105015844192414)) (node (lf 140202699612319) (lf 140748226035724) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 1153030366995988512) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 1153025969217847332) (lf 548875)) (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 9371927891819419615318) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 882806686598234124) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1138699) (lf 3424565) (lf 8191327243009885143088) (lf 1138699)) (node (lf 1532075) (lf 963872585442574394) (lf 1532075) (lf 1532075)) (node (lf 1663115) (lf 1022435872199081998) (lf 1663115) (lf 1663115)) (node (lf 57731273498665) (lf 8560117990604973473806) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981044251920580612) (lf 3440993) (lf 1153042464174211142) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 1035953265466703918) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1022413883442593828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171696) (lf 1153042460818767892) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 102815008776339) (lf 119855827861550) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064487963) (lf 8855364999165921312826) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 140754334302278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249001689) (lf 7010501426313609642016) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8191183122324250886182) (lf 1335443)) (node (lf 125906229469349) (lf 1026943869403299936) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576645) (lf 1135039062123348058) (lf 15369576645) (lf 15369576645)) (node (lf 15101272225) (lf 140750776483852) (lf 15101272225) (lf 15101272225))) (node (node (lf 43433863553039) (lf 3522875) (lf 8191327247407931654200) (lf 43433863553039)) (node (lf 34637904994319) (lf 1008923974879150166) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 1022435872601735188) (lf 13893198023) (lf 13893198023)) (node (lf 15638241449) (lf 5903633724897170210836) (lf 15638241449) (lf 15638241449))) (node (node (lf 118208171548823) (lf 3457387) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 1144013269855010868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 140752723427366) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 6936723451720333836310) (lf 974899) (lf 974899))) (node (node (lf 103364831690900) (lf 1026919680013271092) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 1135032462905999418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 882783596853706764) (lf 1826911) (lf 1826911)) (node (lf 1153056760913526968) (lf 8560081971703559094304) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 581639) (lf 3211543) (lf 6936804530807277813808) (lf 581639)) (node (lf 1035920284480454790) (lf 138553900974085) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1144052859253276774) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 7305586271203111387150) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1140973581) (lf 3260743) (lf 7969885255928744820796) (lf 1140973581)) (node (lf 16174686353) (lf 139654889455742) (lf 16174686353) (lf 16174686353)) (node (lf 16174932169) (lf 1022439171270885398) (lf 16174932169) (lf 16174932169)) (node (lf 1958115) (lf 7305649324896429572116) (lf 1958115) (lf 1958115))) (node (node (lf 2214797333) (lf 3449251) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 1135039059573211188) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1022421581366280248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 8191201127926667378710) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 138550680018998) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9371927887421373104206) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 720660604922314764) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345000124) (lf 7231979448788838760480) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1106053) (lf 3227941) (lf 7305766433879904206896) (lf 1106053)) (node (lf 11879653543) (lf 117658348077102) (lf 11879653543) (lf 11879653543)) (node (lf 1646791) (lf 124807857881100) (lf 1646791) (lf 1646791)) (node (lf 108203214782563297027211302) (lf 7231862345302922264590) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3211609) (lf 1153030369009254462) (lf 1812127763)) (node (lf 12550824083) (lf 1080977167783411758) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022408385615937568) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 1153022669609173012) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 102265185689658) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655861) (lf 8265123229802647207990) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1022439173955239998) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 6936768489915630878746) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 113258623828046) (lf 1318945) (lf 1318945)) (node (lf 139650796011678) (lf 138553095569492) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699514015) (lf 855774093314916364) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099734106302) (lf 1153043561135718432) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8191327236412815376420) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 138552827502678) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1135032464785047638) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490649) (lf 140749836845068) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1812062219) (lf 3408183) (lf 8560289146082511536176) (lf 1812062219)) (node (lf 11879669925) (lf 1144016570537721914) (lf 11879669925) (lf 11879669925)) (node (lf 14698504387) (lf 140752723230734) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960348811304) (lf 1153024868229808142) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190675) (lf 3375461) (lf 1153042465382170712) (lf 99516071190675)) (node (lf 103916265447589) (lf 1144040757645852718) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022425978070679588) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 6493947550754970746902) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073901723) (lf 16911810565) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 1035930175722389562) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 140752723837016) (lf 1810525) (lf 1810525)) (node (lf 16577667257) (lf 7010510433512864399392) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1153024869840420902) (lf 1089541)) (node (lf 30239724216359) (lf 138553498574944) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151028807) (lf 8855473106447699329120) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 140752253059084) (lf 827491) (lf 827491))) (node (node (lf 81605370723237347941498886) (lf 3408193) (lf 1153042463234687032) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 1008926173902405722) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893165199) (lf 1044916485665652756) (lf 13893165199) (lf 13893165199)) (node (lf 909421) (lf 8559982885914686996500) (lf 909421) (lf 909421))) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 1135024765921837108) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1130506872374657072) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 6936768487716607623190) (lf 2023669) (lf 2023669))) (node (node (lf 120958896783508) (lf 1035926879268028468) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685107381) (lf 1135039059975864378) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 738671705165299724) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153055660596461752) (lf 7969822190140798730272) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1630343) (lf 3326231) (lf 8191183127821809025072) (lf 1630343)) (node (lf 1384489) (lf 1144040758250029158) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 124804636262412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 1153006176531857422) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473613) (lf 3457359) (lf 8191327249606954909756) (lf 3288473613)) (node (lf 3959857203) (lf 1080963973643681838) (lf 3959857203) (lf 3959857203)) (node (lf 1843401) (lf 1022405086678351898) (lf 1843401) (lf 1843401)) (node (lf 1859787) (lf 6789194534027151147028) (lf 1859787) (lf 1859787))) (node (node (lf 5972959257) (lf 3359103) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 1135009372893036598) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 1044959920468590648) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 1153025968278323222) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 102263641767994) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 1135030265224888398) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862863) (lf 747685501624123404) (lf 140202833862863) (lf 140202833862863)) (node (lf 14093884496544902529118) (lf 8191210140623480274976) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1646727) (lf 3211559) (lf 8560145030894435418160) (lf 1646727)) (node (lf 12416524453) (lf 16912728110) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 17181728780) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 7305658328797149446158) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013707411) (lf 3342681) (lf 8191345265104976052286) (lf 12013707411)) (node (lf 33538930286629) (lf 125351037141038) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 8560136008302017871892) (lf 8523735087) (lf 8523735087))) (node (node (lf 1270064574753816586) (lf 119857371734106) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825639449) (lf 8855446061760190873654) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 140754334236734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 7010609509406131847194) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829785) (lf 138552290615374) (lf 10805829785) (lf 10805829785)) (node (lf 4228325425) (lf 138553498271828) (lf 4228325425) (lf 4228325425)) (node (lf 9371954918371161129118) (lf 140748494503948) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249067261) (lf 1153012775078117412) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 6936768496512700645414) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1035947767908483077) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 1135039061854912598) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 882809985133166604) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11476885643) (lf 3178809) (lf 8191201146618365050936) (lf 11476885643)) (node (lf 103365905563812) (lf 1008919576832639054) (lf 103365905563812) (lf 103365905563812)) (node (lf 1810629) (lf 1022407285298987028) (lf 1810629) (lf 1810629)) (node (lf 128108608659625) (lf 8560172033800502018062) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1237015) (lf 3408231) (lf 1153043565162250332) (lf 1237015)) (node (lf 134702591025301) (lf 1135007173735530548) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641470535) (lf 140754334023716) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419314353) (lf 6789122477532624715798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832378011) (lf 139646903238702) (lf 14832378011) (lf 14832378011)) (node (lf 105016045559963) (lf 1135024766324490298) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305051) (lf 140752723886174) (lf 15101305051) (lf 15101305051)) (node (lf 16443580633) (lf 6789194540624220913696) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 565253) (lf 3326223) (lf 7305793449980110340134) (lf 565253)) (node (lf 88858040197222780681601030) (lf 1035953267547095140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 1144052858850623584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 6493920524759159963662) (lf 1859779) (lf 1859779))) (node (node (lf 113810124972175) (lf 3178821) (lf 7305766440476973973564) (lf 113810124972175)) (node (lf 3288719401) (lf 1080987066475348064) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 1022407285433204758) (lf 122609439695047) (lf 122609439695047)) (node (lf 892971) (lf 6936696429023057936404) (lf 892971) (lf 892971))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 9371927873127721943092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1022425978875985968) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 1153018271696814102) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 138550545121287) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091067) (lf 138552290213966) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 999880487445102604) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 7010609512704666730528) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335877) (lf 3277083) (lf 7231970450385677025328) (lf 335877)) (node (lf 7046766631) (lf 138554572333168) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 90168208162828) (lf 1646665) (lf 1646665)) (node (lf 1099005867797004452) (lf 6936696425724523053070) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1187983) (lf 3473749) (lf 8560289152679581302844) (lf 1187983)) (node (lf 12282405043) (lf 963872580610506798) (lf 12282405043) (lf 12282405043)) (node (lf 1974417) (lf 1022424877887946778) (lf 1974417) (lf 1974417)) (node (lf 1663147) (lf 7305703368091958116372) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 3473791) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 1135020368009478198) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 1022424880169648188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072821) (lf 8191345243114743496726) (lf 2072821) (lf 2072821))) (node (node (lf 122608365592727) (lf 1035930177802911802) (lf 122608365592727) (lf 122608365592727)) (node (lf 105015911309471) (lf 1135033563759820878) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612375) (lf 855771894291628044) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 8560172043696106668064) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646725) (lf 3326247) (lf 8117450194722365145136) (lf 1646725)) (node (lf 15637881001) (lf 963869286907691060) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 7010555459613533536270) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3473755) (lf 1153049060707205182) (lf 14161207443)) (node (lf 64325524299797) (lf 138552827101230) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995624981) (lf 1022424878290599968) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194319) (lf 8191210134026410508308) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671579275) (lf 16912728197) (lf 10671579275) (lf 10671579275)) (node (lf 12416639157) (lf 1135032462637563958) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 1022439174357893188) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023639) (lf 1153025968546758682) (lf 2023639) (lf 2023639))) (node (node (lf 15100813465) (lf 123154362794068) (lf 15100813465) (lf 15100813465)) (node (lf 4094107681) (lf 1144039658134208596) (lf 4094107681) (lf 4094107681)) (node (lf 53332690051105) (lf 846773490995822604) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358904033) (lf 1153018272636338212) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p42526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286c0464a2d945a28bc046527990da20826d0cda10f712096412810f1266211a8e2c561149b01b48e288f290df25244374a49949229340464da18e921b4439c86ab0e4a0a7432f47b98f722b1a523c0df01191ee63dc87c318921f1461587c7175e0f3c3a087391b421ec43d786890d661ac43508a47188149de167808c948f291c2648bda948f1db43778639148e29142e087df12be24f4491923f182e159c26f808c9b4349dc3e18c490f8e2ebc1e78a47148a1f1461586d124f21c94344827f0d621a843d58c4124fa023426a8bdb0b8249ec0ef8da0a4fb49dc3e187c707060fa293dc7c318921db437786390f8a30ac3dc874b0e82170424187df12be24f446b8923095648fc219854b182d49e65238a450e821ce413d872101ca1eb423d9274a25b44b420352778f8631243e38baf079e35da93ac16d011924063b785bf09de15d44808915115a25841cb86c50fbd49ce2e08bc4a4e313c420c8454a4df0dac1b180fb02be04f2936c261043949263e285910b1e1b4c924526ba482164c37084f909ee0a44934c28d0069499e071820301121392932c181226f0eec89b526385de0bb48fd5261915e22f4481525f8f861e0c38087eea4bb1efc1ec891285130a2410e524d8f7a16d4926525b81c2080a474c94f11d1496648a88d8a4af05b413d80e50119495645e88aea4a711ec2a352519136493e49e8922a3ab1efc1ec91d4a49b0f3c3ee524b88a619fa3ecc7bb0fb21cbc1c952498e8a1fd2923c7bf07964752922c4ef0b6215ca8edc63923b5490e3b686ef0fad490636b874f0b2548fe21e866aa47b1a2c386512988f20232893c7c7224e0eb489482ed05de47fa42cc95110b148ee8e2806ca24f1f1c36f8293052a449a451c909114548e62778524a46f1ba43eb5235925e1b32919c6fd0fd948c6249920ea45f1e143f651fd8f8e1d4c17682ef23fa1652916c4f7006948ae0c0921ca4530a3c1dd82a2a44f256447c52258f761f72911c6f50fb9488637e87f292271dc43ed48199032244a0a1c0fb0285487e11e903aa43b1f1c17383df0751486e3e383e30fe9486605681e4a42f1f1c0cb91f2a42b1e3409c836aa42724d4387454d8f1a0daa2a3c54d0e8a151a908c6f70f761dc41ee87d8a41f1bfc370520d892a124401a520b8f761db437787d88cdf18e433752098c7a1c0c22987890d0d481e244919e925709cc136865e903b207449586cca40b18f4320824ea4072064480520192aa23ea8ffc49923fb125c01a51fb891e122c01a5165a2ca23ea8fcc3bb054947de8ef895ca3eb18fc3208034a3e713c42f08594a3e31dbc2e187d6a3df063c0c98034a3db44ac49a51eb9102256449a51e98dd2479e3dd87d8902f18ec8cf48138f1a04e41b244a58c72229c4558813102e220c48f892f0576129433748898ea6153a252c4a50d99206e40d8888902b1eec3ef895d102a22644ad8813114e0a1416d91cb072647961fe833ea3c719b48f0c88523bf253c49051dd850a0aca898d1310d99476e21e866ea3b3248c49e88eaa3971f7c8e582b2a3af1b3447f893d125d475616d839285531afc365870f055212b28e9c28505b60e628e8c4e90a451f5e3dd87d6a39f0a1416282b2910f24f444351cd8f760a141ed82bb0fbe472e443893d12bd4726079811ca38f015412651c5926620928e1c2eb0eaa03fc1b251c18826115a339c0550ce6093a8dfc04304da0824119432f86960e22192c3250e7e0cba8dec05504de09328ddc8432373254c431417b89e2163a0bcc17b001605e28dbc0f901ee1d5202fc06300be024c05251b585c20e9a8d9c13b0f1a04f28d8c2df06c946be29485310ea93eee7dd8f9f04d63eba7ddc26704d23eea8d6c04102ca02328c8c67908e646428d5c63d0cf61b828d4c7630651469e02b8417091211528d2c055051a093a8d1cfd108ca3f627f2d19f0dc21f140cc4fdf84de09b414f4fdd9fba3f942308fde9fbb11942348fdc897f12fc20b8454a34311bc259845aa33f1f1c14786e0a33b1c0c8cdc4890dc1464602a9190a3330d241f3519784d209947c5519580aa09c40465193891a1b828c8c251006611628c7c46f096613928c6c05708e602328c5c63d0f861e0c3aa51898712461e3b1832ca30b066c0ce832ca3070c5c1c4486d92a621b28c0c169040500060078003000201b421f881f11932544464517f89ae02328bec1fb0bb618d28bdc7c10eca1f328bcc47d011945de35c86bf22eb1cd41c991739282253c4545171810215b28b7c4e90aa6148a8b6c191032a00d2899c4f10f8a44cc2ca849708ad45ae4ac88a4a2d31eec16d8771073244f43ec5167a28a18128b2c81312b544968928594a2c7113401a51618f760f6c37b82850fba44f41cb515f827215228aed1591895456e170832ca2b31d7c3e083c70b5a1f4a8abc7c1078e1d7c3e651558aa618128a9c63b0cb9454642889491075453e3c68754a29b1f142468592a2971f0424687d30e7a164a8a4c963081622ee40d88baa28f11dc3d65145a256242a8a1c42d006945063e284f10bba124c2c6513f8f8a13c42ee84930b2944f64ad913b92aa229a89cc2d7072544de14783aaa26b0b9c1f75133892613c42ca513192aa24b2897c41308da1d84218512d916a44ae4ac8956a253164c3a983aca24f164c892c4f709f200d2891c7870fe9) (q (ReplayFast.packedGroup 6 0x32dc36646458c6e01040228cab1e0e1914366468f933202c605892bc843340fc528824d0ec626f45038045256a291402080430d1e086c76890110a1240643d18375200502961268763137a086441180a49b5326f4411c2d713ce010c14791f8843301e400c806f0432108621084c9018d108621080431b52035472c4421808642f210cc24d0ec626f45038045256a29144b480370f7208644118de105f6042417e8daf084214243238017101a252441780a91be338543d18e309b5f4b1c38d92c700f2006403780451be207cc06a8a371b5e13440634df180f2006403780451f82398c14c80c709621b826f0c041008a4b1406a8e289047011406880cf1bc2191c6f240a5a57e011495a8a45049a40fc9618ff50ec6281c3ab87370f72208c70f8999207e29441268763137a281c02292b5148a25a401b8e3d02160424036881f104225444a98809105a029401b8043008a37c46f484210476005a71ec0790082006403780431c7a3b2c25b80c69c3f26646f98dcb933226f410c896900f600dc022807d1de60bec085810900da207c410895112a62024426882d002e02942108e1f1c1e0cbc0908dca9047208c4cc4e299d86191c7634df387920f5453188378dfa1fba411d2bf008a4ad4522824d207e4b0c3b189bd140e1d5c3dc897f104610ec1e483cd24ca279a411ca5112d200dc037801f008601fc41180b50946115c765810b00da20844a9882d014a37d46f986691bd110ee5288969006e01bc00f804500fe0864779810b021201b440f882112a2254c41b8809105a02d400b80a5094610ec21084571c513bce4b48041006e010c02292c5014a20b44a9882100da0ddc96482a5051e279c1d98ef30c8e3bda964c3b107760c144f3888d0f7e0a144ac88a507254b1e02187250daa0a82962c041008a37043238dbaa587294450392c1808a1a34211910aa57f40fc037801d00fa093a85ec0d1019e3752411c041006e010c41d883712922544411882b00da042c0538db6a157010c022868d0846404281fc4c91fea27341268737200a1bec33f873d00de007c03f87b908aa40fc85588d914c542ae919925f0a5e0d243da503f8ac61ed41a785490baa25fa7fac24d008a4ad47fa8a44a00b1bec3404ff586621d8c4de807b0086011403e836f071242f4802864721551f762f69232849b011495a8a450f721f74531877b24661bf43d687ef0aa209344bf4a27a2d622d2126c5af0c6e01bc00e801f0086011403e807f0bce17b42f783e5144e28544fb8455133209344e684ef0df219fc528843d047a36947fa8647207d4af626489f691f323e44ac890b0c094aee3bf85630f591f763ee92b989b628da767c3b1080d3b2e02080431da23b3c3348ecaa56b18ec95a52b78f760a0c14789e707b61f7c16b895b22760e4a959c921129e23524abc2e706c5236651b87dd899227dc2dd86f52566120436f86d30dae1f74528924312ae257c4ad8959127a255445a88d7114e12ac21e8a1511b225fa95ac7610d56197246cc77f00de007403e8999049e23644f3804323f123661ea87bb00860a1415082a5057a0ec48ea8407072627341b682d31ac91f7637a87bb0d421df433f84330956236448a89610fb94ace2dd86f50f76011425092b30fbb1f741ea8998a567165c4ad895511f616945038a2709d6120c2b94bd980864aca3dccbd900861ee436e92b38e420a8248dc93d12354ac6377866aa55f2524411806ca4f301b493c821ca55b0fe46bb52ab82be0232954c52f0a6e07aa953d2850abd4a961c1808ca50723b46ccc9511099363e2b5808c9a4b05a4692493f92aa24fc39a4bd98f724a0c26f87410e722f643d887210d66352c6c7808d02d20e0c6cc8d0a904b209403652a383ea49f693e88509b331f0c3e383e907f635da6c7cd991a961d2c3a0805300a2015402b8cd5193234c46c7854b055a14744c652a1a53a043c94fc8ef1087254c421529d88ce1582609c06d014a303e6c2882097b31c843d58bd901c6302e6ad8c0b1a952f663d587210d66356c6a58bd9011a05ac605c4031a152f66028805500a61d043a683671ab6352c66a8c991a620cdc1568984978f03a40914bc3978616c42d985b5178d2f0e5e18bd90b7a304a5e1c5bf0b822f0a5e4cbc90b86302a5e7cc0f0b6e2f3a5e0c5b90b762f0294dc16102754a6661f8c270b7e30428dcd1b910594a5e271808c9b430f3c6d0529587962e1a949c76d0eea2e1a948c2d705b62c7a947c34112ba22664a78898a51b1d6c945c94f12821cd2478c94911e14a26430928792a220da942c8f124fb25244325273a4fa49cc606527d8b7e170c5e6527b879e0f4c5ab4da58ee6148c8ec866a9b430f3458d4d8592a620b26b2c13906cd35860b58d2581c202323dcc7b925061d243a086d10e721c943d7927b04f603946b0808d232a015c3408d2514a5358602180451b4a347c3238d849a4b369469886691b1d1ee694187490e821b4439c8da124fa1ee435587250cba1ebc32f827b01ca011404691950da21d243a0868100ae1f1c52989eb1a4a0ecc11889c09a4b359469286691ac14a0e3a087390d624a0623d87aca4ff038c046527d9b421d043e3873924f635a493e87b11ab605ac1ff8d0aa4fb1aac1c38baf07662d1a93dc7410e721eb40b687ae945f20b44a9884e943b13242f84a1b943a) (ReplayFast.packedGroup 6 0x304232ec761228e19726f7c131181d1ede6e387b69bc304bc2b38de09bd31bdc3778b149b971dfc2a38dcb0a9137863bf85470a9211bc6e5c41908ad371e2dd85b517991ede5eb85c1184d1ed63da87370f6d36be24a80c10145363e2b48d8e9b5305840af87b0996f1d1c39f8c6d8f5a1ebc62fc16d0711303e2b3854697b30e0404649878f021acc1c087ae92d301d401282329283014c02a836a925f1e041c1812d06c924b631c86f30eea08f433649238e7a14b43d84921a3c20aca416c63d105923663bd883691af402477c82fb2141229e02182a4914b0edc02080430ec6456a440c285248d21361429138905b1a843be90048d1f1874101468d85321b82333c6a10c971bec392464989de16fc2ba4645927a235a28fc3d5079e261a253c5bf0fad10ee38d86e080df1424950403780de00dc36c8bd888430bc43aa41098ec60422202c2e107620b4c4f387bf050a0f5c1c94219a4a20ae2037c04500de010c21d82a1054e1b7c058c1ab094101be058807d00de00dc350801d049e26645288043043226f43b18109139a08f47fb4219816201f403780370d420074127899914a201ec02182f3043227341c4823d06de3fca10cc045256a29144cc80b10eb61ee420280430876108410c8fff08063e4210cc04305420a9c10c828f076222944f3895905ae2234181443b8e4200da058c0370d4229444cc86f30d12011495a8a450c6e1ee420280b1139a1dd411e866d123e24844918955129e24f4453888511360ae44de87630432266402182bd05660a0c14282a5076e279a15cc2d506de0cfa058c2b9008a4ad452280b10c9619242108109137a1e0405687b91332101401b86a114a21bcc03e806f003a093c3448045256a291431b80430e2a1c8410c82a1054e22ac45482830dbe0a3c1d8893d129e279c491892f12821efc366843b0d1e147c3f78a630eda4adc95885af094e10cc26189f68a3f1d4c4cc83570cce25fa21dc109137a0a3c4f382d70f7e1e044cc84050d42294437986890f5610ec3f78a630eda4adc95887350b5e147c21984e70a8a285221dc9990d1a25fa210c78100fa01bc01b86a1003a093c39f87a10c890ae63dc8999080a00dc3508a510de61a2402292b5148a18dc210843b139a1dd411e82b90cda0af448f8955114e0862347c109137a1e043d8868f06c5208e44388aa8d1b0d0c34684e70ea910ee21087810f72266420280370d42294438a8721043222bc45e89630875199e14186f307ca199c531872d256e4ac42d7851f0866153c50a443ba416298c21d87ee8843266403e806f006e1a8400e824f14a21cdc39f87630f4226f421089cd047a0dbc819442180fa01bc01b86a1003a093c32240b1884202c2347c07b003601bc3aa836709ce14b409e868d87be199c14289e68ccf0f7c1f289e714c61efc1d982d70eda45d2280d1730e691086333807d00de00dc350801d049e26645288045208208f44e68109137a01144cc807d00de00dc350801d049e1ee420287210d1a294428084208d1b41b415690388ccf01f403780370d420074127899914a21cdc39f87630f4226f4210864586c6140626d88d914c610ee1f2897e8213010402182df02110ae63798775047a478c15c442185e601ec022807d139a0e2411e836f205910161ea8df30ef6298a126c95911010866020804305420a9c141828f0762279c3df92470726273416982d7137a04261bf832a8163011403c801900de13240638ea0806f00dc0218d1d006e011495a8a451b06191c6d140a584b234b204acc0f00d900de3dc8045256a291412687370eae1d8c5038ff5207e08640528095137a02c44cc84211be601f4037801d049e2944855801f00fe00dc76584c908ad00de085810912d200dc036881f12a22134021828712fe04846f781c51b8d02c681f8a5113321bcc03e806f003a093c02292b5148a093450387b90e6e1d5c3b18ff50432029404a8e3d133207bc6f992c7080a0af415b888112b2242c05885090a16183495c428780da303c05540b180f200640378043008a39bc143900a812b29444e689bd258e0af44cc8df30de61014058897f0876025416b89e707be499221dc999084302bc95e40b183de01e4020801900de0adc4408959116a02c421086471e020a1c721442180f2010400c806f008a39041438efa880b010c141828519560a9204ac9bd03de29444cc86f3012a1014960843a880b372c346842300f20064037804521ce3a7c143c1c9018502569638999057a1a3c14382b71102220c4ac8955116a24b404a80b185f60bf420240a5849a1d8c4de86450162208c05240b180f200640378420814b08640528999016208640528999050e40fc52886f300fa01bc00e824f0c8a011495a8a45049a4b0c3b189bd140e1d5c39b863712d200dc02187b91c7a042c6f9806d10424b1c4a982bd105a0adc442894f128231b428080ab1bea37a462f86670e6931b602180452025191610c80a5008a4ad4522824d207e4b0c5288763137a1cdc3dc8da9258e0af44cc86f31be60a1c34782b71102220c4ac8955116a229c496809505f60bf4202864503e64ae2322c763137a025417e8a0702160bec4b4803700da20844a9882d0c8a142432380ab1be11916022864518da386c1c98cab8776279a322c0370155025631b8041258a025432286470c92))) (q (ReplayFast.packedGroup 6 0x1f4a972c28f225d4b8e112829ea5c305a404651f1891a47c296ac77d25a94b7e381873d0e6e114c33f879f0a894b763c187010fd94b6e3ae928aa5b344ac2b986c30fad4b5634e92d4a5af480c2ba52d58d0a4b4e49591c70412197a968c41308a94b3e3c186a70f5a1c043c1847108fe19fa966c5ab0f954b2e13991c6a59305941c452c78422471a962c0fb22e54b0e9008572a5831eb495fc76307114af621288c700d91976356865c885f10bc8a952b9a40620a295bc09901854ac607d92a182be04ea94dc27f0d6949c614783aca4df0ee41d6526d84f60e22935c52311d223f2932c25f255d492e70f9098a48b08c419352419eae147487a523f824a48d66cc88108f9f16ac3e7523381320312917c77b0fd9488e2d187caa443037c06452058e0a45d28fcc5ad0fa147ce40c86048baf1c142eb87eca3e316842c651e384fa1ad28e9c4eb239b120c2b9450f8a1e472e46e88fca34300c409d51838a8e151427a813aa2ef13c42c65169850a0e62899c77b224b1c143f648d591aa23a42915047a08e19a4886503f8826116277bd2030ae5129637c84a4850f00e41434e318f8a49aa154c6f9055137d63dd91ca902b0f6c40a4de180a240fa6d2c63b1c6134960398de0978f18e46d24959928249ba480c7bf120125563e291248d771aec8bb465d8c7619724a9c773247d254637b91cc929f015c8d0494d80ae44ca4a5c3d922d1252631c8ef6928f1e346fa49238e8a248a426c7bf109925160258bc6928718e495847dd8f861f7249ec27b1a4919263dd8648851300f4144493b8f7a4912499c03d24d90cbe0af832e923b0f5c8e949138f76244a48cc27723050e5e3df83968c9b18dc326410d80760432335c6390cd5087e01e821e844300f4110421d807a0872213c03f084d109601f8424885300fc21440a9807202a2053c039014d02ae01c80aa824b012c09241238096048a094c04b0251049e02581268243012c090411180760442059c049016502de02480b6816b012405a40bb809202ea05cc04901710906026824084870134121423f809a08fa089c03b0225043e01d810e8883013c2204443809e110a21fc04f087d111602784448fb71eec3ed466d8c7219b248ac955123123964ac891c919f2564472480f9266203a462c933118921ee499887a90e324cc4384831926620c241ec9331079233649988ce901b252440648c39292230a43cc94910f121464a48850908b252442248bd9292233244ec8bd1139225645e889491c324544704931927a48d2482c93d1275223e4a7888e91bb253c46e48b391662412463c8b3118d23de45988f691a322cc4684909921224c2494c909125122c648488b091172424445487d921221f2439c90910e5202e4a9880a9183254c460485b92a6216a404c9511011241e4a8890690eb254443a477992961de2498c94d0ef11cd64a387349053251439a482792861cd2366c9310d9901b6414806c9043209c036481f904201b2408c81f00d9005e4088016901f203c00b480d901a005a405c80b002d22be45788bd12c61f7a47dc95b12aa23ec2bc51c98f76488a1c9c7bf07250e663df8398872b1efc1ca47df8f761f7a2bbc7bd0aed15e63de85788ae71ef42b945758f7a15d2327c6370c9d194e31b86528ca318dc328441780ae105a8e0c053253523663e188d8906f1f0c41b50058c7a40123dcc7c10f7146d602b9270a26f1f1c89b51b38f8648828c8c7c3246545d63e1922ea2e7014c8d9467384de19ca8afc26d238d24ae31d892aa2b701048e4514b80ae47020a1c0530285451e37a91f0a2731f148f9417b8f8a05ea897c7c7236912fe02b84bea24709cc8c8424f80aa093a128c05504a1095602a825488b3015c22c445d80ae117222bc05708ad115602b845488b7015c22d47f18f861fc23f7c7c30fdd1fce3e187f28fdb1f0c3f647f58f861fd2873c7c32245094e02a82528b231f142c8458f8f8a163a1d7c7c7075d16563e285948b1b1f142c645938f8a164a85ec5a322951f3e3e087ce842b190410a441d8c7e1072063c051018d032e02880ca8d0f18f4343413d80a604f209fc053027d050602981408193014406440c380a2030a062c05101890476020811c8277014c09d465f8c76197a342c63d0d091a0e31e86828d0318f4340467f8c7a19fa119c043046510c60228430874f1f1c1d343a98f8e0ea21d5c7c707550eb63e383ac8cc318ec33047d38f821f4a3e8c7c10fa11f363e087cc8f971f043e54969808625a2855c7c5248141b602a9204a083011489748099012005a81fc0c301360274370503980da04344218820a05b416c19b8f3ea033116431f84190ea9404e3aa81051fe9404636c829505261d54805c4f309ea00d27fac6d91fe901be0a9803f00dd3fd636b8ff3814647d27c6c36303be0d9a783d01f209e0cdc79b4f019f9a3bee850840320d53bde377866c882f12bc20b84569de71cec3a187ac9da33fec1fd8f8c9d971ef43df8ba49d8f1d8431d865f0f5e09dc6364ec3954a170c5594e9f8ec21aac3d64e6f958216d455c4e598f7a1eec6184e418efe1bfc31e86a12495372e6e58e3d80ae151a718c6410db208cc1504e298c6e18e46204e1fa176100c7f74e1b8eda1dbc60d4df58baa457a6f9ce9d055a40f25ecc38317b137c66f885bb0b722f126f8cbd70b86) (q (ReplayFast.packedGroup 6 0x196c8d191b70a6a15b426392d0a7934f1c1d8849f03694f1e9df8f8f157a03d408e81a106363efc1fe8fb4a78b02dc7e9850b0c423f52424c06900ca01ac10e8873109220cc9e1d3b702194f069d5821ca77f085c22f8a711fb2468c2348fcf08264ed621893af8ec2197a9d4c5170ad94e861a983470ea94e7e4398832a73b20bc0534a71816e4e7c7e940b7816e377c06f8e6101ca3e8c2338fcf08c63f44209846b1fb2117c26584570cc619e47cb939d040e3e3c43bc659086102de05b8f2308ce3f3c2318fd10826015c2358fd9157a01a4035845f225209cc13c827f04fa3e5c7c78fb51f46081c19b8ddf10ee398425b845508ae145c331824310fa2154093487780ca01ac156809110ee08fa05bc0b71faa119c24f8fce8ce303ac08740b788c63f4402b84671f9e11ac7ec8abd00ca117c338914b094612dc73084cb1bbe44a4048827304fa3e5c7d182ad274202da338c4631fa211ac7ec86630ce219e47cb8a71098e13742318fd108ce3f3c02b846b1fb22af467d8cfd225209e413e849b1f1e3e8c6ef86e1040e4e74730809b018d4e76032806b055a02441208877814e361443b4a7188c63f442358fd908be119c7e78413273a3f5c2fe8057157a29c426586a9225129c62318fd108d63f6433a867108be119c7e78413273a1fd433c8f970cc63f5c0228057157a019403584552752037c0728e611bbe3e8c04882ad15d62c342e08a7101662c0c0f481351076065401a8879040a09029d4d1290d4a13929cec4b30a7e115255ec45f273a3f4c23184671fa23f3c2098431273a3f4c2338fcf08be02042358fd908c63f4420993b5157a127c7ea93bf096612dc2298fd70bfa4ea479181eb0a362aba9d4d39d1fa6118c7e8846b1fb22af433c8f9708ce3f3c32c8f8f040e190c24f8fd502be056c7da8ec105f6141c9d74abd957a4e747e984671f9e118c7e8841308d63f64039807b08be33ec67e903f2296105c25984b50862127c32a86e10efe1d542a4821301fa056c01a809f03612af69d48f230e8a4ed49ce8fd308ce3f3c2318fd1082611ac7ec808108be127c7ea8431277e12cc25b84b51fae1fd40f5851b0bfa2b0c557845326d62af29dfc4570d3613929d4d39d1fa6119c7e784631fa2019422f853d25a2128c9d453bd909e4eee421810ea77315c49cd53b5a73a3f4c2338fcf08c63f44209846b1fb201a4032806b08be10c426386430cb2115422b8ddf1f1e145c33186791f2e081c9da8ec102b605947918fb5066e090c43b887d1b0a215409293b78016029a9dad39d1fa6118c7e8846b1fb2117c2338fcf0826115c33c8f97040e115428b849f1faa01a428393af05f63ed40af8f23276703a49d8c10f108236644a253af80d201ac1108113275721cc424539da73a4e7c9d553ad882640fc34e8430a757128c03291a3275312dc7308ddf274702449d153a79b0a20e29cec56708be4e9c7e7846908c23f647e8845b01021a849ce84e4a74f4e9c01981611e46059c76080e902da3ed40438069085a4ea44178845021a0bcc17d82331f1d4ea66ef806501554d76086935d02454e9e22f856725a2468c0b08f2302ce3b04074816d1f6a01a4032806b1bbe10c432186591f1e0bec0868847106221c4053800d044102de04880b6a74b128c24f8ddf1f9e11847e884b71cc2024403293a3816a4e869ca8838a73f1e947ed539d8c5a3f6a9cdc0ef02ee048c428885ca7334e5442753978caa10c29cacd85014d4e4e3a8874306cd1f663df9391126222ac4af87d8a7231cac398938fa3ce44f41c9538d892617942ca5163a0164db42a2813522c54e2e147927107760b84176938985460a949c3c27504654e1616a836f06054e0e3c08362a70303848c0537f82924dc4077937d907621440915129808a44a29bdc4f10a914de61d9884ca6ef13bc2748bee8a031404426472f8e5e0e4a9bac34d069240129b9c0ef02414dc604b80b4a6df141c08749298696050234cc82112521a629b6d00b0a914dae3b6920b23ee250a9b4c7470ea615229b3c285056d40fe236903ea6cb081c10e5145a44a45143045363851e0eaa9b0c0db01914d7e086935d9086213a9adc7030dc14d6637b87dea6af0b9c1b2535584ca48ea9a9c831108d4d4616b83b307294d3e04082d0a69b4a0c2ae534b877a1f32997c781265d4d2607d813ca68f1cb43618572a68b0dfc5a7534386de0b541a0534186fe4cd299fc28f07760e9a99ec2e70ea94cbe3b1932e9beb1bdc6fa533b8e061e24229867ea6731b2c1cc53378dee489299ac2df23514cce3b387cca6630ba4127532f86fe1ec2996c2df06fe0c9a995c0d501554ca62758574a64f08c4196512f877244ba984c3b926114c961709011225d4c8e13a82d0a6430e843aa531fa41a1b82922c76924894c7680883aca5ab1d8496a531b8d8e15ca98cc77b0fe14c5e3be868698331dd43bb8c18a62b056c09d53138462197a988c23d05654c3e8fb892ca61b1dd411e892d24a3494419f530b8c721dd4945530985c20ea2983c6890d014c1611e903ca57318e43ba92b8a6071b7c151530185b60e5297fc16102814bf624485f2a5f709c412952f985c20ca2938c3bb24e14bde0ae813aa5eb08c433052f3831a449a978c18d25d54bbe1e387d2a5db0a3c1d352eb891a16942c952e9a40625843ed52e78b5a) (ReplayFast.packedGroup 6 0x51be06d92b6a8db014c02881eca8d3065c8fe9468a8d712342cf8590a8d3065ca3383aea3fb1d4c8fe54678dbe0a4c14a8954a8cb13bc2bc54638ee2479aa30c48d0b19517e0178232a6971d7c9a5545d907a217aa2dc78106c951662bc920312c2451a4a9c63912a5515e0ae813c91f323e48e65455a0ea0fd48335453805e471aa28c5df0fe9513e3af87f7244547f62ca849923f9129e3b784a6a67b1e0499e519d8c7a467299ec7c7267951368959242a89749544b191e6a893123489c54478b9605eaa22c3d323cd510e2e591f0a88317ac09c8546a87f479c3628392a87b1bf48ba543b9262209aa1cc5cd0fd91f6637483cf0fb150de34e87b2a86b10f48a385c32867257c32284aa978f10f45e35431944e101aa17c7c30f0e50b616f8754a8571e2c3aa54298412471aa13c747064d245648a8936a84b05aca11c0e30405508617281190651507e15382a3044a0a4401a464d8d161932a0ec7450f65506e3c0837f236150668f687d6a82f0604938541582ce15b2a09c18d282313c497553258f8e4c92a07d40702c204f48e0852d06ae1e4aa06c13d07ca04faa05c6b3006e0232a04c4e50d42116aa03c0fd01fe1e4e3cf87930ea95016017802902564db2a01c2b1047d500617d821ca6b7116422a91a726b54ffe0af87ab0f461e5c340834f27fb04fc9fdc0ff01fa1d5241fc43f11a220fa9fcc1610a6e04f29fbd3170d694fd617182e907114fce176829307594fc62308411021e4fbe9e28424a7db19a412053e3867a19a4121487f8cd2090422288d110fd4efe6cc8120a4a7035401c804b01d2209270fc31b02392d66468885694db1424208842491171c043fa42cb9042222c16549fd87aa0f341e88b5893274b744fe9253277e3fbc4c993e321320b1470f83fb21fa1dec8998a6d07ca4b02536ca6f14e629b421e846f22214fa6045808527bf1c241684993a4a64efc7f781f303e21c242fd913309ca27bc84c82c5058e10042018992a77f4fb49f493df05920b1492987090bf644cc9df53eda7be100c20081f127d20b2416382c50e1217ec899899309c94fa69f493df058a1dec23e847b224a1fc453683e50f6a4b0623e847b0116022496053e988fa11ec045808927be0b144fe85b714de1dec3f883e525821ed29efd2530e124fa49ef84a313fa4b7438485fb08b6139407280df27d7422c2548e88a7d3021404582d11f62180488ec47b2121411e823911ca7cf0b449f0c08b010e15b29efd2530e1217ec9ef81f327c23ec29efd3e327bd4d3e043934ea7cb0484008823ea7c71c242fd93e1a26627ba9efd2530e1217ec7048fb10c02424423d93a31d12037c89984e4a7bb0ecc0ba53db85a209ec13e87b4a7af09ec16853d388e6116a929d13324a54f16463884aa4a748bc2fd870901c6139423a89ef14e1468e36980b094e31b4c36a80b1054527f638485fb240a1e143f889fd24ce038c0e284e508de494a4fec9fd05920b143c292050e1217ec8d18a71277f139406f8e6b1bce02449dac0a710564e9694380b2a72f022c04184e4a34727f4201840103e217ec902870905920b1c162878513261394538c47d08de11ec2a2873d0f59264e96e899314e2024404b8e391c3a374c2ff81a51c6d264e06f8eab1b663a4430085ff01563a94754882f093e230c75087ab1d5a11a41438009132640b6345842694e30124059883b107236140558e391c2e18042ff8e331c6e127c716803f255e11a43d58e3a93fb1e143f892050a2e4b7438485fb13de42644fe909108f6139404180cd01c6037c7d88e891c1207c404880a7105e20ac4289287016a02cc254908b08ae14dc0198f3f049e29c40934fd185a23f3e13a82a49f1f06ac1514abd88ca4aba538c2c50e1217ec4f79027009a08dc4fe909108f6139406680e301be3ec47448e0903e217fc0488039014e4254417849f255e421423484612136422c29b87ab205927f62fd85510c023ec493380e3038a1394237854693df0394272888981160b423b3c2df2705196e3c6813911124852257c7670fa50da6131803d0096052c91d436186d21d1c1b0432382a603a428e8124816f0c8c7d180e506463e8c22f865b1f9e11a42308fd91fa21c8405b84e5095e4e9425040b7957a196c7e784611fa211a47ec83231f4609f48c680411d82007c05b8fd308be18b42638615278a115422b8fd70a56497c8f88a0b13de17044fe465b808a0c8c7d18abd08be127c32d827d231a02347e880551f2e117c05b8fd3004e4e5c0298f23157a29c42b6877f0f4a1f2c3d58fb500aa014c1b6833706d2273a538c0511cc2014c26386151fae07ac25489708cb701141918fa3157a117c8d180570826023413a93b48a6b493c41343239bbe02dc7e98abd08be33ec67e93bf1f1e010c1918ec114e23f648d1846900ae3f3c20984310cb6127c9ec85350a561d5410693d71cc24f4c01a809903614f5e032809127324f5a9ecc56d098e11529ebc0b71fa601a428b8537128a3c8a9eac1010ea94f4e01493d181be12dc06353c981d2043a9e3c20d04650c8e9e393bf1f1e02dc7e98abd08be33ec67e93c91f9e11a42308fd91fa21e4c9e6811d06460c541908755036a14ac9e7c6210ad94f3613c802f236e0c8c9e5c65704654f269df8f8f016e3f4c55e845f19f633f49e48fbf0642047401884310cb2)))) (q (q (ReplayFast.packedGroup 6 0x55a6040808306860c2c1c45567927e247c337556588f6115422b8563105a1392ab1c47b096614bc22a55618efe1df422c555f809e104495e555d861a08ca18fc11d061e0c7c3aa555b89a6363aaacc413207e1154aabc7030d0155560a78670aaa714ccaa2555181d22114428810d024a0bcc19882f0aa9f11ec0b085330ad921de23c8876aa9b0ac4059554b86b646f2412c03b1049552620886690881551e0ea92b6aa8b05849a45543896212f43705541a73605dc030885f1062029aa9fc7050fe954f61d983cd109954ee1f291c6a40b17a490255398ee20f4c1b7912d23cd54de1e184aeaa6b074c9a455338a3a048a9cfc0a9273e4d92a98c0eb05f60432a97c033089e093a942c6030a0e07d4942855a8caf195c8df552d82c214cc09e552b809a1194334882110fa090aa94c087011610c4018811caa4f00cc017843101120472a92c085010610c40198232aa4700f40a6804b08d64d52a90c0eb02a6141ca8fc10f253e156aa8ec53b01fe04f2a8dc0fb2381546622d845d010a545e01680c6aa2b130422a5171810a45c2a89c02b0185544612c82070441543e13f82770cbd54362609232a767051c9d9550b83ea46ec087550988da1304968517981ca45e2a83c24f0056031aa82c03f08ce48eaa81c097016554067ef824e9a9b540469a84031a9954061ff84011a6536766ca86011b3953fe04c91f4a9fb03449bf54fb86fe531aa7bc05300aa4e4a47cc4eb11f12a36a7b8a8ca9f32dec1e58bac951b2a5c1e58a8ca9ef0f3c1e98a8496a70f3c1e98b529a23014c07d91f502fe04ea652cca51a22353417e8ca2a9eb1b641528d13054553ce64e81531a0553c61e3873b25cd53be17c8151021953b60a394eb81d20482a74c7430ea207240e1836aa9bf241447f40a5a9be029468d54e785fa4d92a72c157029e32baa71c34f04a1538606a93878126029a689c63b0c824e1a652cd13194a0bdc64f4d1385f20bec68954df84ca097c68654dd807e00f468a5279840e49e2a6cd4d9103d536e957881f105e4f0e42193c2a9b3210c08954d7807600fc65454d581ba0b42a69c31b298d52ee02b86d90c7a18fc2378459054a0a8c021827701ca527ca5d808ca95b11c4a5654d190a6048aa67c7212535326e656851d193501be075806ea99b053428d928382464a0c2ad54cb819e48eaa64c0d50126029c8dcd1b903e9531e31d8641292d53168b5888ca98712dc22b54c18c8e33faa5fc149024552f6027804b199552ee0af94b98e861d3c31e863f0a9615242598456a96f18ec3208279046552d66c185091b2d52ce67f85091a0552c631d863f086152be31d863d2536478ca4a54ad8c7a18fc2978458a95744ec1c942198eea0f44496823d043152a668d8cb505f6355aa53c4750861301e31d863d17fe301c3458c02a94b256c89d8394a947070c1b24d439aae100c6a154a19a22191c6a8549f82da0234a4ec27b293709dc15052818e861cec23e9280a93306540c891f4a92f09dc1194bc98faa2f0c5e454959a1235642018d46999f36246c9851d199d524e137824ea92318ec31e8089010e1ad2a47c7f92321523623e872129030394272547f878e1d963b287d2a7df062c0c38034a6271c142f790e6949b1da498949b187120cc49a6812480bb012c02e8e50934f29342ad496584220bc233dd153237d0d660b08537027d01761ac8763009a39e402e834f1d220d640278ea322b6391433d8ea520821d843cf8ea1237e26c4756467ba2b639140268e7900ba0d3c748835912ca142433d8ea092cb013473c89a705f639cc3b091be8cf70d6402790411d4501761ac804f1d4601748208ea080bb52347229481009e3a8c33d85371d4a14fc755851706b2013473c850912ca01744d393ef28fe190c8df8e730c8e0bec75687a11d214fbe02986011cd60574071808d232a09b474882fb1ce501762848009000a016c02e82f327de0442a46c35929131d8c8ad5483882610c2a40c04f08de3a8aa3fc00900b601742ad842914032314479467b86b2013473c804f1d46448c756947f1d4a2804044808b027e00bc079867b04a12806a3f8ea5009e3a8c0268e7922463ab45009483027d28061ac804f1d4600c401780f308b219ee722804f1d46013473c867b0e6e1d8c820876128ea3a8473985090c8e2802a3fc04f1d46013473c91231d5a0d640b0813f01e61d8c82087a30ec239147508e91237e26c673982fb0c8e26c21acc04d1cf2013c7518c99192e51fc0b0853708e20d6409f803127f619f422c435980a60d7c1ac834f0f5e19e480c547fa8fe39ac0268e79009e3a8ca40947b009a39e40278ea31932325ca448031005e03f4128948b01161162a44c15d009a39e40278ea31932325c09f813b291607141088e9d04a209bc1388e8907ee3a42a40c04d290239e2a3fc04f1d46326464b9489291651fc0278ea3009a51ec73c548b8a7a150c3aa5489809a39e4a44804f1d460d64108947b04a152261378271290f3a242018e90a90b218c421810ca8ff013473c804f1d465204891947f2907057c3da548186be0d3c3d8547f827e448c01787b528fb09c4128547b8cf219f43d6515b82b6456aa3cc2b1203d51de137827d0d0951d611991bf04f21a021d3c2ed05260e9a965c687259619faa39c42d0cc151c63c8879d0ea9449e0c685a5224d) (q (ReplayFast.packedGroup 6 0x4f340fa950510a6048ca9985170caa4182ad1c0230036059cacec47b01194f3608a905f007e04ac0798f370ce23e840a4804b00ce219443392af2a0a117c83181672ad904560958475022a55b28c4c4710119317e6c294e0917f4dc409184a30a2e115233ac7970f4646da338c12b02c603cc79b80230036462407195a320c6023482f814d08be11f4237906920c214742088675117e19c428181a920c919d609580f31e6e039c01788c91b32110c09283312b3919c6095802f0852190c3238ffb023208ca095c06701ce008c00d8ed90cea41a49e68c5f20c611acad7812b0ce2057407195a3011a417c23785092b524182338d5af01f606ba095d5af18be418c76c812b0a12417c338815d2b4504ae06695af0046006c095808d02ba19c6ad68fa0825711d482f80291db24f3462f90630cea41a423595af01f63dbc0959061082237fc06680d5019e19c47d08e7d1082070c06288c9094612ec21f851920cd04ae06695af2b7204acada55b9806256e47d080d11cfa56f623795bb896e1152adcd5af019a0574adac46f2ad90d4629f8350ab5f317c83193cd1db2039c0188f372b5e417c28493b10a2e146c28e906706a24182ad7cf3718be418c9e68ed901ce56d49d885072b5d56de91d88f30abd56d601885170a361474833906108da0c8aacec6630cd25672a02d23b10ce07d262fcc5f20c200a49e88ed923123e8462f9061006211c49e68023003639f40689405011a159c22a84a329c74e8c6ff540589ba501479b8dff01220344018847101ce538c25184550a2e56ce9cc94bea9c702d441d885122e2145c4a25405810211c4018853729c5317e9e6867520d23b6401d806708f6317c79b80fb02c23dbcab680cd01be2af473e886510764dc4a0284a92a9e419a62fd1891f42317cad6c0d51bfd317e76c867520d2119402793cd0076019c62f55aba0d650ae3cd878f27f5317e4088d9901ce0484198804f00ce19d48348465279a3b6401d923b108e039c08682f306de317c82754058bf646247d081f5279b3b640a3815302a23cdc8318799209d462623d942a8f3334d469b86778f2e462233ac6750f3241aa33aced92b5637fcad68ed901ce008c00d8031021e19dc06680d5019e3e8473e847d28560234831815d279a418425b867528094f369e68f36a80b00a4011801b006212dc22a80c50396501233bcdff2b5a3b6433b80e7021e211c4188d351a6e029c04980911ede39f407d810302023cdc3aa95b30f26418aad9c0e700ce209422f810f00624f3483084b70ceb19d422b55ad9db256b483195b18a12141c82f95af893e419233bc04b0cee3cdaad6c47f0f561e94a158f00ab57054c0a890630f56413a33bc02f0062013c026867720c2407c09b84730cf21162ad4c04f104919de027804d20c219dc80f55a19e6e34d469b9406a9c71154269856ca85705ac071956ca79b039c4208d992a6528065ac844280cf019c827826b20d2098c7fd825d203e095c69a8d37285603e49e68737140150ae033904f04ba407c12b802f2856093aa42d151024150ae033904f04c63fec1359069005e095ca15869d046550ae03382e52351280601791c7049e0baca1549b18aba4eec47747a19402156a033c0670f4e41aa33bc67904a1019e0338257005e41a412f94e28caf52140fa46558c02419c1a8c46f064712cc22a40678052008c00d802f006234d469b82eb0cee3fec12c8265203e41a41a880670cf2568480587a10ea9019e33b8ffb04b2407c1a8826520d20bac19886571e6e01ac033825701ce34d469b906107060dfc3d087ab236e418c76c851d13620c8c284884f20be361403180311a6a34dc23c84310caa1d540818f6f2b4f4e1c6ff55a588f210c233bc7810ced568623984588cef34dc69a82eb0cee1d540178257063a1d8411946778662040c33b8f6e8f2b1e54831559fa2a608ca3cac7a920d519de03386571e6e039c090884f1b0a017c6ff465784ae34d469b86770cae413c1a78353203e097c12c90692b3e3fea32bc6770f2a34d469b825d04c609ac80f8ffb20d20d7c32b467784ae5684827815f0cee0e22ad1c023003611d493f55a184ae00bc12e94e3a38e407a32bc65727f546263d193fa8f2b03cc33b80fd235119dead090690f2a095c69a8d370cee0d3c3c5901f2b3e09647fd46778f2a03fc69a8d370cee407c12c94e31ff519de0af95a120d21e5407980fd04ae34d469b86772b3e4622ad0c79501fe34d469b826504d63fec82794e38efa0c723cac257005e1e54834825f04d6407ca71904e8f2b34d469b87950ec64fea3cac0f301fa1cdc3ca8328ab3f03fc01793fb063a4f2aacec251203d566e04880a6ab3311ec2b655979bfe565606780a6ab2711dc2b655918c3e41aaabbc14f2aed563e3c285e92a7d56362b88ab6ab1705249518122ab1309fc04654eb828e4ef4a755587869e56161388388a69306ec9a455838382080aac0c4a3097639f4abfc091019e02d2abec6ab0e4955ee9fd813c91b31fec46c557988e21152abbc0e92a1555d625184b720c21044290843e869b03cc0ed813c86870d341a18754a31b09e48c6556f9b0a2304ab755738f0e1fc2ab8c7050fe555be212800f014d2af60278abcaadb006c011808caad70834178401980320084046431d863a0c343aa555383a6554a9e1cd852785) (ReplayFast.packedGroup 6 0x88633b83231e6e03cc76c806701ce088459a8e7d0092209259ac031022a022c09585172b751e5642588f70ac108860188115011604ac28b8f0708a904ae33b83231e6e03cc76c803b022a019c073812b20c21a3c3ca906904e609e413f8221203e3fec8279063009a0bec59a8111108e212c91d88f70ab617ec835871d272e3c1e6ff84b7019e39f259ac79520d2088483183231e6e03ccad88ed88f3336149c347958f2a418c1918f3701e63b64ad8879520c604ac830868f0cee0c8c79b80f31db2039c4d847958d1204ac83083231e6e03cc76c8115011600c469a8d370f3214dc827845508b2558438193fb0d0241043b0876304da417c7fd864705f62cd2347c3231e6e0454043808b00621a3c834846b20c614dc9ec468f86463cdc33b80f31db2045403380e704e609e413f901f1ff6413c17d822120c656c4088884710e24d92110c3232b4104ae1918f3701fa03fc69a8d370256118c23293b882570c8c79b80f31db20454095901f04e2413c1368ffb05f619dc07d8f6f0116019c01895311082211c46488710d1e419c3ca843f002a104478382208f2b04540418029094612a473e879501891a3e1918f3701e63b6401d8067009e19dc08a812b203e09b47fd8271209e03ec7b79531108e48ecad68fa1038e1a3a095c115010600a40958e7d0f2a030a783d05f0c8610c23cac3231e6e077409a81c320ce1e547d0867706463cdc0798ed901f63dbc08a808701163c1c2b690632b6218042ad929f2aa93c1e313906a8f2b0c8c79b80fb01e606ca095c3231e6e03ec7b7809702563c1c0688fa1038e0714833905d09520ac43ca80bb002a20fa783c3231e6e03ec7b78097009e19dc0798ed90076019c957883b26e25534254905d03be419a095cf070952419c1918f3701f63dbc027867701e63b6401d80670d1e3e8406892af105e04aa347c115010e020c3474f0786463cdc027867701e63b6401d8115010e020c03380e70f2a005421f88cb1192210c40880d11f42043cad890630c5e080a3cac3231e6e03cc76c81150f2a1114334906904f209fc7fd904f05f619dc1918f3701e63b6403380e7278204323cac3231e6e013c33b80f31db200ec03388c9117e204233bc3231e6e03cc76c8d351a6e054c0a890630cee413a191cd351a6e0c8c0a3814b029a3b64827867520c5195641d950286470c8c83186550f1e41aa32ac795209e04541919063023e019c0738d351a6e195413982790f3e3c1c7fd91b71db20bec9dfc379277e227a32ac031022a022c32a851729c60c8c831808727b1538e3ca86550a2e045404580870646418c830852120ce538c32a852120ce1e5428b81150116021c19190630f3615b430c8f00a9c71ebc30b856c8f2b0c8c3ca53e388aa555c22c53d582064f529e6c0912b290c8e32a851b20ce14748308031022a022c28b8322917f033c6ff4655917e418c0a686551f42045404180e700524f3476c80f503523dbc8328dff0126048c9cd884f10a615c46c2883d20ce5604aca8e7d039603129e6c8bf20c6053407395b1021e21046cc88bf20c605340738122917f22fc827814b0caa3e84317811f022a021c041808b01ce00a4011801b005e00c4101817d0ada3dbc8058123109e361442193cd0396419c6ff8093273615c483281a91db20414a9887471ff6153c13684b72ac94f367b78e7d012e565a45fc6551f4218bc08f81150106039c69a8d37117e41748c081bf0392073473e93cd0246051c33a8ed8a79b00a4017801b004618bc08a808b010e020c2b6900b1ede025c833827101ce00c4427885310b620f40bb857120ca06a40828dff0e8e033c2a780b50946559245fc11504e2407c13b8ffb040e09fc834808b00ce00c419e88bf10aa21f412193e32806198c83094c31cf922fe07381288ce3005410f46558caa3dbc07a8ed90292012c08a808301ce00a4a5f884f10a636646c2884310c2043c45f93cd20be19c48338dff01aa029c0488e7d03ae03129e6c03b022a019c284850b20c6419431093970d6637fc83480d508d248ea45fcd9910c2214c46684a3117e39f406894e2a773418c3c99068917f052425d84b720ce4184338905f08c222fa338c49f1bfe419406a85ff03e919560a480e7297e214c46686551cfa19c403293cd094612ec25b88bf20ce418482f843f093e003c9dc9064a79b04540418029018d4dfe103823e917f12ecaba90668ce3039ca5f884f1b0a569a32ac0d101ce52fc4278d850257025c0538dfe822b039c09580f501e63dbc79b86711f42045473e80d1012e22fc83195a31bfe195483095b30a2e1484833861522e119563388fa1025603d47b788bf20c6059c32a81151cfa03cc79b80e70046006c018956320ce4dfc28b84552ab615b29bfc09701a205249bf939b0b66562a45fc6550ce23e8408a8e7d01a204ac0798f37029203d47b7804b00ce039c01893cd20c256a4832849f20be00fc23395051022214c94388beab5303440a480e70062180c0fa958b10c2145c943845509464dc29e6c6711f42045473e80d1025603cc79b81490096019c073953308c6214c91d80391bfd19563388fa1022a39f4068812b01e63cdc0a4804b00ce039c237847b08ea4184831905f2a665414429411581be37fc09595a320c6045482f80f31e6e19c47d081490096019c073803101aa))) (q (ReplayFast.packedGroup 6 0x6540c8922cabff0b8caff567f8e021e0c340567d81ea0472b3dca832bc229dab3cc3c103fe046cb2e56778daa0a94453822b22fd57fe14695feac5758ac0cc567580860a9ab39c5cd28d559c626b8430acdf2a541e68a76acdb00c40cc5327a7aa06623b4c769264d3f5620083f31fa959ae11282a4ac9b1ff4b26566986360a9ab33c0fb022959965c282c515b1598e5669661858a29dab2fc2e7267d59762d481b8acb714247d252e5876e4b92b2cc4830af1595e375870ea8cf519c8fe83aca2871da48a15021847a4082b2ac7450b2959465648a8b047a29dab26c62710065934b285653920a1c3ab28c3bb10060a3c1d682e105de594408e8163036959460d981fb159d593e3bf85489f6b427482884011f6959360c08aceac9711dc21856498dda1c32b23c69d2c8b1df43405143a2a6450c32f564382ce0472b20c05708a200d2b1fc271049d58f63698594ac771a2c627563991ca24d2b1bc161027958d6029805103d558ce20d84faac6347042a7562fa0c60fd47d4562d95160f4453b562b805a13eab14c3f91d75589e0cb85cf2c4b519c8fe83aea28708a48a15623a49e19bab10c2e707be0ebaa31c3d328c54b0e25384ef0b7e4b0c4ad561f903a24d2b0ec28505b608f4b0dc33f0566221c44d5619846a0acaa13c737284d4b8e14692e2ac2f057c09e56158de60b14490561381e604f2b08c1fb0369583e2468590a3ff1d4c17291ff0b2958362d0960bac0a4fbcb04c58f0b2213e4b03c4990069581627b84970b19580e24684a0ac0300cc20c95e4abff089410a55fd87de0fa4afdc1812bf30b8493855f7854e06e4115811b22ff13748bf4921847a2484af955f58ac613c44a3523d858a48f2a21c5a125e54a5e278944289c3138494b55f38d1624b2af8c2e724e1559e31c9566aaa3051caa8540b8d62502a8b1c5eb22c54c763e3931c81431b6c0505591829e5642a04c47b28111e8623387a0a50b055c94249b182a626c2aafc4612abd4efe0a593bea73f09649cf552b84be54aa18fc165063d542e0a7950aa7b311bc9ec487f88ca21fa9ffc63d27fd40463e39010a033015c80c48158dee20528eac77123a957661d995d8a8e70f04a39558b81de562aab7c0d52add57be2ff9576abdb05240fa52538292494aa1ac6f528694e463609390abcb1c04af254638dd2518aad3c46b2b4d49fe029927eaa630544a98554988d25522aacc46d2ab154ce0a69532a9cf0964a73550781ba541aa00c14f021d4e8e06793a294db118c53653ed84be4fb29d6c263280111e623c93acab9f1e0cae755c982c25722adfc4bb2b7d56be23995aeab5309e4ad444af878a12ba9e5c279279557ae2478f06aabb09dcaae434d82b60d32aa7c6152a9d4d9612c9364aa1b075ca8655e982ca387a3b3c37f0ecd254e37889529253057c49449498eda25224a2c1471289250e3b689428fbb1e143ee491d8f7e2472af3c80329c50176024805ca90711b4a41531387ca4c4aa25c4772961222e3c1888aa5eb1da497a52d188da4b4220bc46f082d457e104915ea29711b48a551d587b2512c8ea55e58f064b2a050d3d501420662af0c3b3058a5762ab1c2e52ac551fe8fd9263030a0eb23fcc7f917ea1b8c5f88bf7269716b4a3f47f98ff22e549a58bf6aa3f054ca8f52698c76123471884a10dc2061c0c5842d24d157661e694312a791fe6af095e3165657645fc87f917ed578e5fb95372bc316b45fb47f9878e1fe43e855d985ae0eccaec55df878e1f428c8c77b232157760fc81f7011951ce3b48231054a51cc148828d006a0b9408c832cabb712342d28590a6670f0c99955d9879e1adc35f83932ba622ac3b6888717e620b411a8af505660af45fb88010ccd4d2e400934aabaf17042bb55d5a2ca1f7aae9c6b70d7e4e3aae8c78b0d0d573e2f6888aab9b123459a55cb8d56293293ac27b24e9572629c813eab8f4fcc8e355c5927e225c19f55c38cbe10c2ae0c7890d0956fe0ee9220ab77022c04491c7005e04faadcc04b029a4abaadac25f0c8e087e103821eab6717ac2a355b18efa19faad7c67908ad56b606f84bb03ae48caad5c5630a8d56a632c8232a6df03ac0a9936eab4f05642b055a3807e230c95780090849568606e92b6ab2f1b5436f84c2a81302042b39408ab2b36149e655918a16542aac0c2ad2a0544a60b580e3225155d63bf854eaacb037c063517984fa45e204fc0a1013e1b82495c92b049d558e1718034a3371bfc8cd5561a98a0c1293fc15d24fd1e863d08424a3231fec8c844af8b5a12baaadd271233e53ae0c4818523e9538e3af92cca90b1cf43a287b09247151c3bf89230a894f2631f863d0e9e1d0c2a293c188de115a395d37101de5212394d2871b3202d40058120856f1bb415b46cd8e561ca436653b992c64892326c6e30c994a7e06d9232a2ef13c42ef858ca0c31cfc1b24f078522028a4a5c285129534d637d867e966b17848bb468f82ee19de42c8840864703a4a754221828e4f22095d1732a3a1d5208ac15f069604ea033cd351a6e0c8c79b80672b56418a033c3231e6e03cc76c81152b62019a08ac4630d1e4182033c12b0cee0c8c79b80f31db20454043808300ce039c1109061009e146483388252b5a3e840e3820306463cdc095822120c214648338677009e03cc76c80e700ce2094ad695911f41) (q (ReplayFast.packedGroup 6 0x5b861f387f0953712a454d5177adc21b4c2d39176ae9b59d43e285a52e995e0e48686048e171b9c385543d812e4e6a3ffc7ff28795e060a3935caeff060c0f256218c6e18e46159621185950f62e9943ca6bb03a49ae577d850a0e4abbdc1832e955de6145939aaecb1e24bb25777987a16d4617430387660c0abbac28d238d4ce689d920126715dce2dd8608a63f1bfc98f5283829a4a0a99cd3390af15dc636984a0a4bb0b6c3df85990b6a13ac92e576f8b764722bb6c17103692eb6bb085c117595dae1e08a82aed311ac95751e7a3ce482c37a8bdeaecf49544b188ad240613bc2df87df0d8615e2bb2c4530a9d5d8e2dd8604aec31bd42e087deaebf1bd42e187deaeb31bdcbac575d8da61c92badc2970dc15d6637a8af0aeaf0c6c0dc46a381ea590a341c6fb0d05112e35187890df6112c33f5755a2b607924a5c6f712955d4e21984aaaea305fc0da5641a01647ecb208034ae9f056c09f5713ae265b82ba3c0232e8d59562f184932caa5b9aba6d72f24d15d2e2d281b4ae93128423a84e4ae8f01cc08e574584f646b2ba1c44d08395d0611e88a911320cfab11d62311d55cfe0c1970eae7b057c09f525da4ba4c6c4ae86c125152cd624685a316694c6e3de87d712ba4c6c4ad56b18f165ac29c7c3db0dee0a149c7573ba2ca15d28e5d28b11fa15ca288c511239615cab4cc4832d315ce63c387ef0fe21c142f95737a282067c89f57358b4a5182b99c7532d02125c2ca5641ac8210b420e5607ac0a581c2c65731831612642ca572f8daa0a8ab96c6ef0cdd5cae2df8aaeae530f6ca1f5727891a45dab92c5a52c055c8e3718930aa0f09bca83572185ce5c7e0c69270ae3b1e3427881390bc21522ac0c0d32b015a061749680ae3703440fa5719a2ee1b4cb7057178dbe125c24c88a700695c562d39536add35ba4b70839f2e271b4cb8457118f0a1d52b87c4930bca1642b86c5e102f50c461888754ad2f0f94b4b570b8b1a06942ca570989e2177c2ca57078086010419657058bc654faa28c78528a1584e0ad9612ae07114c3c4870325955c061ea943eadff06740f556fbadf62eaa883cf0f222e142488354178b5a1f4c39f9416ad6b5ad493856ef8b82474a98dd28b24024c6a364c7bb0d911cc63df913b0e614ba62df92e90c9150fe37b91e6a7231e2c8024bada2ca4732364c6c90e6a4a2c92a895d287d1b263649390857702b415d4ae1adde2eb41ea8ae0adfb07ac0f38099018d5bee1d98b42953f2b0c55b85c1153d5be686c90cd0a123be2b7bc4730a8d5bd639e854eade715242a384f308ad5bc67f690b708064252b77c3cf079a2c32b76c48d0b4a45dab75c5e721cd5ba63c285df0fe122260428888adcf178c89256e58bda1fc2b71c4d908615b862ef9174adbf1e1c1f288368e631cc449f56dd8bce5b6e0c195daadb3011425056d787820b84147955b054a0894a3f50e787ca439ab6ac3e50bda439ab69c1e30fd207928f8c0e9028e47c291ad23502455b462f7953ead9f05ac10156c38b325b0ab66c2df02360df419456cb8e0219fab24c2c52c915b262f687f4ad8f01140218660ad8b07bc0d756c38b66474ab60c3e5027217b40f556bf80e200d2b5ec16502395aee0c683b903695ae609b84f502095ade3c68d64ac431a6c52641938e860b9c1ef9621032625040c791f4ad6b06041f7530983024c22b38d671094147fe8ff96b38dae1d52b13c3df2c4d47fe17191feac2316a41e09610ad631c0c33f524587824912b57d5630ea95ab60ab94c8a3c313a48f047318d921cc41c956ab89261642b54c3cd14f15a9e9c28407042e0af415056a5823e08d41b550558d124152b26c7810ec60dfc3d9505586da1eca5bad64d20a9109e3238426960f2dd41e88b06a83b1cf4a0e526f85c249baadbc4672b6d5a8e34587750cd55a86482969f858a1bb4387569d8e7e1d1c3d9569b8b7a474ab4cc6f912615a5e0c19248860b0dbc182468780aa015c34356958dbe0a82b47c23f10f721ec429568d8116093ab45c84f10b605d2b44c18d2bf15936b449072a8870eeca2155f78412093a944c0b524274a240fa51f1a6be04828ddc0eb0219195e075814f0cad24268dd81f48a2b00ec01f851490d320143fe880314ce298c4348c310b52580c30d84dd09ae47c4b05960508621cf414682270542197c13e82d090d357dc275964d0ffa5a2c401921316a21d74b4a8a6114ca17ec2638be72d1a120c37583b305ae0f34af0953d06ea0dbc1bb88ab22d6221c3228905116a4d9c20580d103ea219443492af0e1e1c4435d869108ca24242de84aaabef1ff4b479694a4271ff4b4a88032bee16a45338a632c9a5a2ca398c490c6e1b8c58d92131862580c30d84d72c0a10c2909c4c717ce120c375881d8f7e0a1440e9212abef16a45338a63057a0f0431995f6a3c318e48f0569590063142470c03100661082449c8e111255a4e16286ed2a7a594c455532d8ec64cb2b48c791063d5a3e162968d90062c6ab45c80317715a261fc8faa872f0f341428396ad0f54f458d5685abb22c6ab41c4f10ea95a0617580348d0b1e2c34256778dd61c2a48ac9150e1551ae2e7818328d547863b9928a8cdb0acc8f0866ca60f221c48282b30e1a08d49835673acf259daa18c285058a50c41c9522d8b5258420cac689149906462ed967323e2) (ReplayFast.packedGroup 6 0x168caf389dc8b4717ec307807100ae014403b85a313da46444e1d7e509c9168e2fd807300ee15b44f5860f1386276c2d194609387183c4f589d70b6a1dfcbea87530b5a183c02a8053223e41247af87a921660d9c19b89c293af165ca3089db0b32275aa30c4f128c155d602b805309e255d2bf3c78509e25f5299cc49326715f96382848909855f8603b80730ad9183ebf089d50c1e01cc03b856d0bd625babf0c4a30c1e01c403b84e513d620048ab89ea8c1f185c30797e0afc71c043c18686afc3577c4f55609ac0a45b4b0457df8d4256c28c6c04323195f7623883590a6e00c422a57db84e2471abecc77107a60ae2bebc5a12e1d5f5602980570a9d5cfe11891e2ae131694b9f480d8ec22032b23d6470d3a457c9d7480d8d3a203298ac18322714a2628c851d1ec947960489288a31305349cd492588020fec864491f81e64c5244ec0572311206e37c82db07961ddc11e97c9123e249489d881b113a22048f291dcadb31b7cb6c5451ae121b4ca2857d382be54d2be8c8f10ac15f3e16a875d06de5712176c6f305d95d9e3b79766af9b0d8c0e88366a6731c1426146c58b7e13bcbb393390732256c36287de9293482c8fb8948af9711bc22c57c98ee6476ab57c7630f8a1b5c24c96ae865b06a419656b38f8a5acc2ca51ff8ec61f1427885df0f0a47fcb8457c789d21dbc36457c58eda1f7abe1c7450b121fb2ba0c7752e815f0689e975ea5b713ac96d42bb8576130abdfc4950182130ab91c6372e455ef61e69078af1b54f4bc69648af77497c127472da406258448192552f410bb61eb8881047a208c159429385da0a4c1d74577885a12822bac5770aea1b0c39687dea3b71bc48ed55d78906575ab41c7c52d0522be399872d07b622bc8b457b98ec6010c020832aa5a706049374bcf97862f3a406c7830e024b4c340405b908a203402d810caf6f013493c57b587820a9abd9c7330af15ec684286471ffd5ebe13782d0a53f06f494f57ad8ba621a43f657a988665b2abd3c3d514ed50e611a9438a5b3489c96c57a5ad8645949c64df587b637d256ec6f50dee2b726fac2851be95e861e7872eaf230f6c912472fa44a1f6c362872ead4b5a942935699850a5a62bc2c18325d55d8e0e881aea6bf03a40a3935eae6b17048e4569b90e22282b18c73d0e6e58c42a25623ac46149a92ec77124b95a2e3749224ace705c42bc470b8d161c2aaeac44f259556262498594aafb59ccb6b544f889a153aa1cc2bd23b9173639e87370b9a5e14a1c538d8dea17043eb46498b7e57543244b9d89062e72993c3e30bb61fc292bc5db15c548de37586ed15e5488e3b086fd0ef62ed2549c5a5228109161228a92a24b11c422c458d8926178c2c650bd8efe1eca5dac6ab2afa3a7c32e92570f5d2ece04f9326976303ec5d3c09903312e8e23e9588848b2ecc12295e7174d2e7637a92c2972f20043af9222890f1dec3fb912485b317bc8994245a17a489c2438bb1048a2e748958b8d176a2ecc1228b9d0ebe1fdca2787cb13262e8c2cb8b970bde0b625c6c5b90ede48da243d0bd2256489c5d98245173a2e5c3af88010f96488c2cb8ba32d3624ec5c686c3094e2ed4242c5ef23210b66b4d8b8c81e303c416c8485090e5e4285ecbb3172e4e342cc8ba303060f1c85e538d848a2e745cb855312164e345d185b10c094e361228b9d2dba2ed42dc8604a59b107cb924b5583064e32571c3e52ae527862ed9190848b2ecc3af89e1048a4b345d349e1848a200c5d342459766091459a8ba2848b2b8c2a88b97048a2ecc3bf89e1176a5b0c2cc922712165d8a571cb97048a2ecc3bf89e1176a16ec5aa84f117465b0c901896123920f545714b55972e09145d9877f13c22ed42dd97a52d162d545d1568b966a2eca5aac4832d8623fc901864512c21f5c3b88b5502725d4c2a549e18bda2782a47c4f10bc25cd24f0d48f2f4d09165c68245088e2e8a4efc2d50eba24fa122cb97048a2e342f589e113be2e9c2cc8b550faa0f4c2da8bb307d216b487b49e1898e2e324efcbb523225e9a223c183227d09165c69313176a09142638ba7079204e419885eb2f4a145cbd49141174616d4912895b24022e5c2cc84eb26523d7c2b980ef090e5a2c0944245827217ac4ef89e1048a196c90a844d05d60ba4bd0424582721e342f589df13c2111c138824510261d4c175854f089a5e8601a80c102fe07b2223c9e113be04e42f5824f05d2111c2a397ad0aca5e82bd6c78d02720ba41b2816d0bd6277c4f081eb017e159404657a98b5a2eca223c78d02720d944f089df0bd6111cbd081eb017e2f62bd0c78d02720d940b497a0a88b1dc4a2257a7af4e5ea45d357ab88fa4a6abd4d5e717655e9e2f68bb317621fdc4c957a5af4a2ec43768ae2af4b2b8c37b8bb52f4717b48c857a183f20232bbac26f2ee95e7e3bd87f4a4f3096493c53e590a221e49f2579d812202cabcdc14102761dfc9fd57998f4614b43aa5797a1223b9c2849084af2b0fec8545793823a06babc8c80f10be05d2b5ac0ed09fe542a99fd6b5267d5e3e27785bd23995e3648288aaaf1703a44125417878e505a213c469084d464e3e29192aebf1dbcbaf572d8eda5cb2b72c7852dc9064e36c8192aabb0834aae5789adfa03740f5574185b65d0444057878ba645d2bc2c5a10da61632b65c7832d95))))) (q (q (q (ReplayFast.packedGroup 6 0x191c68b4a4995f608643ca86cf0e4a0a74072827b03261d0c960863b1de605b45c08a4895f708643a1873b15f62da43d64c478c8e34642848c9e96d31e543919814962731ac638850918a92bee3d4816d114e1e5410c81930e861b3c31e86410c7e1cec39287cd258209ec07282512ada006401b8035113a295c505cd2f0cd23632453c2191b461ea410c8d81032618f43208d95141609444538d2d01122c4c4f68afa9627282c0c988a701120e2458982191b2a36046b9831b188d282e36c949c914f08646c08d9508ce00fc3ca81930c7a19041288d2d009a2c4c5b488a719ce0e244f682f3062e32d468d81530a1249e450580cd0119339e10c8ce6914f18f40c9864104a208646968b69114e339e0b28c47996a14246044b69832618f44e948a78db2229c04682cf30292bee65a850916d22bea589c2191b4620043ca49d393a6295c11e89a08f2b2c4ca7894c705e60c6c10c8c471b0232d46d188070f5217ec6ca846702a614243ca8112988f53c4623863b0c7a58ea623d4f118a1301e072959c962735cc5898219188e1f240d281ad100e1ea42fd8c071b023654673806f1969311e58994f1100e1b5c31d863f2ce1310ea598c9c9703368c6c186471a392c4e623863d0326190413d8251043218ec6d18d831a3a34bc3238c43170208f4589512f99da341a623c2190c76368c6c18d1d1a8e191c62382c51625086631d863d04325eaa6b9c6d9054933660378cd896db1b643a892a496d3300c11e8b688433136c10c4b0d8c7618f423e94ce93a307248c0499f83261b643a886410c7e267c56d89a107962ba48f783ae8433274410c89a115f62c344cf8d730f4e1eac0c983ef225e608458049d19ae61e9c3d5819316f6274c4e88b6907de44bcc108b6c843335cc3d387ab0c7a064c320827f04a21a241f483ef043234bc11e8a5714aa300c8978c1d3043154c6cb512f8f5618ec31e847d29724a6c0af81df0c1e13549e4421983261b6431e92d3043135cec1098230f4e064c36c912f13fa35cac11d8210f4e064c36c8adb225e2ba41e58d72b04318fc31d95a50f4e1eac31e81930c8209fc12886890e861cec1c480891b52059410c94b91a5e608cc10898715f5608e3d587a70c7e18ecad28193130e2da2c10c63d047a300c60e83d10aa635b210ccb4518762c3410c8b7a832753c40c9581f8802357ab5fcd85265552d61d98bb8930f52d465c4193930e064ca7d837f06da1b6415082bd17722c6caec8b509a9b1c8c01b8d4cabe30e0c3d3940aaab7190431f80792d7d353e18b82a299b7336466d840319ad261e4c3863d0c82353ca498d4f272653dc3a186cf0dae1b643a88363038a57c41f688a72ab557c69c981c5033a57c41f6581d8db20a7a6a7cd4f2ff1606e139824ead0b038ca054d4f9a9e350c4c3862f2d09350e3a1873b0f661c743d849879a9e261cc0e87430e76606c3d787231a856076683981b8e421c74a4a5685808611eca7b87430ea2038c0b5808d04da5a141b1581987820ca2c0bcd210cd2354ac0ac6d9054549de021827524ed604631e863f0a6e1162c00cd0d0c8e34a2a80c63d0c82524aa60c4752961528e3918036a54b53ac1d64d4da50203945ec49878d12353c3a186cf0e76299c5318d4d0e4a261c3d7928101ca4a929c9c63d0c82524c9c94d4d9a9e1a24402950116a2299c53183c11a9933b6a608cec9a9b59341bf873b0e861d4431e864106520c9c0b394a304ea3534167824f01e602341b18565069a6004b0954a38ea21cec1948cf729465084c04c19b1fe95a16c098366aa0318ec1798d4f100a1cec34487430ea21904b4287b32a0208cc8df808b010e0d9c2b68139159d5406c088a6314ce353c0c987430db21d441509809059a0d9c1f695010266076c7fa581185e6353c3a187510c760d8c8df98098db20a84166906cad0b5a140c9ca6303262b3ab42c2f3298e0db436c8bb905420af4b42563bac763122c01c6d70941463613c918d295f11fc9fb50ab8c8218fc8554d4f8c7618f46a797ab1a9e600c3a1873b301252bc3d698079006601aa57c7a9295e368ac04c3810e861d443a4863b0c7a1cec6218bff10d2368c77985690ac640646c6866920da34bac01d80f1a9e18ec31e97ab1a9e368c779863b295e53c462454afa9f63474323944b1b05353e3a187510e76600ca48980b30121ec46a7847f06c60d9cc0894af3027071410158118e861cec3d8847f0c5e52bac07d4f1100d60363a1874f0ea21d2439d81c5037e404ac04d4f13011602e31d863d010a020c35a5809900e601e4348c08b00b0de4b4d9364a1574fbc85554a382d6036c3a1875104060724a5158038e861ceca7887af0f6618b4403580183a23fd2bffc7af0f66158c40355018e861d4431e8641049e0d8cbe683ec9a9b1b6431e86412a0133de6a68cf719ea0ff467857fd8d9e1b5c3a8955aaa0354049c957fb80165002bfcc6d9054153fe07d94fe9a9f1d0c31d863d0e7609cc3d88d3988fe1ad2603c869180d33ee6a78d39080633eabfbc869100d5fd638184532ba15fce23d84e4ae0f1b5439253258ec65c1c99257f18ba61fc2523c47b148d5cb692191f72e595fbe1ea82c520f15fb684a90f907f63fb2bf5c181229d5fa634e93aea29f0f7c173828f075d27b618c838893af5a048a7460f8d621acc04645a393d6) (q (ReplayFast.packedGroup 6 0x3fd452383851aa20554a644219835233fa00dc219020e1d4439d98190432354400d8cff1876209466f80eb043235440a88849021a211c43881070652345431e864129264d94694401b843235440a8863d0c82227c00d94931a51227e4128cdf01d608646a881511092043442388311a7a36546354849904a337c10c8d510c620544083803b0e861d3c3a887490c7618f4320863f0e760bec68a8043065208cca5b8969237e34f40458d811a5231ac06b804d270e20bc9578abd198235e4a619012904b086408387510e762094195884929e920964128cff0432041c36c8329033a0a8a424cd27104b32c410c8d5102a200ec31e864107fe100c6af8d3d053a524c68a8c6b1a520bec10388492f6d18c631d863d04ae09ac1338d811a7a1c8423e86b48433360c4128d3d1b2233fc06c814f1a9a086401d87a71b0209a43188cc9198248ec47987a91af6227c6be85070c06158244fcd3d034a607a318cd9119fe053c6a68631108603a4110810d05e6531c68a82fd1abe06946be8507113d40e61348abc9b23353436b8b0d833e1282412cc6b0c6236146c888252b36322a412cd91104a35343188b0d19fe053c9e14b0d961a1d0c39d8169037a496c31786330f59364641280e51a9a18c442187430e9e018406a80cf021a33fc64580e701d205a40de95ad0132332492d80c5027a18bc25b8544904b353417994c71a2a0bf46af882501aa349e0ce8cfe904b18c46c280a70016364417994c71a2a0bf46af8b0d1b0209946a682191af627b40a988250a0e349a6a6cd4d0c62361466f8c6b01d6210c81c810c9a9b18c46c28cdf18d636546a68d3ca07301849c34d9581ae4e1a6a6cd9519fe0bcc071816919be31ac3188d8504f60e249c380cf19160144a788d4d05a1365666f8c6b18be18c210cc04d0432339c6944d918f52360a64fc0eb193d349e0d28d7c9a3709c4836486ba476214ca76471f866253b2318c84f0e3e18c4673471f90d63324074871f109e11ec2378d1b1af5348e9f68669002a110a38fc86b1992213c07487430ea21d2431e873b0e3e35eca5c90191a3754cc6bc471f90d63324427816d128a145c38f8d7f1a3318542b64cef8a2e251261ac0cf2f3921ae6c18d2910d634f412d815f009a00ec3d38d81198230d440f80cd01b2034c67f8c8b0c6633460e18202986b054c44fc7a91af521ae6c1827b1a52013401d87a719de36043d4825f1af6054c40f80cd047d1c7e28b863d0c7e146c2908d7b224a35e2318c34f066253b46644219809a012c694834f1991006e10c863106620cdc1998cd1199235ac00d80230e3e5ff41f3471f838a070c6b58afb191518c63188d15040e097461a83792d360872318c2751b06038411fc72305a108666c1889f047e05140aa8159029633fc6bd8cc90c62014c07982190386496a11fc86b1a321c7c12e804d18d600e440f88111b0a21d411f800d014d346644f80410dae1b641988337066633246b5805301e6247c8fa81db03a2028a38fc25d0c7618f422f8d8319de332419b871f19de3324034806508be36044f6846501ca1c8c3168d7909ca128c25b8c8b01724f9441d489f86da0ca444f8337199232a468a82fb02a2535c026886b1b0649e4677c63b0c7a117c660871f1b01330622f89ed08ca60446bc43298ea21cec14e83291a25227e654815104ba345410382fb047e21d444f8378995f03a481c4c3585e6344c68a82fb198121ae12e8caf1a2a081c658886b19fe21d461a823f19920dbc66880f301f632a466f9531108e21c49b24cd186620cdc1998cc91ad605740e2813a90d732c467f886b195e34541039365275a330617b8ca9034e357a658c0d518d532be6578d3d01ae31aa657c36d0ea21cec14e8d131abe31ac19483ff07e2033c67f8d831ad6322c0b186330392496a38fc27d0e3e1ad264fc14f0219311e67382511aa230ee2018d3c986b097419b823e980705fc8fa4ad387a62b4a57dc63d0c820ac412a8d28933f45249054219808260220c9c19304320f4410c83c9133e29e20c9c19315f52ffe1dd83e88433064c10c8afba9e22e1a128c63d0c8209bc1284a55ab4620ba525c0410c8218fc04c80f50069274e6608cd10cd2332a10cd4f11636064c31e864104aa08641f48d27047a53c462742198ea249c431e86410326095410c89d31a42349c1f7839f037e348c1ff8cee93a7064c31e89d3047a2954a754a498eea1bcc1eb961c9417175448f48a78112022c1c4432d8ea21cec1e2832d2a6d1e566808cef0cd2341a34bca0b1b45086610c94b108ea086657d8219062e531a10ccafb0f2a08640c986cf0c761a5c453892704f61c944008c48914f29243d48a49032618ec34b8a4b19ce086405294dd15f6229c3ca870917fe21a461a89ed180630ec657850b1b221f246244c3b8a12140c2ac8cb10d3207cc0d58c9c980727b46548d7b0a0e054c6be869903e606ac67f49ed88d211ac6bd4697949218f4453819319ce600457d8d19124e327c5b4866908ca1e5438487430e9e1ea46018869188e30ec6bd8553183a1a5c2a582f302be0e22493c16513d91a5e31e819319ce600410c80a518061ea434b8c47124e345443693649a33229c0c98ce73002327c5b486690c7a08643ca86cf04f61c944008c4e99cf18f4320947c993f1e5431e863f08de132422b4b699af2) (ReplayFast.packedGroup 6 0x147e9528017195254043ca8d071a02014465e847b019a006c20f87430e9e18ec31e8d050a9e148460a8a1119da49d413a832902ce291a1a6c0170036107c36b84a10c52189c6844059802e316c5008c6f00b218bc1a64059940231bc02c94ad069b349c424405980b22804637805718ae005c62d801b0e861d3c31e86410c7e212428b8549069a11c462a8457128a2154439851f18a6034c6318ca918ea2c34c06949300863184ada8c5c961b006c20f86d7161a07b228fc057002e316c3a186cf0db21d44320863f039206f46bc80c118d20ebc3fa80350a3e064a02cc01718b6006c20f8059140231bc424801b083e28046378bc918e652b45898c5518ae145c074806127612f265008c6f18ae005c62d8065019a1d0c3a785af17925b3c2a44bc998aa03a400d841f0e861d443a4863d0e7640642388b1318e22f0628d89b09403315c00d87430e9e10cc208834d18aa03a450085af0a42153c5e08bc9188e319c62984a91a65319e290801b0822033491984a31a65311e5e485210b5e006c20887430e9e1d4439d96b31a662abc2d98aac979314842d7801b082210cc00b8c5b0e861b3c3a787510e7634cc69e8c53039206f43fa96b31792064a5e0c52118aa006c00b8c5b083e18bc58993b2940331cc00b8c5b1402314c0e5834d00c2033430e96cf18ae3154074801b083e2c4c9f84a01869a006c62b841f0dae2804250801718b6034c6318c5500c206ac633935d05e60bf46898c5c940331cc00b8c5b0c3a145c28e8c7102d656621a6c017069a316a44fc01b083e600a1a6c01b083e016636b8c46802f019400d80d501a235fc6298ca92a0231d463092a518de1044334801718ae227c62c80ef00b20d342218b59297d0d369528c6f0a2e148428e8c7318e2185461d405981aa005c62b806501a2314c6bf950118c232a463a92a518de19a402c801b0822014406687510c7a1cec62a834d0a3a31c423d927506523194195939318ba0bec19b8b1c913f006c9528c6f0822227cad68c5518e614841a6ca011289005e06a8d7f195231d40688c532a0231849528c6f0cd2016402894ff002d016600d863b0c7a010c5e08a3e802f03546bf80d118a654046308ca918ea4a94637866900a2006c3a1874f0db21d4431d863d18b2005c020815b00b2319c1d68245071a31a40ed834d2b7e15145238275158a2f063238c5c80b303546bf80d118a654046308ca918ea4a946378669003618ec31e829d18ba191c02c81db158901663a186cf0db21d4431d863d18d20ebc1228ac503ba1fd45e08b0e802f035462c8d7f01a2314ca808c61195231d49528c6f0cd20144066801b0e861b3c36c87510c7618f4b62829d18ba191c00b8a3f22a247d463483af048a2b140ee81330fea357c5be401781aa35fc0688c532a02318462e8207003632a463a864718aa03ac9528c6f0cd2104402c8065007e18ec31e808f002e203c56288d110be0774aa4844302ee16f463952c18a36048a699c06100ca34ca952c4b723dd2da600d841f16d219a4c0052798ee20b6c36251ef8c7a18fc9e0515183b6030a654c47d195134ce6998122a293104421f506dad1e0482699c853119a10fa687c26904d609946878d329fe7361442197fb014d364606a955526a64e1a6a7c4652475343e36c8d0f1a9e531a695d15129d91e663cc881e98d734ac63594bc9b0318ec31e8d809b07137cc054d819a861ad200dd4c1003535fe06c80d518c534ae027804d1a5535f690995029af70bcc8ad4d798e9e1d440e181bd020935ae0fd8aac9abf0f640c94d519806080a6a6c4a30b762a7a5e4c4a30b762f2269ecc6f095231ca601c17d180533fe41893cc99cf071408a4cdf8e861cec3d94ccf828e5e2a666c5710a424e6a665c15d302532a631d863d0e42478a635c34f19cd2f061ed819295f72f045e44a4b999e292c28c851b1995292e6c38521199918c60ae93488c4711c4c0842198246215c47b855e8037600c10c801b195206a467f863102ae35ec3118d828c63006c65481a919fe31ac0d18cdf29c2361443180d5043217ec0fa4219803632a4020821915f6292c6bd8cc91a7a056c079853f1af2013c2319803034606a466f8cff18d63fd40ab803901aa0774a70813b105e4abc6c186311aa2534c1a787a7014934f657d8a4b1a531d0c3a7854b1a4f11bca5c4d1581aa562a664c7430e9e014c02b854a998303bc0914a4b95f608642998a4a996330e460085991859322e3d487ca9877059cacc4afb803632a457d961314973324c01801b1952068c0d48cdf149633fa57dc219003632a402086d70db22bec029815b01e654d40ee8ff295f7332457d8c3b19bd2bee10c801b195201043a1875101ea227c0bf81d923ea322c6b58055128234a457d833d130930ee00d8ca90dae30ec623c1a9094130ee67f86d70942292e0a480ef003632a40d68d5f18d6024ca70882f105621444378859024205d419883b307fe311c6a88d2929a64d9468a42198dae086425048258bfe57b210cc01b195208640d48cff1b061ea46a881ad07fe357a10cc8251afe006c6548d7b0c020862412c01b195220946bd81a30352337c67f96ad18d5227e0288a4a909318f431f97ca904b006c65487430e9e11ec0b3856d2faa086400d8ca918d6059c23d856d0a2e068c66f804101aa562c66480f322b6))) (q (ReplayFast.packedGroup 6 0x1d524d7c207135d49de0ef813c86571d8c195523f812e03444208843250e2164431937102ee16cc0fa52338f3a1e449fd521b82ae180c0fa51d781b646028d5c15f2a3a4e8409d81410a824fea8bfcc83105a18f43dc866709b25dd48d3843a8c971a94325512d88ce140cad1507f8946353454f85b315752e8e00e8ba2a0fb11944e6505180721e626bec0d11af9413641e88cd016a003c21f50198dc62dfa7c7c26105564dfa214c41108c210a27a2c27102ca0c3c1c44ee184ee0c6ca2f95e89dbb071c0954d7f8072033c4084d5f896e03126a8c16708ee15b43d187970f5619d418f95e909e6570a69ec16b0c3215b43cb86750a520c7a693d7390be933b63c087b28a971e342a2854b027217da335c66b256612aa667c01d0e8a1eb4a42827f25c132fe1b0933106c932de3c8879d27a9325e01d80391b69324e5318fdb07ee3ef2531c4032f29296e233842494a30a441504a4582be4afcbcd4a0783a2599a4e6c03d26a926660a6812292ff0a9c151820b0465229600e917e821300740844405803a0394084d17924ea1eba03fc6ab275d01f61589403001a02ea03dc01d00a64aaa03cc53706b200c422c4045866a53b2021c02d091e529c25040418daa0a9201bce5d05623e4a00fc7fd264d007664988a514c600dc02292f5003a325c52d401d99262664162870900f201f41688c93006e04244528a630ef629143718709003a01f403f807b0d6a1c049658689192600dc08489cd13322294531801f2c9224dc89d80410f4e0b644bf40419926266401b804100860c9420297b8803f324c4528a630ef61c2403c801f00fe115450397ad09c901ee64989cd00fa00748e38999114a298cb3f8a510d1608f4812403780f201f401b82d100f6010c03f82a12db216a427249959d5a43fc158904c80f701ec4ca49bd834a42524cac8a51926298a03dc9bd132a01ea4f3c77b243526f601b8c9314b501ee4de8037192601ec03c807d05a2266452d8cb726260e244e6836f07a241441f195e113cd32de649897e8baf1dec3fe85d6937b324c4de49578f0e0f844ab4cab85ae54f4a628302806f324c452803714c5325e64980378ff600da64ac82d0d421e043fd88d906921eba176c28505d9324e03c807d078e59d464882d0990f200caef4a3f86861d541858cb693ef120c8eb96c2914b01e403e89f705a2321c45247cf8ebe200c3e74a378dc60f5437b923d23da482a452c8a513ee01e4021807d147e0b4451b8ffe947f27dc52d8995858a2652452c9f714b626541628a3713ee296c4ca80790082010c022807d05a20f5477388a5137a0bf417d8407147e22e452289050dc65ec438648a580f201f44fb82d1132a296cbf787d5021222941f44a3793ee296c4ca87d500f201f41688807058a28dc503804500823b743168ee10a06189c7714a3793ee296c4ca82c50faa201c03c807d05a20114503862d146e1424283862720fd320695381f4946f011483e850b0c4e423250ac2d7271d27de4fb8c91190127de4ca86f707620f1c01b8805146e0f54655828523aa273408489bd05ae21349c792550ede1db44b18a1514a2489472085bb13ed323617d8ee699131bec333882d2fbe0a6424e91aa932b32244ca8999191a324640091f8991b0f1c4cc4c8980f201f438482d11332321e1e39674990b594c4af47d78ede1f5a641c6fb2fbd3206a5196748faf16e43eb4c7f847a5f6263ec2d518a531ee25493a298d344b4912470d8dd21c32633c04b199d318e3be86a10f59315e025923e988f311c2504c538c6e4a32623c48909c930563c2937a979310f48e84b7d8122033c9da4b0d9002577a51fc7612d8d28b63c6876305be5a0a50dc41100da23449d4843e8ce3191c33884269423471c8af820f054128062018f449393031c016802b013602748d5968d08ad271e13794d4938b037c23784b72a2e115a4dbc0390092532a4d7d3ad275654c24c3c01b083e261a128c4b323dd016600b86d900b2035c1288cf11f1e227a28fc5090645094628f8251019a32a477989a384f608fa28fcca904a2337a1a6cd2d066e355a196c3c1071109461a6805901ae033c066847b0a3e094464392a502d61d0c3a7820303962c32128c059019e03341a6851f065a4a946548c9508f6015c424863d0c7e115ca568c9318fa268c9c98c8904a2321419b89af0a2e05ac03087430e9e1d443a4873b1aa231fc8098093273606a42b88c90935f006c31d8043140227124d1c51702d60184066801b0d9e18ec13d9275235a080c0218c7b2e6e320c9ae864705e628b450d83890b6a5b540c9432d936e268ca80827b195211ec1688723065a26ba4d1c9b719524e4c12889d313462df44d7cc95191a19a464249a384a21d4431d80432f72268c5b49817135e0dbc4e249a38ea25ee402080431a5a52a46ab8337134526de654847b0ea218ec31e950114224e4c4e48b7d0086010451f97b9138e26dca54801b083e191cc0094a1066e32fa5bec051195211ec3a1873b1ac21ebc0b5847b0e861d3c391939709762c362a7856c93934e4c00d863b0c7a31f464a8c8519120cdc4e48b7d138e191c6b082751905284613d847b05a21c8c1968c969403191c641432d82d6080c13d805129d249d493b8389065a00da28fc47b069a016406b80cf002e03346408cf10a3e12ec27287231a11) (q (ReplayFast.packedGroup 6 0x27d20c8c3090ac6284c3b98a050aa2259c01f843d0a4e145446f88db1236493c46783d712a6474452186890b8616f49d78a6112fa289411381908a4f28144b387590eba2254521401f898e007a1ebc7590c990c1e2eb8a61060e272c4b392430b7e482c4be8a25079e53744f243078bae2984181c3d32415007e18489f51406007c1eb8a130606272c3298a430d1629644028a050a4e22444af8307111a26ec530876311c5149e3b985268ca728143b08653111a298443488e38ef61eb2446c3d32ebd194e3b9895f0a4f493c8ed823d132d0c1e01e803b06de0b543ae8306860727d4184801f07ae284c21e8773140618e401e87812c9a26ec32987610f5a1ecc3fe836d14c21eec8a385c312ba256cb96888f11d208d450284e90eba149c49f8303023e0b4c4f2836b07be25f2329c96714861a2c52c88050f6a0e0c1c084e087af280c18489f507ae296440287ff0f6a4aec530836d0e7a1d5c3b1876d1376194c4e5894712f9194e01e803b07a60b54183888d22565d8494b8a2487af280c18489f50c721a2c521876125761ff453087bb0eda28f44ad9297140a289427583d71396277c52689ba87af25f43b0877f085e238a00fca0313ea0c2401e803f0ca6296400f8a430dc6194448b912b11ca254c5098a3113960f5c530876d1479007e18489f51406194c52c8761143e1ff4530876d136a284c3bf87b3147a257c92789430866293452789cb114e007a527c97d0baa04e4ad54a3da8c64e344e58a252bea25f250fc65314b24aec3d68a130ef61e044a98a611396477c4ae94628ca7259c402865314861d849118e9f257629843c08a131396254c1e994c28ca72014329891711ca254c50992bb0e7a25f44a38a311395280e4be8a0314861a244fa8309143e245c472895314261dfc2ea8a31139604e447184732b5528c64968996943f1a24329c03d007e194c3ac8a0494071a244fa83090d5a1aac52c801f13961e041eb8a6112fa238c50989b592a647dc8a348e38baa04e4b7943d78ffa495c4be401f8ec20c244be88e314c21ff43bd801f0f6227944cb836d05b60f5c98648e3861227d44be877512ce518c1e9936b12ba10f444c8a130efe1754b79811f26862256a3989ba912746dcb2145a786da1ed228ac03f007615442b1851309d2284a184c5150612287c52785a70fa514561e38a4e8613293c1848a030b32579c5184309940638ac4da8893147a1d6c52785ad1b7a091416b803d007613ac28a88e3112a0c24a93c3b10fa5224e52785ad1b7a091471589b505ae00f401d87650762280c275875d0a2a224c1844e2b895e293a6deca4f095e293c14783bf007200fc01d85ad269636f471595272711581e077817489ff0abca3740ed81da13fc08755dd866e47c2adfc0d704b602546ca54e7a9ce0bf443888472691300e07792871b32540c030812091ab1dcc21e86f10b7a120c27788d50955007600e8c02948f007452355a3803a60325b6c01d16d942ae00e90aa8c1f007430751ff803a47faacec01d2d5d55f600e95dc913b007444e49d7803a275aab1c01d2c49557e00e9608a5e700749795223803a488a5dac01d1769552600e957ca63f007498f5529803a5902a34c01d28d1519e00e9466aa3b0074b40516d803a45b2a8bc01d2c0d53fe00e9732a8870074a2154eb803a5832a74c01d2dad537600e9626a28700748a14191803a0642a6bc01d2c15138600e84e0a4ff007493f547f803a51faa39c01d28e5534600e9562a4eb007493a5269803a49a2893c01d224d4fbe00e93eea2f300748bc4d11803a3442a4cc01d2931527e00e949ea3fb00748fe5163803a458a98ec01d26394db600e936ca01700748055011803a40426d2c01d1b49404e00e90129feb00747fa4bd9803a2f626c7c01d1b1d358600e8d60927b007449e5263803a498a718c01d1c61483600e920ca3f700748fd51f5803a47d24aac01d12a9465600e9194806b007401a408d803a0232a0fc01d283d533e2308a1aa9971f0cb8854c5af92530e8fb975ea983094c97d82730f6952f631b875b05aa24faa5cc4f709e21172a59c701049d301e00e8c06a95b052c090405b8076016aa54c77f2f314b6e3de92da9fe703547f9467184ca19c2412c0d510494c9617093248d8b1dbc36254a7807a5eda5e7c5fb179d19263b78648a9471ef4b4c523d8dc648f283ec04f20f93546a258d509b0311f46c04d4d8faa35324e8c0db13a122be37b88aea9430f5cba051858ec646129a4c1472691527607594ee9abf037c6af514988c2452203cc47100f1454606e9150a6ff09649bf4c158bbe305200fc77b003d51be0689502a8bf1e14bf8542f89e65d0a99cc5e3267148de374923685d70bacb5c54218ec65b3297cc76325f150263b19528a7db1d8ca1053d98ec650ba193c763064d4f2e0de946ea787177cbf353b58ec64f2a9d8c7390e761cf439b831ea75b1b4cba449218dce248291ec6e724790c0e16b8302a7570f04b34539387a25852050c6d701414dee2b59408a6bb00fcaaf535588264f6243fc25f10fd20563b88814a6a7007423f827d1ac14d26074810ca6631054ad25327869e4a8297ac14701d2148482694d0a5c33f341fc90a0a597068c9a047d38ebe1f4a95fca2b0b322822959cb0d12f54aae1ea896aa54f01cc0388202a51b11bc8da435786ae) (ReplayFast.packedGroup 6 0x12a497a4b259bae36d46e28ddb1baa051c19b825d05f66012575cb5b15d60dbc59252cb8292051c75d4bd3855e0cf44b34aeb97a62e2c57594a116b54aee1588b7c917b12a445e526b8fda07343f7525784c6099c7ff523796fa12b2911c7bf050a1bb4b0f969e8d831b0498d520d886a12aa8fbc9392ced2f1e3788bc6a3d713bc935978e976b1d845da51db8ff6488a8e5c7630c7a1e2ca1651678c6a439e0b480e31745432e31d86e086231d8c188506da61e4842523c051148d22f606792f48883104445e88c3205a1102806c26b0076054455e4e2b8076536a691c8751192348a41ac8d1106919ce104867300aa47ecbad4df781f6585a6f7c0e9297d37a69fd94569b7b147407489b0991305ac2b64545879a0ecc2a24a57a2be09cc52b4b8d8aa62e342dc916691cf18e43b9855309d210f449f88e723a12b0e0158c88956f03740464aad955a2adc5614d4d80a601541b04c8980520bc25a2c05504e6023259fd1672d152a762fd8a9c96771bb437586e715d92cce26984cd01192cc659985b50b722cc2599cb3b0b7e2cca59ccb45167e16c459c4b498eb21d745a44ab7ae562ada55dc7590c9d2ad68658ef50a12435a556caad157616c455a4aad8b7216d45564c4d8efe3132629c1cf035d3136b7b87ac96a72d4ca7c4bc38ee20cfa2d3c6890b4d2bee5e18afa984300c401982f0953b35342da8a9c979f439487d864720192bee57d8bcf18511f3e1df87ce983b258440c977297cb401c84e82fb1de12f8696d88fc97bb1d8c1bf87ae97430f84ab94b9385ae0ecc1c94b4d892e5672594c3e111b12c5e0408388912f225c9a14b0185be0dfc195418f85de063c1d44afda38e09c413987ae95e71d7416b97c695df07a40f681f7027d2b9616b8c5295bb16e42da8c0c95af1a6c8a94acb8b7216fc6134aa1896617c253cc415086129d6049817480b709ec003c277054d000e0048007000a000c02d939c94af26d419382e3238d293e07494ee9487033c9c34a3d8072035c91d4a31829a118c28e855e8433053410c46c18d861b048e54a2781de05da50fc18d2ac5284e02a820929ad280e31d87610ea927ee1de85b525ad27d61b682352f99277e1df875f25cd272e2da83bd0fb648949019346936b0b7c193497d8076053c06c881092cf096c9f2883b0166002c006906c9287059cac94917839a496a472c0ef2581238e06792131869237e1ed935891b7166499448cf84ea0c9a363c771077a480c2da87bb0b3213ac2b986c30d8e1f7c4ef895a8d3b1df434e88958ec21eba446c52f0be10f0e3b187ae877b16d44b083c30fb648943b783bd1bd21bdc57f8e412eb10ef61e183bd19210f0e4b085b52d160f0c8ae91c90fb64894489876f0dee2b5c5778afd026e17ac53a43bd911a0ec42da89612d160f0c456872f0fb648943b783bd112a09121dec8cf077a37a2467c6e50c7a481a446c3b10b6a25841e188ad0e5e472491286f715ba2bb42da968b0fb648943b783bf1119225637b8add15be3904572488d8dee5d6457f8e4116310f0e37797c4822f16bc2d9811707861c0496e90e7111a1fdc552488d8b5e1c0487385b1026e121c55943c38b5e045c2d983c32626121c56443c395422b8c3fb8bde822f045c2da8c4f111a045c2d885b5183a2b2c2d98be10b5e0f0c6268681878e32421e1c2c50dda5fac12283cd050a04e43c68a5707862d34a9e95d9115645ac1b68887116a477415b8235015a0d9c3a9854f089a0ecc205951d03de05fc0f243c385be0dfc1e28367064e05ce13695f6822f22342d985b5022e2f9c3af85b50b6616bc2fd8bc3154e05cc3408be5058a48dc5f387c12fd62e4c1e6813913f61e2c0c988950786220c45b893723ba102c203823503de0db40f2870f06ce4f540bf86e305d254a45ee4895afd62e4c09c83b107662ca497792cb26821a960d481e48d032f9c3e0880119223224586417382e6559215ac4f3283d05ce05685b50b662a9c5f397eb17260f341428193013a026c0b98be5058a0adc441913b2a7a0ad21e1d13b079a16cc2da884d056b12bc59441738f821bec3704117911a16bc2fd85b5032604dc2d884c918421bb455a82b5089e11243c587030d0e0cc48d384cb058a0f0c04682d1028a04b41c1919f17420f340b988070f82467414682912a3a00d41b38117046a2ce48ee88232a7905ce55a87030d0e352c79f919d024e0a34148884f006a36140be8f7302e602a470443c38f160924354868086fb09243529390822f0df41e1811723512246148817f1b5d15162058a2710990ad6b5886a12d621c0cae882350d1204dc6108489098602b415a8545050a1f1c5d045458d12151414182b5858a1bb415a91eb0e2115160c986e0826f1e2c38186872fea114c99d824b04e604dc8058495098611f406f8def011904de99d97f504e6092c229878b0e061a1c2a29765026e05849068a47098522362da85b10b5e2c5c3c5888d0e061a1c5808a792fea114c09c824b2f7e402c2a7488d8b6616d45794653876e0a3c11882a48c9b122c20e45278f1e224a28ac77b0f610c266e68e330a3a38ba183c277071106461e69430803f579c00f819109b629620c8ca050ac6284c2748551061200fc01c803d007606444af895d123623741eb851314861d744dd8a4d04621e946fb41918ac6284c1848191060e)))) (q (q (ReplayFast.packedGroup 6 0x185c8b893e10fc20b44c0a47e18c2e1e6c8b887e50fc21fa404f87c30e1211ecbf98c890ada178c90394d902ce06ba6d2c16b2b05027e3fe93e122e2027c38483c105a2369253dc04b1c9d027e3fe809e8ce311dc20a95c2813f027c3e1867122e21e3c3d2870914f61c14a9f84892a8e5ae4bf293af29060694b464b25ac0a59b2587c1612855027e3f2879b0f1e1f0c33893d50e12027c53485ef0bc6481c0cc4a7b8e1229a68b897f290db0824a5946718ce21c248b887052fe51a4e1fd84031c1919c69f087f70f361e3c3d487a522e21f0c384938d167229a43fa93a708f65fcc644856d240e12240a2816705a25ae43708a51051a0f047fc8a7b0ce2036406a8edf150e54ec6f04671a2e24f8438497f308f632242b6814502ce0b4453d807312aa1f0c3498de107ce130c19884a30e1219c4a97803501ce21b4b318dab1ba21cac6e4486da74602ac41788510242392c2018e4c8ce336ecb3f8e4910da2a1c3388ac508063852436d3a301560a1c4178ac5108a39c46e08e552a623a3a349c47b0ada059c6dd870927c245c4168814519125fcc0f2953b096e59fc78b8693150e19c42018e1108ca3852338c81f10da23042018670950f37e46dc8deb05f637f2349c0ab050e20bc6c2907b10a2218c0fa8403058a2c1434990b91dda3d1c2d88dee8d271a4c3488b0e94f71f0c53d8a872a763784a778ede950f3e2c06b8b2494f7128c3e18a7b1bc20f9c7238331150a369c6e7872b1b892a169d18e63050d29ee0f2953b096e3c5c5928fdd050d29a63d2938d16724f843fb879b0f5245c43e187090fd25a341e081ab077606b423d849d231e5fccaa796b90dc25b2c2f78e8705a23cd48d28ff91e2e37b480c8a7b150e29a4bc68a849bdb29dc38482c507a241ec7008eaf050d19c67078ded0ce238527fccffd20063fe41329058ac7b0c44796538da71a250c24f81b0958b1a443498ac49cc739a42348e62a73b1b54367831105410e861d087510d9e5acc1cf979e87431f0c3aa939d074258f4bcf46518d1624543284ab784ea2ada72dc48909412a2615582af1cb52a1e544868b150d5b369a093c7237e0d9a9c1c275278e46fc9c14eb387c607aa743ceb31d0d37966f28b7d1cd15b1e238845aad730a6c37053a782c24e9aab6d56d07ee100c7eb556da0ea0fe47d65029a0525b2a00cd56d0032066284ed6cb231640a6297888a9e833d0484e833d20515abe1f28f34ad5b0b142a24f8b9ed23aec7cf8f8b135e3e4ab4dc82f279923565938b4b167a235459b568195e22bfc58a88d51609594e1228b9f172223545d24e77809e01340248e76abef00acb404dbb807600fc01c8dba9e5b567c9e396529d7b05f411380349c9f013c7274eaf819a3cb476f4e879d0e3abc0a58ebca14f57dc1fd8403214d5a6612b825320393ff68018ffc9b6f00ec01e80391b6d59b6016966ca31759fc8c5968f84220d54178568d88f6311a841d0831f3d5a060178198aceb238422b4f358f0e32fa798c10523e9238631f88e09e5b12ec2724f2b87ca07aa724c04b1c913c5e0258f309d633c5c79a8eb11e5626bc7964eb3829e3aca9cec7c30fc60e6c3aa459d909622cc2ce500384d20984133867b200542261628b7ca10737647d28f1d1f5e391c72e8039029611a49ce507ba0f6420c2309088a0f711a4232907a9ffb19ec7fe5667813e00d2b29c6410ea919ee33d901c9ffb098c1358ffcac830fe41ff905d2a8e39f2b14c46527894e76957809127392c763348b1c9e63013c0268f309c9301340248e489c8f012c723562780aa09bc046409580920252668c0db02ba3342729d387014e02447295625aa6a3dca723c0491c8d536638296d117653c7e01d94d89d0f05440a781471e3d3a066a58d470ea939b67258e871cf639b4740846906d12ade0288ab6ac3f0154046561d9c2a353c70856179f6241ac1ff905aabbb201c3bd96d09bf336e47048dc91bf21ea4aee8dfcac2b3a249d18e08ac1b09d413d8324ac171d8c1c287b2ac1339749d18dd89dbf3b7c72e80cf1bb1348e2328d2297bb1e045ee48e38bfe238a4e1c89d138557de82c83f920ed57d679a83f91e713ace0aa81491d6541f6089907d108d56760fa8edf81aa03446d54e3f9dca36e471f8c7b1dbd3b6e76b96291db51c4e19a91f08e2307fc100808c8d6f1c4c35b8710aac75f8c38095630069564e82d8fb107f241e2ab1c09f036154a60e2854e9e030af4780840107fa3ef2a7cc05708da0232a66c0ef29994e9e3e1940d0fc64fea721c15f1c853ade0eb8ba69c870d3c09f4dc19d6e370472194e1274e4dc2727c0491c9d53be06980d71b4d53760748124a9b70abc5be4909829e242408954c388d24f12745c46b18cd382e7058b7d1d15353e0278d4ea85703ec09f413da85604f2a18c78705be0d8a59cc76122a52cc65988b38a7cb14dc0b0856ca78b012c01d881119df3664677856ca7231c2440352bd807e4af29c6c16b2b254d6617c9780a68f025c0bb531b8f861f142fa435d86ba5722818cfb91f5a0ff47e45025a2b61d8c1ab43158ec60c543aa501da04a4074134825b20614076812901d04be4162812c25d04d6099c812530fa066096c82d530d86965cf2800c2f905fa4002214d3c508514bd60b0889ca5af10446994dd589d627ea4b3c2ad12cd0d5e29683569b6b) (q (ReplayFast.packedGroup 6 0x100c995961c882f1c24bf98071030205f43d2879b0a563ee424583c1290612848c584169cdb074474397f300e200743c787a50f360334040847b272e3ee43e18f2b091639b453d854f1c7e5b2c279803b2d32592c83d8ee50bfe5012736c52b29061d54b1e8ee50bfe567443188671b0a39b49e692c7150d3b9682b8f3d212e3b94840826b29853ee63cd8ebc9bb7565442746939bb61a4a7a1ce0721263a1463d90869dd755444174e8d9f6239ac0698f9c9b6b3d0c7468eeb216a42b46da90b2944f025c5134f9b961616645824f059cd6379ca6d8fda9b6b11946da4ebda5de201a75ad48708064e8c70b4e8f9cd64e8c6f34df99cce4e8c6f14ddb858a100c5be8e8c9b930bec80d4dab95ba30c248aceab274638e2327c9150c9d28065008f3c9b1f55b482b90a507f63ee2386d1e923da1c3255bc181031a17d23f6d15f04aa0b8c1934495892a3c1a16cc46908ca3c12116c22d275d027ea0c870e803f027c16c9133003d137606f92b68787584c5718616803f027c16c83c3156e007cb09870909ba48bc36787c3035a1b5415287ed0cea57a23f6d22f04ea21b444486cf0ef61f0c0d681a30daa4b743f688932e7e1eba26ec709013e0b6400f8ab7245e1dec0b388890ada5dc426e82d11d1e1d84a044ab785b2027c91786d5003e2adc0d682a2956f007c55b809f05b236ac9174ab7956e007c1e1961305b2027c91786cf0da61dec0b387c30e1216440da977114d211ec26e8d8f1b8a1e7c5a2889306260ee41b396e09b8b39c49d39643006210c255bc7091b890f0e16c809f245e1b5400f81670e122b8c30b8dc911120f0c0d181ad03520a9455b81e487870f0c6ebc27d1587039416843c3a45e1b543bd8167158603d40d0811d054a57a41e14ac3a45e1b546eb8ae30c2e2b0a6ebc1a701c23f426e4c01f1b92027c16c922f035a5cba6e4c2d9013e48bc00f8ae30c2e1b4c0b3870911aa375c3d58dc9034239ea6e4c1e5148e037c9cb86af1b9200b4b384dd785b2027c917801f0e122b8c30b88d5158636ae0d0972e958748bc36786d30ef6059c3e181e5148e037c9cb8dc9005a4e9cb38491988fe15b246ac70901c618bcbf9489597220ecc59347f39b563faa3f6c73f06ce0eb4b70457781aa029a245c5cd091615da2e6c17d02fe1732111c2231f15173675e856b9f1600d21ebc1a51cf503261dd82a10daa1fb43f9878707cd007e16c809f245e007c89987091b8a03242b5401f8782007c16c809f0e1244cc917856b08ee37149a7856d2cba1c2404f82d9226648bc2b58477003e4d3c2b695e72632375c20f8dc525ba0f243bd8551077616a407281b105a2589c747817104f61cfc3b085cd06ce0f5a2cfcbdf090630b21ebc8d52ca65a049a895e111560dbc48d8b7f17060f5c5b340cbac9621dc44a40c9893e06e200fc2d9013e48bc36a82a30e12027c16c9133245e15ac6e29319003e032491081d50361032606485a922e1032698c913301961dec3e180c9018e2b8c01680291586592c6fc8a0281971dec3e1839b07c603240659171005a00a42cf90592c9515aebb8862114d1007e16c809f245e1b5424f95df263244cc36987091b8a06c41cf82a114d215ac00f8b252ce208b44c088a4803f0b6404f922f0daa4c6496e91330e1237146eb82a114d2137400f856b0bf611dc76f96c70ef62b8c48c915f1bb63a1cb25896900660234ad482571d6a07d443188671b0a02acb0e84031c113b7e8018ede9d6b3a1c7ce4ddb8cb23b1a6ebc77b0f860584a06803101fe03f4b0b4dc58c5e29a26d5cfe30952399a6d3cddb1b4e37146d58dd69cd3053c0a48eb49bcb40746f28f9b21060ab4734564188d211948804eef829e05547774919a45e1b54571891905413a3e2b585691d1d4d9e4119366ac5753448c356179406592ab00c16d0ad9560e06880d51b65551eb258e5aaa5f1624b15539d8daa0a849ce956aa9df580427d4f9d9f6239aca598f2912ce3e7251fca3f0f5d53663d7875502da4fd216cc61505b152ce7de8f29066e3e726c7c7a30cea0c7c44984fb070a009c6c753a78ec24ebc8db95e90f5d0b6604f870922e25fcc25d915727c20b4416c84a30e12598cb0a52fd891a4bf29c6c36f108a327a7fecffd213542e61fc905aa0b313ec50150198e761d443a79012a0070364a774ffda04e19a48454f8b851a0a827a3c4031f393cc606989669e2f1ebc8db831e9ddb0dbcaec4eaf9d524e8c71b4e8f821201d41684e7b9e02585a738c76306321eba731c75f078a224a72ad0951dce142c8424e4faf62426a726c7550f5e0c2c63642b7858a0ada725d1712d9d38565ec951d0f5e2d141b34e1190464772707c6a9011938362d28bb29c17166455c46798cf20d9a6fec75306cd37e62d284fa9bdb0c4c3aa4deb829636aa6e7c1d12a89372606381e49b83123c0514db987ee3e8261dc7510e9e3cc2542c28d12a91f86a6891a88c2f03ccba7409f8ffa30ec9f091710e120b4423d856d02c205148b887092fe612242518c890c2e027c9f087e12f3e1e6c3c787a90f4a1f0cc0a82a70546467c148828d035e06e49ea9547093e16940cc959f2a760bcc80e8e49150a36e420082c50806382a6dcd7f3094637e49d196411cf52a166dc93a3150a53bc72e4db99bba37641fe8dda9b570cdc4b347e185a25cba30bc09f0e12) (ReplayFast.packedGroup 6 0x1e6c3d2877f0aca0a049cb848b28c206c4afb8b251dbe1f0c9ea8bb32ac6093c3f38457203a39dc6c7966116ea29ec71f8cb10bfe429c01d814f0d225012245c7090efe201c3e185df0fca2eca21bc0532f3614b44eb44218dae1b3c3e0901886931b74a4f40998842026418c964301f2456c3cb870906920a042f584b70a9d0d2621080990632590c07c80f7005200c4ba3915b0f461e5c3d481a7034205b438488e303ca3b7c2f593971d020e2457b833113ae0d246858cd51a6232640a48966884310dc04c842101b601440b687090aca1e5c3d587a3011a09dc0e581c3050212dc2a786711cb510de04c879708421c2414085eb00a206c40e7848b1e7a396a210c43701321e8c3d587970f5215940b687091e66038c57b95df291e128c2f58eaf1e7602345ec82770776396c32886710a6e04d421046518f561e5c72d822d1e7910de04c816d0f461eac3cb87a9036206040be8e63086e07ac95481390a5a34443848c6d08430e1413b93971f1619442104c6d878231b221bc0990f5210dc70ace37212a422475444378362074404c8e630306322c3d485171c2a10da775cf9b15f1398e0d880990f520764bf687090bd606c40be817f08f61394aad93970a52554c0c081830132322c3d187ab0f2e1ea428b8e151a9638247738e891e7e3a04a6c8eeb2799385670a82c515f138561628f9a99171e8c6454ded8e0a5b4c3e0c53709851b6e1e388068da31b4439d87ca8da31f0473143138f3e0c4a328c6d10db6130a04cc651013211ec0b3877f15ee069c6f687091ec63d6c0288281017e12c425b8a470bd6481406089c30a9e079ca17873d0e96385444983b907d13d8e1e0915a9eb70264328877f15ee069c6f6870903ca17ac29493971eb61e7c60583138f260c4c4494f5b95ee11ec73887af2c861ce43b0802f1b8a3d661198aea9bdb194438480991e4e1dfc3cd81a71bda0a042f584b7100e57743e181db0a9e1d3c293c3c10a4d37b640387c32da6014c079915b0a5a3fd46f64f278f821dfc7318af7a896600a3f9c5ed22e91b963c296c88cf71d8435787ae8ca319ec04c870908f61fcc2f58f2728da06c40b580e3011a19440e189c32d19194604c867b0fe63c9c24485eb0efe128cb8681ed027214b429b81352b2e130c3819771083e1b9436895df1d5e585465883bb273a0a8450182170ca20b147cd8af68ca31b8c3284f2781323c9c0e481b09e4f19ec04c87f30bd6128c23d970d036205ac07181c52bbe3abc771cf3b011a369e72d89c38efe369c3d786af26623b8a3f9c7091e6606c233dcf590bd63c9c3d287090f360264071878f0fe601440e481c3018212dcaee8c3b0a9e1f0433d968c8fe73c9c0b5847b01c61c247ac85eb0f4a1fcc4e197e51cb608b4a414f599e4e1c247994f43828e4f1279ed64b290613cc2a74f3ba57e28ea799c47b1e57038c2724f27813206c2788c051096e550c785c54f1dcb0a3480548e383c614cc0f445cd8e6e5bd204cc09911c6075c0e78ee500a212dc3bf854f0e7a13cc3d785cd2662396a772c7090502238a6e4cf131b9242ea771d4830a9d238e0ce809911c606842f584a30a2e3af40e88ec58946324cb0a4ebd886e3ad675a8e8e9b4f1dfc39e90410a9d238e04c87092fe6038c47181d303a214dc6d34e85a1324facb0a4e678952422a471c0990e125fcc07181a10a2e391c21b82c511c510de21b90991e7e38247738fb11bde49f441248e39d0e238c7338e6da90e100c5be8e1691c710dc84c8e891c12238c7d84e679cd62df46f34e4783b237926fed0791e7e0cd482d4df983a2379664995929bb73cfcbc08ee69b6b46fc1504da7992629ec85c90788503037cbf94099850202640ea87f30f0a5b44ab2467b8ce2402c1059542850306740d081830501105e33d8ff885b31f1c99042819b6a07441cf82d90bd61c243cd87a50f1e376c03a8da7089a14ac20b87c300ea05f40bf801d006a1d54108820d0501369ebf28da69bb70b646da81d1073e17ac384878f0ace11ec26589c3113a02342a780551bfa0fa26dac2d92b1e1fca6d3c47b0106153c3a983e906ce09b43388c46882f201c3e0839f02fe00744eb83e885b3105c16c46939d0e3eec7d78f1d1d7658a47d344178f3617b475e42d98a2e0b6420b81d10d263b146f18e671b7e3c9a349c5170e120b649cb97f3019a01c400e841703a210dc3c787a50f361fcc3e1848b0d2614aca41963d15d75a5425047f38e123ee2349c4031b6910de7038f3b1d0a36fc7714417a552105c3f98df8882f1a4c7a142d98e125fcc038801d02fe06040be878f0f4a1e6c066939705b23eec21b81d11d0e391c57584170a9e13cc75e8f2b0fee5b2c24582531962592c6d38de50d220a1a6dfcddb12892bae3d28fbb0f365fcc0668071210629ec8a594830a563ee48a1909c886f06040be878f0f3610da53dce5d1f5a3e9c254960885b31c24bf98071003a06040be878f0f360b6421bc1eb027214b475e87c30fea4e74a6542d983021c243c787a50f365fcc0668071272e145c1d881d11d0e39b420b8a7b0a9e13cc75e8f2b0fee5b2c245825319625a641e0964b1b760b642ff81f515d650144308691086e36647ad89451e150b667998ee51b7e3c4416c82869dcb3b944a24f339eb23d8c3348f329d7b1c2475e4ee58076213c4298d85058e))) (q (ReplayFast.packedGroup 6 0x207c5ba8d85014e380a5bac04f299d0b0671793a31d450026384856501320e740d6849f1b762bac29b85330ace00247738e092116421483d814f01aa013c7428281148e128c12b8a1a801306b424f85370ace002471d8f152226442c0a7804f08c22dd412b82c1148e2df47564b7581b20a1a55ec14f058e1942004c49f167206b40d28008884f10448168442801336ec29b8009029e3bbc75c8cbb1b863c2478694a929c21044aae882f1da6230c213400984d214dcb2080d90ace159428b8009009e2af4408882f08060b141fd8d23015637ec63c8e171c4e52a4ab49194801359047c08e2f22025384328882f009a002402e88c32086291c213826d20292bae04c81a501320e740d6851715d63ca43848b751bb23da475d8945109e214c6c288cd270e033476f97f3093e128c25b8fa522923e9a5bacf6d1bce035c6f3852b1d912bae1ce87090132145c57580cd01aa036476f97f31b9a374425184b7093e03bc70292d71c052bae04c81ad15d52bde43088631b3236149db812295d7159c2b2851715ee37347048dd302921c2407794bf10a620f416382c51b8638ec9e2946f08ca36cc5758e2e95ef159c2b2851715ee2dd45d8ca871ee52dd628b8a8702921c2416382c51f123ae49e28b7d08ca395c5758f8095ef3c6c73494e110564a1c41780390e123d9c79f8269157a0b147ae8c351ca22bae25b8280950f052407789d782461b4662f884e8d2717b43bf84f10d26153a295c52b12891a4e1f285ed2272253436886df101a36d4b3f452b945e4e1a24ac0ef297d105eb9894fe873b02640d580990f36069457b8aeb0f86105c2f487052b1e127424f84cb0dc212446f0839d2b2e015c295849513ae0f9a20bcaeb15ee0264384856509ca4e5c140849d093e033454383c1013206940d687c920521e6c8a987c30f524e2caf584371e6a598420b44378a5a14dc20e8436882f1e6c3d484170ace1dfc2b2979b1db61a4c29596748d273a1c349907b278a57d2543c7090aca02640d684e5019a01c424e828115d61f0c57b81a50fce1b841e0839d0f521e6c1ab8e870fce1f0c04c87c90a2e57acb5c828d07ce402c19882eb29965a3cb308eb1150e049c5178e52964b39bc5674af7813206943cd877f0aca2bac3e185ed15ee1c14b68849d0dc237b404d805103b612dc7854af78bda1f0c38484e50502127424f807103ca238c09a852d0a6e1f9c20e94cb0dc2084caf5803495d702643e49390958b406c17d8f12954f12ec1404a9d850237021abc7850f8605849fd835702752a6683f8a9f153a2a9a53dc1c92b450b660a782d894c70f04aa447eda5f61fb2528c6191b4928fe06b80aa92cf16646ea400381aa000a472c15711c921b60248d7e8f83073c5d84707828e537210fc259043d1b469e191fe845b1abc116469184da21b2248c491285d19c63769306880b11ec202466b8de219aa328c0d520a10b6606a91e481931b7ca3f40a1848a1a2c5d740998132159ca1180a10f461eac3d4877f0aca1c2406487c509e24504b8c9461050213949cb852f0a662bdc76f80711c9a28fcb418f17068a5704383926906920b647048e89204e149e95d907885b301747828e6905b10d267568e3b132a2df216cc269158a0fec1438e2681932bdc05087a30efe159429380c906325d1c1a488928193149c06480a10f52159416c8d9b1e760d26265834885b3149c04c8567284602843d587a90aca194416c8e371fda3c3c84a912101aa053c1348f611c2a4f1425b8465221d19463d1856729520d1cbcd42d985b202642b39423019206c42b285270996028479d8bd92a36194404642d9819202843d480990ace508c29387a30f561dfc2b28529097638542658f3b011a06c413b82d92cda570c57545278e120a0406480a10f52026470a8313958206667058aaa8193322c050c0a103420324278914c81931dfc0cc870901921ceca2587af30165a32064c77f0142066404c85650e1219c429387c3240a4e5c18991752ee2371479e865901910c4e3bf80a10f8606642b28529062639c46e293a72c8600bc7ac46719ec60282293c0a10332069cb7880990142069c0cc877f0da2149c7b186710996159c2b28ee28ce31c241408e1524962a7c83f8e0b1531149e04c80a1034e06642fb84a30976122e75a961483330284384879b1e4e2bdc40387c30a4d062e3af92ee830f4cf4bcd40a18132159ca1181b1091602848a084cb030e1d840c58189073e030c762418bacda551a0c3c48b0142132c8a084a315ee02642b3942303621dfc2b28517030e062416c852d0a52030c75e418789960064b36867b2a8d028657b848b0132159ca11877f0aca1c2428b828109ca4e5c76f80a128265c64a30852f0a663a1c0c387630ec21e7cb92964b2a4a00cc15086d50cfe0fb465f91c71f3a298c33841878efe5a0c0d8818b030e5c64a0980710a2e0f040cc93c707da324c338cfff1bb6323482d4199ae4a5a0ca0984f10f8a49a421689d72739028638493970132159ca1181b101421d8c3b083bb2bee59b4119964b15d5028604c8567284606c43bf83bb014202642b394230362122c57b84a12cda1dfc3d7887714a20a840cc86dd27a910de2b3843689172bdc1dd80990ace508c0d887090f361dfc1e388070f86122c8a087051765122e38483c7100e02642b394230362) (q (ReplayFast.packedGroup 6 0x1abc61846db879a5df2357c5990d5d1b1e1c2808c8a1f13ac28796c28d2f183c392468d8272506a311c76d271d14ae36d83bb0a5515ae1e986c68a57455c004852b291e2b32295d15700122b348ab800907621544220cc51187a30145db8c2f2eee0f3c2cc84eb0e5a272c1de91cd0ae6256c40c8be30d961b0c89d86070bd647541c981ef170a0b5c9a2924a884f1c94210c4df0c1d02a689e88de8133166461740098012039423d80990e12006c20f8c470012026414e87090ace039423d87430e9e520421385e92faa49d4654863d0c82563ca4980a50946006c3a481ab034a06b425e84210c464544295808f08d215ac54e80a9002e20bc2208d008ad7319462c8c5518ba26bc63044278012026414e84270e12603a295cb751a0d109e654801b083e2e04654863b0c7a1cec2b582eb00ae0d5e34b8a4086933aa47b08f8529fa3fb2160c4f12e1504263c287f0818713c4246970a81330f1c04c8709001211eca4081092b1e030c0728a93058216bc29883130aa226045678ac124ea2cfc1e983cf15164d5c54a42c18e12002423d94810132509408480e505810bae3bf856708090b06549958f00121c2440385510582260459292751fde0fe485d40998e12002423d94810212563c40380c30bd60bac9a7809885d75bfc0f641098e120024175934f02110bae384800908f652042448357100d042606181090e12002423d9481240a2a4c1e4855105830c4c5928acf167e2b02084c709001211eca4084a3058207240d58eaf0bd62a4c072810885831c24004847b290217ac54984a301ca11ec04c81e5034a3abc084cf3b24ea369c60340998efe039423d80510131030e1e382c10a5a1c24004847b29021224299970b05d6563c403816100a614e429b80e52c4e49d425181090e7e0d8cb1880290e12201c0618b2512290b062968709001211eca4084890a665c2c175958f100e05840298c070a7214dca3b80e52c4e45e425183b102720eec16081ef0356070c75783490e12201c93a82bd19623bac33d868b13fa267c62442c180121c2423d94810a6e14cc1dd829902720bacac7880702c2014c603827504ae0394b13917924ea128c213954311c639dc1a48e8f122a06940d082c11d5e36dc77784650bfe50145a980d51c4d109e93a8d0b255a356a175c709001211eca40848905d60d5e3e192050fce1a32175c3bb07da04e45ff4099896e173408440098132069404c83570e121f2440380090e861d3c3a881ad05d6041429585e92faa12f2175c09906ae1c2400481ad035615942b387a928961e9400d803f0a2e188c1758281148e128c12b8abd19e2316c6838c9d1fba340467a80d702a2109a55ec01b16ea11a466d8bb10806328c6a98abd18c92ec600b8c7918da34fa5bac017003600fc65a8d8b029e2dd2175c0090e1202641ab86cf0f92201c3a185330fea2a9c02981ad1fea0bac1dd83e6954f014c09a81db1fe92a7600d8469014e20bc42284411aa6338468b9531195915ae3a1873b1a361eba295c47b0db2139454e955a86af026400481ab06ae069428b8ce918ee34245438cd286af00241ab80990356006c01f944b0a2e188c0d68d471b46342465c8d8d01b2343cb20814f084d0d5e04c81a506ad12f63a1874f0e92153c0d692a520310d5e38480990012524423f980b168a18ec367918d0f5606b46ac8d2f1a3a33a44d78cb8801302640d58008862304d409c831086ab37cc15582af1cf108462f692dc80130d5429b853300121e9410883571fde3f9c6f38c7b1cd50d5e10883550a6e14cc00487ab0f4a0d5a245c41108c2110a1abc3571d090846004821106aa04d429b80990a5a014c2b38709093a127c1408a47083a030413c856a86230c44ab54355813206941aa4437a50e30d21aac0090f5602640d68e8704221e942cb87090aa2145ca2485ad06aa16bc2f685eb05023b7c0f1848b0a560f2421b81f5167e30243578c30886f21844318d991b0a10dc9e68af71ca110de6e189451b990d5e1628e6c86ab00241088099035a1eac3d285670efe11fc38481e50502037c52380c1168a09e45d88f10842310dc1ab8009013216942b38a470f4a1eac605870908fe1ad43cf848b094612f429791af0bee497c38094af04220d54af244bda5ba41fc92544378132127c3848009035a069424e879f0f561e9413c8273272e12f45d885370a6610dc553959701452ec66988ceb1976356c4d78d1e954f550c04d8436897b00243d28709272e128c3d5848b272e020c3bf8aa7097a12dc2a7874b1bc114ae7648de71eda14ac7944a99878246fa47ccec91f7a3ca47c894b305f647c2357c5b311f10d5e00486af0f3e1eac3d285670efe02640d681a50b4a127c64c8bb10a6614dc1ab8a991fde4424888846119252ec600486af0ace291c04c81ad0f4a145c5d88ec91bce3ca46df8e6a976300243d28099034a16b428b96611e7e2ec47044c99948e128c24543578a660d5a649cf13213238e48888f87157b013c55e435786ae1fc2646c2e502092baeabf8e88801302640d58008873b2514826885280130e7404c8aeb0a6614dc004849f191a3f746f38ff11fde3f9c7f08e6b09521104b4d4c8d8e120a042518fdd1bce3fc47d88fe71fc2035c2208c8b905e02aa63cc14f02aa3b5a213c04f103e01b446088d1084d31b60278dbb0002) (ReplayFast.packedGroup 6 0x1a4c6088bab187e0f3c6138ac10c7e046c08c8bf72ea214144038421228659346198b790eb21b02282d32f21b22de428286c185b65f1a35dc693175630445a18c27187e1dbc27782d7079e1b243ae8bf68d275bec94c8bab0d2630446138c3f100e0f3c9978b790d2f0b6c0da81710d891a4e72c8c11184e30fc277876f079e1f6cae5895d12b630cc900863717ee1d64264928b17ae0e3cb2c463fa68206cc5bc817124f1144e2f695290fe91446b6a81390e025aba27ece45055a3b5225ecb5b0b822dba252c7170dc111062da859909d61b02211d5f72cda03ecb3343c5878a3eac06b8de2878b036406a8e0685d7006c23484611b15030e17594f101850bae1758a3b01860f142b28510878b030c22081a5035606b417584230aca030c00d863d0c7e159c27e87a90ff6137c264808d08ae095c1e285f7153e31cc6598d8919ca35546828151009e118432843c58776108c06184fd0e461fec3d481a5035606b4175874f0ea21d2439d877f094a12f480981e106ca0f12252c139154e0f165a98cfa85d7159406194b105d61694c0142eb8776108c06182eb094a1fec1e28192894b0bac4c084fc85d7108cbd18565018652c4c0182eb0b5e030c0c9863d076215442cb8605121a242c89d912b24865e8412242eb8186064c2b282eb094a1446a589802894b1ea4061877f0e9e5f5421181ab094a132439187b71b1d0bae3bf80c30e9e5f5439d82eb0186108c36785670e4a1eacb42949489fb108c06186cf0e76159c26f82eb0d2d108e1dd80c30846169444f44418b4a42aa211c009187a159406194b10c7618f400483c10d2611048f18423053a18ec4038b81188911062b280c329621b3c3a7877f00120ec42a884410bda5f54bcf9803094b007455384bc8883201c22044278bbe46421d0d2552771030e1e380c28623092c01a40c3818628ec1d083110ace15941db43a18012030c1e38c3c842313ac28840c387760f1c1d080c30ff60c442b386fd0fe6159421340c3878e1a4c1d085ed00120f0410887a50186108e1d88c0511424c4c99d8422842317b41d88ae30422108a1d0c3c707410efe09c83e887430e8418885670aca0efc213c981076d0f162898aaa877f0e8418885670aca0efc50483b6877f15942b3831107420f141df83b1059a0b3c1db889d190628ac3f884c913f10f162f09575076d0efe2b2856706220e8453383b7859a0b3c04643a1878e1a4c0048c05291e002461780090aa2314427e8bb687371cb4b7743118efe0efc3e183c506221bf43fd883723220e6c29487930e490c461e28311077e00245fa83a1184a13ac3de8abf0bda0f8cbf58b0911162ddc61b83d10eea08f431c97cf076e2d021e2c311077e159c1e287fb0fba129437e8979084d12961df83c50ff61bf43ee83110ace1c944bc84df28150f1618883bf00122ea45fa86bb0fee0f148bb8c24878b2afc27583b1094a1d741e28b408d770c440048c3c894b48145ea87bf0bda2b8cb72821116122ddc1e48c37050a220411e82db0eea1aec25243a18efe13c42ef96e90f360e82188c3bb078e0c441df856711c61bf43fd872513021082471c3110d2700245664311877e00242f69191180a238c27883bf0bda1f0c3bf856503060b04b8994512d2a1e6c3d2869306225a0a471c3bf0bda464400483b111c6481498987a526760f0421148e38bda46441e088a08d1b0f9434648dd815a07bcb6048a1976e2c646178be3169e14aea9e92612d85108e5db8b19169e2e14625836f29410efe1df852b172e108a3e4c3cf07aa29aa211c7c908462b023e4c7c9077e108c29584c928262a5455283cf0b7647244ad913b282205c49a8976a877f108c45088dd077e2aaa46ec8a1077e108c55c852b0846228446e8ac111c6132455248e3ad86480cbd383bc91bb0efc56748a1884622841e38aaa914322842958423078e2b04289cab90aa21abc2a884c90a2522861e387c988462b3a311c6ab1d8d108e1dd8422884f20042134423878e14ac211948f18122fdc2648bbf0dea2e645f7924d12b644ec1e08b99165a54f457c4423a91e14ac3e484230c4613245eb4733880642ca311c55109922f34289cb9109fb16642da83cf23e60ef2211c7c90a56108c61385670aca0ec427585c10906144c79d8bab079e108439685790c4608b427e462382e22eac2e084eb0ace159461987590c4630e464189af0a5e14dcabe8a4703c9188e1d8876d0d920b5c1e08b428a271704b77872d1755108e3e4852b0ace15942a88423045a245479d84fd89be0232211c52b0f9216ec2a888e30f361e943d486af133e2e941e791c912ba256c4b08819227623743e48ba5079e30ac79d8e590a56159c2b2855109be182c04681f303e2095c4d78cb10eda144c3ac86371452289428b84fd08464a2c91d82d305b60b5c16e88a116e6315c1bc8139140233148d7451398561d645d2877f07623e6c311953d11021ccc1698b3d16e6144c6b2810715322c024d7c82d19060df454c852f29060fa45e7499f8aa2245635789148c472e946168623160924562dd8605174a242c1e7912b2391238e2dd86f50762154433387f111c624546588f9b174a1db41428a1523aa2cf45ee8b72922b1814616944d1215238e2b384df1456183a3f8c5bb2d865e94396876d04891f263e4852b09922f9a3e4cc3f0aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5112353c6a71c1d12f625e8b7a9b6f400476682f71dd136d61578e7495a70f3c5694db188de13921f1c3e311b136ae86b851d1e9d369ea3c8e7c9b4b11d47954b1781062c5a6d1c5ef2bba55c265fc5f1197d35fe3ba86f31afd366e16a836f1a2d363e1f490fc983b30748a34bc98ee62f226c6d1df0d7a47da68fc75309ce10f43b988e923be347a6c5c2db067d2f865f091d287b70f6c1d0977c885f1d84356842e9b1314642908f4c8c9f1b8c32748fb89de23ea56ac3d507a62b526bfc23d07a20b541b7961a86231e2cb589557089e0c426a9c5c11aa527d60b882c5079a0e5c455916b110e22d48e789f5080d354e2418d5284fb5ebc13e967e9acb49ec94a4d5b8ec6356a6afd34f22f10cae16f832a88931c0c22486a72b6109263be86a904910ade14283cd056d356e36387b09ab3057c9fe4ad387aa2b4a6aac4e90a01354e39697b319b514063df82d70eba140269fc7610f5934c686890cf0a363d2a697c2312fd1348e49c96489a3f5a94be44d178eee08f41e892512f91342e38196449a0b1d1c3d84abb8d122aea0cbc19728da51a267dd0d91ea2146c8704ceb89d21cc2335c43d0cd514d6274853499d31df43b0943691f7120c47d4ce1893a1292398c75d0e6121363bb82db251502a61ed80a91099336e1e794a524492a7689e8a9c99ab07a419781e4998b4b848644aa1954240c265dc74f0e8632ea65fcafb21c132d68528cb51ea932ee3a894992d6532d619b903a995b034c6f54ca38d9e212426142498492555a64cc7632352324e3a387ae96ef1cf43a287ae95432ddc84f840320cd2a7e54f85fd154131ee12e8267204d31e6ac180cf1cd531de10593b4813302646024437864608841e884371081040e081952e98db09dc1b04c65811202042724c619faa41cc1fa8faa986f4be4b3687e0984b024c04b8db2981746549f14bff81c646025e7c6a130352a86550909297631e045204ba986c21e04a2d8b450e7e1eca5cbcd5f005a56f25bbc40107fe415a5bacb2d0aa62cda471c8e31f7e36e47d94b5b8f221e740af957a924b249483583f520f12d4eb4880f728e12cfe3918806964b289ca2e9370950b1f142498a85241d2c2619a94ac95cb03540688db095bb03a49414abf9d264e8c70c4abd84b609847fb4647a206446432390168ecb1d94a9b897e956f00bc08e49af935e3ea47328fb71e4a37ac7cc4aada22e3d8428e910e8e9b1d043a68364954f13bc24194589543423c3018fac953f424c84686011f551ce639c87410f652a761ed9168952711d42504a418ec650b24d7c9af01b2034474149af9f52034c732499f96d6154c5b34349913e0d22398c2d707661cc2360c7bf15c91a5e0c1859286931f4c1a446938d8229021a4c3492ef62b041a492f306925dec34b88070d2626bc4cf83eb265e20da4d7c80707da59bc4bc4837952a0ecc54146938d264372282c505135d1a5e41b869715811b1e1c386c694d70e1c1c28a00948343547e3860121b528a639e87450f591fce30787ac8d831fcc3604a0189be1364046469786924bcc1a48697140243547e3860121b64374391871720ca0fec86183ed03b212347184a01906e2802512c183036928760c1859094031a5c50083ed133d280634b83ed1faa28043918faa94030fd4391907293970a3401a49af9fda445c300911e933f3fb41fa90f892f343d43018fda922b4e8467648e391c60fcc1f88f9e91c73ed41fe8fa28d2f1a5c41b84c90bf120debbd83488d77180c20083ff20a51a5e1a48505091a1f14a6b828d0949141635d869686930d242828837100e3fb440388e292034d3c93648e391c6447c2f884b9240d238e86e8afb0802425426593da8a0b14141a48837100e48a40da8ab703022ab4ad08fef223638e4ac1815723724caa41bc3490f8e48a414782a5037206d40c0961308760324931822704124cfc770878106cd1e4e24188fb2ec1141628283490f26201c34b8ab7036914162828793143a1a5e7f78603223514161a4872324510d2628286970f260d2447147f1a4060ef21a4c837174a2e7c277850517721e4c34b8349100e5db43f848378a0a1e4c34b883711c7436c2f890dd0992201a3c9cadd0f26308a41bce59106e303461883b3079e1dbc59e83490fb6201c4ae8bef26ee5884ae585531856445487887590bea0764945838f1f0522863c08e9e906f0d24403883718460f3c1de8beb240613ac8e684c9178920de1a48807106e30242a98a1d222920de27783cf2eda27ea34bc5050d2e2e942cc8b988fe313245738b9107aa120c1de92030af11a5e28286970fe21fce2fe85ff1f891fc628286970d26201c50e86c19f92180c86b46978a0a1b0434b87938b6236aa34bc5050d821a5c403879318620f3c3b787db12ba23a45f7916f099210cc5e68c83087a30b23c9c697100e14142cc8c090d8216641e783bd240613bc26481b5177e05c4b2c46978a0a1b0434b8c31079e2fbc2a981b5223643d40ec8ab88d2f16646048599079e1e4c997869716cd1e4e1d98b2c8d8330342cc8bea8d7717f42ff8fe886933fb488b83f50c0243e488f8aa10bea17c488781d903be07842518f610a3a0d22349d0d90c063f32282c6930d76141486a8fc702ae30445d58c27187e1dbc27785bf079e2eb486d90c3120217d40f08e950c7f034490993708a0b) (q (ReplayFast.packedGroup 6 0xe2456982f3194e5e046634059913e1cec00b81ab25ce01bc02c801d00ae014403b86cf0dae4a9cc0a872329022cfc2f784c280df0164319801680b3227c3a1873b0f5a005c36c81ab19520a8a00ec0170db202c4071801d02d611ec0468fcf0162605200ec059002e038c00d841f00de007466f8d4308fa311a00ec29f002e038c4d1806f002e2ffc00e805901626074a6981b6853f005c3a1873b0f5a439c3d8406f80b2005c3a1873b0c3a385202cc01701621d44175801701c602c436c816900b211ec046893d04ee0a7a02cc0170c52165c05881ef00361b3c39d8bff16da067c0d4806f14f601648f793c92f3e32ec6a0819315f6364c6b18d6f196633941c6850901d626c45ca8c1d17110bae0d48105a35253d202cc7430e920162058c0170036107c36b80b080df1d0c36b86d90c8236bc8fa8c3b22c635e40e38ca280b3072c0e39018808f06ac00bc01b007e005c037835709c21e94082807700a6011c02a805700e201cc02c8cc30f2a0bac391862d2fe60a1c2518a1b18dd041600b835700de04143a8832902ce1f341938275180d1f36082806f0db2344c15247958f2a09ac12f8d208f2b355c12e8d2c86530d5c03781050db20ca415244e186ae01bc3a1873b19521eba1abc06f002e1d0c39d87a902da1eac13d84e129a6039468d8405113a006c20f863b0c7a2e041ab44e1820a06e403784e105e6005c3d4827b01ca11ec03d86212c02145c65c978119a513860378017020a1ea43d58d130e761f3400d841f0c76359c65c8d1d17020bf45a3406f802e01bc08287a919ed01be082806f1a110416082889e84a3170c2df89f08187158c0614105802e1d0c39d81050c42030c1288ca901ca1ebc39193e684a3005c31080c304a21e94bfc93e10036107c3a1874f0e9218ec39d83c11e590946a4a8105802e188423d80ab8186580200bc01709c1029641894e0802f227c00b81ad19b1005e44f80a50036340c2338c43193a005c0d28d7329ea52eca7d83871a0234446de8cbc814b02944948017034a6052052c7430e761eb46548017034a01be0378d46802f53c400b81ae80df10046b340179a7201bc00d841f0c7618f40558ca9053a540477980a50e462cfc1e08105002e310c897879517f5041613d8057109247bc66e958e802f005c00d803f083e31ac6a0881f050e210c5898c552aaa3162055c1051a72006c4c387a7149602ac6818cd71886341c62d8467270e343c52a40ab8f4e006c20f80ab1b3a27b468782510c02338c6388651009231ac9528c8e84a3006c6598d9319ca27fc63940ab8f4e18f43208d9705e60dfc18b947d014a094400d803f18d6350440f8d850156006c20f8c5d16263154637907d18e9292e00b8cf101ae316a4c3cd390e8618ec31e873b0f5a4a0465c8d4704fe38dc94d8d83099201ec02c91ef1a8231ac3a1873b0f5a09fc31e8641049e34346cb82f3130e3c7a4ffc5091b2104160d781051c7624a607289a2820b06bc03787430d9e1d3c31d863d0e761eb49408ca904fe38dc94d92eb1b06132403d91ef1a5231ac082922f15f6367a082cd410e9e1d4408280591a7201bc00d803f0e861b3c32085f30be21fbca9d81e119423fd4a0289ff1a05138e0ef892880df01bc270ccdf1b0209e465497f880df01bc27081a119b11386525880509c613840dc8e3b8782365e36c94c70541292e36c87430e761eb465484e1037238dc15044e180de1d0c39d8627034a1eb4654981480df1b640378cdf1b0232a413c82a080df1384402806f09c703949eb406f80de534cbfc44e180de05943a1863b0c7a1cec3d6928104fe4a6c26884e309c247bc03d8a4b0c2206d4664c3192e8d292e0288cc91496361e0f2897480df1d0c39d806f0f62189c0d8406f8bf61b3c36c8d8706fe06c493786110c4e48bc0374d879a721d3c00d85fb007e1d0c3a8863b0c7a190439d94c7036218442d586270f5a4a04654827f2536134427191ef279201ec6358059020a292c6c380512be251f465095b71b2d361e7fa8cd512e935066c3801a99b3534c6b94a0b9416185a650c01b1a1a350466c8ca09c6f0f04a5b406f80de064a6b6c503253901be1f48ad300dd34e6a7294f299bb1d0c3a4832f29aa4062621c01b083e310a037c01b1ada329c0378cdc993709e469c49ff803627fc64d8a0e9c2b18cc3d691670f61326e2848c9a9a1b098412d8d0c9c1f089414b931e99eb11acadc4cc3998633d40a58cbc998705240aa8cc29c17077cb094e078f1a290429d91b09be74c6c6f94e058a82185a107c20f04a9380e36e826f2eea083c8e5824e98f731ec9874dfbae5e0a9c9818817046537ce2fa92310bf137b625d92209bd7038c8c74021805600840148291263d379e39f91532ab9361e23084671b0d378eb7196029bc3002400f4db58f1a0d9a667c77f0a8e370c2a48057189a333a6d3cdb51b4d376e12f8d4e97a7034c5e9464b83be379219ac3351e823d2419b903486ab0d5483c902705623a2212ad1c70c960952656cf61209642dc84a8cad1d513756231846722010cd67a0833506663cba6e9c5491b861d4c98e4db5855636d233cc67919d9374601a900b289d37362a3805726d93716a41904129f2452ca878ce89b871cdc39e85489b7f037c6df4dc181d2315a6dfc4b71b6136e62b3856501192dee1e98771251e) (ReplayFast.packedGroup 6 0x425484886030a0e2aa268ed2d1211526ce704909102ae425430180d503ea218c6c289b32b5a566c74449b3a122055c84a860301aa07d44318d85213226cc68dd3cd1d1126ce0e78f3f0a362bda4b2cd0d02fa060484a8d4b1a363cfc5039553039e41e484c8e890bfe3474430928712ca409caa680911c112596721834f12ca26ca68ec1f5029e24940d08ee69a3705b40be811d1a2b052484a8ee71a2242642ff95ef03ea39544308d991bde145c2909355211534460ec8d1099df33bc4304d13948e3a22688c47b0c2a15b406189249a1f141c57a4d0d81aa3822684cd4b123e341e520915a9a0b119c23190852116104c1a84d019a96055c0aa8149029e424482d8f3f1dce330e48f80f32c260d4c1a393b10a5a1d0a53ece7b102f281c49247498bfe5c6a064c3bb224e032440b89a300560a3c9f98181030a1d2467b8d0124521f1c24e8cc303724e0419492670e46577c18991071e1e42dc86e82f914f9340e17c91f09a0348a40c2811d02ca590c0449481291a1c8c3da4cf7877606149148cf72cba047426d934e99ef136c10083bb051e0a949919228902f48a41dd828f19ee0a92177c71b05a10616177818524e103261dd828f2712032440b82a5245233de13a871b1585337e1e48cde99e3030c85e4ce58a0e156a66bc06503e92fe68da858e97ef025c074886110c64a1c6cc88591086540c4a28175269208843bb8d5497eb0e34b034bf381de0cf40904bf1867a34acaa64bed8ba62eea336c6f3047a19b25f4ce79066e39422c6c7052caa5f0c2c64bd588ea5c92480c90123812f462b1801e977716a431a4b959b522fea5b1c7952bd2197a5a0c0531c792cd69978bdd19364cb2595c11f26852c061e693670db52bd65fb875f172a505c5544801a4e244d489b475f8ebe578c59547f98ebe2cac66b8bf68fef2f749a0932f0d6250523ecc16702e62c023afc75f22ae2fda3afcbf710021d7c5fc83cf07662aa43fc8bf50dd22bd45c987d923aa49545b189632d16482c8f485af17e61dbc5f48b3517da120c09b8bba8ebf2fdc3fb9156895f1dfc4e9439b8bd6175467285af19e233dc5e88bd5187a1d7c1cd84af16812f461e7968b12b648046808bd117e25bbc619818b8b2e062a680d159079e5a2c371863712be2f5ca518b0a99ef17542f08c27a2b2309a678ccf1095e28eca39439b87664bbc5fa8597073533c6678934b07165bec16b83db161533c69a58b428d9b49543664ce58baa17b4671d159187d2bd61428af4877f07a41df81e499c30344256490d89e22d3489c46d98c0a244436c890c86235ac402b831099bf05c44b34cdd83a6506a66cc7fd0bb64c6266bc7f7266524be0c197d692330b7c9978bdd125e2462669c6fb200a50e439245358c721dcc29a895286bf0d7c7024ca185c63282544c36113fb27f45444cc7a4be077c96e4adb876e48a2544cad315b5272e14889ca806f2a2401b4cc389361b8265ec597229a0c4a65dc14d01d2251428393bc997347c47894cb7ac2606ba659d1d9179132a670e82d91df1329e3b381732659329639f836295d310f402c4adb95b60f2c5744ca3a1e643942848efe994308941934c9d8e0619c2647c14f280931d68c1846f27824684b794c73879e0ecc5794c719a2a38224fac6ed13e931be6988d891b5531ae58282c5185d31765f182c515e119ae3b9866a98b73fcc4774c598b822a9200bc0171c0d008600b802098ab005c7074c4d802e37ca623c01719c1310e00b8d58950b005c5424b5b802e2d6a18ac01706292ec600b8bb09877005c9074a41802e290260ec01728e12d4e00b8b528847005c21144a5802e12920c3c017030d2fee00b957a9767005c7064b89802e3c5a5c0c01727f92db600b96b896d3005c812413d802e04f2589c0171bd119ce00b86729127005c4494a45802e2912576c01723552a7e00b8cb694f7005c9194a55802e5d6a525c017274128b600b94ca9437005c76e49ff802e34f24f6c0171459274e00b96829373005cbcd49b3802e52a24d2c0171765268e00b9206930f005c8c94949802e466a494c01727a90c7600b831c8687005c1a1431f802e0c7a33ac0170ce904ae00b812a8877005c21d4915802e522a480c01727f5227e00b935a9093005c9ec47cd802e501a3d2c017281d1e5600b91b68eab005c8e14751802e46ba3a7c017233d1d2600b8fe48dc3005c3704743802e1d5239dc77f1ab51bbe2e091d322ca5cd236cc905240215cc35e969e8c4b1a2431244438822110a24bc02d0066125c4aa46d7956616fc55c46cf85be0d9a320c6f50dde2bb231ed5f9120118ee00b89148c4b08d44a445138e7e341212ad1bd04a909f6041827c87b71bdc1ed450f8aa22a7a270c7850a25105e2cc850e86af1d4c20b406f8f8a01ba107d775041d0d363908d5e808f1bb4023401d8aca0072194c62f28490bae1a28f44853f1e04b664193807256fa082c157190102c63b9962280df169493440598b7a47aa023c3cd239d00766e18c4c8037039423d9274802f1b5c00d841f0942016400e805700aa014c00b87510c7618f40d480470f521e94a7b81ab235225a465289b3137226945b4834d13a5011e00b81a90ea2011c08286d9008e1d4400b819f075a016400e81a90c4a01cc029807500ee1d0c367874f302a4e0493581931912145cbea89171282))) (q (ReplayFast.packedGroup 6 0x248a1f8c2f920d504ae7b990990ae205da05dc0c31911004e0ae801100260714a114063a0d606ac84a40138022334474480131dce0574029907900c604ac0dd81c71ee64264075809703f21374835838d02ea217442f8845107a527482d80bb094612a484590e71b6246ccb8383ab13f902ee04b93710176018415891bb204e0bccac2407d82ba508a031c33120f2004c7738011025606ec0e381391ee64264ab980eb012e1374835838d07e211f40ba905b00c6217442f834f10f220f4813807d0562487457085b715bd13767b9809701d606ac70490950ae205dc67f885e88fb0e341f8817520b6217c1a7883d2a9a409a009c013038a04ae0ae80c58022508a009d0790026416c0d383f120d5004e6a5819b1ee603cc0ae801119ce41e40099613123e330c8b981a9034e0d1c848909520d60ea41c680c5213214ec18f40c58bfa2a42009c0f319ce41e40cd8f73038e426400981392dca06a4ae690950ae22b54583401383863a240798ce720f2390c81382b116fa3822008c0131e7e0044062909102a63b9c079815920b6055c7d895e9034e0a9a062c01100263cfc6a5862f1f6205540a7905b1dce03cc06280110c5e3ec40aa905b00263cfc0a78ee701e64c348ad83191249031629c80658a5a0c7a008c5a900263cfc2fd8d4b00ca42440b0812b1f6200447b9955321320314744971b10c24a1c23e81d109ba50ac0bc84a30952422cb6395790f16106452089651bc913760098f3f00223dcc23e81d120f204ac7d880652122554c84c85fb018a3a24b8d8861120e4a1c06885172552422c25480b907aa172223ec0131e7e019484880111ee6554c84c812b1f6217ec0628e892e36218494380fb27f2422c2548179aafe3822062c1cf09b900462d4812b1f62004c79f8065212242542fd8615213215c4008863f1d1203140ed9079048607d44308859120e05e41e785c6848734347d840c580ca42440098f3f0bf604ac7d885a9002218fc74481711a96131c06240118b52425403290910c2a42642b8817102563ec40098f3f0bf6352c2518011018a3a2404b971b09522184845885927f2039c0bb40c582c2037c06280292c6e47048b981b10a5a341a008c4a300ca4244008856300263cfc032909102c2090c09f80292ac9090e0098f3f00ca424406f81db08f6014c5ec812b1bc9004625185a9212a01948488615213215c40b8812b1f62004c79f85fb1d1207a404b971b09522184845885910ea14dcb6397dd02ee198c198835b069600448138c7b048504ae032862f212101960098f3f00ca3b9c23e812b03f6584a095c5a900263cfc0328ee70aa204aa23ec0651dce15442d48d1b1f6217ec2d480131e7e154431a80651dce282c0ad80f32c2654d493b81dd1ee641e47448d7d0562409c1a78de4828311f45a240658aa216a484a80131e7e17ec283806502be05047d886351a1a3414a85928501d631c20a0c0650b524254283855100263cfc02985fb0c3a42648b3909b08d6050428b952119ca3dcc47a88ef01f6281c0dd887d10864a8499390790662409c12f810f0022500c26e8e888283426c23580e30b5242540098f3f0bf618c47b9936f01d615c4a9088410a322164845846f0282070c696414182be515c0a0803106a6302a032c5a9212a141c82d806526de3dcc698811305f206748354d318b524254283855100263cfc2fd8fb10c6a343468281f52fa22192032d05b00ca3822696d3471d1101962d490950a0e17ec42588f72b4e210c431884710e2004c79f8d2d00ca03540678ce51f623a2428b861d03862e5c84c8519211534b684d80131e7e17ec0fa8fb108fa0574071927f168a09e48138fff05f64d92638c5172c490ad61358d4e84335324704401380260ad431090910c22426428d8fb1029217ec56e8ee701d237bc6cc886103ea019410c4add834631c47b947a18116095c22a840f2579126e0cd8ee6802717ec30e862f0c5242648489095029a146c24d90850a06119c94180130f41126e30e90990c5e424428d8629212a126c65d8ee68937126c209862f0c522b7468d95bc95bb187484c862f2122146c0a68629212a3a240cd8f730ae250f224dc61d213218bc8488629212a17ec845846315ba3b9c0cd861d213218bc8488629212a047c2a3851b1ee615c424d85911ad534ae0cd8f7295bb146c56e42b59a56185415a4aeb9ee62bac7044d2b9f62425484c8e09104a5afc4314d29829242543a488631a4336149e68e089a37425428b909102563cfc15a90990c6a066c7b98e091a1315c40499188856b3424848412b9a9603cc0ad915b0ec60ad42ea8a0b05be04aa15ad15b02b603cc0298d4b0c6a07ec97b81a722e60ad4520422f886208bc4da4add8a0e2b72684ce090c3a3ec40ab85fb01aa2bac0fa8f7310c656b46c28d1a95d742540ab8603299128c625992d088db425470481570c0603540fa8863146242142368f3f123e584c3c6853b1a1128c623385032add11b60ab8e0901aa07d443288f11462422c430928708da104c690851725a254542518aea9a43055c70480d503ea218c6c288611b324edc4cc4aa9a12a424484c8aa91e7e146c70480d5104a21844318d991b0a4edca5f4aa9a12a424430189b31a9603ec5548ee7123e584c0ad8e090f1a145c06a810508c6422c29e8a4102392aa60f786351366) (q (ReplayFast.packedGroup 6 0x11ecabe4087810e145c0098f3f0a3a422c0a68063213207047b981cd20f2072c7448069002212cc23780ef039a070409491c706625eec090884f0257216c2f8856f144d04a6019829308b2497c12589fc824f0814127408780c642640098f3f03823dcc0778087212226642e4884e810f004c79f8063213207047b980ef039a41e40e58e8903de01a40088d4b0aa205ac23d80e3011a587c81382b1067a26444c68c03130a04a430585e10a6217ac29488411a9a4854bf58a4110aa243c4c7898b06da0b4c2d1898310fa223c357838d04424dfc180406380d2018c848816b1a26018c84880131e7e01a404385212116015c238957c810f018c848847b00d255f404380131e7e3dcc07780632122004402b908b095205e4429894511963b9c82d96010026015c2d785cd010e3dcc00881a9212a5c342b88a190f964afa043c1bf20f206f47448063212205ac2d780131e7e01a4071847b113a587c046908b204e1484158833d131a196c4c2406380c63dcc0cd81f7010d018e0098f3f0a3616bc0778999109e361442d8e0900c60724055ca431d11021e0df9079037a3a240098f3f0a3615442d780691dce03a407185c7011a587c5a0902705622632034c06900260fc2034c241024e3b9c0348087212205640558f73037e07440ec81d51f623cfc84c8e890a36180406892a31bdd049e04380ab1ee6049c7d881a31365049e0558d2a810f3824093812b0a6e021c1f8cf3f01563dcc034836d037e066c0ce8dfd1dce340c8354087824e04ac29b8f3f01563dcc034836d010e3ec406a8e7b034a068468a412b80224f82055c12700d2022c008812b01563ec40098f3f02960fc40d48e09212a024c32591a712861282325c5170a5e4e6c2b89098815704ac034836d002207bc05543f180223b9c9f0851701860fc4bc0412b80d20db4848815902563cfc70480131f625324300864a825701a4848812b1f6221b4034812b1f6203bc025815904ae213c4728b09295a426483c833703c2409c744827304da034484d8fff08d600f440f412b81de05642e4884f02462c2428d812a8b93361442d8e09279a3a240e581c900c504ae2e4907880c741e40098f3f093605c4049812b17ea018a47ac0931999232e0098f3f02962c2409190790a4217260e69098848301a41b68de4824f01a41b68241024e004c2e48df91ee517260098fb100d2055484a836d0b9217fc325c64b2131172600982191f611376027803f08c25012093c2412116049c7d884dd1ee63cfc2e48495109e21b66c288748b933cfc00885170a3a4f8484844dd9e7e01a41b684dd1c8e426226ecfb100d2052c1b6852109ba3a240ea8de489bb4254068874915ee3822093c0691e7e052c845836d09ba3a242e48f73037e07046fe90990a4212a4093885302f320f40bc45c989ba3a2479f8241212a422c03480ef0b92073483c8b09106b348442745c99d12025c0348f3f0296172226ec0691e7e052c120909521160db40e581c9037a42646fe8f730a4203bc093884f10b63824095cf73012604aa120c06904823ec40098f3f0296382401c908b06da022c008849f210a118420884dd1ee603bc41a80cf1d12072c0e4909920f214845848d33109e128c4608f2b084a21b40d4979690db4f842e686b30efe1eba41ac461009e095c008923b10a654cc09190910a2e4f8226ec06900263cfc0a5836d04ae06f40df81c11d1237f484c80cf10da12a439442419c12422c027806906da095c00881ef02aa035424f908508c24d743288f7303465e5c055d3e10107030c73d4069a0b613747d880830116021c8ca9027009a09fc84d8e09015601a4120909903b23dcc41a846b08d211948489085211614bc518483584ae19421acce0901263ffc83594e1105e20ac437885927ba4d92120d05b09ba3ec470480d504ee3ffc01e80830116021c8ca9027009a09fc84d825710f24244120846908ca4214845841304fe09dc04587a32b85090612b905b04fe426c041808b010e4654813804d04ee3ffc01e84dd1f62382406a8879212202ac0348011103e50146c285ff212a21d47b981d103463cfc7a18ee680d33ec4034814902ae053c79f90911dce077c503834b03b603cc84c8f730c2e0d64744851721163ff443a84a9106a1112055c4dd1f62382406a82771ffe00f4041808b010e46548138207009a09fc84d82570022352c83c82411d1202ac79f81dd039e42647b98879212223d4465814f1dce35447278875105e21bc6bd951091eb11a42329085211612dc20985372af1232e813804d0ca121e60ab846b0c025012055c2570106022c043919504fe09dc7ff9027040e00f426e8fb11c1241e41208e8901aa426c0a4833d01564244a918853024e2fcc28d8f7303ae4262055c08b002202ac4924875a9c23822120c0d5204e013484d80910562553441d887928060904198833d0cc63ff479f80792122149e0ab976889bb020c0458087232a409c26e81bd037e3a242938e0889bb126c0098f3f0106022c0439195204e3dcc02d81a703563b9c7049095028e024c43a909909ba15c474481770392217483c885117e521d60098f3f039607347449079019e2fc22e4cccd2131126e0098f3f01de03a424d8f728b8f3b9c22f847b08ea11bc84890852f2e422c0a984110952146421f93bb119511f63bf87b12082) (ReplayFast.packedGroup 6 0x18c7d881d51ee63824a708459105d01160418f3f00923a240348d4b148e059c0b68ee720b603e402294ed20f20cdc8138159128a078484585212131056606f84b7139103e60318fb11b32218468680831e7e018caf68fb081070124744806901063b9c0ad8a47212203e40248e8903ba42640318fb10c02020c773815b00a201a406f808d08be11bc845812b8a32041207cc0630485020e0318fb1029e012474481dd2132073c7b980832122180410c408380923a240348161148d012607c80491ee6018c7d880d1010607440ec8f3f213204ac0d281a1212a3b9c70485ff2bde0b6472a84a30952030c68e412b80c63ec40248f730106074479f80f901a2004409581a31dce3824048847b0a56580428b93991bdd04ae0318fb100923dcc04181d9213207446948f3e810701247b980631f62020c0d0892481073b9c09588631b0a018c0418fb08257018c7d8814f00923dcc0958f3f03a642643a489bd124904ae07c80491ee6018c7d880ad023e07ac6f2816d1a2104a64a28ee681f301247b980631f6226cc07c909903b2069449240f980c63ec484881570c025c6c4318d8501070344acd8e088093020c3b1835d1e7e03bc0318fb1029205c405681e505d608e40ac809701a20124034801101f2217442f8851107a125404380b50a2e0cc4094905b02ca0c6c18c8fff007a08dc81395c704a60fc41f492cf0ad904a625183310a2e018c034836d066e39ec8138321238e3ffc019836908be10d429140f981060bcc0b880ad00c60d740f285af1e7e03bc7d8814905d60f2411c809701a2012451381750ade0e2c07c81f5025253f49b8872b0a2e1ddc277883b06620b6c43783e90fd604ac82d8e7b07fe0dc419082891ffd04ae3b18d4b0f2a0bcc034831b061e3ffc0bc87428253018c7d8835d1e7e03440ac80ef012e05d4142838b144e15bc041876305e605c405681e505d60f2411c8d4b0df204ac82d831b061e0c647ff906b071e04a419883e90fd617b43ca8743048212543bb83592c350906034885510e605e69b2902729de094a094cf3f00c63ec4043884f1b0a04a2095c1590df2020c179835d1e7e03bc03182eb079208e47d8836d07fe39ec1909257277e0a1419b8e11248d03e60ac835d1e7e03bc04b8175050a020c0318fb102920bac1e4823901a201244308867250e366405a8495010e1be416d81790eee1be482d961b063608dc01e8ffe8107056409586f90022018c7d882eb06ba3cfc0b880ad03ca020c07c80ef079208e404b80d100d24b2482d824102ea20d40bc424180c63ec40a4806910ba217c42d885110c6125418081f5204e471c8af802f1ffe590c1b48555212105e604382db06020ffc8ee88232ef904ae00880631f620bac1ae8f3f02e202b40f2808301f216bc0778149079208e40ac809701a20124a7e93710e562c94277883b10724a1c3bb885110b621840ba81f504823bb416d905b06020ffc1b890270512457c7ff40f98292034419883e5010e1cac42784a30255020e0b880ad00c60d740f285af1e7e03bc7d8814905d60f2411c8159012e034428b85e10bda17ac24a958b29fa50f4427885b02ea0e2c1f4817901f2120c37c80631a96152c1af86750105152e4699259240244ec1de96c32a7a2cba0bcc06306ba3cfc7d88517092a03446cc886104725af473d964302f10d7e00897530a950d76175823900c63ec46a580f306be055c0aa909120b60d74032930c86bf0bac0ef9099047203cc6a5915b0ec638241af830f261a245473393a286bf08e41af81ad0a57018c73d435f80c63ec417581df213242543a4886d10c50bae11c815902e202b40318d4b20f207a40f182b1204e37941af80f305d508e60ac809700c63ec4773814f01d608e479f852b108248fc42c909902ea077cbde452b84723cfc77380eb00c63ec40a7815901a201a400891bb05e614ac9b885c9250e077c1978861213239ec0fa86012122171c0b085cd818615b2295c0631f623b9c0a791bb05e608e479f815901a2004429581f50b92077c84c84a90c02422c848846f27c91726031806920f23794158815f204e0d3c1c4452b80c6218c6c288751f6108e677380eb00c63ec40a7803b02e2056404b80d1009202b46a2811f03c60f2411c886110c6219c9438d9910b2210c05a8495010e05d437c877717ee0b6c11b8285293a586a11ccee701d6018c7d8814f02b2025c06881f508b220ec42e80b502ea05dc11c884f1086555429591ba8473056414286f902e202b4031811f03c60f240758fb1029e00ec04b80d100921254043877705b63bb464f8847046e4774b0d888307fe52aa11bc517094608dc11c923b101e117c21a840f0a471154845445980c63ec4773814f00222114428955523761254043855305e60dbc28b83312122416c0b688a70ad90a2628b886f002200f414492af07261554454909111d2250c291846121090fc68489533211651ec4a742eb85d6390c29d94890e850e360af958686030cdc043424182ca01a41c4420582ca0c1a0bcc1ad2122486c84a415980c63ec4a37886d107104a69c38e08810f05249b9406380263cfc03190990382072c0e68f731d1241e404b8087204e0cf4094883b1072214442d94ed1dce2fd40d3906a8253018c84c81cb039a41e404390271d120ac461a8e08810f021c848805500d2)))) (q (q (ReplayFast.packedGroup 6 0x41602a8e7900a6539c72840edab060bcc0298e5101da39149a48847108600ec0a480571d46015473c805d1bb63ab40828e73024a207c02a80c51cf1049602b8ea3004e11840bc410585e6014c72880ed1c8a4d24423887100aa4d9473c40ed85e602ac74880551cf20c6c73995831b664d944378c8a8093014c728814701563a4402b8ea300aa39e40128ddb1d5a01243d582591d4a39cc28482188093015473c80571d46014c72881471bb63ab40558e9100ba48ec2318048815701540298e5117d205640ea80ab01da3912055cdb30072056402b8ea3004e04947358c79015611942308ead1d4221dcad28e730c8601fc08240ab82b201540298e791ca2052c05580ef07fe395c0d08e96824b36cc0ac805500a62fa4728814b00ae3a8c03981a7033606a474b8e571d52309447a80ef1d560494427885b07fa2fd40088e9d0c3a245a0f5c3fd00210756179802503aa39cc0ac805500a62fa473c825d1ca2052c02b8ea300ba36cc01c81eb1c8a1c1c17c88531d2e0a7400880d7147a353c2308ead043356a475041eb85e65d1a0eac15900a6394417d82f71c8a3a5c0d381a11cd636cc5438e5682f321dc750415980ae3a8c0298e510a3a3a9403b80730a2e148468c8eaa820b015473c80531ca201c403a8be9020a3914ba382f32a2221bc4178a3f022b0b44008410585f603b69af8706818b095c12d801101ca1c8416840ab84ba0cdc62b40698a1201263d58ea4808b01349324013a91206ba008c0692122041484c80ab018a01247d880131e7e01a484880ab0a3a422c0829099096601247d88e09033e3dcc04980131e7e01a484880ab0a3a422c28b8105213203b4773849b029a011400885f325a215bcbcb81770cee043a055c0ed1dce01247d880692122004c79f8011128a32ec4279095033e3614421885b03563dcc8358e09012652745fa905b20f22744055410581da3b9c034909100923ec40098f3f008a004428d89451976213c84a8843033e06ac7b9906b293a2ffc82d40ed802201247d8804502c6508a062c0491f62004c79f85170a3a422c2378a31097e1282034c0491f6205ac02280c4809304147b981ef01da0f5c02481151e7d01260249091020a3dcc07681a31dce11ec70480d5008a34040f7801102b239ec0b68cef03ea05e484c81d50a2e14842db908b274601a20eac0e902465afc4274179809242440f781591cf600440828f7301da068c77387a3124a382406a80451a9637b42bf8e892746075425183a50ea217ca0acc1051ee60694076c049212211ec84a81590bfe426400880451bda3a240bc8ee71c1202440828f732aa63cfc06a8d011a92351405393a316fa20bc251884510a203b4110934929da251428682d50eee145c39a856d0be64954632818d123a2c3454a41d58122029c41788510e3e0f9a0bcc1051ee6012484881ef0022352c0d080f51cf64ec4b0085310a521eac5c44159820a3dcc024909108f6382406a80451a0200446a581f502b23b9c0b381a1124a05e479f93a915ed05e60b3951b2a8a4b145b44159808a04147b990950092424423d81ef020e06e40ac8f3f018655120acc3b11c120354b5a80451a0207d4431884310c236640828f73009242440088d491a8a047c074957719de0484a5f93490a1a05b43bb82d520b637f439a83f9073e49541ca8a908253252c05c4115809242440228d4b02b104160249091008a00446a58e09022a059c0418f3f02f204142b641159c12012484881291e7e045423d8049212200440829600822b416c7738e091a1a04a479f9387105e04544288086825305c4024909103de00440b0812902f3012488e415982c21e5c3d18b95137214b452541298ada030c0d74115a71a20ba082c0ef008a340428b89d6814b030c4a1408382ce584c48f80f322b645cc2968a408093012405280832d89012609480a5010607bc0dc80490afe02947738551022a056479f8105276505660418816822b011400885171bee17cc79f84b30a3a422a052c049008a02940bc8f72814b020c0f780a51cf6020cb3440a59c120564041804503de39ec08a8f3f01de07541c58a75014a217a0ead06b008a20dc8bd8ee1054d05e60d1846c822b03cc08a415981062492094c08303de39ea041ce0901aa020c7b98093009201140088aeb035a3b9c07581292aaa210442592871b32216447b81770ade056428b85f3094612ec9b88e8882b301240228d010aba048c6828f3e82531544082c49f2f2d03e641f9370810700440d281a1212a3b9c3018d0e8093011402485172132146c79f86010aa207bc70480831ee637dc1eb8aa880d32e5c74440498aa242643008011008a2abc0248d0103de018c0348f3f01f23dcc0d28a7c81f33824041c0451a025322034cadd0251018e42b8d9911ee218466b855e809342640228011212a2aa40bd958d1ee501160318fb100923a240418f3f008a424470480d500d23dcc0eb89b32132180428d849f210a119c082406980c63ec47048c5f10c6018c7d88e0901aa01a4022909100c63ec40418f3f0292012474481f51bca18040f0909880d3018c7d88e0901aa213c43180452122020c79f814900923a2403481f50c0242640eb81e11ee641e4492808701260cc41e589272c0e116442e4045808a018c0248e8900d2291c0b3816d1bca020c79f80491d12) (q (ReplayFast.packedGroup 6 0x1efc16d877709d218dc3ac928b11521224265953d11020e7c1758b4f07620b6211bc5d71b460f240ca825b0bde4c4c2518b19176e297452c8259183e312c6028c3d0f7e306431c823d09d2154c89997cf169e08dc1d887ed2dba30bc2d890450f5245c49f0902f05a20ff4811423789d208f4379863905b61efc44094a105da22ac454837106e60b0c927928b125a19bc3ac84390d3106561448369003e06542fd85ef1326368c1e487e3046e1d8417b824306ba0b14776838926262034a398b4a86bb0b1418090551491090e1b4819505ee0b1411b85ef0ec2007c989870509461f0c5b596dd16e616c42448243133e166488a908f093e295433042f7832a17ec1b48aff046e17bc4c987610712007c38287c32dba2c142d88af91dd6154c88a822d093e1224265842f22a61984168957d0f4e2db45504195832a175c5854195851206542eb875e832b0da411b801f05124c4c0ca87d510d20e520cac3cd058a2de4776880d168630e40ca8300846f0da414487bf0bde4c4c38285d70ef65e7c1e4823716f22c2c6198c11071e1fe416d8285058a18dc371877709d21d6417b42378bae0da414487bf2dba110c16d823715fe2be47758b11160a1ddc9bb85530eb218dc2d8893f2f0508deb6e8369046e305c6158bfd26ee154c21a4237888610a43b182c505120a1416d96dd0bde1c14bcf83c90ef60e241b4801f0f7e4c4c3e186e306b20fc411b8c1b089219c445584cb11021b1c1d887b306ba4d3c35342378eee4ddc11b43f18bde110c1ac86e3058a0a2414287052f3e0f243bd838926261f0c1f88c00846f1b8c31b8759127e08da221c4a32dba0da49898b6b15b2090c4cf8b7326ee10d62cc85b10db110a61628289050a17bc382979f07921dec1c493130f863bb45a386e327262d2c1f8c671099622ac44083b106ba09f613e82d0872b16a48be43698bae0da4ac783c90bde1c148ba878505124c4c3e183890912132c1238395086611341f8832d0dc20a444e5916307ae37843cd9291112624a421483b315a22d2c58f8359168d10a63708283072622ac8b5924f116a10a4b3282c5162a2c4437396a288535b1420543f18e0a12243e1839e87af1d8ca688742874b419c83186011f410e7e14686e0872b17bc38284890712563c3c287c32fca076c196854e848f5c0c90484530892091cb0f812f181d0e3e5bc8b0b18720d6461943698bde0da41c4c05100ae5f921b4c7c30e0a1e141afc4890996432c1168291051a36e48b1435d88920a8c153828d28ea0b66aea86c705b10cb637082911dc90b663b1829105b2272a180c775058a24b433691df0d7e348a144c5ef0ef60a242fd8da304b64c4c38287c316ae27ac57396dd1d962e941808b23065a09141ac9473175d0d66af9963924790cb65cc91330e0a591c5d7832d0f521e9c99d8d0b2d962e7c8af94830b62154c323432d8e0a591c22483c10ec627ac3e193ed065a1aa452b93f72412113c4e5889e865b1dec99d801f0f650c061e482eb16ae0b5457382c505060a346bf82452e06591c5cf8baf0eee13bc31b86e30eb60bde338882685d7122437042d98f2a1f82144c25b0bae2eaa12dc5ef0e0a279a12ccbe326262e12121cbbf26262d9a11bc9372d3d08863ae91e08433069c11096fa83ab1a2c32741a78432069c2fd83b10766270411b8836834f08641d989c10bf60ec40d3883703060752010c7c500422a12120c493030617944aa41a784320ecc0d34239a96a2d4210cc837030608642f295da843308640c189eb076207562d2848d02b207547184237ae120562110c837043316841d881fb1449075638d972e834f27043e28021034e2a142f28836834f060c41b417996462b4458f8b37164e206c5a54159ae4a11d49cb94812e9a25fa092c8ab12be1cba082c3470a9103b6480853925fd03168ac8ac081771d8c3bd87c311b246441f3837f05be2f7499786b10f4a1d441b387d90ad902ae07d92f680d324542a6406581e604fcae48064809301a474b804901563a44039807501760cc419640bb80ae3a8c0348e971b66067472b80531ca2069c722814703563aa447a8eab00ee0c8c2838ea50c3202ea024c0691d2e02ac7488e6b2b0601246648e448093014c72880e9007605240628331064647c409082f30092214a062c03b01563a4402b8ea300aa39e40298e5100e601d41c482f326925e04423851d1bb63a943d58eac80d3031473580690336395c6128db301563a4402a8e7901da0bcc18d939f1ce503b6ba38069876202ac74880571d46015473c80531ca201cc0128e4529ce39cc03480ed12d256a48bd8ead0cd20c1c3428a5281db009c03b84311c8a014c72880551cf2539c73980ab1d220c341d8876880d3031473580ed05e601a2076c0531ca2015473c94e71ce603b44b4406980ae3a8c750846100a639440a393491082212c46488f700d23a9428e85090ab901a602b8ea300a639440a380e90c5e4fc402b8ea308c202ac74880551cf201a4bf08ead0a2e19a422140ed9d42014c728814701d202ac74880571d46190c0ac8429021d031602a8e7900a639440a480ed020a39cc4b48db32b065d1c722812502f2097c0628eac82f3015c7518ea108c2014c72880ab1d22494c0acc0691671049602b8ea300aa39e402e86591d5a097c2328286820b041472280ed2e8d) (ReplayFast.packedGroup 6 0x15601285ab00460064aef805100a618cc30d8d868093538c01240238046015401284db14be008c012861b00a2012430a805700a604545be830880ab0094308861b2bbd008e01180550b86009400c805100a601d40f2807700e218840394077804a014c00c805100ea0794401898080eb008c02a85c3004a18bc319807180ae014c88d928922210156012801900aa01c416c805100a607944b84071898e009202ac025098e0094308861b2bbe27e2012c025057601c403b868109c90096012807500aa294c4c080230eda27044ce970112b644eca9e89eb0f0204a203ac0750046273c1e980251382294c905895d11320da4bec407580e2015c03b8c8300ea06fa094c3df06b90156038805700aa01dcae88c8300eb1c0c2724025804a080c09483c1054601c403a82ee825304a401189eb133a0a140ce42038252008c14186d5033906fe02b8055262d0676569805700aa27ac4ce89cf05b61dc4908938f12be2574443889903164c5c1b4418b8dee0acc1fe8bc2825357e400cc18b003204a40ce418b831600620cecf3b03062602094c0190b2e04a40df8803040618d40ce87d0840718b4aef41bf8252015c02981bf2b56285a0dfc1bf030226020dfc129037e0bdc4c041bf804605c42638251037d04a60b880230b5e04a42ec8183030217541018a17037f08fc1e78a2b037e27e211fc9db154e2752101c61b0032165caef41bf91f65d7a094c0190c36165c039d5df1301006609482030032173c0df40198252080c3088171004600644bb85d9030217544f889db141a0f3cbe083888033080c039807100ea01dc11f80190f9e260211fc1290406184430d85d903b206042ea8023047e008c1e790f88407080c0c08183025205c4011835f147628ac4f583cf077a0dc49018a170bd60e7a1afc3730252080c03880770bd60d7c27243738252008c10181830faa0aec2f8435f961a069464842bb80e201d426485ad05a20f1c3b24203825201cc038807500ee06fc00c89df130106fe2d78171004615fc0c6896f079e26040df925512c65a2c95941bfa6a25c544b6412980e601c402b80530252066c0cf82bb06be06fc19482030a8e18cc1b9897486bf015c02880531c463bf487b8f5321d63a6404880cf01d2051c29084a926fa02d215dc023255606043ea83d506bd08fe4ea8b9d13b104a60118129255604a401187d5047e25dc0c685a507da015c028805321ee3d4c8758e990a4212a44ba914112e108fe0948171004608fc062896712e508fe02b8053047e56ac4ba423f80461dbc2778649175a1ba44b884d112f504a60b8802300ae014cb1a818303020f2409485a313b6151c4ec876f09de19245d689fb0dd227544ee84d113c504a6b1a818302e204a42d683c90046015c0298a2b071e18842a38371142d04a6b1a83c9004604a411f82bb071e28aa1cfd5d713f10aee11f802300ae014c51595ab2ece285a11fcc8724aa258c011823f1432482c510839f2d16447c15d8a22873f01542dd85b913e24824506423fa4aa258c456920300aa5d9caeb823f0b6a283c4f99209241628ca11fd25512c622b49018574825358d41e4802300e20154028805300ea0e24094838f073e577c1d190491ebe3a9c7f581491e6208fc84943a3804616d49a8953713590e7ea939300871f0f2451d896714110e269a889ab2a6e28aa094c5fb0712008c028805300923fb488f8f6101a217040a481f510c24a1c09487288713008c02b80530c5a151c1b88a1726a254dc4d443718ede4ba2011c02322b2299a15dc05700aa1c74341402380460aec3fe87fb00e2014403a807709ca0e2425187e90bde25ac168897b12de0b141e68e01274639fa15dc02305761fec038807709ca0cde38289a28577014c02880230c66186c759886912e5008e011837122ae136c52f8bd10b5245f44c04027a06e0cdc85040258f020aea011c371071e008c2d285ad00e201dc27280250fba2602012c6fd245e17cc1cf89f88047132402b805126724814382838f2fc61f0c0118027093a16b424f97e109f61b841f887c3004600943bd8a030ec21fbc1d185130cc20d0c18682f087e301dc03a86b52fc2015c02a8a3b14a6285c5048553208d0e3e02b8051071e481499c83f122ae28ec52f8a17003e4afc1b943f1871e12145868980871f01c403b84e5071e27e44c0839fafc6294c02b80552dbe1f7450b843d06d2410a1c7c07100ee2c34272437380ae014c5564371a2ae299a1b4c99d14a608f44e7435f93420f3c4c442bb80aa014c15d435d85ce250217bc05100a607ecbbf42d983f625c2161d67310010aee1bf86ce822b1c240388075058a0452144c5b32399096e0da86a3037109663c487030d0e4cec23f920904e60964bb281610996023212cd33b08fe482413987890e061a1c12c808d018603945239597054509662968c0e82634cec9048273168204c459940bf8bde02fa123c5ef0e1202fa121c50f211a423c2ff8fa8846f17bc24280bf890e02fa0cac4fb0e8502fe12d85ef0e0a08dc2238ecb2b1e1e140ca931309461f0c58c8bb714be096414282db017e0d7c62240bf980a30bc27583c90eb2122458c82431896091c22980bf0985090e3798775047a559c9858433110a0aea11bc19504b617bc989870509461f0c1c482370f0611244068b19176e096460f8c05188a))) (q (ReplayFast.packedGroup 6 0x14fe1a795ba8a6700147e690d902ae14cc0ad96131c16185ca9a81dd21923de474b8d7d056240dc1a792e08a6743642318fcd009e001440180132fa606ba009cef921b2004cb7c853304c7428413186728a67436477c803b1f9a055ca0240139f9a00ec850840320d6055c8e290a104ba098c81b90090412552c66240059f9a200c28b85330a7e4364869815708c6150477c80132142203470e8783000a156c86e46738ce640222adcef921b2118c2ad880f893e5be22adc15718b6156a3c1d0d91f9a180c86e8ded1d2e127c9e690cd2df220bc4618782901b1fac009c5411df214cc86c853f21a6118c7e685170026074c0ef8f79219203ac1fd906b0ebe5be44d840139c3a35a4576801302be150477c803b0a66436429f90d308c63f340ab8803140e4ac4ad690c9069e3a5c81b80912a9a0fec41d906b008a1fe60df90e28a83150429d8d6901e60c7c3fc4809a0120c548ad480381aa38723fcc15b01e614ec6b487eb02761fce32d915a8fd7077c66243518f4a0d423f1c4670fc3127c86643f787ee0042103c277040d04ae300846302551f667e690a102aa00ec40f8843102236640b08f5101d24d247a88fcd214205541b781208ce742846b4825d04ce09ac81b906b0ce6438a3ccc14b0096098c01e819b1ef238743cc87d3819e190e74b833d839637b210fc1c9037a43247bc833d17e621ec7c74207a01209c481b8207009a09fc871808b00e2004401e819b1ef238740498d95105e20ac43789332b6a087c17990cd0c86456c7a880ef1012103c21847d18a2e43840cd8f79035203bc86e8e1d0ae2024caa047cf8a061f2e0d490dc8f4b118c23390d3082643323c1c41108c21092039c27500e51de623d862f191119ce43b80310ce51da6072850e891754cc5ac848a8ecb1dfc2b6445982ce1162245c51d09151d7e13d875e800b00ec2838ce52a3e23bc4798005108648ec1ba81128ebf11d43a8c0e500f51d2623d93ce8e7715c41e3473584de01ca397c34b069e1d9c8ad40ab837602aa07cc4a901f1005e1bf80168c1f183c457973a83e30ddc0f884088e1750140ab814924711b363bf97fe8d0313e401a42898d9a136c36684c90d9a1a045f387290d9a1c2c2758c3f0512240c92a8b5101925a1c5dc470b8b2e16645868c3e8d9b1b348ac80c917711b6e3de89f68d9b456462886e316a20e2c11c87290c862d2431b86cd0db6131c5f3870b29462c6a385d15916a222acb4346db8b5e314437182d714c21cac27586430c6e1ef42b78c3f0b321b6c5f385f109065b0c3758be10a2e23fc47e8903244e1abc32289051262223c45d890b0aae156425696570e160a0c397860901a20b1c91d87788db70b5c36d46cda2b231443718b5105ae0e2c11c872909d6190c31b86cd187e201c39a8be70db72c6c6d082850db60b14280978d11561dac64e963a8e6b120cb6186eb0b66488c47f8e390c8a48da366c2d722b213ac2638be709061bac58d8da1050a1b6c36685008e5f0f2c1b796a68e5745645324729a2b23022390c59912751c7e0f681e701b6031a14ac29503120eaa388c5490ea636d2383ca952cf62b32379c4f12e620062373c4d509c91b662d1808909f51b3e8ac8ae68d8f2a7430746b58e6e4182354c28d2cd51a9e03881ae8d47039402446998f2a24a40d74687ad86537cb2b46839dee0ef233bc08d0cb519be0ae925a8cdb09b4636435385be1d8cb098bfb06a646a2330c37b045626d232dc78d148119663ca811c8c97060c2eb46498ec60b8403b92d28c8f320c3be86a10ec6318c3d7852f27c245c41c3889c8c675b7c64a80ba878f2fbc1e385ad8b5a1f4c5f7462d8d221fd22d6c5ad17dd18662ba970687e30fc467b45d1851e4b4c064413188a6174430c81310a8d18662e8825988a60962308c16108b104f606181610279183e37b97908bdf0b5c1d983da8bb30b1400843d78f2a5af200cc01907ad0cb600c832c804300640104241803209020acc01902b1032600c80c88baf006448645c98032272a2e3c01915b5125e00c84968037006400d45ab80321cea2d1c0191ab515d600c90e68a9b006462a454b80321a9a298c0191b7114ae00c8dd08a4700646e9434d80320d3228cc019186d143e00c97448a1b006453544fb80321fca272c0190d8d0d2600c834889a3006450044238032108a210c01908410ede00c83b686af00641ab449b803258aa243c0190e21121600c8bb488ff0064599446d8032287a22cc019180d113e00c9352880b0064202444d80322e8a223c0190c1d110e00c8b4c88730064abe44358032557a214c01925e50fc600c8a62874700648ed439f8032519a1c7c0192a390e2600c971686e700648b643718032545a1b4c01929fd0d7e00c944286bb0064a7543098032450a17bc01911490bbe00c94d685b3006489442bb803251ca128c01929a108fe00c927480df0064037420380324fba0dfc01922f1067600c932482530064a0f4115803247f204fc01922c5023600c900a80ef0064808407580322f62039c0191ac101c600c893c80af00647184055803247ea029c01912a9014600c91ac806b006401a404980320232012c0190dfa53a2011c6e9013d006601180190092285a00cc049004a00642ea898080330144012801900ae014c2a3862f03ca2602024c02500aa0124316861b1681) (q (ReplayFast.packedGroup 6 0x1948718bdd22b63be401d900d008a42841a79036801f1544000800f007b01f477c4013a5a240fc820847928f6342a007c617265e456a000cd690002003c86985430a7a004c01e96f922b603cc3b1831f0f6100f600290e1002a3f3400090d90c0202e457a4013801e434c29e8543000a00540008d69093e06d40dc80fb063e11f2007c0151f9a000486c8157000a4384300851700f6118c2af88ed11de23246c2843f001e3f342bb8e1c800314dc869852d0a72145c00a8fcd000a438401e80d1002617fc86e80830272200c00084610fc100060b080151f9a000487180658f5606fc77d400188f6013c0b0807b002a3f346b4806d2142019400d8ef9002209a44be8001250e249405a81db1d2d01b6135804f00f600547e6806d08062344835844501ca589c3349036810700546b480830212546c0d741099ad214b40b080151f9a11ec07690a1010614e429b90d30cb604243cf90e3080641ac30880e52c4e51dc13a903711ae19a4540410982c200547e684050a8103b63d18a4b01d9034600a8fcd1ad205540a780ab21423be409c8cc2802700547e6880302c201ec00a8fcd01a202e429b90d3018a3de431f8e97148e095c00984dd0fc24372068c0b9018a01ec00a8fcd039e3a5c068801321ba068c654403d9ad200ec01e88091df102e600a8005177600547e688030bf6188486e8013002a35a404181088027058429b90d30a2e04e400980ab82c200547e68d6902aa053c85080651df1004e03d80151f9a001487081f510c2219c94389070b8a15c47bc81d1039e432474b904d01721194157801280f702ac00a807b000a2eec084c621037102ce00a81b2815701ec00a81af015602cc251800503a203ec0c18cbf15c646cc632813e816702ac03d80151f9a001487080c50c024364aa281ae815700547e6800521c202ac05990d901f3180406240b38156128c00290e10a6e434c25492211d2d02ae03d80151f9a001487081390156180486c814318a63a5a055c139025e00547e6807b1df2053c01d84a315ea02ac29b814321a63a5c40180df148e0a040fa8257088e219c6a790e281573be486c807dadf2141c24f90dc80f7056c07980151f9a00148708d6922b61d8c03d90d9265e185c3bf87b10f5a0c7c29e90d302560334226407ba2b601ec0ad84a3002a00148708d6900fa434c2548e9703b6291c662837b00c901f629b95792fba10645d8407b9ad2584c251800521c2488474b84a921a614f403d4015802a436407c81dd1ef202ac03e81a91df2203c0a980eb15ea043c42281751c3901f607c807c815707740558015000a02cc084817ba2b64cbc48f410983ba3de400290e121ba15c400a90d90bfa02ac0bd80f9027207145b790c9021230a41ee8b0282eb001487081c302ea3a5a059cef91ef2436487080b321b9077607c81bb00f903e60558517002a43640ae862921ba03e47bc819b1df200ec0a985071c3a18a486e85fb05ee131c26b8257253e017474b93cd019e20bc89689a7219a11ac23187a50862438c869869f08ad03e600290e1002a4364055862921ba02cc77c817102f615c40ae8d6905ee135c8ad85ad03f6140c03d891f219a10541bd822e816705c40bd80f88157005486c800521c218c47bc80ab28ae584c07f8ef9016618a486e858f01f3141c39d40b380fa02ae3188f79002a436400290e10386071474b90c9012e02ac05980f91c3905d604b883b10ba55fc2d9817681f3033c77c80eb012e03e441d885d2a060f340ba40f9a1b23be40a98845101e043a059cf791df203ac86e936f0ae21a3a055c1c50c62005486c800521c20f0c30b87cb243a43242fe81fb15c100563bc8015026a0ca200ac47b24fe038c0ee80ab1ef21de429c85370a2e057400290e10276070c0e28e972192050c00a8ef9035243740bd8571040e432486990a107ee113cb13947721c640dc199866916e1005674b809701c611ec869810701f2004415780d30166005441d8465108a438c2ba8279214254c480440f9a1a609ec227960d2c4e01cca3b90a121c640dc46b83331639005601d8e97012e095c02780b501f220ec00a92af02a2428413f827b04e2438c6d3887f206d07763bc81390651050e00290e1094612a4bee90d280f7584c3f9891e80271fe48354005800a071c30e807c800b3f3440180050026553c86c860321ba1f8c0a197d309c63de486481dd02be055c02e8e9707f641ac13d875f01ca06fc03d90cd21c600fc158950310760114293903704ca0d3ca14900885630ac429f903682871fac0a18005196d050e7e680132a9e436430190dd0bf600146b481d3028615fc69385f30bea0d6c25c895708450d4623887ab0f2e310c1a78a4b08324f8a009c0051f9a200c29990d300265f4c2718f7921920d442ad8e9709fe053c77c872f0c2d13fe0fa8d7d10c20ac4943903726e20d3c25197dc86a33f3400280132fa63de427190c9100643640ab81f510c24a1c0ee8e97012e13fcaa6906b206e09ec1a794531c8507760ee8cb6802714cc8698005002607745cb40138a66434c33990d906a23f34002880300ba004c7058cc48ce73f3485081550a66434c002880302c2554c7bc81f510c24a1c2ad8e9726e2128cbee96c72af200c49fc9277243a331c864861515c1156e23881dd2a2a00c4a96454188060042299d54f0a65) (ReplayFast.packedGroup 6 0x5428b80011ea2001477c80e9028e4374091884f1b0a4f3474b81bd2b5a51841894027802a145c7e68e1d00023d440028ef901d2051c0918d9910c2214c466884f1b0a03549e680a71d2e023cad690e1104a437424f90cd2aca128c25b914921a5005600a802701c62942013c47b0ada580401390e3069a39ea013d0a11f9a200c0028ef900023d44025826b00c21f64866846500f500560138e1d21c2067c02290d3093e433470e8fcd01aa11ec0028ef900023d446b487492c02428403090e3002a4dec20191f1091212d40088a5511ad018685080051df200047a8804b08d209ac3ec40459f9a03540008f5108f6001477c80e9028e00ec29094bf10a658048508e7b056a0d3487140278ef206e4002c00500c600047a880ef00da011401390cc808b011400280011ea2018486c89992a6633ec03dca3121a501863178942804f001470e80930352437403680011ea203bc0228027105621640bb857121c201ec0028e1d03524374071804502c600047a8804b029a54cc233850321a611bc25980490fa61e82013c045000a00047a880a7279a018406b8e970242048c835802721b233eca9981cb172e434a013c00500023d4423d801b0e6a009a036c045000a01b403dc77921b101b600287cb109e216c0008f51029a01b474b807b219a119c42b88f70a06020c23790d30a3a1572041c84f10b600047a8814d00da3a5c03d90cd08ce00fc429800501c6058c02580490106095c91d408390b6001470e80011ea203bc04987d302ee15c4870407b80023d4407780051c3a024c24f90dd02ee15c419e90e080db01b4039c0cf1c3901b604b80011ea20534429884f01de00140718163009601b483581bf21c6548c8048275009211d423790cd21a600fc208848b1bb6202c3318127206d01b60008f51029a20f400280e302c6560481b814121c611ac13489b71c390116002819b00da433402290d908ce00047a88f7900f6438404180732999020e02290d900f6438400285fd0f9501ee0008f511ef203bc0228517000a387404990d900023d444cc884f1b0a1f4c0534073808a436403690cd0f9e0012022c565000a066c7bc806d219a00fc28b80011ea2012c6b481a921ba387403d90e113fe01143e990a10f324e1c0a59009105e4abc0398267002101ee04980ef0ae25502036c00500da18bc6b4800500da11dc0b180011ea235443b287d10a5201ec01896430ec60c545c4844f054d01ee23b964b01961d8433d82d92b8501b670e800100da438486c8517000a3d440cd8f791a121f2a036ce1d21b2145c002806300023d4407780931332213c4298d85107a01b46f68079a79a3a5a036c00502c6072c0e68e972192033c61a954d055e40dc83580e104de11d4b0f406383363de2022c46708c2436429790d2801f28c48664005800a00047a88fcd0292003c86c80451ef2018c2fd88032b1607d428b851d10ca434c2d488f121ba28c46b690cc80c73f34002800f008a3de470e90d900023d446b480630a2e1474869894f096611bc3be84550062106418f90a10f6a100ca46906a80c700045438f50808b003c86c80051f9a01140d190dd0c06387406a80011ea2052406281f503ae218caca8e96808b3f3440185fb000a00047a881492b5a3a5c0fa88631b0a4f3470e400f800a18540b380051ad211ec2b687650a52003c33a831e801f059c007847b0eca096c3b184051cf5003e0b387491f9a00047a881a3001d00167e680011ea2438400285fb0bfe180486e90d908f6068c0b3856d001f3de428b8495109e317c70e40059f9a200c0008f51029207d443088631b32361400281210016029c70e4005800a003c28b90e100023d4429090d3008a3f340a4880303ea219c0258063280a00047a8804b1ad20054871826b139a428480486752bd101160b3803f0089018e0b3801521c611a4022d3552199005619880011ea21eac8918026801f00047a88fcd0292200c0fa8af71c3900160008cfb21b23f3487080011ea205240318999092a002c7bc81a321ba387441280d5272a218a000c001002a00145dd8045001e2bd2032c8031f990006022800f000201ec00a8fcd02c2019497f8617161e04fc77c8f7901ce053c31f950b1d2e03640ed906b2192006c9704065808a003c032856915e901960228001002a3f346b48065069e1eac03a87a306fe40dc87180cd06a2456c026825f21a63be4232803b191d01963c08045001e000400a8fcd2142100c83580650ec61d848ad8ef910062424a8588d701d64e0c6e78f7880cb05842024045800200547e68005008a4382007c001002a3f3400290e1001e01162ff860121ba43640b08748801f000400790d902c2566400790d900ca003c86c80151f9a200c022807917ba456c77c814f03ea21844319287108601b40418413219a142c31090dc81074fe4000807b2af24494188808f018202d474b406d802a3f3477c814f17ba1e0423880011ad200c407380fd01fe04cc9f1810d140603b4036407982c2000400a8fcd1ad2185c587813f2fba01e477c8f79006200a407e80ff0f9a1c0c3be8d0b0cae280c9ff801900db46fc46b4045a1a600547e68803001e4364310806521c61194022814f01563be45ee915a80cb058400a80651f99011600790d9000200547e681f510ca011430b8b0f016501160b080151f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e40bb818d073e1fa49b140f98e2e12343e286e101f213e427b85c881f35e148ac8717091a03e43a7821882032d4c0d740f9900a1ea417887fb17fe0d241a587c50e2e12343708383151a0fac8608fbf020230742bd80f921890406109810087071c5c1b9c48d0e9d0bc61a587c50e2e123437088050f3a12bc10982f12272485c610837285e32ffc10984f125e2040617880f7020206ba1a5c3830702134216cd1591be2308a139c3ed236105061bf814107824cd2100c41b09f20b620a0c37f04d605040ff832128421d220a0c1ff06425084acc837f03fe0c849f694210fee1fec3c082df0ec61ecc1a486b10b8e111c0fc9457028107fe1bf83c1136904be2e987fd03fe158c0fd83e70402333c1a5847d2f0e468c09741ff83f6158c3fe85d325ba48143c28ba103fe31d2097c7fd2f0e1ffcb9780e106a504268ac8acc82070424904933b025e09cc23f40f5836a06e408180f488af4564b28445389e61cf42a395af2179113e8ac8ace8893595c164831487f31fc4b61432987660dbcab09246862b12b425583150ca9092612484490996012213fd62f07f609fa185c8e306160ca41fc840320b90bae38282ea889b053c0a98fd2888b1604221444199665f2221fd0f521fa18047ed40cb89d21d64065443b845610e2212c5b711cd108e3b18632821f1db4087441980125c72208c3cf07aa1b3a207c68b0a690ccea2385cb06e20cca011c76f0b86008a1fbc62700210f7673e83f51cfd0f0e7d48f1d1d76147c7d2439d957231645674029805e00a4494805286f71dcc57443718ea60ba4080837086a74c8c02043518ac61754b27433d8dea354a199c78d13a50cb61e086612cf20bda150c6d50d22541c150432986da0ec41ff88e2864f4bec10a430b91c63ed41fa83fb209d076e3e481da83431d8c185874282cb06840b24315acae40e4b3b40f581ea0c7a188c9ed06a50306060852a86032c142d98af085fb2e942d98b9085b3126401a42b58ffa2f441ca4115822a49c2158d15916fd03f62b180fc852f051c01d428199723d9213fc3f31f8909c63fd851484cf099c1c3811b25f109ae3b1932f0e3a33b2133c4d1070a0b84115832684c709ec467403b809600ec65742599e060bf4807422f8ef61fecb73421f8996131427242078e1231920eec49d0875076eb548a96820b1d4c08241b38a8e31bc74990bf153643120c9c3a71bf5061e0b4830682ef189c4034175acba201a0b2c1a30691058e0748bc082bb0c6c964415b82ca59f20a1c6d7159d05061f6945a82570ffc0004127a182141c7784123876e1c92088c9fd1b1d043e345870c821b17ac084c45304b256ca07ec1fb0baa2eea076c77b1a7d03ae2bd805281cf375488284612219037e8d28291071e0d9a069c0df01a622fa06fce7d01ae36b2068c73f1925033e3b186d881971efc42640b98f1a1c4205ac7c50de502ce1e8830081570e2c6b240978e960cb2047d6ab17f1020e99d920904e6114c12c854706b61c0c26191c70f12460c040951280fb1df433c407b8e8a347a03cc075175101ce3de844080db01340c9406b8f8e061a032c15d1435018e62482891861018602a8a92807b144c39f8747089e1eba013cdb717c9005639b8ca480271d043a58548801f1dfc06187b0800b158c6674001800a019400a8001002633ec3218073000b003c00a90d900023d440028ef900c6009c74b80011ea2001477c80e9007a01847e69401108e20c4acd8e1c80c3003c2fd8061007a01ac869846f002a43640008f51000a3be40748147009635a40718deb0026145c2aa92d108aa253c25f90cd081e1bec3d092bd084a1b8402488c702d2212c850811104ce235c14b906a80d7005486c80011ea21474009c013007b005486c8005007901860138e97002a43640008f51000a3be4251806100d6434c28e839c80d7003c00a90d900023d440028ef90966018e8708cfb0bfa018a030c00f002a43640028ef9000201847a84027802a4364007802721c2037c3008fcd000233ec7a880051df203a40a3803b009626644278853108601b491d806b2df2043a035c47500d501b600a90d900023d440028ef901d2051c2ab810e80c315542ab93b2804f003c013806121a501ae12b826302d20122030c01521b200047a8851d067a005486c80051df200040358f50804f003c00a90d9000a3be40008f51004e0184035cfcd0c06018e86e849f2df24eca030c4c1008b072c9b04027802a43640008f51000a3be407481470a2e154ca8490cd021e211c46295bd081e296a007c01521b2001477c800f00fa004e0008f51000a4ecc77c400f802a43640008f51000a3be407481470096145c67d851d21a6004c0878847004e5414007402780023d440028ef901d2051c009810f109623dc00a90d900d61582009c01521b200047a8851d21a6145c00280132df1005600a80271f9a200c2fd80011ea2001477c80e9028e07d44308d99128a1854310851721c24374290959121a6433426392d0804f18bc00ac005002a5b140008f51000a3be407481471f9a38743bc85170246213c6c28045004e43240e48078808b0ca47e6402788f6038c0b5804900023d440028ef9028e009c00d8075232a13941838011206e40245e9821f1d2d009e0008f51000a3be4850871311ae09d41fb4015804e067c0138e1d23f2) (q (ReplayFast.packedGroup 6 0xc72047c05300de0e1c3c8808f0c3e0bba047c7c524b60f04153831b01460c72029c08f0daa1b7c146805300ae070421a4053811e1b7c148828d0306014c03785e702ee1f143c8857b063a06ac39182a6811f1c642c38a1d0f2201bc3e287190b0e10d4b02802b00321e9c2c584930ff60894047888907824b8a249c06f0f221c642c396050f8a10d401580190b16124c3ce837f070e0e149fa89d318861c7cb4483e88b0f01bc3c887830b0e110a3c1c5cf0bce185c3e284a48e3301bc1c287c50f22111438c96db0af60c740d082a68e331f14070878302ee1c6437047838ff60b421ced1590739050e8ac814282ef45640bb4301a2b20c0217ed15905f91d7e8ac8ec28d9b45643664063a2b2018a383d1590e0d1d3e8ac97f68473456411c4219a2b208620bcd15902f1069e8ac81a68e97456465e4743a2b231aa3a0d15918b91cfe8ac91e68e7745646d040aba2b202aa39bd15916e91cd68ac8b3e8133456404c472fa2b220da389d1592df50c4e8ac8312814345640504711a2b23baa0ccd15903311bce8ac8f9a8b3f45642cf46d9a2b2225236bd1592bb91b4e8ac8aca8d4f4564658469fa2b25dda349d1592eb11a3e8ac96628cf34564b164675a2b259ba339d15926ed198e8ac8e6e8cb745647144657a2b2386a32ad1591b8d190e8ac8eca8c7f45643db4633a2b23962318d159252118be8ac92728c5345649494627a2b226ea310d159137d185e8ac88068c2b45646194611a2b2265a300d159189117fe8ac8a608beb45644cd45d3a2b22e0a2e5d15916ad171e8ac8b728b8b45645b545ada2b22c122cad159162916168ac8ad08b0745645594581a2b22bfa2bed159172115de8ac8bc48aeb45645524569a2b22c9a2b0d1591515157e8ac8c3c8abb456451c455ba2b228d22aad159173d15268ac8b228a8745644f4453fa2b2279229ed159157114e68ac8ba48a6f45646064533a2b230b2296d159169d14ae8ac8af88a4f45645bc451fa2b22d0a28ad1591871144e8ac8ad88a1745645af4503a2b22e1a27fd1591755138e8ac8c1089bb456456444d7a2b22f5a261d159161513068ac8bde897f456457844b9a2b22c6a25ad159184512ce8ac8bb8893345646274495a2b2307a245d159170911f68ac8c4488f345645f14477a2b22c62234d15917cd119e8ac8c5088c345645db4431a2b22f32216d159186110a68ac8c2e883745645a8439fa2b22a0a1c7d159166d0e0e8ac8b3c86d745645a54369a2b230aa1a5d159158d0d0e8ac8b10866745645ed432fa2b2305a193d159175d0c1e8ac8c4085e345645b342eba2b22ff2174d1591809089e8ac8c00842745645f5420da2b22cb2100d159173105d68ac8bbe82b34564502406f80de5e140ac96db00dd05668ac84f709f217243e2806f0bce173c2c384a5100d03e606b8c1280df45643e28175183a0b4c07c815907620db403781db04021fec3834205a2b22a52100d159159e456454a85af07b604120edc2e92e165cc4177858506d101be8ac87c502ea307416980f902b20ec40378105152a2b3c5458771271d049e8ac8aaa80df1e743c88159024e03e44538b170f8a1e9c3fe87fb2e4a10c4ae1829b0b4a0bac9d6806e82eb1f143c8879d07ae16940518175044e076a0bac17501121e7427b87a72b865c920bac5a502e906ce8ac84a502ed05d627b815909f217243ce87910f8a0f5c27887530f4e028c0ba81b3049605cc9d781dbae4a2f5453c41b38f8a2d6c3c8836b07da1f9c24686e082eb0c1cac28214814713dc27c85c90406080417780350362028c30f91d682b30eec07c4105a2b229da07cc7a7020a03e43fe85a502ea06cc0b4815903b6060c047c4350b1e023c2c892490ea65b2c36f83e5064d076eb4b88a6836745642d2817501f21ff410982190f521a4c51280c482eb1e7407c85e70f8a16943c883d70ffa04140dc816902b3496c15341278f8a13dc47040f9a2b21e743c887c507ae03e40bb81b722b203e40bb8807042608643e2879d0f52060c0ad8159114e0cc41998b5b02ea16241a181db21863bc47a48127064505d60428183099a11bc1f681db256e06ca0acc10502b201c41534159a2b2056c07c8174820b456407c87c50f221e743d38105100e05dc0ac820d2aba0bbc30f8b63037105668ac8205030603e408281770f221f143ce8929042608643d487a7183a274c27b85892bd22d6c509815907da25620acc8a7151a0fac9f190c121863bc428382f0820b45643c887c50f3a08144948213043203e43d487a706da05642c1857f183a379cab5834514960414aac8c6f03060e3a0acc7fd01f20cbc2f18158865f45643d4820503061ff4109821917fe1a4c06242058f221e7410281b70f8a1e54af442f1a2b231bc5f54205a2b20d2c07c817704261e443ce87a90f4e0e0c3f382052dd60bc2102d15902ee189c102958909f257a45ff81ae840b09dc3e2820513a2535498180292bd206ba102d15904ee0cbc60a849704321f141b68205005216547838035041259fca5c8c6f071f29bc5588a8f2bc229fa102c7c50b024c0c1a1938104090e0e8ac834b01f205dc3e287910f3a5e7c36a86d3005257a415188890d4d0d2e8ac80f902ee09dc3e2879d0f4e15f42bd87e5183a0834aae959f21960a44178842d071d0bc60c38205840a06ba109c42922b2) (ReplayFast.packedGroup 6 0x1e9c86340bb8f4e1ea4863846b218102de6ae804f009a42fc81a8915069e0824a3e867d1885003601c82f301f22084715800d10e63bc410e831b200d002e7d18fdb06161e9c7ec82690f523f4c0148ddf01ae00e405b8cfd00b60a9c05d8f230096053407c8a3d0016024c04888531ed6398454f811503263adc9608fd6822b02dc179831b052e3b0205dc2a706161e7401487a90f4e1e4467e8a7b01760dfc18e8c4309e604a205dc30b00b63e8c7ec82691bbe00e405b8193071a3e5c02680bb1d8206bc22687c101f2024473040bb82be33f432c40b58ca60322059c75f252e0e72041c2590001009601281090d1e02cc04187fd17a200446eb80ec810702cc012868f0106241408486b70d12293406480b301062414012868f02121adc3448a4d073e04143b09153040a1c1cb568eed06da07bc2b08ced1bc2127c12d40b3804a1a3c041890502120414376834b0dc61c3a041c083018a1ff419788ab020a00941f8820507ce1a3ca9e8011073e4d3c44482df0782098c3514083913602ec2d780b5060a045c041853d031a0452041c6790ac216bc0128109020a16c42d985830aea059404184dd0eea0d6405982b906961a24526839e810712240414165846a482422b41178ef616bc236953f02c902d605d88ab016a14f42d885b30b0615d4ac783e7016a14f410280250212041437681172a7a0e7c093837f05be0f0492289b50696085c3ac81d4816b08142d780250212041437687c3016a1e1c0cc8583003e16dc2ba97052dce0f24347953d00520e7c3b182df2c9a1a2435b8935049a477411a836716260d342d28242833304144f68220816b08142d781050ac2220448e8171092e1dec0cc85750b6e160c05a872e83331dec21a40bb817608142fd891111fe049c0cc86050aa6160ca09853d2d860cdc2ba41998626124c3a9971e8177244405d82830b06049c0cc9154850702ec29e8105071623fc4558127033213acb6185730aea1204382958f07ce54f41cf809710910886a9e839e8177244405d8605024e154cb768582817702ec2ba877b0b2e244447588ab024e5c9c2c185530c162f2426e8701044108be3bb8826844307bc01281090b2e5c9c00f838b0bf604143e1868f2a7a0e7c3b183c113de0ee49d586bb20c502ee2cb89111156041401281090bc645042c696ab0b06007c014812702e2154c1cb860b07fe42ba012c0bb004a136c8c884c90be500968c885e90aea009410280bb0a7a136c1d187fb069608841cf84230ac20b6c3de80c5024e191c27596c30eb24ae426e4221a32217a42ba8025040a02ec29e84db018a049cb61890324aa54f40824025844200941cf422185e6032205dc0bb084e1fec1178b290b0615d40828561004a45fc1cf8d9b09b902eeb768583024e1bf44c38283040a1efc3fd81050cea02ec1cf82d7172622ac454877b045e221c110857509ba1be43508cd281771fec26d80ba892706343a5448f81b6333a211c7fb1652108a167c2cf05450eae14783ab033e0c64185442b8d5a10ac59c4445831a2002207c385070e11fa188c7c528420c421f0c7452f0902ee8c886470175015627a8055012d0ee60dc8bb3035d032e31b80ca87230e44b914399811202042b385aa872b16d42dc853686a7366c12243158d960c52197ccd911b204243fe945f003e0e5419787fd28be007c07293da865f1ff43478010849f093c1aa4327a7b6004218fc3532e5d0c661dd92e500b6064a184c3d120410c161f0965e85c7596c75d42d38f3a2bb2097c7fd28be158c3fe812f17d90ac63d980290f59099e1dc8266843f1d843558cec83fb0b5418241b38282185a0b2c53d0b6615d2075cab706b9028683a83fd214901be4a18164800b17540fe80048083010430985af06fe00a43c8879d0f4e05c40ec850d02ee1b5c3e187e50bda24a40d19309034a05fc18486a92fb659fc03782d3230e085c07a80a1064e0b6c15840a196761c9c32780eb01420b6c2e940f588c20b6c24540eb96760752037c7c30d52015437082830b2e0db4321806f01d610a429b8369086203d429940eb8cb64ca427588ff11fa240c92a81b30aee03ac28541b389d6120c0d98495065e2cecb9141b38cb603ac158848b0ba603d63ac840e81d71ddc9458759064e0f2c1cc406f842605d4178852b1a2e089a029c5530d5d010630980410c2e00a418f85f68083184c5ff87c30c2601040298c1d05c60b9402a405387824bf424786a9011901061e087e50c2600a40208097043e17ca020c7e925ca1e743f287c300521e4460e830f134a06ba014c0eb00521ea43ce879100de014c2d280410bbe179c07a404187820c640dc402980a601bc01485a52d120f0417782252bfe06d40c1919900825e7a014c0eb00a601bc3c887a9078200a4b0280b5069100a603780eb0f221e743e2844500520f040d9831d0e6a0a9a0d9c7c509ee17240d9431f899e1b9a18cc7c506321e5418f84f1069110d61f39704862f0c5cbab41a18f8a1a0400c40eb80de03ac2d493ab0c36581417783c1014700ac05140f58f8a5aec07a8319034216240d840eb80de20141c28ac2811f173c21a4053891a014c5ff806f011e03ac1c3838527ea187c2c88225230903ae0378033005606a40d580a3844a126a047c05300de0e1c3e28791011e18ac92d91d70356067c1538f0701d6))) (q (ReplayFast.packedGroup 6 0x1cdc1bd86d881670324854803903de01c40b4819f0166496c0be8060819308641c183ff02a23f6c0cf90f90166147c2cc8113108e20c49e693cb1d3902ce7ed81fb0e5d017697280c8807303641d889251fb605a401c805d065e187487e80e301660102071c05b08fd017601c80d9076224945ff8fda8073004471380d9076224947ed804d21ea05a40fc803921fa01740e181bd1eae3dfc28d814d1b2a28bc660405d9d3a4e8c5be84a906aa43bc23791948073389c01c804d21ea05a400881c10396071c7bf805d1d3a30947ab8b7d029a0afc1aa80f908be465206cc1eb2151035e445958f0f0a5bca066c5c9054502eebaa81b0816f0f54082408d8f0200541b0800f1729021e3b0806280d7372414040698ea6076a033cf5706463c0a02fc0a1218901363bc80c308f6038c0b5804904ee006c153404b8e761b3c1ea84b28077119c01bc3d508ed00363b180cf0f5e11ec272400b8616000c0058037009a01ac033808d07e63c7475d92cb035e01a4025800d0075012e001830b001600dc026805f010e0232006c0030616002c01b804d00ce02341f980110f5209fc78e8ebb01d2012c965806b192e0bcc0d781b900d20fdc633800d0aa648d2046c06b1bba3e847908ebf01ae012c0a380010f4e3f2c134828680cf0c2c001800b00d6019c0468fa104d200043d38fca811b0c2c001800b00d6019c02f808787e600443d38faf232e097c8af8f9280d7021c1f980110f4e1ea40358fae810f00043d387a91f9601ae235827e80cf002c0268c97006e000c18580671bba3e847908ebf1f92035c02580e9028e48d4000851b0f523f12033cc9707e6004478e8ebb25963eb43d4804b01d209fc0b1851b0a0e0b8c043923480bf002c0268c97006e000c1858331035e017c1f9801119e63c7475d92cb0f4e1ea454f8faf04fe11ac03580671f5a146c1e18cbb1b82021e24f83c480d71e9c7d7879d19e60dfc8cb825f1f260d148df8c1d26065cbc8a990cb082a1722033c0691e3a4b2c75d8c9700ce3702034d5ad1dbd019e78e8c970a3a3e9c03380cd2a1a3b7a033cf1d00964b2c4358eba80bf0cc464b8ddd1f423c8475f80d7028e00043d387a91f9609fc134846b18ce370428485170a3a146c7e08fc314623f22026c00b061601341bf878100ce33e402f800080cf0c2c001800b009a1e041bf83f3002233cc02fc79d07ad0136153827702b90106012844e806f013407d800b000601041f98dd900220c2c0af8791006e0dfc09d813f039e067472e8b7d07a20f342e540378616000c02083f3002200a4026800b19e60e3401b83a70f3a057c0c0818916b60234035403787e637643e08e5d006e2df2026c00b000601041f98cf300220c2c53d804c80830c2c001800b1f4200046ee8cf914f60104a6d8e5f039e013615381af02be387a020c00b00063e84000830b0f4e3f2c67c8a7b0f3a057c5ad89b9264e0d1c7ca806905563f0c342866914e5002e00183fb07ea002c000830b0082057c3d39069071a407c12f804d1bfe035401c8d3700ce1ea413f887928aa0b4c0e997928083000c1fa83fb00020c2c79b87a720d21e740a4800307ea0fec6ff80d5001601040fa886710ca00e469b806700020c2c34487a904fe33d4a91825704be3fec80f91bf04124c0cb9790cb22a658fc50885c908261e2c33f404187ea00041fd830b00821ea4831404187ea00041fd830b0aa2180c1d2906500be3dbc3d3906908d6010202fc3fb07ea56b40d183dd1db210dc284849f20bd01060a4804b01aa00e404980411062017c91d404190a6217c04383cb2c0d002e00183f507f637fc06a803900020c2c3d387a920d209fc235815700163cdc02580b70176180c83280411ede06bc18d8ed104ca194205dc04b05e607d4a02886304ca210c7fd934906363b6205bc15720ce0e9428d8c808017000c1fa800106161d8c3d4827f02ae0fec3d3906908d60e141bf87911bfe035469b8a451886145c00583a51901002e1bf87910ec6310c0e9853b0201000e005830b000602dc20080d91aba386400080390176016c0c987a92182055c3c887a700521e74863869904d211ac07c809301223ddc7498eb710f2431205dc04d009640d41c68f48816f000c18580b707ee06d40ad81b8816f002c82e801100060c2c00687a920e2180c63080b701761b5c9cb87a7093e2ce44bf40bb8016000c82e830b001a00443d490710c06318415382a30416525c24f92b4816f0eac397400d86321c4a001c30b000600443d3800320ee0c2c00683f70229003605b800300220c2c3c88617001a5cbc3fa400d8006002c82e8011061602dc3d4907102ae003470080d5007202ec079855e822b0c5c15340f38aba501434a82a70462185205dc0110c2e1f943d49071070e0dfc3c88d3b0ec6180c0128c610dca01045c081e31ee23ce46df80ef20de1b44a9940b78a1a0c2a027c63f19c50036001801106161e9c3d4907708d641c2001c00b0616100400080031e9202ec0a4804b0802000406c800d022a045a006ce19200e09840064003801610040008e191aba03643b182f30616045405b90070176000c77880f3061e1ea48608157001a529c0279035217e2454721400381b20bcc0a78003001902de185800b0802000408a8763061a02dc05d811788020c6c778814f1c320364006411584d2) (q (ReplayFast.packedGroup 6 0x8d4051915d1116019406a82b31106480406cd6c305d1035615e83c1061500de0848059091600dcbf584610faa17ec30b84950b72016424584770bde14b41e082bb28424cbc5ee8b3522e2152a01bc037098e157a01bc4770faa11e40718059091600dc06e80e108c21bd424a85c30ede1f7c4ad913b2a7a14b40d995ff01b204241e08661000203540fc82d1002200e415681cd03923aaa06ac47901c2118437a84950b861dbc01b87df12b644eca9e852d07825d2c01b847901c2035423040e381c2118437a84950b861dbc01b87df12b644eca9e852d2c220422070c10900b2453c24540dd846a042424a8059091653148ae824b08ee03648a7846081b312542e1876f00b2122ca62915d0f161bd43ef895b227654f44a8852d015a03543e291cb09ee57ac0d040d58dea12542e1876f0fbe256c89d953d0a5a042421484ef175a0f0491680990abd019e2e78066819302fc084405980b202ce2e8810880b30cc402c846108ce0f6407a8109092a1ddc059855f28d610a436285bf02e203244ad96110a5a33ac17440c991be11da059c05908ce125423080b305d21ddc2dc83d90fb6258440c91548167016423384950eee16e423083d90fb62574474810905d202cc63980cb22ba14b4697847c81670ba404c855317925c2423c4059821202fc23c8461092a01642ed87fd25ba11dc40d915c80b3157c24a80590aa60ba202cc0b10abe042405f847908c2125421484830eee0cc417480990e420dec02c88fd22ba10cc06592d508f902c6b6e8108814f0364a6040a3887a1bc4058408b863e0374b9740858d261f7a033c18303d101763b785c480671dec3f7870511b20cbc064803311b2017424a803300ba0b142c0403391b21dec3f7806700660cbc2ec870513dd00ce06a877b24be0214a6080a70146019c02e87ef0e0a236401980e1087a44348218553047a2d92042c0d5014e028c033805d0ef61fbc382931911b200cc04280b30116443421e80e8816715bc04c4085810a022e0518553014e1dec3f7870511b2022c21e8bbc811723643bd87ef0e0a0174033803321de019c02e877b0fde1c1446c925f065e00cc05980c88067497ca8c845d08b600cc0458889049d021606a80a700ce01743bd87ef0e0a4c6446c925f21ea038c074843d221a546422d8ea5010a0abc19340e99796179c55140e381aa43d405380670ef61fbc38288d906f60c141e68b8e81c32d741e8930481ab1dec02e87ef0e0a236406a40d9a7c2094a06ac32f14d1029e033877b0fde1c1446c925f065e029c064c9ef0021029e162915c81470cbc92f851500ce01743bd87ef0e0a236492f832f0abe135c00f843d014643bc053868912a6477c49c86b701671c1415582af20860a8475140a7a22603b434586148147017446c832f0abe007c3bd87ef0e0a497ca8c845d08b64f4c019842b0f6a58fc30a868b1329019e02e8067003e4c642d7925f0146165405386890d1603b41a140a78cd636344a940a38ef61fbc38284be8123490487740898bce0092033c8d908ed017698c85ed0049006e01c801b0146568200dc3b10112019c0dc859700ba389c0518fdb07fe42a40b880391d3a006c29e820500824e8c5be85c10c1d006e2d0857f00360312033c0891fb6389c06a80a307fe42a403382f302e200e408c81a3063643e480795a11d3a0244053882f10663614428886f1162218c9b283b5207a4c9c7ab8149104a01045be88150d8e0b7409040a3807202247ed83ff2152019c1d8817d0146068c3b486a900c1028e01c80891fb60ffc854806705e63c0c0a78e2701aa028c0598f572692211c421883110c607d4acd8e9d03ae006e00d843e81673f6c06a81d308f611d487a843f21d2142448440a3807202247ed83ff215209ec05187511ead028e0448fdb1c4e0354781814f07fe42a403382f300724d2442388431062218c0fa80d92b363a72044c06700720ec40cd8e271e06583404481c1037a06ec21c90fd1d3a3d5c22f88bd08de43ba044c3b10072019c0cd960d1e06067c17980890bf6121c87c847b21ea054c283859d02250226044819b00ba3c0c713803901c2019c1d891810cde42a49f68f57149e2e9c4238cff1d390226044803900ce066c781819f21f20384179856f05de294487a81530a0e044c42588b30b3502260cd80670762020e01980a280cf019c0cd805d0106086405995f680cf3f6c1ff90a900ce056c041406780723f6c1ff90a904f635dc1d88033005e0e9c10c95f70192022445393f506621e04071871300ce15940744067a1ea10fc4bc81d321f211d40d190e91e06142403340e384f6021426d82d081930ec401c8fdb07fe42a407180c881d31e8c0ca40e381ca143cb2e40c987620e9c14680391fb60ffc854827b1aee1c4c071897921f203940648049093a30ec9a740e380723f6c1ff801b215103660eb80dd047e10fa064c28d007235dc0ee9480816700e40cf81fb038206f40fb90f91c4e1c4c87e8e9d0bfa4e8c87a84a308f60edc4f740839e0600e41d880b301060be413a82332152032403881870f021972064c05d076202cc10c83b30a723c0c17f82f502e235d4b2e820109fe259c020823924be5b9411b82450aaa10942be40b380ba05c47818e2701660ec40dc859704320e0cb2e820d0a3e259c1cf823924be5b9411b836b071e) (ReplayFast.packedGroup 6 0x474429284330676066426e94c504ef03842ba4187824e0acc13b87c70ac20ae43b182e1055e256c90082bf018a1dfc25780770a7a061cb618574857f0acc12f42b9824e0aac1a582770ac20e7c15c84e709d64bc429e42b980821dc43dd94bd12b60aba159c1270ac20aac1a580410ee20f4c8f4895b0f760acc1cf94bd05aa257431b827725b613a429e94130b050ace13b802507de4b92157c04107a61dc4a1f8104855702d413bc2ab031601042b0877107a60aac8f4820512be221c13b872f020a011c22b8d2f06961b8cb504277804a01043b883d323d2258c45d895d0dd20b6cae984072a721c341b6839f0d121d8c52682770696160c06581268557158410282db00821dc4155938f02090aae2b0820505b600941f5804107a60aac15e83fd055e00e45e18121113203144ae976f1226482c2ba85b909ba05a42c142ab840a158402083d30ee2041437b972912be221c8ee823505550abe11a818b0557056c22b42a187060dbc2e3401787c6005a06ac70901a900de384803681171c24045400d801a005a14bc709063d087e10f801684cf099c00b4283859e005a0a0c141002d09fe38489c684fb186400b41778e1205da138c271002d048e0918016816302c400b427b9142005a13bc7090d99033e067801684d71c2438342658e121d3a131c647002d0986384827c8043008400b425f89b6005a12dc709073509664f0801684ab1c243a142538e121d02127c7090c79083e10780168493378c00b423f8a9a005a119cc4d002d08c66238016845f095400b421d8e1236fa105cd35002d0826631801683eb2f3c00b41eb8a1a005a0f4c4fb002d078e268801683bb188c00b41db8842005a0ebd5cb002d07561db801683a7129400b41cf890a005a0e5c7090dad07061be8016837b2b5c00b41bba2fe005a0d9d75d002d01fe03f801683435c1c00b419d8896005a0cdc447002d06666418016832b1c9400b41938e124eb20c5c7090d1d06268c88016830f252400b417f8e124d3a0bec70927b505ae9ba801682d3390400b4165a56a005a0b1c8d9002d057e333801682bb1f7400b415b905a005a0a9c7b9002d054634d8016829f1aac00b41498e12185a09dc6a1002d04be3fd80168243201400b41178e3a005a08ac71b002d044e38b8016821f1c5400b41098dfe005a080c6fd002d03ee37d801681f31acc00b40f58d62005a079c723002d03b626f801681d3135400b40e3899e005a070c4c9002d0376166801681b3136400b40d587e20cdc4f7922880df066c03740bf8dc6043a05ec2d7065102ce2e0879280cf07ec03340b186fe09aa051c7fd300d02661b8835680f70f540c5406587922a2202cc2db045d00ee0bf80bd2bd500de6d284a0802f042403d80b308c200ec2af805908520ecc296803708ce005c24582e924ba1d6415d847c802f01ec1d880b308c20ecc2969421002e0f2401d855f00b210a401b8467077a480c30b82e901325bbc23c932f265a2f7415d8249193500de059846100f60ecc29683b10076157c0328059085200dc3e18785017e17b423c847709061be4174809923a623fc32289ef09565cbcbda84330d52015418e84e1154101ee00b80b308c200ec2af8059085201ec05f83e508f211dc24580a3110101ee0598461007601942338617000211dc2f783c10a59005e084807b002e00ec2af806500b200dc05885ed218a030c174809921ee06b4064c49f194501ee00b80b308c200ec2af806500b210a401b84670c2e0f3c39690fd021217ac06c8478802f02cc230803b0abe019402c8429006e0ecc29680c908ce185c1e790fd1aee005c084848b0bd601ea064c109016611841d9852d0762019401b80b10bda573c23b915d194e1fb490f848a816302cc23083cd08ed01ee23c87712f4a0ba201dc10900ca0164214807b0ffa00ec2338477266e256c90080b1006e0ba4275895f0c8a1bdc2ea81fb098e11e42418579095a05c405683be816301ec3fe803b00ca119c23b933712ba226401b85630efe02c42458771021217541dd8649030214b4595852281635fac084407b806e03f4084406580b210a401b806508f217042d98467025e157a032c0590192119c084869f0b5e00dc2b180652fd604dca20894700760ba4230915d0866139c3b6920b26d6256c34487312c9a14b2032c03700b210a4064846702121a7c2d7848b0ee2019429682d50206457431c830312ba4b6c17440658192119c24580590d3e00dc08485af0ec6040c26684d322ba1394366868920da11da02cc109291e00de03280370192119a01bc0b1085201ec230803702e201642458495079e1b1416b852d07821984a1082e912ce0bdc2af40b1806e060c084407b8212060401b4065806e05c424a847900f6119c2e18065154e10a2032c065031a00da03dc05909160c14032c479006e05c424a84610212019421485bd0906519447e8903240649544b080b108ce01ec296953d08ed01ee02c848b07ca00dc24a884900f6457466e888a81631dbc37a83cf0fbd01960c1803780b2122c01b846700ca157c19783e50211019601b846700ca02c42144065806e119c08480e108c202fc23c847700ca14b4a9e80a3915a480c06c4065806e119c05f847908ee1be40708461050a0f3402c848b07ca12542d884ef0f0e1f0c3b182df06fe506c3b38755023e)))) (q (q (ReplayFast.packedGroup 6 0x456c060c321194102de1af83e8814324bc00a409d82ea154c2bb409b84aa16b42a283828127132c262807481231bacb2b86b70d7a1a24bd484aa811b096400a408981120622045c09d2aca026c0e940779eea4e1c709405b87ca0052027c1830029009e0d7805b00a1004e00a80770b4a02dc0f680db000a01dc0d4801315f635c401390ed043a022a013c00515f63d547be80ef016e01dc0d490f301920532009c1ed00ee12dc07081491eae3c0c04890f52766142424f90e8800b01dc05b801503da036c00281ab0352023401380130a8e013c0a480e1011727144e4815a809f573c4e24027816e00540f680770356036c01386e5052e0622013c0b7002a07b406d8531009a022c03b8005035606a404685170292013c8628f771de23d2470c81472f02024c9cd80270ade19b413680e1066a12f2027c77f030e037405080e1009d023606d8517199e013409e8000800b18ac002408b802a030406181ed011a1b940458188811b01dc05b80c10aca10e40d480c3009a145c0a190c51eee3bc47a48e19011a051cbc08093004e4e6c336826d0b6616d419a80e116c1050e2fd80b701821dfc02681430292061c39a818b829602820c3c5d7032e08620a5c5fb01c218fc23485b30859050e03b80b7018206a40268517027b3d5c85493591e0503066e185470bf601dc05b81ab002a07b40fb81f9091e030485e846f01af016c02440c18a8e11cc0cd80d7029101de05b801503da036c09e90f71eaa062c28b80770bf6050c3bf81f7018243ccb27848f197613d40a48eff023a066cb0581e2818317ec02680c30a62429486283fd21fa41d40a480dc80ef062c05b80150a2e04f47be8f5503da036c060804d214a052c66088551146061c03b80c30a6213fc862825707fa0ecc389837920ea328433091bd1969030600a80b703f603040c5c13d1eaa005405b81fb031e1de4879818b21da1474271418f816e1de4b078015027a3d547be80ef21ee43cc0c590ed0a3a05342cc8536831707b4ade84b7005a1c7a0a6c14d2a66118c28e934c827b005405b81fb0279061e05b817b83f60052060c0b7002a07b40a1848f0292151c06d81f701c237140bd40778efe02dc00a81ed01b60a4c03b80c3052a063c06080c680ef370c9b48077075d05ee0c58014827b02dc00a81ed01b604f40a1817b030d062e0b280430e3d061e00a81ed016e036c0fb80e103c6031c116804282f70524667804d0a62270c72d88d48287036c00a86e52b1e050a0bbc237002904f600a813d016e07b406d82372f3e050e0c98100827b00540f6813d2c1e2bec0a185370ae23dfc0e580e0828705dc0a18f1882ef2bec25b85211ef6050e2b886d3085904f605b8f53027a050c28d852121e243ac2388c88828714dc27185b5096904f624b96ab05b2146c29090f12af243aa05cc4530171027604e84b12ac904c6afd8014824f174400a410585d60804360820c818b2cc414040b783ce005205ac247002902360bb800080d31ba4ae9870e808319640d8402593da050200ac0b7071600941f680b704420e7c16b8205076202d4020801506da00a4034808d020a0f6caec80c50b5e0af42c181b3058101a600a836d016e0e2c110826a802b08841cf8041016e0f3c1028187002a01a406285830186062c3c090a90f62403c17d86b502f63c0a062c221073e01040a180b680d308841cf8205016e010404680690f6a049c0618c730b0501a605b820504420e7c1d8804102420314034812718e6160c0828a150bde1db42d785bb09ba4b7c2ba4069811a02dc1028221073e0ec40208cf10b061dbc034408d816e0814110839f00820ec409d84dd0eda01a650a8104802b08841cf8205016a1f140c3878100d22a641b18015011a0d843a993c7031604f407c863a80d30814110829b073e02d43e281870f020094098818b04be087c061813d046601a41b241318ec2010405b83cf040a02d43e281870f021a7404681310f5d08861e08205816e0e2c05a81870f020094102839f06fe0c441394205816e0e2c179872f000201040c58121018a04142f78a150b7216ec3b685830aea05a426e418b804a02dc05a804102924a5c2c1814398e6049a098c62509b902de10281872e4202d60c380410a7a02d412f80c5016e0814173812707760a3c9768cdf075902de05a825f018a14f402083cf077a480c09396c304ed02d602086e9004a14f43dd80b7055e041405a8575073a5cd44af895b240244ec0988205050a54f4b91839f05760d2a098c53d004a049c27582c2816b04141578143008204c410287c7051e467426e8a37016a0d2a098c48903160414012818700820e2c1f6822109ba04c438192090cc6052404b85ef002235dc1cf8e03233908860208a3724160d2c4ad913b05760882157c18700820f241e7965f040902de02080b7055e01043748663244a257c48286bd057d0abe29e8483098e15d20a1c53d0082160c1578b9d0aea0acc36586bd0d86129c4ad913b0572009429e858309de01043b7814325b224d415fd69f02090ae60c3804104be04240a089a3073e08141e78b9285670abc2c1853d00824b0c37b8104855f160c0938313030e01041f8820518e60cb41cf42ab846a056a0c3c56105560d2c31b82b3024e1d640c3858309d201041e987710f760abc4ae88e92516097c06285530b72) (q (ReplayFast.packedGroup 6 0x642fd8149011e396c23a84cb008e012c1ca968b12b644ec02a803d036a12ec1e08eaf0b321bcc2f7838280ab0f3c2fd817100de259c9a881b907820e0a025c0190bf605242f58505007a002403381b90036059c0e8804901ae270a023c03700660f3c37480190bf6052404781ef03ee10e40238255013600443b183c1045606fc03894270f5d011e2da8599228900f62fd81b10a0a02940da4033803217ec0a4817b058a00440bf8033030257ecbf5933f07760614127811d007a06ba019c01902f60b1404784b3009600cc01d80370a7100ee27585b50b321a0a019c0370a72007e35e86ed0b6a321499b4019811e035412396dd003215f429c86eb09060ad427f82fd2d86166402988ff244e15544438645120a242c256860902f602b40f782c505525b0404885cb048a0f449884019811e5b743bd87c30076015400f805900ee0a141e6804706d218dc37196932cae488c1c18939126e24d4240803307821aa489d824d0b8e0adc49080cb123a02b4299853702e21c04af280971e0e114400c40478dd65b0c24185b30d0e23fc37188870c8a241402384ab0d6e0244334830680ef16b41a186e30d0d016600f803b00aa1bacb6e8247011e0b2416282c704aa17d4308830106865b0c24186af0c6e1b8c47f85570ab21b6c322881105164e94256401f80760154375808f2dba091c06e82bb0ec208b42178439003e0af416482c5058e095438885f50c220c04b61848300a61abc47f92270b0215442ab85590c8a242c2f6814d050e207c25686091c6a36140568403034a335403b401f8dd65b7400f83830b0a5b0c24185b311fe221c3228905008e12ac35b80910cd20daa00fc6eb01aa5b7432182470eba0b5c00f85ad060213acb6184830d0e23fc90186b90c8a241441484ab0d6e02443328594803f5b74a9e95d91dda22ac456836d120a480c35b96c30d12171c6768511003d015601d86eb01aa5b7406e855b0aba309c26182c500aa016415d822d0a3e1c4c16b953d2bb203fc58088ab06da0ddc1ba80af0c8a1444a0284e3016a051a02cd6dd01ba130c162803b184e120c37586150c6e1b8c40e405581aa5b7404780dd09860f3414282c50076309c24184eb0dd6190c2a2851f00660aec293861505b618dc37187592e4644c4a1d88b91106103419c80468077023c06a96dd048e10c4275877b0c8612fc1298285079a05643b1803305760f04354850b0666248431b86e30eb2130438086712bca01642bb8055145a11441728251025200ec1304159879a1bb412380d501ba135c2b486d905ae15147768b0103de142c05693a307ca5b0400f809d1c41055636186cb05ae0ecc1e783a10725049628f97d90a4d01a62b4857d0db20f3c16b8068820b18c41d995d91dda0f6c15085c10a1503fe27f8eed0a4d023e047820d02b203fc0ba86eb024a084c0c98af50ba208043df83b305ae065c39496dd003e0f1c24181050ee6089c295953d050a0644455972306da33a4175410582ea08340ac81250426064c57a8201032e1ca4b6e83c7090619cc00f85b70a56083410082d707661bac0ac82c52a7a06447768545115622a41b6815503e6221c3228905020a33a402384ab0d6e089c11d952a832f0b5c1d985b70dd61dbc8a38cdb07b60f3c4af895b12c6574c3228905227622ec0118b9303e20b2418a4193841a05d4092821328d60f1c2de82b503261ca2092c1250ba20802092c6eb07660b5c09287290a560b14776854516022374178412585ae0ecc3758159079e065c57a85bb2ede17bc0928cdb12b6258c3228905227622ec5c981f10d7e1b2c224419785ae0ecca3583c70b820f6c29540ff898e091c394808f041a03fc2d781938ba208040c7c5ef0a5503fe1238729011e083407f85d1040214ac16b83b3058a4e3c776876d05e204dc11340ff84262bd412387290dd21f5c4ad913b0ba214aca9e8200811f023c0ba8891078203fc1e381830bca5c3c5aa8241227e13e411295ff1942020cbda827f1c861a9207fd5fb0402023c0ba824701fe131c57a40ff8e521ba4926895f120a0aec07f82c50a5503fe17586e30dd21c3a047d5fb040200dc1e3848305760bac31b86e3244614aa019c3c10f8603741f288490d1a0dfc99680330ece506c04780ff2c661a440e38a550615061e2e8841082f71744367414d8bda1dec151972f051a0a443728dcd22b60714bb140418e8e1d4c2218592806f5c9423a848d0b4a1f140c1946b2f0a5c2439e874514f200dc10382bb0081027e04f840f1941051e241920c82875fac02540878ec6021a09ec731112d03be2c085530a5502d605a85bd0b62005412384d6816b138c2d980b50aed03ae325801481bb0ad404640db893a1b82064c7630452197a063c101025e1dec935400587d227f400240c193fa0fa421f40b78dba0a441468676806b13dc01a40a186fe1d8c676809986fe0b7c0a08ca103ea5ada047c1490f0218b4a184057891a015a040c1710165019e0a48000805f13e408c8c8c805700ac2e78014805705ec94b835d0056168401780a1002a060c0f280c7036a06c404083c101d500be00a80a10b42023c05b802b005e0584ab2813f0132060c0338591261a0d6c36f821503620304baa40b7802a0284047863500565594033801503a2164436f858f0ea6023c017930d0ffa02dc1ad82150362) (ReplayFast.packedGroup 6 0x7640f081df002e016c004812f037603e40468189011217cc06381010f86078ca4680270f56059c0d881af01b60a6c004812f011a029c0c480890be6031c00888f90a82521c8198e17055a2df2013c00901f2078c0a2808d291a03b409781bb27a603d40538e49031202242f980c702021f0c01380db093e3b7c01992c9035e36ec14d80370022375455e82cb103e0a1c27e88c11c5e29b471640379dbe00440738abd050e38ca019c00904e205bc63b81ad054d009e0a281b100a2009c65686031d19009e4d785412161005e0048189025e016c0468015002e08dc06381d900461c4c00481bb014e149c01384c30a2a0bb4a50823d1e8d009e5cd86cf16420d4c5c5402387820024063877b025e02340d7811b01b215b407685a2803f036c118810f0f6900660fc804d0031006e3be8afd02b500660cd80d08013002400a400b8a3e2e4c27f400980120064047801f19c6099400595fb078212cc9168001065a02ac1f4801a8017023c00c801f0012338ca35800b04ca004420d80630eba1744259823905ae131c0008469053a51ac31980fd275e5fa425a86890a6a126200fc5d100461ba40058009011e00cc00f851f0c42189c2a4838f28d60f3c274876f070647a42df895f12ba258c322890511d222ec2638069090602cc0a38171245a0ec4205840719c21c2c12e8df50b09007e019800b00120064047801f079e009c0a484e300221dbc8f4895d057618549f4817f019615b49978526804f0f3ca3580370a6e1dbc8f4895d0576009c065832d0b8d00de1e784c700a651ac374862f0aee48944ae82bb0666032c196850a803f1ba427f855528d613a429c801f0b7e256c9009611098e05c4b2c857c8067008c004808f006600dc2a4853909fe061c02980470af9014e24185c109d65cd44ad92012ce6584201bc08f0012008c01983cf04b600dc0fd8053070613ac26385690b82120cb9a895f12b6221c90085a90af205c405d80ad056e1612029c0372cf2014cbda822b05ed014e07285630efe06fcb0593de808f22441e0877f0ac6027a01bc009079e023c0118033001600640a4851f073200441e08067006e011c28a80bf05761852023c1bf267500de61384eb0dd21eec31f84d7244a120c4af895b24020aec2bc83910c2900cea3584f1262a147c3bf84428047002400c808f05e600ccbf5802328d6086427f8ae100ce2bcc20c84e2804700ccbf586e90016002404780230a72309c63982d7076607ec29b85d50f1a04e42b185ad26d22c044fa9218804700ccbf5808f001200dc01e80470c5e008c63982d707660f6c2c04023806e002401997eb007a011c31786e9001615542be801f0906257c4438645120a1ba401194350d6e12ac35f82450d1210cc367868507aa5862023c037011e13ac01997eb00160064023857d0b82120c0a1973512b6258c90088bb0af205c40298ecf2459014e09c85d506da158c05c8350808f13ac3ae86e9079e0b5c1d986c90eda014c2ca81390baa011a029c1390f1a17540fd86e9160202b40f2856326d227d2023c4bf0ac656ac2e093691b8601f41b68c68807b0bcc27f87130c7e0b5c1ed84c2806f023c27580332fd61d7417980090032131c27f8ae10e2631cc16b86c909c61db409c810d0a2900ce01986e900160024047852707e2149ca3585c709d61d741798ad30b9618c463983b30b8a1b242ea876d0ba6040c28581052e6a1704241833d12be258c634864511760ddc2568d7d081500ce17986e90016002404794630ee20f4ca9c895f07620ecc48285d1006e1c4c29c84c7245a13ac04080688017002c16280090032023c0bd873b0972130c2c286e928d61d7463982d7076616b42c084eb04b61b243b8876d0a26165409c81372b5612fc21985c12e6a120ca19400b858a0024261832d2bf60b1415e800900320f0426183e903f6002a013c61528d60da200fc539094e1552004c009004e1d8c00c85fb029212e4162801102fe4fa400f87650809007e00c85fb02920024019808f006e10b400f846909720b1400884cb02f9009e01380330716002400c85fb029212e4162801102fe4fa411c841b00ce5e34aec85cd0b4d009e019838b0012006404785fb029200dc21684b9058a00440bf93e90e7613ac35c86e30c020aec11c841b00ce576428085cd06da1dac04387b0803f1664b6180530b661abc47f8903244e12d42a8890524aa242c043877f0c121eb434496770d6e1afc37183fb1726180415d841a801300cc00c85fb0292023c1e78037001218fcb45895f12b6246c900913b003e5b0c01386bf0dc62e4c1b482bb0705009e0478033079e17ec01b80090c7e5a2c4ad9201003205244af891b003e5b0c48282552cad007e2fd863f079e10c401d86bd02aa15a41e082bb06661d6492e850b265a2f7410b8aba801300242628046801300f42cb8891006e00cc1e780190bf6052404784cb093e2e340048171034a068c4b3806704aa14dc1d9801109220e0c9ef82750935002601e8597011e2e3424f84c5099600dc01983cf071600642fd81490012009c0d78f011cf605fc9ef962704ea0a9402a85370b02007c01d40558bd612442e4813501ee36d40024009807a165c0478b8d112200dc019838b003217ec0a483c1009617ac1df800927a25104060404b872a16042f7838e807b128c01b8033079e))) (q (ReplayFast.packedGroup 6 0x1d8c0048019013e02bc0c181f903ee071c0cd802f05620e243a286968033165c00687630efe0ac40ed8117073100361e0808305de003400e8009003100760c185e10082008c8d4401985de027c2b3856500270754bda822b03c500361e0808305de17942ee8e4b0371001e0fd8007039a00240e480e103ee07e40cd81c50792049c0d481ab0b2e002c0f781e301b2127c0b2800d00261544306890b2256015c9a081c1003a0152009c77f0012593cb79941d02d6015a006c257000a0024079819b001607bc05587790c12242c895800d21be3bd486b8f4f01a62ad4745400d8012066c1e480d72d3a46a405a801f0382015a003c00901c207dc0fc800d000e049c0d581fb00260064056800901b2007406b805e803b002405f800a8033001c0fd8005001203ca009c1fb000a00240cf81f7027207b40f183810e9a022a006c007024e067c0d5800903f607e40fb80e103c61de406c849f000a02ac07c80f3001a004c03c83810266507432680cc802702b4009813f1ae229ec02f400d88b611540e0802d00624f445774007801207ec00380e10121001e00481ab03f207dc0cd800d0a52507402c80f3000e078a006c77f03ee07e400e8009033606ac0f1800d01b2006433d8070803b071c093800903f207dc06c801d00f202b40fc81f7001207ec2f5801d0336078c3bf960b0b2e07bc00585af0c12242c895849f02ca044c07981ab054e088ca3a8055803e018a00ec59703de07ec00585af0c12242c89580090bd6127c0b281f703c603cc0e381270356013405481990c9a007400f80cd27da018a00fd225266e190200ec06504da0a9a002c00b000a015400f80150012007409c85d10181007e093800b000a015400a805b018200243c08153093a03b424f80d900ea52143da801f01f204ec9e9819b083a04b406f4017802e021a060c0170181004e00b8012817f005c0a54063802e018a05cc017051102d600b823880cb005c03240b3802e1cd2057c017069102b600b89fc8157005c57d40a9802e2232053c0172bf9029600b8628813f005c2fc409b802e1caa04cc0170c01025e00b85fe8123005c2f8408f802e1ca2046c0170a05022600b84b88103005c25a407d802e12ca03dc017093101de00b846880df005c2164067802e106a02ac01700de01dc0938afb00ce015203bc0090aca030c2b381d52e5e0a9c0ca827903c501c60ea972f12fe03e40ca406fadb60052033c0152db6019c035c00901d9019e00280150012019c2b280c30ace14c403a819b01a25adc1378e7a80cf016c004847b00ea127c3a493e102ca05840b3806680d34cd416f832b15320d9a033c01715f642ec00b800902822bec19880051fde03142018ac500220a7414f4005801200540fb81f90336016c00287b5003300240d580d903c601c40034005802e019c004801503ee07e40cd805b033e06a40d5800b08f6013400c843919320ea4b6d849f27c2059440989fd000a070c03181d5002e00240c5805f0b762afa033c009002a07dc0fc819b00b606ac0358127002e0fa400a81c5001207dc0fc819b0f02078c1c0826f01a20d9a00ec01d1b8608246e5405b802a005cb6d805b00ce01a40fb816d02c2159c57d81272496005c1f4978880d3002402d847b03b61734034806b83420a8a034c00900b611ec0ea40678012016c23d80ed00ea019c1a680d100d215b4b1396b680d3005c004878100ce04540e7805b08f603b403a834d01a22f7419896db02c2059c2b3836715f646fc0354067802e002402d847b00ce03b403a96db02be01a46928afb249501a6004805b08f6019c07680750b9a39ea033c00900b611ec0fb81f900320134644843903b65adc09c9627138629c40ca405b8016141400481f703b61ed402d827d2936078a02dc00901b201c202ccb77009a28a202bc01707d1015600b811080a3169402b40218012008400a404781f6056c1078986804b008c3d7400b802e002c01284ff19c6130c1ea80470a2a482c4ae8899002e063467184452fd657e4293823d0249011e00480fb06e5009600b8ce309860f5437b800b00120a14012852705b648448ea805312be257428a88871132056c11a807a804b005c57a838b19c6002401287130a3e31cc50a84e30eda14540cc815b08a2092c1019410807b042407480e30336048a005c01700a20e2c5708047002a338c261803d0a2a002c2938053847a0b6c37b8285241647544af895d110e226403d400b802e338c28a84c3050a0e2c570920b12b644ec005837f05be5adc0b981fe801f1d8c1bf8bdd001e026201ec017184e002400a813b19c605a431f815b046a2054293819d038210e426b81990dee0e2cb9a803d12be147c443876306fe59348ee8cf10a5e0af45504047808e014609384fe808f0024023805109c61b4c261876f11be0a14054895b0a3e44ec92381410a4d01461c580090e26050427186d30986149c40a823502b608f428a4047802e338a01bc151037a4b441054017801204bc00b815d002900862f28183004100ce00480e0804f061c00a4023801205b423d8022802f005c0b1402384be15b200bc0090312005c00a81d90045005e0bb8009031204bc046810101121f0c2f980c703b2005c0ca80e501b200cc3da850f004d00ce004819527c21164013c1b1035e0a6406d40178012062404680890be6) (q (ReplayFast.packedGroup 6 0xa4002964d0186159c2b2802f0cc20122002c009002e18fc00580ad001e0034178852b00a620541558004801b002400580ad002e001c007800d2ede256c900863f2d86171c00c85ac801b002400b800b0862142c0ba925d0eb2075c1994007802e001c1e78007003a005c00580330c7e003400980110419004e006801d0066001c00580170c7e00440c7400d802e0074019863f0036001e004800b003a14e400b80270b6a15242a1853f00060ef4901800f02d20914100876d00761d7446d80f100e5000e0048015003a00cc0488127000200a407680d90006001c3c7879b0f5215b40b081672dfa0f2402b800d05be01a41b380c9006e24aa006c01d0156005c349922512b64804005800f00261c442f78569041a5b0c1c14007824e005c2088009000e049c019801501da0364001800101e600740558091005200346b890fb20ea43cc7eb849f011611ac134815715ca43947128e9b007e02549e64007801200cc09383c900ae02c4003859700270074055801700161a4c007922512b6258489d88190c0a1cdc9bc80ee800f00240008033003a00a406c80ed024e015c03a8739011602c41e48015000603cc0558091002e002c12180af00260ec438880bb001e05c48b040038012000400e80ab0052005c00581ef000e10e46448411001a015c6658781016201d40e0969d06ce007c11a895f12c2493c40c86090c161a9c04e97c90005003600e80ab0122005c00590f721e61c4400785ef001a1cda00ec001002a060c004811300a1001600b85330b3e00b2000c0010029000e00b83df0005000601980008007012c2aa40018012000c0138001000a002c015877f003a0774011801700160084106817505e20bacbb786f506de0b545bd875b12ba4ecc44781fd0766049c10040238012005c1c184310542171cbb7877105aa257444c833f046a056c2998c7f0b59008600b803b090615a42b5850a803b5fac00780170caa0074008818f0419007600b801b870617bc2d64011802e166401d86ef02aa15a2007c0170afa14e41fc820080070024002851701c200aa000c0090022007400d8399002a003c3bf876300021eb407a80090782075405380028003002400a801d0036003c1cc80c30aca00040ea80a70071006e0088005005600240a983c1007a006c1c393ed047e39ea00ec009002a099c1e480ad001e2462008c015001200443b1800503f207dc019802b0efe07a402687ae8023005400481f903ee066a002c0150ba2008400285e1002200c400487810ec2053c012827a8023002400580170046069c0008021000a17840c185af003a02b40428057008e258c7bf8179117607c4008803180121694bc284f704910046004807f02ca053c14e915f25a243fc7138011207a43bc232806c804700c4011932f00ad008e0048021000a00c40ef85e1004645c401a878117ba053c0cd811b00d100d602b80318012005c01080050bc2098c32b85af00162464056873f12c220640188551004642a41e0800d0256181a018c00900d60f840674027804e005a017c009078202dc141402d8076089a014c009022d006e1c3811b07820c9200bc009002e01ec00d81d7024e00a404440178012006c07d80172c8d00a60338017011a0dbc03e80b52941006e0938009002e00b400d80ad011a019c1b7806300524b3401780a500f60664a418057214500be00480170036019c03e80ad016a00b4090800b011e018c01780810efe026405c808d06de1d6c16a809b012e00c42768035017a2e4c08588a922d6223c44c88b5270a362c204821b046a07cc0ad8341002a17840c184f1023e48d422f894d0a9d00d603e8285011100c63df94bd18fa04f445b88a903e22e4cbbc9350805f005c04680990c6e1ddc2748501011100b600b801b016a01f4046806706de018c0048017008e005c046807b2942022200dc01b0132023c3ac8017011a04c403e82db0f7e02b402b802d001202241e080990c6e005c04682a70546457c36e815b00f6029411e8309206a0ff4ae2902b09ce0c3460e402d8036028c059401b82620f043b186a90012005c02b8089011a02b400d822f260a01ea015c0910009005e0478009002e1e0412f800b002a523cbc297092db6020439e84e70ea601dc2d785530056066403d8bc708821a2411a82b100463e32015d709251a5e1200bc02b001200b4031807f042e019c3ae8017010208b4017821f0ace078a017c36d19560222016c01500120dfc16f80170102097cb5b80b707820a0c7ef8531014100ae00a97eb00f9005e00b800b0012097a00bc06f002e00242cc85530a2e1d5c3ac80990f0200cc03b803706f601ea00bc00900de16642d885530bf6145c015802322e24f843c08017006601dc241837b042201ec0838199006e4bd40348062805700ac1e080090aa601bc0318165083e105c07080768057005403785b10aa617ec28b922b0056018c00480b521ae087c0498090805700542fd8009014100763b8805c80271ccc7f5400d801a0f042cb800905761aa4021801d023604640308012803b0f040dc81b701b207ac28c843b064900660298815055614ca006c02b004200342cb80192b9a005200cc1190782013c00c80af0d520bbc1c480450b263c1c01a401987821de40da400d8b2e0f0404182ef001a179400a400d8b2e00341e0808305de) (ReplayFast.packedGroup 0 0x4825f024e00cc00380030efe03ac00380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42526 : (runProg 6 (evenMask 217) (s42526,get4 s42526 0) p42526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h62 h64 h78 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s42526 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3301 124),Z7513,(R u1 Z4 1)⟩,⟨(R u78 Z799 78),(R Z4567 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1620 32),(R (R Z5781 u62 62) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2461,(R Z6820 u70 70),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z168 68),Z3536,Z7664,(R u68 Z168 68)⟩,⟨Z1018,(R Z4947 u15 15),Z1018,Z1018⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨Z2661,Z6974,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3739,(R Z7802 u64 64),(R u65 Z430 65)⟩,⟨Z1309,(R Z5284 u87 87),Z1309,Z1309⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨(R u117 Z2843 117),Z7143,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4116 u15 15) u62 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u124 Z1429 124),Z5498,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2326,Z6622,Z2326,Z2326⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7382 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3352,Z7569,(R u65 Z24 65)⟩,⟨Z888,Z4632,Z888,Z888⟩,⟨Z1720,Z5813,Z1720,Z1720⟩,⟨(R u104 Z2491 104),(R Z6851 u70 70),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u65 Z219 65),Z3585,(R Z7696 u64 64),(R u65 Z219 65)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),(R Z5007 u15 15),(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6122,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u124 Z2697 124),(R Z7015 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z514 u15 15),Z3787,(R Z7851 u64 64),(R Z514 u15 15)⟩,⟨Z1331,Z5333,Z1331,Z1331⟩,⟨Z2207,Z6406,Z2207,Z2207⟩,⟨(R u104 Z2904 104),Z7192,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4252 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1479,Z5558,Z1479,Z1479⟩,⟨(R u78 Z2378 78),(R Z6708 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3093 124),Z7424,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,(R Z7611 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,Z4676,Z940,Z940⟩,⟨Z1788,(R Z5855 u62 62),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6893,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z322,Z3633,Z7736,Z322⟩,⟨Z1189,(R (R Z5040 u15 15) u62 62),Z1189,Z1189⟩,⟨Z2021,Z6182,Z2021,Z2021⟩,⟨(R u53 Z2726 53),Z7073,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z544,Z3837,Z544,Z544⟩,⟨Z1364,Z5399,Z1364,Z1364⟩,⟨Z2234,Z6474,Z2234,Z2234⟩,⟨(R u121 Z2935 121),Z7238,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z735,(R Z4308 u62 62),Z735,Z735⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5717,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2415,(R Z6746 u70 70),Z2415,Z2415⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7445,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3469,Z7645,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z4729 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5978 u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2611 u118 118),Z6937,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u68 Z377 68),Z3713,(R Z7767 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R Z5228 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2073 104),Z6266,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7113,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u68 Z581 68),Z3885,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨(R Z2268 u60 60),Z6544,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7289 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z751,Z4404,Z751,Z751⟩,⟨Z1592,Z5746,Z1592,Z1592⟩,⟨Z2440,(R Z6785 u70 70),Z2440,Z2440⟩,⟨Z3243,(R Z7467 u64 64),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R Z7530 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R Z4584 u62 62) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5788 u62 62) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6828 u64 64) u70 70),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3543,Z7671,(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R Z4961 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6058,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2666,(R Z6981 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z450,Z3756,(R Z7816 u64 64),Z450⟩,⟨Z1313,(R Z5294 u87 87),Z1313,Z1313⟩,⟨Z2151,(R Z6346 u64 64),Z2151,Z2151⟩,⟨Z2859,(R Z7151 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),(R Z4200 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1441 u96 96),(R Z5532 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,Z6642,Z2334,Z2334⟩,⟨(R u121 Z3039 121),(R Z7397 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z7578,(R u65 Z28 65)⟩,⟨Z899,(R Z4643 u62 62),Z899,Z899⟩,⟨Z1736,Z5822,Z1736,Z1736⟩,⟨(R u104 Z2495 104),(R Z6856 u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3593,(R Z7704 u64 64),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨Z1132,(R (R Z5014 u15 15) u106 106),Z1132,Z1132⟩,⟨Z1995,Z6138,Z1995,Z1995⟩,⟨(R u124 Z2701 124),(R Z7033 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z519 u15 15),Z3799,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1337,Z5372,Z1337,Z1337⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R u57 Z2919 57),(R Z7201 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4280,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,Z5568,Z1496,Z1496⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6717 u70 70),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u124 Z3097 124),Z7429,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3418,Z7627,(R u4 (R u1 Z89 1) 4)⟩,⟨Z952,Z4690,Z952,Z952⟩,⟨Z1797,(R Z5862 u62 62),Z1797,Z1797⟩,⟨Z2579,Z6904,Z2579,Z2579⟩⟩,⟨⟨(R Z332 u87 87),Z3642,(R Z7740 u64 64),(R Z332 u87 87)⟩,⟨(R u32 Z1202 32),(R (R Z5049 u15 15) u62 62),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6202,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u53 Z2732 53),(R Z7081 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3854,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z5407,Z1372,Z1372⟩,⟨Z2238,(R Z6491 u64 64),Z2238,Z2238⟩,⟨(R u121 Z2939 121),Z7248,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4352,Z739,Z739⟩,⟨Z1553,Z5725,Z1553,Z1553⟩,⟨(R Z2426 u15 15),(R Z6752 u70 70),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3200,Z7450,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3473,Z7650,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z4922 u15 15) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5994 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6944,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z389 1),Z3719,(R Z7775 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5234 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z6290 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2808 53),Z7119,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3967 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,(R Z5472 u106 106),Z1392,Z1392⟩,⟨(R u124 Z2285 124),(R Z6568 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z2981 121),Z7295,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,(R Z4415 u62 62),Z755,Z755⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5754 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2444,(R Z6793 u70 70),Z2444,Z2444⟩,⟨Z3247,(R Z7482 u64 64),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z7544,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5800 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2482 104),(R Z6832 u70 70),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u1 Z176 1),Z3568,(R Z7681 u64 64),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4972 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1909 117),Z6086,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2672,(R Z6991 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z464,Z3761,(R Z7831 u64 64),Z464⟩,⟨Z1319,(R (R Z5301 u62 62) u87 87),Z1319,Z1319⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R (R Z2884 u40 40) u64 64),Z7170,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z638,(R Z4228 u87 87),Z638,Z638⟩,⟨Z1455,(R Z5540 u62 62),Z1455,Z1455⟩,⟨Z2345,Z6674,Z2345,Z2345⟩,⟨(R u124 Z3085 124),(R Z7410 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7586,(R u65 Z32 65)⟩,⟨(R u86 Z908 86),Z4653,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1762 u106 106),(R Z5837 u62 62),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2499,(R Z6876 u70 70),Z2499,Z2499⟩⟩,⟨⟨Z297,Z3603,(R Z7726 u64 64),Z297⟩,⟨Z1146,(R Z5025 u15 15),Z1146,Z1146⟩,⟨(R u104 Z2007 104),Z6154,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u124 Z2709 124),Z7041,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z529,Z3809,Z529,Z529⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨Z2221,(R Z6448 u64 64),Z2221,Z2221⟩,⟨(R u57 Z2927 57),Z7220,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4291,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨Z2402,(R Z6728 u70 70),Z2402,Z2402⟩,⟨(R u124 Z3101 124),(R Z7433 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3425,Z7634,(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,(R Z4702 u62 62),Z967,Z967⟩,⟨Z1805,(R Z5871 u62 62),Z1805,Z1805⟩,⟨Z2583,(R Z6916 u64 64),Z2583,Z2583⟩⟩,⟨⟨(R u4 Z339 4),Z3651,Z7751,(R u4 Z339 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5206 u62 62) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u104 Z2064 104),Z6226,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2743 117),Z7093,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3866,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1376,(R Z5417 u62 62),Z1376,Z1376⟩,⟨Z2242,Z6502,Z2242,Z2242⟩,⟨(R u121 Z2943 121),(R Z7256 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z743,Z4366,Z743,Z743⟩,⟨(R u32 Z1558 32),Z5732,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2432,(R Z6767 u70 70),Z2432,Z2432⟩,⟨(R Z3208 u118 118),Z7454,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3493,Z7655,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R Z4930 u15 15) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z6010 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,Z6957,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z404 1),Z3727,Z7787,(R u1 Z404 1)⟩,⟨Z1282,(R (R Z5266 u62 62) u87 87),Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z6302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z7128,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z599,(R Z4080 u15 15),Z599,Z599⟩,⟨(R u32 Z1399 32),Z5483,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2299,Z6592,Z2299,Z2299⟩,⟨(R u57 Z3012 57),Z7334,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4524,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1607 32),(R Z5768 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2448,(R Z6798 u70 70),Z2448,Z2448⟩,⟨Z3260,(R Z7488 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7559,(R u65 Z20 65)⟩,⟨Z873,Z4624,Z873,Z873⟩,⟨(R u65 Z1700 65),Z5807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z6839 u70 70),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z212 65),Z3575,(R Z7686 u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1104 86),(R (R Z5002 u15 15) u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1917 117),(R Z6100 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2692 u60 60),Z7005,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z472 78),Z3776,Z7846,(R u78 Z472 78)⟩,⟨Z1326,(R (R Z5308 u62 62) u87 87),Z1326,Z1326⟩,⟨Z2194,Z6382,Z2194,Z2194⟩,⟨Z2894,Z7179,Z2894,Z2894⟩⟩,⟨⟨Z651,(R (R Z4246 u62 62) u87 87),Z651,Z651⟩,⟨Z1473,(R (R Z5549 u62 62) u106 106),Z1473,Z1473⟩,⟨Z2349,(R Z6688 u64 64),Z2349,Z2349⟩,⟨(R u124 Z3089 124),Z7418,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z7597,(R u4 (R u1 Z36 1) 4)⟩,⟨Z928,(R Z4667 u62 62),Z928,Z928⟩,⟨Z1773,(R Z5845 u62 62),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6882 u64 64) u70 70),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z306 u15 15),Z3617,Z7730,(R Z306 u15 15)⟩,⟨Z1154,(R (R Z5034 u15 15) u62 62),Z1154,Z1154⟩,⟨(R u104 Z2011 104),(R Z6166 u64 64),(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u53 Z2722 53),(R Z7067 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z538,Z3828,Z538,Z538⟩,⟨Z1350,Z5389,Z1350,Z1350⟩,⟨Z2225,Z6458,Z2225,Z2225⟩,⟨(R u121 Z2931 121),Z7229,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4296,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R u78 Z1532 78),(R Z5586 u62 62),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2407,(R Z6736 u70 70),Z2407,Z2407⟩,⟨Z3105,Z7441,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3441,Z7641,(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R Z4713 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5966 u70 70),Z1815,Z1815⟩,⟨Z2602,Z6932,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z351 4),Z3686,(R Z7762 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R (R Z5220 u62 62) u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6246,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u117 Z2748 117),Z7108,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,Z5430,Z1381,Z1381⟩,⟨Z2255,(R Z6530 u64 64),Z2255,Z2255⟩,⟨(R u57 Z2954 57),Z7275,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z747,Z4388,Z747,Z747⟩,⟨Z1566,Z5737,Z1566,Z1566⟩,⟨Z2436,(R Z6781 u70 70),Z2436,Z2436⟩,⟨(R Z3233 u64 64),Z7459,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3501,(R Z7659 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4936 u15 15) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),(R (R Z6028 u64 64) u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R Z6970 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z422 65),Z3733,(R Z7793 u64 64),(R u65 Z422 65)⟩,⟨Z1300,(R (R (R Z5275 u62 62) u87 87) u106 106),Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6312,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),(R Z7136 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4096 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1418 u60 60),(R Z5492 u62 62),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2321,Z6602,Z2321,Z2321⟩,⟨(R Z3024 u60 60),(R Z7361 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4548 u62 62),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1612 32),(R Z5773 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2452,(R Z6806 u70 70),Z2452,Z2452⟩,⟨Z3292,Z7501,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3302 124),Z7520,(R u1 Z8 1)⟩,⟨(R Z809 u96 96),(R Z4569 u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1623 32),(R Z5782 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2467,(R Z6821 u70 70),Z2467,Z2467⟩⟩,⟨⟨(R u68 Z169 68),Z3538,Z7665,(R u68 Z169 68)⟩,⟨Z1023,(R (R Z4950 u15 15) u62 62),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6046,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2662,Z6977,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z3741,Z7809,(R u65 Z431 65)⟩,⟨Z1310,(R Z5285 u87 87),Z1310,Z1310⟩,⟨Z2147,Z6330,Z2147,Z2147⟩,⟨(R u117 Z2844 117),(R Z7144 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4192 u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u124 Z1430 124),(R Z5501 u62 62),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2328,(R Z6626 u64 64),Z2328,Z2328⟩,⟨(R u121 Z3036 121),Z7388,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z7575,(R u65 Z25 65)⟩,⟨(R u86 Z891 86),Z4636,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1726,(R Z5816 u62 62),Z1726,Z1726⟩,⟨Z2492,(R Z6852 u70 70),Z2492,Z2492⟩⟩,⟨⟨(R Z225 u70 70),Z3586,Z7697,(R Z225 u70 70)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u118 118),(R Z5008 u15 15),(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R u86 (R Z1126 u70 70) 86) u118 118)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z2698,(R Z7021 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R Z515 u15 15),Z3789,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1334,(R Z5338 u62 62),Z1334,Z1334⟩,⟨Z2210,Z6410,Z2210,Z2210⟩,⟨(R u104 Z2905 104),Z7193,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z685 78),Z4254,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1484,Z5561,Z1484,Z1484⟩,⟨(R u102 Z2382 102),(R Z6710 u64 64),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u124 Z3094 124),Z7425,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,(R Z7617 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R Z4685 u62 62),Z941,Z941⟩,⟨Z1789,Z5856,Z1789,Z1789⟩,⟨Z2560,Z6899,Z2560,Z2560⟩⟩,⟨⟨(R Z328 u87 87),Z3635,Z7737,(R Z328 u87 87)⟩,⟨(R u32 Z1190 32),(R Z5041 u15 15),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2029,Z6190,Z2029,Z2029⟩,⟨(R u53 Z2728 53),Z7074,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z545,Z3839,Z545,Z545⟩,⟨Z1368,(R Z5401 u62 62),Z1368,Z1368⟩,⟨Z2235,Z6486,Z2235,Z2235⟩,⟨(R u121 Z2936 121),Z7244,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z736,Z4316,Z736,Z736⟩,⟨(R u86 Z1544 86),Z5718,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2418,(R (R Z6747 u64 64) u70 70),Z2418,Z2418⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7446,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3470,Z7647,(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4730 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R Z5982 u70 70),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z6938,Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3715,(R Z7768 u64 64),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1270 121),(R Z5230 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2076 104),Z6274,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2754 53),Z7114,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3886,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1389,(R Z5466 u106 106),Z1389,Z1389⟩,⟨(R u124 Z2274 124),Z6558,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7290,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z752,Z4408,Z752,Z752⟩,⟨Z1595,(R Z5748 u62 62),Z1595,Z1595⟩,⟨Z2441,(R Z6789 u70 70),Z2441,Z2441⟩,⟨Z3244,Z7470,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7531,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5789,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6829 u70 70),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3550,(R Z7672 u64 64),(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R (R Z4964 u15 15) u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6070,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2667,Z6982,Z2667,Z2667⟩⟩,⟨⟨Z456,Z3758,(R Z7817 u64 64),Z456⟩,⟨Z1315,(R (R Z5296 u62 62) u87 87),Z1315,Z1315⟩,⟨Z2154,(R Z6348 u64 64),Z2154,Z2154⟩,⟨(R (R Z2880 u40 40) u64 64),Z7156,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4212 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨Z2339,Z6646,Z2339,Z2339⟩,⟨(R u121 Z3040 121),Z7399,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,Z7579,(R u65 Z29 65)⟩,⟨(R u86 Z901 86),(R Z4644 u62 62),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1741,(R Z5826 u62 62),Z1741,Z1741⟩,⟨Z2496,(R Z6859 u70 70),Z2496,Z2496⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3594,(R Z7711 u64 64),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1134,(R (R (R Z5019 u15 15) u62 62) u106 106),Z1134,Z1134⟩,⟨(R Z1998 u40 40),Z6139,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u124 Z2703 124),(R Z7035 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z523,Z3801,Z523,Z523⟩,⟨Z1338,(R Z5375 u106 106),Z1338,Z1338⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R u57 Z2920 57),Z7203,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4284,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1497,(R Z5570 u62 62),Z1497,Z1497⟩,⟨(R u78 Z2390 78),(R Z6719 u70 70),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3098 124),Z7430,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3420,(R Z7629 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z958,Z4691,Z958,Z958⟩,⟨Z1799,(R Z5864 u62 62),Z1799,Z1799⟩,⟨Z2580,Z6905,Z2580,Z2580⟩⟩,⟨⟨(R Z333 u87 87),Z3644,Z7745,(R Z333 u87 87)⟩,⟨(R Z1205 u22 22),(R Z5050 u15 15),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6206,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u53 Z2735 53),Z7082,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3855,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,(R Z5410 u62 62),Z1373,Z1373⟩,⟨Z2239,(R Z6492 u64 64),Z2239,Z2239⟩,⟨(R u121 Z2940 121),Z7250,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z740,(R Z4361 u62 62),Z740,Z740⟩,⟨(R u32 Z1554 32),Z5728,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2428,(R Z6756 u70 70),Z2428,Z2428⟩,⟨(R Z3205 u118 118),Z7451,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3488,(R Z7651 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z4923 u15 15) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5998 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,(R Z6945 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3721,Z7778,(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5261 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z6292 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2809 53),Z7124,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4056 u15 15) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,(R Z5479 u62 62),Z1393,Z1393⟩,⟨(R u124 Z2287 124),Z6570,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z2999,Z7298,Z2999,Z2999⟩⟩,⟨⟨Z756,(R Z4416 u62 62),Z756,Z756⟩,⟨(R Z1602 u96 96),(R (R Z5759 u62 62) u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2445,(R Z6794 u70 70),Z2445,Z2445⟩,⟨Z3256,Z7483,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R Z7545 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4613 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2483,(R Z6836 u70 70),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z180 1),Z3569,Z7682,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z4974 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z6090,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2678,Z6992,Z2678,Z2678⟩⟩,⟨⟨(R Z466 u14 14),Z3762,(R Z7832 u64 64),(R Z466 u14 14)⟩,⟨Z1320,(R Z5302 u87 87),Z1320,Z1320⟩,⟨Z2160,Z6362,Z2160,Z2160⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7171 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z639,(R Z4235 u87 87),Z639,Z639⟩,⟨Z1469,Z5541,Z1469,Z1469⟩,⟨Z2346,Z6678,Z2346,Z2346⟩,⟨(R u124 Z3086 124),Z7411,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,(R Z7587 u64 64),(R u65 Z33 65)⟩,⟨Z914,Z4656,Z914,Z914⟩,⟨Z1765,(R Z5841 u62 62),Z1765,Z1765⟩,⟨(R u104 Z2500 104),(R (R Z6877 u64 64) u70 70),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R Z302 u15 15),Z3613,Z7727,(R Z302 u15 15)⟩,⟨Z1151,(R (R Z5027 u15 15) u62 62),Z1151,Z1151⟩,⟨(R u104 Z2008 104),Z6158,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u124 Z2710 124),Z7042,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,⟨Z1346,Z5383,Z1346,Z1346⟩,⟨Z2222,Z6450,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z7224,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4292,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1501 32),(R Z5579 u62 62),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2403,(R (R Z6730 u64 64) u70 70),Z2403,Z2403⟩,⟨(R u124 Z3102 124),Z7434,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3427,Z7638,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u87 87),(R Z4704 u62 62),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1808,(R Z5954 u70 70),Z1808,Z1808⟩,⟨Z2584,Z6920,Z2584,Z2584⟩⟩,⟨⟨(R u4 Z340 4),Z3682,(R Z7753 u64 64),(R u4 Z340 4)⟩,⟨Z1235,(R Z5208 u87 87),Z1235,Z1235⟩,⟨(R u104 Z2065 104),(R Z6230 u64 64),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2744 117),(R Z7094 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3868,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1377,Z5424,Z1377,Z1377⟩,⟨Z2243,Z6506,Z2243,Z2243⟩,⟨(R u121 Z2944 121),Z7261,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z744,Z4368,Z744,Z744⟩,⟨(R u32 Z1560 32),Z5733,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2433,(R (R Z6778 u64 64) u70 70),Z2433,Z2433⟩,⟨(R Z3209 u118 118),Z7456,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3495,Z7656,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4932 u15 15) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z6018 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,(R Z6958 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z415 65),Z3729,Z7788,(R u65 Z415 65)⟩,⟨Z1288,(R Z5267 u87 87),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6304,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z7129,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z619,(R (R Z4084 u15 15) u106 106),Z619,Z619⟩,⟨(R u32 Z1400 32),(R Z5486 u62 62),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2316,(R Z6598 u64 64),Z2316,Z2316⟩,⟨(R u57 Z3013 57),(R Z7342 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4528,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1608 32),(R Z5769 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2449,(R Z6799 u70 70),Z2449,Z2449⟩,⟨Z3261,Z7490,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7565 u64 64),(R u65 Z21 65)⟩,⟨Z879,Z4626,Z879,Z879⟩,⟨(R u65 Z1703 65),(R Z5809 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2488 104),(R Z6840 u70 70),(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨(R u65 Z213 65),Z3577,(R Z7687 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1107 86),(R Z5003 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6102,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2693,Z7006,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z478 78),Z3780,(R Z7847 u64 64),(R u78 Z478 78)⟩,⟨Z1328,(R (R Z5312 u62 62) u87 87),Z1328,Z1328⟩,⟨Z2196,Z6394,Z2196,Z2196⟩,⟨(R u104 Z2895 104),(R Z7187 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4247 u62 62) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1474,Z5552,Z1474,Z1474⟩,⟨(R (R (R Z2373 u14 14) u38 38) u62 62),(R Z6700 u64 64),(R (R (R Z2373 u14 14) u38 38) u62 62),(R (R (R Z2373 u14 14) u38 38) u62 62)⟩,⟨(R u124 Z3090 124),Z7421,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,Z7602,(R u4 (R u1 Z37 1) 4)⟩,⟨Z930,(R Z4668 u62 62),Z930,Z930⟩,⟨Z1777,Z5846,Z1777,Z1777⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6883 u64 64) u70 70),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z307 u15 15),Z3619,(R Z7731 u64 64),(R Z307 u15 15)⟩,⟨Z1155,(R Z5035 u15 15),Z1155,Z1155⟩,⟨(R u104 Z2012 104),(R Z6168 u64 64),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2723 53),Z7070,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z540,Z3829,Z540,Z540⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨Z2228,Z6460,Z2228,Z2228⟩,⟨(R u121 Z2932 121),Z7234,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z732,(R Z4305 u62 62),Z732,Z732⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5710 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2409,(R Z6740 u70 70),Z2409,Z2409⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7442,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3443,(R Z7642 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z976 4),(R Z4714 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5970 u70 70),Z1816,Z1816⟩,⟨Z2606,Z6933,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z365 68),Z3707,Z7763,(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z5221 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6250,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u117 Z2749 117),Z7109,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3882,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5457,Z1384,Z1384⟩,⟨Z2264,(R Z6532 u64 64),Z2264,Z2264⟩,⟨(R u57 Z2955 57),Z7276,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z748,Z4392,Z748,Z748⟩,⟨Z1568,(R Z5741 u62 62),Z1568,Z1568⟩,⟨Z2437,(R Z6782 u70 70),Z2437,Z2437⟩,⟨(R Z3234 u64 64),(R Z7460 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3503,Z7660,(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z4937 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6030,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2658,Z6971,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3735,Z7794,(R u65 Z424 65)⟩,⟨Z1302,(R (R Z5276 u87 87) u106 106),Z1302,Z1302⟩,⟨(R Z2131 u106 106),Z6314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2833 117),Z7137,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4108 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1422,Z5493,Z1422,Z1422⟩,⟨Z2322,Z6610,Z2322,Z2322⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7363,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z788 78),Z4552,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u32 Z1614 32),(R Z5774 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2454,(R (R Z6817 u64 64) u70 70),Z2454,Z2454⟩,⟨(R u124 Z3295 124),Z7502,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3307 124),(R Z7521 u64 64),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4581 u62 62) u106 106),Z811,Z811⟩,⟨(R u32 Z1627 32),(R (R Z5784 u62 62) u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6822 u70 70),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3539,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z4952 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z6050,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,Z6978,Z2663,Z2663⟩⟩,⟨⟨Z436,Z3749,(R Z7811 u64 64),Z436⟩,⟨Z1311,(R (R Z5290 u62 62) u87 87),Z1311,Z1311⟩,⟨Z2148,Z6338,Z2148,Z2148⟩,⟨(R u117 Z2846 117),Z7145,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4196 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1435 124),(R Z5504 u62 62),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2330,(R Z6628 u64 64),Z2330,Z2330⟩,⟨(R u121 Z3037 121),(R Z7394 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,Z7576,(R u65 Z26 65)⟩,⟨(R u86 Z895 86),(R Z4641 u62 62),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1734 u38 38),Z5819,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2493,(R Z6853 u70 70),Z2493,Z2493⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3589,Z7702,(R (R Z249 u14 14) u22 22)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R Z5010 u15 15) u62 62),(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R u86 (R Z1127 u70 70) 86) u118 118)⟩,⟨Z1990,Z6130,Z1990,Z1990⟩,⟨Z2699,(R Z7030 u64 64),Z2699,Z2699⟩⟩,⟨⟨Z517,Z3792,Z517,Z517⟩,⟨Z1335,Z5366,Z1335,Z1335⟩,⟨Z2212,Z6412,Z2212,Z2212⟩,⟨(R Z2907 u118 118),Z7197,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u78 Z688 78),Z4256,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1485,(R Z5564 u62 62),Z1485,Z1485⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6712 u64 64),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u124 Z3095 124),Z7426,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3415,Z7624,(R u68 (R u65 Z65 65) 68)⟩,⟨Z945,(R Z4686 u62 62),Z945,Z945⟩,⟨Z1790,(R Z5858 u62 62),Z1790,Z1790⟩,⟨Z2573,(R Z6900 u64 64),Z2573,Z2573⟩⟩,⟨⟨Z329,Z3637,Z7738,Z329⟩,⟨(R u32 Z1191 32),(R Z5042 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6192,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u53 Z2729 53),Z7078,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z546,Z3840,Z546,Z546⟩,⟨Z1369,Z5402,Z1369,Z1369⟩,⟨Z2236,(R Z6489 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2937 121),Z7245,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z737,Z4346,Z737,Z737⟩,⟨(R u78 Z1545 78),(R Z5723 u62 62),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2423 u15 15),(R Z6749 u70 70),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7448,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3471,Z7648,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R Z4731 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5986 u70 70),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2621,Z6941,Z2621,Z2621⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3716,Z7773,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1271 121),(R Z5231 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2081 104),Z6282,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2806,Z7115,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),(R Z3935 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,(R Z5469 u106 106),Z1390,Z1390⟩,⟨(R u124 Z2276 124),Z6564,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z2977 121),(R Z7291 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,(R Z4413 u62 62),Z753,Z753⟩,⟨Z1598,Z5749,Z1598,Z1598⟩,⟨Z2442,(R Z6791 u70 70),Z2442,Z2442⟩,⟨Z3245,Z7472,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3321,Z7536,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4592,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5794 u62 62),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6830 u70 70),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3563,Z7678,(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4965 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6074,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2669,Z6988,Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z3759,(R Z7826 u64 64),(R Z461 u14 14)⟩,⟨Z1316,(R Z5297 u87 87),Z1316,Z1316⟩,⟨Z2155,Z6350,Z2155,Z2155⟩,⟨(R Z2881 u64 64),(R Z7157 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4220 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1450,Z5537,Z1450,Z1450⟩,⟨Z2342,(R Z6650 u64 64),Z2342,Z2342⟩,⟨(R u121 Z3041 121),Z7401,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z7580,(R u65 Z30 65)⟩,⟨(R u86 Z903 86),Z4650,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u102 Z1744 102),(R Z5830 u62 62),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u104 Z2497 104),(R (R Z6862 u64 64) u70 70),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z281,Z3595,Z7714,Z281⟩,⟨Z1135,(R Z5021 u15 15),Z1135,Z1135⟩,⟨(R Z2001 u40 40),Z6142,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u124 Z2706 124),(R Z7036 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z525,Z3803,Z525,Z525⟩,⟨Z1339,(R (R Z5380 u62 62) u106 106),Z1339,Z1339⟩,⟨Z2219,Z6442,Z2219,Z2219⟩,⟨(R u57 Z2921 57),Z7215,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4288,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1498,Z5571,Z1498,Z1498⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6721 u70 70),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u124 Z3099 124),Z7431,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3422,(R Z7632 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u87 87),Z4692,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1802,Z5865,Z1802,Z1802⟩,⟨Z2581,Z6906,Z2581,Z2581⟩⟩,⟨⟨Z334,Z3645,(R Z7747 u64 64),Z334⟩,⟨(R u86 Z1221 86),(R (R Z5052 u15 15) u62 62),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u104 Z2061 104),Z6214,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2736 53),Z7086,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3856,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨Z2240,Z6494,Z2240,Z2240⟩,⟨(R u121 Z2941 121),Z7252,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z741,(R Z4362 u62 62),Z741,Z741⟩,⟨(R u32 Z1555 32),(R Z5730 u62 62),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2430,(R (R Z6763 u64 64) u70 70),Z2430,Z2430⟩,⟨(R Z3206 u118 118),(R Z7452 u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3489,Z7652,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R Z4926 u15 15) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5999 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6947,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z396 1),Z3725,Z7779,(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5263 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z6294,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2810 53),Z7126,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4060 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z6582,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3010 57),(R Z7306 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z757,Z4420,Z757,Z757⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5761 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2446,(R Z6795 u70 70),Z2446,Z2446⟩,⟨Z3258,(R Z7485 u64 64),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3333,(R Z7551 u64 64),(R u1 Z17 1)⟩,⟨Z859,(R Z4614 u62 62),Z859,Z859⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2485 104),(R Z6837 u70 70),(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u1 Z182 1),Z3570,(R Z7684 u64 64),(R u1 Z182 1)⟩,⟨(R u117 Z1069 117),(R (R Z4977 u15 15) u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z6094,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2679,Z6997,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z467 78),Z3763,Z7843,(R u78 Z467 78)⟩,⟨Z1322,(R (R Z5305 u62 62) u87 87),Z1322,Z1322⟩,⟨Z2161,Z6370,Z2161,Z2161⟩,⟨(R u104 Z2891 104),(R Z7172 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z640,(R Z4238 u87 87),Z640,Z640⟩,⟨Z1470,(R Z5544 u106 106),Z1470,Z1470⟩,⟨Z2347,Z6682,Z2347,Z2347⟩,⟨(R u124 Z3087 124),Z7413,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z7588,(R u65 Z34 65)⟩,⟨Z917,(R Z4665 u62 62),Z917,Z917⟩,⟨Z1770,Z5842,Z1770,Z1770⟩,⟨Z2503,(R Z6878 u70 70),Z2503,Z2503⟩⟩,⟨⟨(R Z303 u15 15),Z3614,Z7728,(R Z303 u15 15)⟩,⟨Z1152,(R Z5028 u15 15),Z1152,Z1152⟩,⟨(R u104 Z2009 104),Z6162,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2715,(R Z7052 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z532,Z3826,Z532,Z532⟩,⟨Z1347,Z5384,Z1347,Z1347⟩,⟨Z2223,Z6454,Z2223,Z2223⟩,⟨(R u57 Z2929 57),Z7227,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4293,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u62 62),Z5580,(R (R (R Z1525 u14 14) u22 22) u62 62),(R (R (R Z1525 u14 14) u22 22) u62 62)⟩,⟨Z2404,(R Z6733 u70 70),Z2404,Z2404⟩,⟨(R u124 Z3103 124),Z7435,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3428,Z7639,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u87 87),Z4706,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1813,(R Z5958 u70 70),Z1813,Z1813⟩,⟨Z2600,Z6930,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z345 4),Z3683,Z7759,(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5214 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2066 104),(R Z6232 u64 64),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2745 117),(R Z7106 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨Z2247,Z6522,Z2247,Z2247⟩,⟨(R u121 Z2945 121),Z7262,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z745,Z4380,Z745,Z745⟩,⟨(R u32 Z1562 32),Z5734,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2434,(R Z6779 u70 70),Z2434,Z2434⟩,⟨Z3211,Z7457,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3498,Z7657,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R Z4933 u15 15) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6022 u70 70),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2647,Z6961,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z418 65),Z3730,(R Z7790 u64 64),(R u65 Z418 65)⟩,⟨Z1294,(R (R Z5270 u87 87) u106 106),Z1294,Z1294⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z7134,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4088 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),Z5487,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2318,(R Z6599 u64 64),Z2318,Z2318⟩,⟨(R u57 Z3014 57),Z7350,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4545 u62 62),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),(R Z5770 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2450,(R Z6804 u70 70),Z2450,Z2450⟩,⟨Z3263,Z7494,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7567,(R u65 Z22 65)⟩,⟨(R Z885 u22 22),Z4628,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1706,Z5810,Z1706,Z1706⟩,⟨(R u104 Z2489 104),(R (R Z6847 u64 64) u70 70),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u65 Z214 65),Z3579,Z7688,(R u65 Z214 65)⟩,⟨(R u86 Z1113 86),(R Z5004 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6110,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u124 Z2694 124),(R Z7008 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z490 u106 106),Z3784,(R Z7848 u64 64),(R Z490 u106 106)⟩,⟨Z1329,Z5322,Z1329,Z1329⟩,⟨Z2198,(R Z6398 u64 64),Z2198,Z2198⟩,⟨(R u104 Z2902 104),Z7190,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4248 u62 62) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1475,Z5554,Z1475,Z1475⟩,⟨(R (R (R Z2374 u14 14) u38 38) u62 62),Z6702,(R (R (R Z2374 u14 14) u38 38) u62 62),(R (R (R Z2374 u14 14) u38 38) u62 62)⟩,⟨(R u124 Z3091 124),(R Z7422 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,(R Z7604 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4673,Z935,Z935⟩,⟨Z1782,(R Z5848 u62 62),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6887,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z309,Z3620,(R Z7732 u64 64),Z309⟩,⟨Z1182,(R Z5037 u15 15),Z1182,Z1182⟩,⟨(R u104 Z2013 104),Z6174,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2724 53),Z7071,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨Z1358,(R Z5395 u62 62),Z1358,Z1358⟩,⟨Z2230,Z6462,Z2230,Z2230⟩,⟨(R u121 Z2933 121),Z7235,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z733,(R Z4306 u62 62),Z733,Z733⟩,⟨(R u86 Z1535 86),(R Z5713 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2412,(R Z6744 u70 70),Z2412,Z2412⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3445,Z7643,(R u4 Z147 4)⟩,⟨(R u4 Z978 4),(R Z4715 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R Z5974 u70 70),Z1817,Z1817⟩,⟨(R Z2607 u118 118),Z6934,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u68 Z366 68),Z3710,(R Z7765 u64 64),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R Z5224 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6258,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u117 Z2750 117),Z7110,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3883,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,Z5460,Z1386,Z1386⟩,⟨(R Z2266 u60 60),Z6536,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z2956 57),(R Z7277 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z749,Z4396,Z749,Z749⟩,⟨Z1571,Z5742,Z1571,Z1571⟩,⟨Z2438,(R Z6783 u70 70),Z2438,Z2438⟩,⟨(R Z3235 u64 64),Z7461,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3505,Z7662,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6034,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2659,Z6972,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z427 65),Z3737,(R Z7795 u64 64),(R u65 Z427 65)⟩,⟨Z1305,(R Z5281 u87 87),Z1305,Z1305⟩,⟨Z2141,Z6316,Z2141,Z2141⟩,⟨(R u117 Z2834 117),Z7141,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4113 u15 15) u62 62),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1423,Z5494,Z1423,Z1423⟩,⟨Z2323,Z6614,Z2323,Z2323⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7367,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z793,(R Z4558 u106 106),Z793,Z793⟩,⟨(R u32 Z1617 32),(R (R Z5777 u62 62) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2455,(R Z6818 u70 70),Z2455,Z2455⟩,⟨(R u124 Z3296 124),Z7510,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3314 u96 96),Z7522,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R (R Z4582 u62 62) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5785 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2477 u64 64),(R Z6825 u70 70),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3540,Z7669,(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),(R Z4960 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1891 53),Z6054,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,Z6980,Z2665,Z2665⟩⟩,⟨⟨Z440,Z3750,(R Z7814 u64 64),Z440⟩,⟨Z1312,(R Z5291 u87 87),Z1312,Z1312⟩,⟨Z2149,Z6342,Z2149,Z2149⟩,⟨(R Z2857 u87 87),Z7150,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4198 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1436 124),(R Z5508 u62 62),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2332,Z6634,Z2332,Z2332⟩,⟨(R u121 Z3038 121),(R Z7396 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7577 u64 64),(R u65 Z27 65)⟩,⟨(R u86 Z897 86),(R Z4642 u62 62),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1735 u38 38),(R Z5821 u62 62),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2494 104),(R (R Z6855 u64 64) u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3591,Z7703,(R (R Z250 u14 14) u38 38)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u118 118),(R Z5011 u15 15),(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R u86 (R Z1128 u70 70) 86) u118 118)⟩,⟨Z1992,Z6134,Z1992,Z1992⟩,⟨(R u124 Z2700 124),Z7031,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z518 u15 15),Z3794,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R Z5371 u62 62),Z1336,Z1336⟩,⟨Z2215,Z6414,Z2215,Z2215⟩,⟨(R u57 Z2918 57),Z7198,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4275 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,Z5567,Z1495,Z1495⟩,⟨(R u78 Z2384 78),(R Z6716 u70 70),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3096 124),Z7427,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7626 u64 64),Z88⟩,⟨Z947,(R Z4688 u62 62),Z947,Z947⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨Z2576,Z6902,Z2576,Z2576⟩⟩,⟨⟨(R Z330 u87 87),Z3641,Z7739,(R Z330 u87 87)⟩,⟨(R u32 Z1200 32),(R (R Z5045 u15 15) u62 62),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6198,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u53 Z2731 53),Z7080,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3841,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,(R Z5406 u62 62),Z1370,Z1370⟩,⟨Z2237,(R Z6490 u64 64),Z2237,Z2237⟩,⟨(R u121 Z2938 121),Z7246,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z738,Z4350,Z738,Z738⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5724,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2425 u15 15),(R Z6750 u70 70),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7449,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3472,Z7649,(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R Z4732 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5990 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2622,Z6942,Z2622,Z2622⟩⟩,⟨⟨Z387,Z3718,Z7774,Z387⟩,⟨(R u121 Z1274 121),(R (R Z5233 u62 62) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨(R u53 Z2807 53),(R Z7117 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3966 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,(R (R Z5471 u62 62) u106 106),Z1391,Z1391⟩,⟨(R u124 Z2278 124),(R Z6566 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z2979 121),(R Z7292 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,(R Z4414 u62 62),Z754,Z754⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5752 u62 62),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2443,(R (R Z6792 u64 64) u70 70),Z2443,Z2443⟩,⟨Z3246,(R Z7473 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,(R Z7538 u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5795,Z1659,Z1659⟩,⟨Z2481,(R Z6831 u70 70),Z2481,Z2481⟩⟩,⟨⟨Z175,Z3566,Z7679,Z175⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4970 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6082,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2670,Z6990,Z2670,Z2670⟩⟩,⟨⟨(R Z462 u14 14),Z3760,(R Z7829 u64 64),(R Z462 u14 14)⟩,⟨Z1317,(R Z5298 u87 87),Z1317,Z1317⟩,⟨Z2157,Z6354,Z2157,Z2157⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7169 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z637,(R Z4224 u87 87),Z637,Z637⟩,⟨Z1453,Z5538,Z1453,Z1453⟩,⟨Z2344,(R Z6652 u64 64),Z2344,Z2344⟩,⟨(R u124 Z3084 124),Z7402,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7585,(R u65 Z31 65)⟩,⟨Z905,Z4652,Z905,Z905⟩,⟨(R u102 Z1750 102),(R Z5833 u62 62),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u104 Z2498 104),(R (R Z6868 u64 64) u70 70),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z291,Z3596,Z7724,Z291⟩,⟨Z1137,(R Z5022 u15 15),Z1137,Z1137⟩,⟨(R u104 Z2004 104),Z6150,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u124 Z2707 124),Z7038,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z526,Z3806,Z526,Z526⟩,⟨Z1340,(R Z5381 u106 106),Z1340,Z1340⟩,⟨Z2220,(R Z6446 u64 64),Z2220,Z2220⟩,⟨(R u57 Z2922 57),Z7217,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4290,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1499,(R Z5575 u62 62),Z1499,Z1499⟩,⟨Z2401,(R Z6723 u70 70),Z2401,Z2401⟩,⟨(R u124 Z3100 124),Z7432,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3424,Z7633,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z966 u87 87),(R Z4701 u62 62),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1803,(R Z5868 u62 62),Z1803,Z1803⟩,⟨Z2582,Z6910,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z335 4),Z3647,Z7749,(R u4 Z335 4)⟩,⟨(R u86 Z1224 86),(R (R Z5056 u15 15) u62 62),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u104 Z2062 104),Z6222,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2742 117),Z7088,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3861,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,(R Z5413 u62 62),Z1375,Z1375⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u121 Z2942 121),Z7254,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z742,(R Z4364 u62 62),Z742,Z742⟩,⟨(R u32 Z1557 32),Z5731,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2431,(R Z6764 u70 70),Z2431,Z2431⟩,⟨Z3207,Z7453,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3491,Z7653,(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R (R Z4928 u15 15) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6002 u70 70),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2639,Z6951,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3726,(R Z7781 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5264 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),(R Z7127 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z595,(R Z4068 u15 15),Z595,Z595⟩,⟨(R u32 Z1395 32),Z5481,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,⟨(R u57 Z3011 57),Z7333,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,(R Z4514 u106 106),Z758,Z758⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5766 u62 62) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2447,(R Z6797 u70 70),Z2447,Z2447⟩,⟨Z3259,(R Z7487 u64 64),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7558,(R u1 Z18 1)⟩,⟨Z864,(R Z4616 u62 62),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5805 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2486,(R (R Z6838 u64 64) u70 70),Z2486,Z2486⟩⟩,⟨⟨(R u1 Z186 1),Z3574,Z7685,(R u1 Z186 1)⟩,⟨(R u86 Z1103 86),(R Z4978 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1914 117),(R Z6098 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2691 u60 60),(R Z7000 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z469,Z3775,(R Z7845 u64 64),Z469⟩,⟨Z1325,(R Z5306 u87 87),Z1325,Z1325⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u104 Z2893 104),Z7176,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z641,(R (R Z4245 u62 62) u87 87),Z641,Z641⟩,⟨Z1471,(R Z5546 u106 106),Z1471,Z1471⟩,⟨Z2348,(R Z6686 u64 64),Z2348,Z2348⟩,⟨(R u124 Z3088 124),Z7414,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R Z7596 u64 64),Z35⟩,⟨Z922,(R Z4666 u62 62),Z922,Z922⟩,⟨Z1771,Z5843,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6880 u64 64) u70 70),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z304,Z3615,(R Z7729 u64 64),Z304⟩,⟨Z1153,(R Z5029 u15 15),Z1153,Z1153⟩,⟨(R u104 Z2010 104),Z6163,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2721 53),Z7066,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z535,Z3827,Z535,Z535⟩,⟨Z1349,(R Z5388 u62 62),Z1349,Z1349⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨(R u121 Z2930 121),Z7228,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4294,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R u86 Z1531 86),(R Z5582 u62 62),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2406,(R Z6734 u70 70),Z2406,Z2406⟩,⟨(R u124 Z3104 124),Z7439,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3430,Z7640,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,Z4708,Z970,Z970⟩,⟨Z1814,(R Z5962 u70 70),Z1814,Z1814⟩,⟨Z2601,(R Z6931 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u4 Z346 4),Z3684,Z7760,(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5218 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6234,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u117 Z2747 117),Z7107,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1379,(R Z5429 u62 62),Z1379,Z1379⟩,⟨Z2253,Z6526,Z2253,Z2253⟩,⟨Z2946,(R Z7264 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z746,(R Z4384 u106 106),Z746,Z746⟩,⟨Z1564,(R Z5736 u62 62),Z1564,Z1564⟩,⟨Z2435,(R Z6780 u70 70),Z2435,Z2435⟩,⟨(R Z3232 u64 64),Z7458,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3500,Z7658,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4935 u15 15) u62 62) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R (R Z6026 u64 64) u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,Z6964,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z421 65),Z3732,Z7791,(R u65 Z421 65)⟩,⟨Z1299,(R (R Z5271 u87 87) u106 106),Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z7135,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4092 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),Z5490,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2319,(R Z6600 u64 64),Z2319,Z2319⟩,⟨(R u57 Z3015 57),Z7353,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4546 u62 62),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1611 32),(R (R Z5772 u62 62) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2451,(R (R Z6805 u64 64) u70 70),Z2451,Z2451⟩,⟨(R u124 Z3291 124),(R Z7500 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7568,(R u65 Z23 65)⟩,⟨(R Z887 u22 22),Z4629,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1712,(R Z5812 u62 62),Z1712,Z1712⟩,⟨Z2490,(R Z6848 u70 70),Z2490,Z2490⟩⟩,⟨⟨(R u65 Z218 65),Z3581,Z7694,(R u65 Z218 65)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5005 u15 15),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6114,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2696,Z7014,Z2696,Z2696⟩⟩,⟨⟨Z493,Z3786,(R Z7850 u64 64),Z493⟩,⟨Z1330,(R Z5325 u62 62),Z1330,Z1330⟩,⟨Z2200,(R Z6400 u64 64),Z2200,Z2200⟩,⟨Z2903,Z7191,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z682 78),(R Z4250 u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1476,(R Z5557 u62 62),Z1476,Z1476⟩,⟨(R u102 Z2376 102),(R Z6706 u64 64),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u124 Z3092 124),Z7423,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3390,Z7605,(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4674,Z938,Z938⟩,⟨Z1787,(R Z5852 u62 62),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z316,Z3632,Z7734,Z316⟩,⟨(R u32 Z1187 32),(R Z5038 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2014,Z6178,Z2014,Z2014⟩,⟨(R u53 Z2725 53),Z7072,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z543,Z3835,Z543,Z543⟩,⟨Z1363,Z5396,Z1363,Z1363⟩,⟨Z2233,Z6466,Z2233,Z2233⟩,⟨(R u121 Z2934 121),(R Z7237 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z734,(R Z4307 u62 62),Z734,Z734⟩,⟨(R u78 Z1536 78),(R (R Z5715 u62 62) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2413,(R Z6745 u70 70),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7444,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3446,Z7644,(R u4 Z150 4)⟩,⟨(R u4 Z980 4),(R Z4716 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R Z5975 u70 70),Z1818,Z1818⟩,⟨(R Z2608 u118 118),Z6936,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3712,Z7766,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1265 121),(R Z5226 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6262,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u117 Z2751 117),Z7111,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3884,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1387,(R Z5462 u62 62),Z1387,Z1387⟩,⟨(R Z2267 u60 60),Z6538,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7287,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨Z1591,(R Z5745 u62 62),Z1591,Z1591⟩,⟨Z2439,(R Z6784 u70 70),Z2439,Z2439⟩,⟨Z3237,Z7466,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3506,Z7663,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R Z4943 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,Z6973,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3738,(R Z7796 u64 64),(R u65 Z428 65)⟩,⟨Z1307,(R (R Z5283 u62 62) u87 87),Z1307,Z1307⟩,⟨Z2143,Z6318,Z2143,Z2143⟩,⟨(R u117 Z2835 117),Z7142,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4114 u15 15) u62 62),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u124 Z1424 124),(R Z5497 u62 62),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2325,Z6618,Z2325,Z2325⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7369 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4564 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1618 32),(R Z5778 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2458,(R Z6819 u70 70),Z2458,Z2458⟩,⟨Z3298,(R Z7511 u64 64),Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42526 ok42526)
