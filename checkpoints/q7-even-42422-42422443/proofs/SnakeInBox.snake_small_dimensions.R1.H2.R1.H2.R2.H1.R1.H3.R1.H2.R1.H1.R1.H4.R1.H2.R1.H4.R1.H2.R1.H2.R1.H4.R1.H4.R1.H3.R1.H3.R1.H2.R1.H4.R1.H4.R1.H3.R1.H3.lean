import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s26995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 123159932780588) (lf 2751782949) (lf 2751782949)) (node (lf 14966988943) (lf 1130525565549002822) (lf 14966988943) (lf 14966988943)) (node (lf 1957999) (lf 1153042460952985622) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767374980) (lf 100064484048948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 1144014369366392884) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151174) (lf 5903624714399380570126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 1153012774809681952) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 8321974277) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 9150620988537844842550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305051) (lf 1153035863346249742) (lf 15101305051) (lf 15101305051)) (node (lf 141304358969569) (lf 1153018272770555942) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 4228128791) (lf 1080990363466727526) (lf 4228128791) (lf 4228128791)) (node (lf 15503909063) (lf 9371927891819419615318) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288199) (lf 6051252714582900473878) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309881) (lf 1153043563551637572) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 100064618266629) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 918829986595897390) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418129) (lf 1153002877862707212) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958063) (lf 8191093043734633545754) (lf 1958063) (lf 1958063))) (node (node (lf 9887797105876965343236) (lf 136348368306228) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363716797751741530148) (lf 1117010363385823284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804116066455) (lf 8117243010447808053262) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1153022670414479392) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1117004866700378188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 1144026463994478650) (lf 17114325167) (lf 17114325167)) (node (lf 15101321435) (lf 7674539170375017906196) (lf 15101321435) (lf 15101321435)) (node (lf 3260681) (lf 1153049059096592422) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 139646433460231) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 1117015867520909402) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 8191093041535610290198) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 1153049062854688862) (lf 3211591) (lf 3211591)))) (node (node (node (lf 122887) (lf 126452763508780) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 981880382318657582) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 6125039685380314759180) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 7969849208440028119066) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 1035927976698888197) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669463) (lf 136347764326452) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 7305631307199385174030) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 1153030366995988512) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563877013) (lf 117656804884566) (lf 14563877013) (lf 14563877013)) (node (lf 2105521) (lf 136354475212858) (lf 2105521) (lf 2105521)) (node (lf 141302345490593) (lf 1153012774004375572) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 1153042462697816112) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 131948911951916) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 131956428734576) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 1153018271696814102) (lf 909421) (lf 909421)) (lf 3490139))) (node (node (node (lf 598057) (lf 963865986695086126) (lf 598057) (lf 598057)) (node (lf 131404458745999) (lf 9371927869829187059758) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832836757) (lf 1153018271025725452) (lf 14832836757) (lf 14832836757)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 117656804573242) (lf 14027202705) (lf 14027202705)) (node (lf 66524279119897) (lf 9150503894947532996662) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 8191147080333092323342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 7010555471708161441828) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269901) (lf 1144034161180262490) (lf 1269901) (lf 1269901)) (node (lf 1459208065340948484) (lf 963882478765523020) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906709701) (lf 1153030366190682132) (lf 15906709701) (lf 15906709701)) (node (lf 3457325) (lf 8191246185913173721150) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 126450682773548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323589) (lf 1130525562327777302) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 7305793441184017317910) (lf 2056431) (lf 2056431)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 136354475212844) (lf 3288670245) (lf 3288670245)) (node (lf 14966939791) (lf 140753058463843) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 6493974574551758274586) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 112159246352436) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 126450682773556) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 1153002877996924942) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 7674638256163890004000) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 139646432919557) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 1080963974449463350) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810651) (lf 1153042460416114702) (lf 1810651) (lf 1810651)) (node (lf 17249067233) (lf 1153022670817132582) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858209) (lf 126452897906790) (lf 6375858209) (lf 6375858209)) (node (lf 5436416071) (lf 1144037465016746070) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365787996358) (lf 7010483406417541988374) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3440955) (lf 8560289158177139441734) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 95666437472300) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 95665833541678) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 6789077436038792790028) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 7010555466210603302938) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758505101) (lf 139646903238708) (lf 13758505101) (lf 13758505101)) (node (lf 34638441930791) (lf 1117012562409111604) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 5903651735997144842254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7969849211738563002400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 1144026464598868044) (lf 3825410071) (lf 3825410071)) (node (lf 1564849) (lf 1080981565829988410) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 6493974571253223391252) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 1153022671488221232) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 123156979630124) (lf 1319057) (lf 1319057)) (node (lf 14564335817) (lf 9371981937213971415130) (lf 14564335817) (lf 14564335817)) (node (lf 15638257865) (lf 6789149499130388987926) (lf 15638257865) (lf 15638257865)) (lf 3260753))) (node (node (node (lf 1171591) (lf 131950455947308) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 95665833590830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 7231844329804901122060) (lf 1728659) (lf 1728659)) (node (lf 9445818464107209818288) (lf 1153029267081691162) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957261) (lf 1080963975187660854) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 963870381587251254) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 8191075022739054264334) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 1153035864554209312) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 123159933132890) (lf 1269787) (lf 1269787)) (node (lf 17248493729) (lf 1117019159478976570) (lf 17248493729) (lf 17248493729)) (node (lf 141302345474209) (lf 7674638249566820237332) (lf 141302345474209) (lf 141302345474209)) (node (lf 3244321) (lf 7969849224932702535736) (lf 3244321) (lf 3244321))) (node (node (lf 29140078370853) (lf 918834384642424876) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 139653010145404) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 7969822184643240591382) (lf 892971) (lf 892971)) (lf 3277149))) (node (node (node (lf 1384583) (lf 123156980342830) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 9150620984139798331438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118761350267028) (lf 7231979437793722482700) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023603) (lf 7305649331493499338784) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 119855827861562) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 9150548930943806783542) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245066907) (lf 7674674275065304383502) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 8560118002699601379364) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1319061) (lf 131956428636165) (lf 1319061) (lf 1319061)) (node (lf 13758963909) (lf 9150566957436944203852) (lf 13758963909) (lf 13758963909)) (node (lf 15839592644) (lf 1153049057888632852) (lf 15839592644) (lf 15839592644)) (node (lf 3244337) (lf 8560226103384309628990) (lf 3244337) (lf 3244337))) (node (node (lf 127005338443943) (lf 139646432919596) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 1130525562596212762) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056363) (lf 1153029266813255702) (lf 2056363) (lf 2056363)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 126452159529004) (lf 7046832169) (lf 7046832169)) (node (lf 1071978771065159878) (lf 6493893502061884063756) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114734831) (lf 7674566195271317061658) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 119852807651335) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 139646432919604) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 6124994650483552600078) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 1153018272367902752) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 69823216705583) (lf 1144014369366966326) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 5903633724897170210836) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 1153025969352065062) (lf 17248952545) (lf 17248952545))) (node (node (lf 4228079631) (lf 1144046255673950320) (lf 4228079631) (lf 4228079631)) (node (lf 5973286981) (lf 9150666042126304673878) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720617126) (lf 8117288050842128351254) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 1153042464845299792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 112155286667271) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1008906383766503470) (lf 11745452171) (lf 11745452171)) (node (lf 16175079633) (lf 8117243009348296425484) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 8560081968405024210970) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961448974183116652550) (lf 100059450884103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 136354475212852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 7231817309306648477710) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956299993) (lf 1153025968949411872) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972893717) (lf 123159664713814) (lf 5972893717) (lf 5972893717)) (node (lf 12819308705) (lf 123159932780602) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 7674566191972782178324) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162383) (lf 1153025970023153712) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 1144009971319816236) (lf 15100813457) (lf 15100813457)) (node (lf 6107537483) (lf 1117012562677792858) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915977) (lf 8560036930209727168534) (lf 136904835915977) (lf 136904835915977)) (lf 3473751))) (node (node (node (lf 139271) (lf 139646903238700) (lf 139271) (lf 139271)) (node (lf 97318524510351) (lf 1008918478394589230) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 8191075021639542636556) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 7969930273233320935450) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 100064484622390) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1080963973643714614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 7010501416418004992014) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8191345248612301635616) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119857170497674) (lf 1035947769988956250) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 131949717749818) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 8560117993903508357140) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227941) (lf 8191246182614638837816) (lf 3227941) (lf 3227941))) (node (node (lf 10773132750418941878276) (lf 1035927976698888236) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 51132727140365) (lf 1144040757646032998) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 1153022669743390742) (lf 811083) (lf 811083)) (lf 3424615))) (node (node (node (lf 1384581) (lf 1080959575597105159) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 1080959576402952238) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 1153030365653811212) (lf 48934106587207) (lf 48934106587207)) (node (lf 137455463973042) (lf 1153011675298037792) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 10403111059) (lf 15033491514) (lf 10403111059) (lf 10403111059)) (node (lf 136901614297257) (lf 9150566945342316298294) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 7231979438893234110478) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 8191246171619522560036) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1810581) (lf 15033401349) (lf 1810581) (lf 1810581)) (node (lf 1630279) (lf 1080987069562355788) (lf 1630279) (lf 1630279)) (node (lf 15839297700) (lf 7010456384819777716246) (lf 15839297700) (lf 15839297700)) (node (lf 3424565) (lf 1153040264614051902) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298467) (lf 1117004865827602476) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1130525562998865952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 1153030366324899862) (lf 8389533805) (lf 8389533805)) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1144050653250650156) (lf 12416524455) (lf 12416524455)) (node (lf 1071978771065127054) (lf 5903624713299868942348) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958119) (lf 8560009910810986151962) (lf 1958119) (lf 1958119))) (node (node (lf 13624369291) (lf 15032811527) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 1080976068271767604) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 7231799294908138962958) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 7674674284960909033504) (lf 17114783959) (lf 17114783959))) (node (node (lf 819738705199775878) (lf 123158993625164) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341879) (lf 1035940071326974010) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 8191029990041315360788) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 1153035864956862502) (lf 3383707) (lf 3383707))) (node (node (lf 6375530511) (lf 136348502556792) (lf 6375530511) (lf 6375530511)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 6789140491931134230550) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260741) (lf 1153043564893814872) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1220741) (lf 15032745989) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 819750798014988334) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132506252353737) (lf 7010456379322219577356) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 8191183115727181119514) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783705509597364358) (lf 981884783251111990) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091751) (lf 126452159529012) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486395928) (lf 6125039686479826386958) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136904835801273) (lf 7674737335355692335136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 1080981567373705302) (lf 10268893333) (lf 10268893333)) (node (lf 1515697) (lf 119855089664058) (lf 1515697) (lf 1515697)) (node (lf 141302345490649) (lf 6789140490831622602772) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 1153030368069730352) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 117653515960364) (lf 3422871587) (lf 3422871587)) (node (lf 13758980235) (lf 1117019166458445926) (lf 13758980235) (lf 13758980235)) (node (lf 16712016041) (lf 7231916392896497319958) (lf 16712016041) (lf 16712016041)) (lf 3293529))) (node (node (node (lf 335889) (lf 819750798618968110) (lf 335889) (lf 335889)) (node (lf 96218744414351) (lf 963865986091106350) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352149) (lf 1153011673955860492) (lf 14564352149) (lf 14564352149)) (node (lf 974931) (lf 1153042461221421082) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1144014369366392839) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 7896125297933001785398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843141784) (lf 6789149494732342476814) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347548) (lf 1153043561135718432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832378011) (lf 1117012563415990362) (lf 14832378011) (lf 14832378011)) (node (lf 945866985711370435) (lf 139646433460282) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 9445746397716005126304) (lf 8560145015501272629268) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 1153042463234687032) (lf 3211559) (lf 3211559))) (node (node (lf 56628003282983) (lf 1144014369366392876) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 140754333827084) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 8117423158830949711894) (lf 1958125) (lf 1958125)) (lf 3342697))) (node (node (node (lf 1646737) (lf 95666572329006) (lf 1646737) (lf 1646737)) (node (lf 62125695672337) (lf 123157516566580) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1153043559793541132) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7231871362397781671968) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 131948912001031) (lf 14161240211) (lf 14161240211)) (node (lf 1116994424628641944) (lf 1117015865104990262) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605901) (lf 8560145012202737745934) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099733975230) (lf 1153043561404153892) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214813711) (lf 139653010145287) (lf 2214813711) (lf 2214813711)) (node (lf 14430052551) (lf 1144026463994871884) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798886) (lf 8117261029244364079126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 1153049060707205182) (lf 3473719) (lf 3473719))) (node (node (lf 8486322021408760414342) (lf 123159664312364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966988999) (lf 140754334122032) (lf 14966988999) (lf 14966988999)) (node (lf 8389500973) (lf 8560262110191096102934) (lf 8389500973) (lf 8389500973)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 119855089664044) (lf 3288670247) (lf 3288670247)) (node (lf 16040730767) (lf 140754334384208) (lf 16040730767) (lf 16040730767)) (node (lf 7584211047) (lf 8560289131788860375062) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 100059182432263) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 112155286782004) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 7010429358823966933006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 6789194540624220913696) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243022086067363844) (lf 8926494778) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11585104749883086422042) (lf 1035927978175676470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890977997) (lf 8560262105793049591822) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249067257) (lf 7305739406784581795878) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375612439) (lf 1117019160485757030) (lf 6375612439) (lf 6375612439)) (node (lf 8486466154191170060422) (lf 1080987070233444438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 6125039690877872898070) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326265) (lf 1153035867104346182) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 117656804573189) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 123156979679278) (lf 15637815465) (lf 15637815465)) (node (lf 1513271052884082760) (lf 5903633720499123699724) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1974385) (lf 1153011674895384602) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270329483268) (lf 136347495333895) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11363716797751741530132) (lf 1144031961552699444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798002144061571270) (lf 8191029986742780477454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 7231979448788838760480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 140200551833775) (lf 981902372551442490) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321431) (lf 8191048004439824875540) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 7010591507102250238000) (lf 3293449) (lf 3293449))) (node (node (lf 158331889188880) (lf 139647037456508) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027399365) (lf 123159933059162) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757367775272) (lf 8560027923010472411158) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457357))) (node (node (node (lf 188423) (lf 126450682658823) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 123156979728430) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761491) (lf 6493974566855176880140) (lf 1761491) (lf 1761491)) (node (lf 9445818464107210014928) (lf 8191210137324945391642) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957263) (lf 1080963973643681797) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841255) (lf 1144050653250650164) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509769) (lf 7674566188674247294990) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058409375531192) (lf 7969930276531855818784) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416458905) (lf 1144031962022789206) (lf 12416458905) (lf 12416458905)) (node (lf 2105505) (lf 15033401402) (lf 2105505) (lf 2105505)) (node (lf 123709890961617) (lf 6789194534027151147028) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 1153043562209460272) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 136347495333932) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 1144046261780856944) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 7010591492808599076886) (lf 893027) (lf 893027)) (lf 3539291))) (node (node (node (lf 79791760605869320014184452) (lf 963865986829303854) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 1117015864568119342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564237461) (lf 7010591487311040937996) (lf 14564237461) (lf 14564237461)) (node (lf 111830139851395718072385586) (lf 6789140497428692369440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 119852807700485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511025036863824265240) (lf 1008923976489680950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584816600607743361050) (lf 8560081961807954444302) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328845) (lf 126458870415365) (lf 14832328845) (lf 14832328845)) (node (lf 1459208065542299652) (lf 9371909871923351961676) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15906709669) (lf 1153035863748902932) (lf 15906709669) (lf 15906709669)) (node (lf 3522861) (lf 1153030369009254462) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120685952419553286) (lf 131948912001068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 140754333909014) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 7674728322658879438870) (lf 1958091) (lf 1958091)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 15033401388) (lf 3825541157) (lf 3825541157)) (node (lf 14966907023) (lf 140754334580840) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 6789122479731647971354) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 117656670355508) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 131948912001076) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 5682272792713718054926) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7969786161343779700768) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 139646432919559) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 9372026953419035902006) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 1153043559927758862) (lf 14832853197) (lf 14832853197)) (node (lf 141303956250849) (lf 7674701309857208188966) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1812127759) (lf 1144040758250029158) (lf 1812127759) (lf 1812127759)) (node (lf 5973286983) (lf 8855473100950141190230) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365787996326) (lf 7231844335302459260950) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473723) (lf 1153043563685855302) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 100064484048940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1144009971319865390) (lf 3959791659) (lf 3959791659)) (node (lf 16174948557) (lf 7010438364923710062604) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 7674638252865355120666) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 139646432870407) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930775) (lf 119855089664052) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 6493947546356924235790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 8117423164328507850784) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 981902375437156438) (lf 5972893719) (lf 5972893719)) (node (lf 1564833) (lf 1117010363385823290) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 6789122476433113088020) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 7969849220534656024624) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 1035923578652311596) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 9150666044325327929434) (lf 15638077641) (lf 15638077641)) (node (lf 15638257833) (lf 7305658333195195957270) (lf 15638257833) (lf 15638257833)) (lf 3342673))) (node (node (node (lf 1237127) (lf 136347495268359) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 1144009971319914542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 7305631306099873546252) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464106941382832) (lf 7674737332057157451802) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288604689) (lf 1116992771199516677) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 8560009904213916385294) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 8191327234213792120864) (lf 1007675) (lf 1007675))) (node (node (lf 6107389979) (lf 123159932780551) (lf 6107389979) (lf 6107389979)) (node (lf 17248428193) (lf 126452159529018) (lf 17248428193) (lf 17248428193)) (node (lf 141302345441489) (lf 8560081965106489327636) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 8191210153817619808312) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 963870381587218476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458688581) (lf 9150666050922397696102) (lf 51132458688581) (lf 51132458688581)) (node (lf 909411) (lf 8117396137233185439766) (lf 909411) (lf 909411)) (lf 3342685))) (node (node (node (lf 1646727) (lf 123156979630087) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 1035923580129165358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960373522580) (lf 8191210129628363997196) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056403) (lf 7674584212968361459744) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 15032860677) (lf 5570207763) (lf 5570207763)) (node (lf 12416639145) (lf 963870384137617462) (lf 12416639145) (lf 12416639145)) (node (lf 122610245001371) (lf 8191183109130111352846) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953151) (lf 7674701308757696561188) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319053) (lf 131956428808304) (lf 1319053) (lf 1319053)) (node (lf 13758963909) (lf 981896877275037772) (lf 13758963909) (lf 13758963909)) (node (lf 15839592612) (lf 5903651740395191353366) (lf 15839592612) (lf 15839592612)) (node (lf 3260721) (lf 1153035866567475262) (lf 3260721) (lf 3260721))) (node (node (lf 127005875314855) (lf 963882476215304236) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 140754333941786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 7674737329858134196246) (lf 1663147) (lf 1663147)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1144040757645852716) (lf 7046897705) (lf 7046897705)) (node (lf 999913480043151502) (lf 7010402336126691033100) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974511) (lf 7969714100451206758426) (lf 1974511) (lf 1974511))) (node (node (lf 11476787339) (lf 119855827861556) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 963882476215304244) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 6493929531958414721038) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 7010591498306157215776) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546404981246148614) (lf 981896877879017548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341883) (lf 963882476215304250) (lf 8523341883) (lf 8523341883)) (node (lf 1810637) (lf 6789077440436839301140) (lf 1810637) (lf 1810637)) (node (lf 1157564758855909600) (lf 8191246172719034187814) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 6375563279) (lf 1144046255204073479) (lf 6375563279) (lf 6375563279)) (node (lf 7047028805) (lf 1080981566635507798) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 8191075027137100775446) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1153043564356943952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 112159246352428) (lf 303109) (lf 303109)) (node (lf 95668988559498) (lf 8486322024702932336686) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206673) (lf 8191029985643268849676) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488242360368) (lf 1153018271965249562) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956875) (lf 918834388467810358) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 15033401396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 7969687072256372719630) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 7674728328156437577760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825475609) (lf 1035945570965700694) (lf 3825475609) (lf 3825475609)) (node (lf 17248542905) (lf 1035947767908483130) (lf 17248542905) (lf 17248542905)) (node (lf 141302345490653) (lf 8191075026037589147668) (lf 141302345490653) (lf 141302345490653)) (node (lf 3244303) (lf 7674728336952530599984) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 100059182432300) (lf 1335331) (lf 1335331)) (node (lf 1679563) (lf 9372063002007264231514) (lf 1679563) (lf 1679563)) (node (lf 136904835915945) (lf 1153012774138593302) (lf 136904835915945) (lf 136904835915945)) (lf 3211609))) (node (node (node (lf 204807) (lf 139646432804871) (lf 204807) (lf 204807)) (node (lf 97318524477583) (lf 1008923975952810030) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 8560009903114404757516) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 8191291202118238208026) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 100063880069127) (lf 10805715087) (lf 10805715087)) (node (lf 9076653869361651925142) (lf 1116992771199549494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 7674584203072756809742) (lf 16711884953) (lf 16711884953)) (node (lf 1711436586065756268) (lf 8560280130087163756576) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805797013) (lf 1080983766262743130) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 1144046255204073530) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 1153022669609173012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260709) (lf 1153030368606601272) (lf 3260709) (lf 3260709))) (node (node (lf 11342749859) (lf 1080963973643681836) (lf 11342749859) (lf 11342749859)) (node (lf 51132458639373) (lf 9372063014101892137072) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 7305766419586253045782) (lf 811051) (lf 811051)) (lf 3457383))) (node (node (node (lf 1646725) (lf 1080959577141149742) (lf 1646725) (lf 1646725)) (node (lf 62125695688745) (lf 1116988373421981742) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587159) (lf 1153035863212032012) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 6494001599448057430048) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 126450682773509) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 9371927874227233570870) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224362949183415074970) (lf 7674701296663068655630) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140203773386943) (lf 1153030367264423972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1810573) (lf 15033475196) (lf 1810573) (lf 1810573)) (node (lf 56630687899719) (lf 123158993535052) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 7231817313704694988822) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 1153042463637340222) (lf 3522869) (lf 3522869))) (node (node (lf 127005875364007) (lf 112158508154924) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 140754333990944) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 8191291199919214952470) (lf 7584194637) (lf 7584194637)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 139646433460268) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770662473870) (lf 6051198665889813790732) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 1153009475872096282) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 15033491508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067571941522) (lf 1144026463994478644) (lf 100067571941522) (lf 100067571941522)) (node (lf 118211661586583) (lf 7305586271203111387150) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 7969822190140798730272) (lf 17114783927) (lf 17114783927))) (node (node (lf 963853893275631750) (lf 1035940071326973957) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1080976068271767610) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 8559964871516177481748) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 8191345251910836518950) (lf 3178761) (lf 3178761))) (node (node (lf 6375858199) (lf 1144050653720461432) (lf 6375858199) (lf 6375858199)) (node (lf 13490512069) (lf 1144031961553010774) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 7010501420816051503126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293509) (lf 1153049062452035672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1351813) (lf 15033475116) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 9371765740242601426990) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353681) (lf 8191048000041778364428) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1153022670011826202) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 981884783385329718) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1144040757645852724) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 6493974567954688507918) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186392) (lf 7969885240535582031904) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805780631) (lf 1117010364258517078) (lf 10805780631) (lf 10805780631)) (node (lf 1515681) (lf 1144034160575987770) (lf 1515681) (lf 1515681)) (node (lf 123710025179297) (lf 8560027921910960783380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277077) (lf 8560226095687728234544) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 119852807651372) (lf 11208532131) (lf 11208532131)) (node (lf 1663171) (lf 126458870595686) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 7674638250666331865110) (lf 136905372803273) (lf 136905372803273)) (lf 3359067))) (node (node (node (lf 598033) (lf 819750793317302279) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 1008926174976098350) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832787653) (lf 8191102043237306908684) (lf 14832787653) (lf 14832787653)) (node (lf 974899) (lf 8560289133987883630618) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1144014369970962486) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 8043699250522946633782) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1153012773601722382) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1153049058693939232) (lf 2089087) (lf 2089087))) (node (node (lf 10403094669) (lf 119855693922394) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 8043744298613848326220) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 1153025968144105492) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227943) (lf 1153043562746331192) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 112155286781996) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 140747018625038) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056429) (lf 8191210135125922136086) (lf 2056429) (lf 2056429)) (lf 3391851))) (node (node (node (lf 1384601) (lf 1144009971790233646) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1080963973643681844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1153049057351761932) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 7674593220167616217120) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 131950455947322) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 123157517140022) (lf 34638576115739) (lf 34638576115739)) (node (lf 191321265094732) (lf 1153025967741452302) (lf 191321265094732) (lf 191321265094732)) (node (lf 9445881521099197104318) (lf 1153049058962374692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4228128795) (lf 139653010219134) (lf 4228128795) (lf 4228128795)) (node (lf 14430036163) (lf 1008926177660452950) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563297027211302) (lf 8191048005539336503318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 1153030369411907652) (lf 3211577) (lf 3211577))) (node (node (lf 8486322024707362447494) (lf 1080981565829988396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040730823) (lf 140754334187576) (lf 16040730823) (lf 16040730823)) (node (lf 1974509) (lf 1153040261929697302) (lf 1974509) (lf 1974509)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1144034160575987756) (lf 3825541159) (lf 3825541159)) (node (lf 14966939847) (lf 140754334482524) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 1153043560464629782) (lf 8523751535) (lf 8523751535))) (node (node (lf 1006739467) (lf 100064618266676) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 119852807700532) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038389123694614) (lf 7674512145478718750734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 7010555469509138186272) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220755) (lf 8321974279) (lf 1220755) (lf 1220755)) (node (lf 94905178124557991190806554) (lf 9371981917422762115126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305051) (lf 1153040261392826382) (lf 15101305051) (lf 15101305051)) (node (lf 141304358904033) (lf 7674674288259443916838) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4228128783) (lf 126452159528965) (lf 4228128783) (lf 4228128783)) (node (lf 1646665) (lf 1117015867252473942) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 6493974572352735019030) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 8191327255104513048646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 15033475079) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1080959575597154350) (lf 15637881001) (lf 15637881001)) (node (lf 1513254010118275088) (lf 6051207673089068548108) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 62129856716849) (lf 8191102050933888303130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940491) (lf 8926494772) (lf 9731940491) (lf 9731940491)) (node (lf 93091568007182266614972436) (lf 123159932780596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 8559964868217642598414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 7305766425083811184672) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 112159112527948) (lf 1677910037) (lf 1677910037)) (node (lf 139650796011694) (lf 123159664312378) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862871) (lf 1153006176934510612) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 7674674293757002055728) (lf 3326217) (lf 3326217))) (node (node (lf 1319065) (lf 819750793317302316) (lf 1319065) (lf 1319065)) (node (lf 14564270277) (lf 1144037465285181530) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 1153011674626949142) (lf 16175145191) (lf 16175145191)) (lf 3211601))) (node (node (node (lf 319495) (lf 131950321729580) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 1080959575597203502) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794259) (lf 6789122472035066576908) (lf 1794259) (lf 1794259)) (node (lf 9445818464107210014896) (lf 8560145018799807512602) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731789) (lf 1080963975053443126) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 139646433460276) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 7969714093854136991758) (lf 136904298930391) (lf 136904298930391)) (node (lf 1024123) (lf 8191291205416773091360) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 1144031962157006934) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 139653010145338) (lf 12416589985) (lf 12416589985)) (node (lf 141302345474265) (lf 7010555462912068419604) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522847) (lf 1153049059767681072) (lf 3522847) (lf 3522847))) (node (node (lf 12013887651) (lf 139646432870444) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 136354475245688) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 7231952421693516349462) (lf 1007725) (lf 1007725)) (lf 3195229))) (node (node (node (lf 1187975) (lf 981880385204600878) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 123156980269102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960776290500) (lf 7674674273965792755724) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056439) (lf 7010501426313609642016) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 119855693643834) (lf 1204243) (lf 1204243)) (node (lf 94300641405253634983526424) (lf 8486466144289054965814) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 1153018271159943182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 7010591500505180471332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1810587) (lf 126458870415367) (lf 1810587) (lf 1810587)) (node (lf 13758931139) (lf 1008926176989364300) (lf 13758931139) (lf 13758931139)) (node (lf 15637979301) (lf 1153042460818767892) (lf 15637979301) (lf 15637979301)) (node (lf 3457327) (lf 7969930293024530235454) (lf 3457327) (lf 3457327))) (node (node (lf 96218610196643) (lf 136347495383084) (lf 96218610196643) (lf 96218610196643)) (node (lf 130306155323533) (lf 1130491477735243802) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 8117450180428713984022) (lf 1958059) (lf 1958059)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 139653010145324) (lf 7046766629) (lf 7046766629)) (node (lf 16040648847) (lf 5682236762817187397644) (lf 16040648847) (lf 16040648847)) (node (lf 8523735087) (lf 7010483408616565243930) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 117656804573236) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 136347495383092) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881991) (lf 5903633721598635327502) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 8191147090228696973344) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 139647037456442) (lf 3691175955) (lf 3691175955)) (node (lf 69823216705591) (lf 1116992771468492854) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1153049057485979662) (lf 15101305037) (lf 15101305037)) (node (lf 17249018097) (lf 8191210143922015158310) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228079639) (lf 131950321827952) (lf 4228079639) (lf 4228079639)) (node (lf 7047028807) (lf 9150621006130030886998) (lf 7047028807) (lf 7047028807)) (node (lf 1071984270166769830) (lf 7674566193072293806102) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506491) (lf 1153049061244076102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 8925954092) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 819750793585803310) (lf 3959808043) (lf 3959808043)) (node (lf 14027432081) (lf 7305586270103599759372) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510992432) (lf 7969786158045244817434) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 139647037456436) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1144034160575987764) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 6789095451536813932558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 8191210140623480274976) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 981902375571374166) (lf 2214797333) (lf 2214797333)) (node (lf 2105535) (lf 117656066375738) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 7010483405318030360596) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 8191210149419573297200) (lf 3260685) (lf 3260685))) (node (node (lf 1843361) (lf 1116988373152940076) (lf 1843361) (lf 1843361)) (node (lf 15638143177) (lf 1080983765658763354) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 7674593214670058078230) (lf 136905372803303) (lf 136905372803303)) (lf 3408215))) (node (node (node (lf 1368199) (lf 8926494764) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122137102) (lf 7896125293534955274286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134467) (lf 7674566187574735667212) (lf 14430134467) (lf 14430134467)) (node (lf 9445818463007429755056) (lf 8191246166121964421146) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436088337) (lf 1116992771199516679) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 123157516599350) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 1153009475066789902) (lf 16711950553) (lf 16711950553)) (node (lf 2089211) (lf 8560262115688654241824) (lf 2089211) (lf 2089211))) (node (node (lf 14698111123) (lf 123159933149274) (lf 14698111123) (lf 14698111123)) (node (lf 1153025970560958624) (lf 1144040757645852730) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 123709622460577) (lf 1153018271562596372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 8560145035292481929272) (lf 3326241) (lf 3326241))) (node (node (lf 10773096719422698307588) (lf 981884780365135916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132727140421) (lf 1080990362728530022) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 8191183113528157863958) (lf 909387) (lf 909387)) (lf 3318163))) (node (node (node (lf 1187973) (lf 123156980359214) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 9371981913024715604014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776175764) (lf 1153025967607234572) (lf 120960776175764) (lf 120960776175764)) (node (lf 2056371) (lf 8191093047033168429088) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 15033475130) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 1008926175512969270) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 8560117990604973473806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 8191210142822503530532) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1810593) (lf 131956428636167) (lf 1810593) (lf 1810593)) (node (lf 1646789) (lf 9371927886321861476428) (lf 1646789) (lf 1646789)) (node (lf 129757942939812) (lf 6493947550754970746902) (lf 129757942939812) (lf 129757942939812)) (node (lf 3309873) (lf 8191327250706466537534) (lf 3309873) (lf 3309873))) (node (node (lf 100617059360931) (lf 123158993141804) (lf 100617059360931) (lf 100617059360931)) (node (lf 8117504253868195217548) (lf 855771896774901792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1126030764565676202) (lf 8117459187627968741398) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 131949717749804) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074081079438) (lf 7674485122781442850828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 8117288053041151606810) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 15032811525) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 981896874993221684) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 6789077437138304417806) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 7231952427191074488352) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782161559) (lf 981896878013235276) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 981896874993221690) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 7010438369321756573716) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 1153030367398641702) (lf 3416479) (lf 3416479))) (node (node (lf 6375858203) (lf 1144046255808168048) (lf 6375858203) (lf 6375858203)) (node (lf 5973352521) (lf 9372026971011221946454) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 8560009908611962896406) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 1153049061915164752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 565253) (lf 117656670355500) (lf 565253) (lf 565253)) (node (lf 26941055131685) (lf 8855256906177794457646) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 1153003977374351372) (lf 16174948497) (lf 16174948497)) (node (lf 13577312604388730732592) (lf 7010591495007622332442) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745239183) (lf 918834388602028086) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 139653010145332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854838808) (lf 8191048001141289992206) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905775325369) (lf 8560172043696106668064) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 1080981567239487574) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 1080983764853276730) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212065) (lf 8560009907512451268628) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178773) (lf 8560172052492199690288) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 3892740140) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 1144034160576266330) (lf 13758980291) (lf 13758980291)) (node (lf 16712081641) (lf 6789194535126662774806) (lf 16712081641) (lf 16712081641)) (lf 3227993))) (node (node (node (lf 335879) (lf 139647037456428) (lf 335879) (lf 335879)) (node (lf 105015240155279) (lf 8855401021365870575662) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836819) (lf 1153009474932572172) (lf 14832836819) (lf 14832836819)) (node (lf 958515) (lf 1153035864151556122) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 100064618840118) (lf 11879456911) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 100063880101942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 8560027918612425900046) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065756252) (lf 1153042461624074272) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805797005) (lf 1080983766396960858) (lf 10805797005) (lf 10805797005)) (node (lf 13624729795) (lf 136347764326458) (lf 13624729795) (lf 13624729795)) (node (lf 8302034753247350751392) (lf 7674701299961603538964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309861) (lf 1153035866164822072) (lf 3309861) (lf 3309861))) (node (node (lf 92370051022980) (lf 1116992771199516716) (lf 92370051022980) (lf 92370051022980)) (node (lf 100344827939109294114947140) (lf 1144046255204171888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 7674701301061115166742) (lf 614443) (lf 614443)) (lf 3211625))) (node (node (node (lf 1253521) (lf 1116988374025961518) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 9372062977818008420398) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775721031) (lf 1153040261258608652) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 6789149504627947126816) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 126450682773511) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 1035951071812173878) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 7969849201842958352398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 1153035864822644772) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990879889287708812) (lf 15033491580) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12027664485213765386246) (lf 1144037464345657420) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273252903) (lf 7674539171474529533974) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 8560289153779092930622) (lf 3408183) (lf 3408183))) (node (node (lf 6715398561535624495238) (lf 1144026463994478636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415751) (lf 140754334023716) (lf 14027415751) (lf 14027415751)) (node (lf 7584194605) (lf 8560226081394077073430) (lf 7584194605) (lf 7584194605)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 819750793317351470) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 7010501423015074758682) (lf 2089199) (lf 2089199))) (node (node (lf 1155085) (lf 126452763508788) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 123159664312372) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 7674521152677973508110) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 8191183119025716002848) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 1080976069681348684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 1117004865827602490) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1153003977911222292) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1153042462026727462) (lf 3211529) (lf 3211529))) (node (node (lf 6375858191) (lf 1144050653854679160) (lf 6375858191) (lf 6375858191)) (node (lf 14027399367) (lf 1035951074228093018) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 7674584207470803320854) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 1153043565162250332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 15032745991) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292748) (lf 918829986595946542) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8855446076609772716176) (lf 1153006176397639692) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 7231979445490303877146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 123157517213750) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 131949717749812) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384969) (lf 6789122473134578204686) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315186360) (lf 8191246169420499304480) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416393367) (lf 117656670666838) (lf 12416393367) (lf 12416393367)) (node (lf 2105529) (lf 126458870415418) (lf 2105529) (lf 2105529)) (node (lf 141302345490641) (lf 1153011674492731412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293461) (lf 1153035865627951152) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 15032811564) (lf 11476967587) (lf 11476967587)) (node (lf 1794251) (lf 1144040764222718054) (lf 1794251) (lf 1794251)) (node (lf 136905372803241) (lf 8191147084731138834454) (lf 136905372803241) (lf 136905372803241)) (lf 3391835))) (node (node (node (lf 335897) (lf 95666437570606) (lf 335897) (lf 335897)) (node (lf 105015105872015) (lf 8855419035764380090414) (lf 105015105872015) (lf 105015105872015)) (node (lf 14161584277) (lf 7674638245168773726220) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 1153043560733065242) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 112159246352442) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 1008918478931460150) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 7010555459613533536270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 8560036937906308562980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269909) (lf 1144034161046044762) (lf 1269909) (lf 1269909)) (node (lf 11953832472922519257092) (lf 1008923977966075980) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9445746396616225063072) (lf 1153029266679037972) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260711) (lf 1153049060304551992) (lf 3260711) (lf 3260711))) (node (node (lf 88858040197222780681601030) (lf 119852807700524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 140754333843470) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 8560145016600784257046) (lf 1941707) (lf 1941707)) (lf 3457387))) (node (node (node (lf 1646745) (lf 1144009971319816199) (lf 1646745) (lf 1646745)) (node (lf 91882494582086001678942224) (lf 1116992771199516724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 5534689832924518449166) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 8191102054232423186464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 136348368306234) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1144037462869262390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 191323345494106) (lf 1153029266276384782) (lf 191323345494106) (lf 191323345494106)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612443) (lf 1080990361923141637) (lf 6375612443) (lf 6375612443)) (node (lf 15503777987) (lf 8855419057754612645974) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777095) (lf 8559982887014198624278) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 1153035866970128452) (lf 3227961) (lf 3227961))) (node (node (lf 8486322024707295297670) (lf 1117010363385823276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382927) (lf 1130525565012131902) (lf 14027382927) (lf 14027382927)) (node (lf 16175177933) (lf 8191345243114743496726) (lf 16175177933) (lf 16175177933)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 126458870415404) (lf 7046766631) (lf 7046766631)) (node (lf 13624729743) (lf 140754334498910) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 1153049058022850582) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 8925954100) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 15032860724) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 8559955861018387841038) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7231916398394055458848) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253525) (lf 9060712506) (lf 1253525) (lf 1253525)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8191345238716696985614) (lf 14832853197) (lf 14832853197)) (node (lf 17249067249) (lf 8560118003799113007142) (lf 17249067249) (lf 17249067249))) (node (node (lf 6375612431) (lf 126452763689062) (lf 6375612431) (lf 6375612431)) (node (lf 4899528773) (lf 123159664623702) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 6789122477532624715798) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 1153042464174211142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 139647037456389) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1116988373152989230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1513271052884049936) (lf 6493929530858903093260) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129722695729) (lf 1153012774407028762) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758472331) (lf 9060712500) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 1080983764853276724) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1153003977508569102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 7674701306558673305632) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797335) (lf 1144026464464650316) (lf 2214797335) (lf 2214797335)) (node (lf 1564857) (lf 1035945568885194810) (lf 1564857) (lf 1564857)) (node (lf 17114603743) (lf 6125039689778361270292) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765))) (node (node (lf 15100813465) (lf 95661404307500) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 9150621008329054142554) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 6494001593950499291158) (lf 16712016103) (lf 16712016103)) (lf 3244369))) (node (node (node (lf 581639) (lf 131948911886343) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 1116988373153038382) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 7010483400919983849484) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 1153025968546758682) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473613) (lf 1080963973643681799) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 918834384642457654) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509721) (lf 8117288046444081840142) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 8560226086891635212320) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 123159932780549) (lf 14564139161) (lf 14564139161)) (node (lf 17248493745) (lf 1080990361923141690) (lf 17248493745) (lf 17248493745)) (node (lf 141302345474257) (lf 7231916391796985692180) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211553) (lf 7674701319752812838968) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 100059450884140) (lf 1351717) (lf 1351717)) (node (lf 51132727140427) (lf 1144050659827368056) (lf 51132727140427) (lf 51132727140427)) (node (lf 893003) (lf 7674674279463350894614) (lf 893003) (lf 893003)) (lf 3244381))) (node (node (node (lf 1253511) (lf 981880382318559239) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 1144037462332391470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960776290452) (lf 1153022669072302092) (lf 120960776290452) (lf 120960776290452)) (node (lf 2023635) (lf 7231862355198526914592) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 119852807700487) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 8855401025763917086774) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350171) (lf 7010591488410552565774) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953199) (lf 7674674287159932289060) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805747853) (lf 126458870685798) (lf 10805747853) (lf 10805747853)) (node (lf 1614019) (lf 8855419052257054507084) (lf 1614019) (lf 1614019)) (node (lf 15906414757) (lf 1153043560330412052) (lf 15906414757) (lf 15906414757)) (node (lf 3211569) (lf 8191291221909447508030) (lf 3211569) (lf 3211569))) (node (node (lf 100617059377319) (lf 8321974316) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886822541) (lf 1130507970409906202) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 8191237156723686408214) (lf 2056395) (lf 2056395)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 1117019159478976556) (lf 3825606697) (lf 3825606697)) (node (lf 16040845455) (lf 5903597691702104670220) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 7231844337501482516506) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 119855693643828) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8321974324) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 6051207674188580175886) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114800375) (lf 8560081971703559094304) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838659603) (lf 963882479369502796) (lf 5838659603) (lf 5838659603)) (node (lf 4228341807) (lf 9372062982216054931510) (lf 4228341807) (lf 4228341807)) (node (lf 1843421) (lf 5682272796012252938260) (lf 1843421) (lf 1843421)) (node (lf 17249018081) (lf 8560145025396877279270) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375563287) (lf 131950456045680) (lf 6375563287) (lf 6375563287)) (node (lf 5436416069) (lf 1035945570361720918) (lf 5436416069) (lf 5436416069)) (node (lf 1108013067185733798) (lf 7969714098252183502870) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3522875) (lf 1153040265822011472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106501) (lf 112159112134700) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 7896026214343152943150) (lf 11745452195) (lf 11745452195)) (node (lf 15101206729) (lf 7674521151578461880332) (lf 15101206729) (lf 15101206729)) (node (lf 111225344864161882050265136) (lf 8191147086930162090010) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 100064484081718) (lf 3154255887) (lf 3154255887)) (node (lf 34638307581975) (lf 131956428636212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 7010456380421731205134) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 8560145022098342395936) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 123159664697430) (lf 3825410069) (lf 3825410069)) (node (lf 12819308721) (lf 1144031961552699450) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 7231844334202947633172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293453) (lf 8560145030894435418160) (lf 3293453) (lf 3293453))) (node (node (lf 15100813465) (lf 95665833492524) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 9372026973210245202010) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 8191102048734865047574) (lf 132506789404841) (lf 132506789404841)) (lf 3424599))) (node (node (node (lf 1630343) (lf 139646432804869) (lf 1630343) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 8043699246124900122670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 8117288045344570212364) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 1153030366593335322) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 100063880069125) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1035927976698921014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 6789140487533087719438) (lf 15101272217) (lf 15101272217)) (node (lf 2056411) (lf 1153040262600785952) (lf 2056411) (lf 2056411))) (node (node (lf 14698111115) (lf 1035947767908483077) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1117024657037197370) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 7674674278363839266836) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178789) (lf 1153025970560024632) (lf 3178789) (lf 3178789))) (node (node (lf 10773132748219717271556) (lf 123157516566572) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 1117019159747559526) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 8560117995003019984918) (lf 909355) (lf 909355)) (lf 3359079))) (node (node (node (lf 1253509) (lf 1080959577006932014) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9150666020136072118318) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1153029266142167052) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8560027928508030550048) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 15032860679) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855419040162426601526) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1153022669206519822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 8560145024297365651492) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1220749) (lf 131956428824688) (lf 1220749) (lf 1220749)) (node (lf 1679557) (lf 1035951073288568908) (lf 1679557) (lf 1679557)) (node (lf 15570862244) (lf 6789095455934860443670) (lf 15570862244) (lf 15570862244)) (node (lf 3375413) (lf 8560262132181328658494) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427555) (lf 1080976068271767596) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 1130507970812559392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8191246163922941165590) (lf 1941613) (lf 1941613)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 136347764326444) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065159822) (lf 1152999579327774732) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 8191075029336124031002) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 15033475124) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 123158993141812) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 7010438366023221690382) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 7305739403486046912544) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 123158993608780) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672815) (lf 123158993141818) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 7674521155976508391444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 8191291208715307974694) (lf 3514795) (lf 3514795))) (node (node (lf 4228046863) (lf 136348368339064) (lf 4228046863) (lf 4228046863)) (node (lf 7047094345) (lf 1117010363654537302) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 1153009475603660822) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 1153042465382170712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 119855693643820) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9150404811357684154414) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 5903651734897633214476) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7674674281662374150170) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 963870384741597238) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1080990361923141684) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495359512) (lf 1153006176531857422) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 1153029267484344352) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5973155865) (lf 1080981565829988359) (lf 5973155865) (lf 5973155865)) (node (lf 17248542881) (lf 1117012562409111610) (lf 17248542881) (lf 17248542881)) (node (lf 123710025179345) (lf 1153009475469443092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 1153029268558086192) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 112155286732844) (lf 2886000675) (lf 2886000675)) (node (lf 14698520779) (lf 1080990369439416422) (lf 14698520779) (lf 14698520779)) (node (lf 16712016073) (lf 7010555464011580047382) (lf 16712016073) (lf 16712016073)) (lf 3277145))) (node (node (node (lf 598023) (lf 95666437521454) (lf 598023) (lf 598023)) (node (lf 131403519221903) (lf 9150548926545760272430) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 7010501415318493364236) (lf 14564352197) (lf 14564352197)) (node (lf 974947) (lf 8191327230915257237530) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 1144014369836744758) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 1144014369366425654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 1153011674090078222) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436586065690716) (lf 8560289137286418513952) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1319067) (lf 1117012563281772634) (lf 1319067) (lf 1319067)) (node (lf 14161600707) (lf 1144050653250650170) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191840) (lf 8191210134026410508308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 8191345261806441168952) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 100063880069164) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1144050653250683000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7969849206241004863510) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260777))) (node (node (node (lf 1384593) (lf 95666438111278) (lf 1384593) (lf 1384593)) (node (lf 62125695672361) (lf 1144009971320455214) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1153042460281896972) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 7010510433512864399392) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 131950321729594) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 1080987068085960758) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 8191210130727875624974) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 1153042461892509732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214813719) (lf 139653010202750) (lf 2214813719) (lf 2214813719)) (node (lf 12027736542807803314182) (lf 9372026965513663807564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 7969687076654419230742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 1153043563148984382) (lf 3424567) (lf 3424567))) (node (node (lf 8486285992611741450374) (lf 981902372551442476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989003) (lf 140754334040102) (lf 14966989003) (lf 14966989003)) (node (lf 8389501005) (lf 1153035863883120662) (lf 8389501005) (lf 8389501005)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 9060122629) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 95661404356654) (lf 15637749925) (lf 15637749925)) (node (lf 62127843418185) (lf 7231790286609372577804) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 7674584209669826576410) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887652990688889487364) (lf 131950321729588) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864357) (lf 1080981565829988404) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068439) (lf 7969669057857863204878) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 8560118000500578123808) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386017198214) (lf 1080976068271767559) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325175) (lf 112158508154938) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 5903651739295679725588) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 1153043561538371622) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844508694) (lf 139646903238780) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14564270279) (lf 1080987070501879898) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 8117306065240637866006) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 1153049062720471132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 126450682658821) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 963865983540740142) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 6051252709085342334988) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 7674701303260138422298) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214731791) (lf 123157517230134) (lf 2214731791) (lf 2214731791)) (node (lf 101717107859607) (lf 1144046255204073524) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 7010483402019495477262) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315055288) (lf 8560181050895361425440) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563877015) (lf 117656066375687) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 131956428636218) (lf 1450145) (lf 1450145)) (node (lf 123710025113761) (lf 8191102047635353419796) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326229) (lf 1153040263674527792) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 126450682724396) (lf 12013838499) (lf 12013838499)) (node (lf 1663115) (lf 1117024664016584816) (lf 1663115) (lf 1663115)) (node (lf 9150666052579047833768) (lf 8560081966206000955414) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440987))) (node (node (node (lf 598041) (lf 95661404307463) (lf 598041) (lf 598041)) (node (lf 131403384938639) (lf 9150566940944269787182) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836805) (lf 8191147079233580695564) (lf 14832836805) (lf 14832836805)) (node (lf 811059) (lf 1153049058291286042) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 117653516009479) (lf 14027071633) (lf 14027071633)) (node (lf 66524279119913) (lf 8855355989767643299894) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 7674638246268285353998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832328853) (lf 1144034160575987719) (lf 14832328853) (lf 14832328853)) (node (lf 1459205866317692932) (lf 8855401037858544992332) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 843875) (lf 8191246162823429537812) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 7674737351848366751806) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 15032860716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1130493676355878932) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1153025968278323222) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 1646761) (lf 1144009971924451374) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 100063880069172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 65426780905495) (lf 5682263785514463297550) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 8560036935707285307424) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243006692703223812) (lf 136348502523962) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104751532957909018) (lf 8855473083357955145782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 191323345494092) (lf 1153030365788028942) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358969585) (lf 8560081975002093977638) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2214780943) (lf 1080990363332509798) (lf 2214780943) (lf 2214780943)) (node (lf 127008023044291) (lf 981902374833176662) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1153006177068728342) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 1153042464039993412) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 1144031961552699436) (lf 1384489) (lf 1384489)) (node (lf 16040845521) (lf 140754334236734) (lf 16040845521) (lf 16040845521)) (node (lf 1941709) (lf 8560280124589605617686) (lf 1941709) (lf 1941709)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p26995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47c8888a39947209c44eb44779c0e3e6c686847708f23e842058f8ca2232964887ca6b04e2284252cc5951e42076c52c81111c0d369e5398b97161a2f3c08881db1b4d44360ed8db0a2173d1479f86a91e510d5620c841706aa0e0a884c38306ae19c2226c44d089e00aa883c6090af14416024804d04cd16b60f985aca2071b243658b38a20316d435d50ff8a362e8a87ec04f09490bce30586830dc90bc617982f09f973f2c2b450fb8d2612fc35f50b980460efc85c50f9873e0e941ac50f7827e04f435f50f589ae156a879c6130766105a878c4450ce10bc61788080a1df39b4699829d1d39385670a8d910316331a876c61308561922853c613214d1c663628718905720ac4148309105943ae2af860b0d16076c2bc50178d8a405a873c039007a439a874c6c50da51dde08887fd0eee0aca3b0c7e90ec1439e266846ca1cb00dc01e843707e54346309843108311b5636286d49f6f08b47db45ad8b5a1a4486850e38c2610c432450858882145c26f50178da6405c84250e18a2e1b7286fc4e702a11c6638c8784a1bb0a6c33850db8d9608b418482fca1b308ac80f50d78eca1e2a7edcfdb0cc542fe85f8062a1ab018c85f80a2a1a7184437b50d18c1e162a867c4450a1211aa866c693098a1aea865c2ef0d2a1af2864c5b50ad12fd65fc8bf5046e2f62863c6090aed42863fa871f00c5109e21390a100c51d06400874081bb050c06e47ed90121fb433150a5a14a018a862c7b32187200c39b50c180c6027c85fd0a90e391ed63da87f5217b1d240d150bb89f22462806c13f02311df63be87688e53403439450b98706106a85bc4d7216b10ec04050b385260a5453f50b18ffa1dda3f7c7fd0fde198a857c7f50f691cc64008730a15b1a0c3048417082a14541b886e5206a15da855d0890f1542a6401872881bb037404050a7886a1922852c72101fe1f7c39d50a3871612e4808c06320221eda850c71f0fea1e9a3a8c7f50ea1427e06b8080a13b051c040509b85160a2404050998602425c272501b877a406a84bc78f0f261f0a84ac6cd0d2e185c37b50938d960c3482742b58d1a0ad23d7c7fd0f5d424630285170d0a1f02847c14704420384040508d8f261e3a845c77921131fa43e9501f8d960c3480f50878d960a5418582fca10b204c3c286df8d8e1b7c32d82fca1071a1428e86dca103188c389507f9fa6201283ec62d04de099283dc6830c121b7283cc3bd0bd90ad608882b4a0ef127416c507588561052839c3b307d541c61d38080a0df4044031506d8e921df63fa877ca0d7087c2df47818f9a1e02834c4410905419e25d84a4a0cb06b4831c4bb0aad418630286dca0bf1f742eb505d8c2a099282dc6990de91c5638a8806a05b1b241d885f720591c6638c88050da541661b783eaa0af10a42aa5049a0921eba82ac66f08cd1eee40a87ba8dc71b1c371505387023e92828c6110df5413e34386e0a09b03c4090504b888e112401544ab8bee4112252c4ab0cce1292824c7fd1031411e1df83bb0055411636386d1204a410e36386830c121b7a820c55f0af540fe30c83810d3a164281ec4bb0aa940ee19186f6a073086c10a856a8fb7086c10a90268f831f6c36e47178e2e1f0281bc4cf01010ee640487bc876b0ee41da802a9fa33f443de5035a0462062819c80d0f471fa43d150318c5a1f8e40388090fc53b96109820d1dc91f867d387e0a05f0ec4363902d902e1c543de88130e32201427c86d10ca61372815c60520531b1c36f50278bba15aa812d0171025408e3fe87d0a04308a41388248a03f0a5417e501d845a0a54182501b889613b236ec6c70db940663dd9017902a201280ac6c70dca405412647658fd21d92127c6c7045a0c4412786e5202b1d943f4881a8d831a5417786c0a0270b9c031877f20231f7c390500f853219c407a82d2a01b200c3a3500b889613ba804c1190d42046a7d2c69f1f49401e334866f0945400e243848f0ce13aee8018ebb07123b0a802d0051d06084c7475005841e084474f500387160e5475c50018b060e847fb4fff9d4a0e347574eb59ffe3ad41c78ec69fff0e5c1c98eb280030034000835c9ffb080c1088e7e9fef01347fb4ffb842208347304ff989d617b27fbc1f900520e0a7fac5390c7e10f27f9c04f074202027f8cedb0c523b227f7ce6d0dde39c27f6ce8d0dde3a427f5c6cd0d2e19c27f4c215009a06ec0fc4fe7809a085c0fd479f90021e7a7f2c6cd0d1e3f8e30f83210ded3f8617a82f701013f7e363868706321b927eec3ab0101170e2e185c90cc60bf47edc7ef0ffa1e227ecc4cd0aad3f5e2228fc58a021b3c2908fc49fab188420d4fd3902a1e127e8c715102d3f3e36383110c1a08b43718fbd06013f3635086709f5f1b3c7d74fcb874a1aea7e4c14b0609067e088819e9f8f1b3c22585291f8b0ef42764fc386de15c27e0c6770bf21b4a7dfc6c71f813ee63638fb90e3220147df87870e2a205c7e0c6e10dc6193c2e086d29f7f0bfc32a8fb49f7b205c7ddc8090f0d3ee6363878510260bfc32d86e09f6f0a4c17e4fb5860217243694fb3874e16fa7d8c6c70f761ef438c8715100a205c36885c10db93ebe1de844b09e93eb6363860d04521b7c3edc5d7102e20243ed4fab8ce617dc3694fa98d92052c1804fa7902a204a7d2c61b03e616427d1c69b0df9) (q (ReplayFast.packedGroup 6 0x3d1223bc5db0bb211da2cec2371de509ce293835504e6104213ac07704e9165e57f8ae70d8a28d458581d9021d15ee11489d2884f1e0417340af961202bc30e8aff146a2c2c18d904303b3204c40a88050d8a1672057caff084e02bc2bd811f1186231c57386a5146a2c2c18d855f0d12410c40d87e90fa6441c0ec860b0aee0dcc2cb88c50b72020405d83251bbe1c847a7459d93a63f0453d45979f2a3d747a287371c0d15ee36684778d1e1bd4122c52715ed043e18d851d05e5042e2fb8ade815f109c57f8ae70d1228d4305855f16121b14462811f160e043c339807703fe167410d80af048a15e45fb8db30fa21b4c3fe8cdb1032065c82185d7161502be57f855f146a2b9c46388c3023e3cf45fc8dc10da6042c6728355032e02bc57b857b0b2e2c2c79c8405215909165838aff15ce1a2451a860b0abe047c122824708ee175c585851d05e6204c40d88150fd21fdc3e986ab08f215da2ebc57b15ed1676344860b0abe302c7a28e070da634341238f210af207f43e78029102a0e0c3fb8f8d08f21aaa2bdc6cd0a4e1b4c1aa44279612175c213857b1e022fe40fd81fd03821f6c2f6457b8d4a2b9c46388c3023e08442bd8077017607ec78c8f091b660e5c390457b84221a942c98aff15ce1a2451a860b0abe1b1446388c3023e167438f8b0b06361474179881b0fd21f4c2bd8371071a1da40fe8021017210541de83b315de40b456f47699e3236cc39bc0cf0e43042c809459d8d8a28d45738aff17f63c240fe81c10bda1c7c1de83b316162bbc56f831b0a3a40b417944278bae164c5738aff118a231c461811f160e043c2ce84270ad240e439083671e3236cc0948383019e165c78a4427a072109a390c56920720d9c7828da90706033c08585971e051c7e34786bc8baf28d40eb859316121b14213824514f6175c4e94477994e2f8c36942738172008c1c1410f8b7e28e4087808104e63d1408f81fb0b7e36fc213caff1e0215d423b8f3884e7047c0fd827317962c1c5379111172109ce13a82110176047c0fd82731186231c57f8ae7146a166c2cc8db31e32042c213459995fe166c5738211017615d412382450b321aa43c2871f0266042c6cb471f918e230c031871f0e421fd43ef87690efe1cda3c2c0d31a0a136429d83548e6f1b1414082e30baf3f0440288150f0a3edc56845999ba233bc7a980d31d42102c0c18f5a84e7047c0fd85990bae09cc6e882dd1449175e0ed8b8b0222374416e8ab68b3336cc78482dd02222a7a23bc38306a615a213ac11f03f616fc13a8bcb160e29bc5c88111221909d608f86c503f616fc339827515fe2b9c51a867d1c0e3c8412382451a1a11dc06984af1db61aac0bb87f91012201c3c38fb515a1165e1c4842684eb07ec2df8ce284e7044452a410f83f6043c39b80750246175c51b8b01119623341398f450b2e16640fd8f011e7a15d479c83830046009c05c812119ca030c3ee4273971e09d41398247118218a42cb90131ea923067ca8f5d1a1a404c05c838900460e0c7c645d780ea175c826813b0242009c00f8383017223047488e3302f23392460cb8f1fe2445c3148f831a0215d41238a688e6f043c0fd811f010202ec2eb8a371602232c46687371e8a165c2cc87dd9e521f746e04737823e175c46688cb160202ec5c78273048e1cdc31485971eaa37dc3eec12920251cde08f8ae9119a232c05d8f951eba381c23b8d0d025213640689013083e2b841d9850d07dd175e2eb8da72229175e5c78da71eba0ab4703410f83f6043c03a85d72216051409f8e911b8205fc0bb8ce514b238ca2ebc0751c622e3c39b85d7209a04ec5e781208e6f16543148a331806091c68086d38172024c368c0950bd9175e03a85f11c0e175c25781451db61b44519824702ee343452c8e5e8da319cc362867d0da1175e2eb8271048e443a2ebce07145e11dc0bf8a31035e3fc2087c1fb1c62047c04080bb0bae442c7808f451e52370402285a10b3e165409488c115ca018c087871d0ad2200c231873701fe35322ebce31171e175c2ca8a3304e227422ebc11f0ce617c436285d714662b94123867f08ee12bc368c6ab0ff2202440386d28baf3d7408f8e0702523e543128c090406011405d86730be21b1433e8f8f04e2091c1218d0d01a231ec017910f095e1aac3ff87f90fd220243e987dd100e15dc2eb86d107120f1c86a510f88ee272a7c7c67d1f2a189408f8e07181219cc5178f8f095e136435587ff0fee1fa440a87d3102615dc23e8fa120c2149c51d4f8f945e381c23b817f1fe206c45184e3199c6369c08f813f221618a47aa86a91f1d369e6d38dbf9e023ca41568dc09b4f2e3c3148f55055a37da671cf211eba0ab4703904d023e04ec0908075179f446476d4a3983f616fc6d3807514722f345388b092226076c826813b0242007c05c8e271d0205e466d4a39947229cc5868bcf03b63c045c7cf210c523c6251cc0751472442c0a2813f171e2c0c2ca8dbf1d1e05dc0bf8e3119c6296604880b8947328e488780750b2a2964826813b02423fc488cc01f0172445e68681791cbd3e6e0ed85951e41369e0fd85bf023e444c7cd8da7171e2c0c2ca8f44971f44542ca8b8f0222370288aceff1e4e0ab46df5113979a29c4584911117253e6e08f8f9b14e62e5c5868bcf2223076c0888db29f37) (ReplayFast.packedGroup 6 0x2c02288c5110ab913261de8445090314242764245888a141c1b7846482171a4c26486be815f2bfc0578af7048a3d8c585810b023e2b9c28e8fad1c0a2b8483d8441090211e42668f98821702bc57b82451ec62c2c87d810b0a36140e57785050fa5042e5838f6316162bfc83d88170e2a2c24339900b15de1f4c27b850302161b62805c8171f761ef456850098a1a0dbc22184bb08c93d8e30f8fc120121bd457386671ec63eb67d6901a848b2bdc290851515ee02bc57f8aef048a2c2c7f28ae720162c245838fab20372b7c80ac42907661434806c5ff20b1402e220851520f612041b88b090c42145446488c5099a40b43618adf08520ecc20a80b50b720202804c61f0d1e1bd2800c4cd0d851206344881b090220627fac28505060202240d0890f5e1fcc2408593095e1b0a7f2c52315ed3f8e2838fc9888a13b27e0c61f0f0d3ede1908fb58c3e1bea6d3c5f70dad28d62fb86d88a3f164c255c5ff0a3d0f2e34c871e815f2bfc51a80af0796145457b842915be3ed4585851d0636146c5738aef077a1f4c6d384f70d262c24583867309553ed657b851514d23c543338ae71ec7146457783bd1de53d565858f1515cd0f2e0578a3515fe0f2c57b842915be3d8c7aa8fad960e2b9c7eb8aef16123eae3398fa38bee13e47908f8fa0321b627b1c5270a422c2c577831b1ec60bca6d3c44b09da13d42a18da69eab3d5478ac61d0f0d0f2e0578a3515fe2bdc78a8b0b06360bcc1e5842915be14845778f63a05a2c227aacb0b06360f2a790c44109f23c661d884dc9e2b1a3c781c61d0a4e1bd2779c50509d907666668181194d02be05781d91c631a642968a689b7f112c27a8671095a03dc46541d99616076428d8ae49b4f129c5c5c0f10231171633990e883b30764584457b8762138228fc36f0ad10f2e1928f7686ab1294251844f023109ce28f844b09d902be057827307962c22139cae71192145428e851916162bdc577861d06aa0ef406a8272879702bc5c58bf7160e0f2c2bd85c50bb2091419486fa8b8b2fdc1228fe715fe3c7c2ba856914f63e2a2bdc2451f4115b61168304879719cc7f38aff15ce1a2408f8a350c16157c585831b05e6206c40c85c50eca42243e58c090aea15ec1c18a7b005215b42ff85ef13a62b7c8228fad078e0f2c7be456d8ada338e10e81d48af728d4585831b1ec637c42bd833519fe302e0bf8ec098131a242bb86ab08f2381a5fbc2230b7d2e2e5738b8b0a2a2f3e28e8b0b171f1a3c5344b8b83b21a3c1228a688b8b0c6c1378f110b8a36cc19a817f1d01076651a8b0b06362bfc0ec82f2960314842ae8aef205a143456f44138bc6104a2bdc26f015a15ec1254ae595ee2b867eb8aee815f23240574ab79eb61aa47cc4a7b86a60e0a534c61d0de92966099901294ab1b2c84c4a398d8e4242369c0490da528be00c90b8944b10e485b45c58c1a40522e1c5c50b8520562f8902e849f1834127480987523fd2401c6cb1f91043e363810e9003157c88342f38d8e0bca3fec6cf21e11fee366903a8feb1b2c7db47f38abe431a06ec22101b91fc636390848fd3181c81047df861240723ebc6c7209d0c0636583008aef157c2bb41cd806607320e7c033039d072e01981ca86c300d41b0435d806a0d721afc03506bd027e017809e814300bc05040a3805e028a089c0430225040601881008163010405841df808a077a0f0c04503c1077602281dc820700c40814363806a0d8a0e8c03303a1078e02281e281ff00c407f4377808e0dda1bac04706e91b8636386e08af3157c2bc4725902a1c923e7c8150f9d1e663ef87988ebb1f7c3ae47538fbe1d4a396c7df0e591ea63ef87d68ed71f7c3b547978fbe1ea23c9c7f50f2d1d6e3fa875a8e731fd439c47738f261dca3b1c7930ec51d163c987448fcf1fa482f47d98fd21f9a3e5c7fd0ff51dc63fe87708f231e443e5479d8f221e723e6c7910fb11eae3c887aa8edb1f343b6475f8f9a1d7a3aac7cd0ea91f1640187c48f2b200c3ca475790021d5a331c7f30cc51fae3f886628e4b1fac33140638e4a018a391c72300c51c7638e80628e371c6c031478f8f1e1e4c40e86e48f7b146c189814b05fe198436383010baa196c2e786e5102e20243de84e485fb1b2c17e43058d960c1217fc6cb05fd0c0e36583028db31b1436c46d78d8a1b5a466c6c51f551b9636386e489c31b2427044e58d92139226ec6c909b9137e36484de89c71b2427148cb80964032460c6cd21a5204e21590f2900f17f487647dd8bfa43923e9c6cf20351f4636690508f0f1b3482d4785809640223b4c04b20991cde367900a8e43086c800471f8d9a3f8a0fac04d03e907de02681f683f301340fc41fd809a07f21c1c04f07051be636686f88def1b3437b46fb8d9a1bea37ac6cd0de91bf636686fc8baf1b347d141fb809a07ea278c6cf09e113be36784ee89eb1b3c27a44ed8d9e13b2279c6cf09e5046e025811a823b012c08e41218096048208fc04b023d02e602480b8815700dc0554119809604620eac03b03a916663628fc08b2f1b1488144778bf6432213ac7031fc902be58480af0bb217742cb82750b261c7c1228b07146a047c1aa84110706008c01480b903fa034c23b85991b823d0c0c18e9088ef3c7c74081831b6509d62cb847704ea17742ec827315ed09d603b82750b7e))) (q (q (ReplayFast.packedGroup 6 0x39dc09f8d89028234b407381471d26017c03085651cca0a740da8101039e45963aa873c8c7f04fc6c4863f1ffe458e1fc83fd1d5a45860cc8cbea2bb34b402f805b078a0f8c623808501fe44ac050463f899e04fc6c48075070a18fc21e85ff06de15c4751915d070e32fc75283f903323ab28afc43d0c7f18fc758515d87fa3a947ff915b870e45662b28ea2a2af021405851558d6e3ac28a9c54b1d611b7e36591510fce1e2c40d86dea2a3195c32f914fa05245367de82fca06340c436c514ba08e44d28a4c69505a141c601e907097bf00c40198bdea28f022405541e1840607828a2c517156d450e32d82fca283030405f8e88a27f03340618cba94f70aec08f439b873629ea89ec7cb103144ee2898466a27304ec08f51378c3207c42c847438202430c3a151358c3217b2899c60d0dc944c60c58cbea25f1dc415150ad852242b2896c20d20dd44ae396873aa25319ec370512783e60b62892c0f10235448e14882b2a24308b47d450e58cf6439288fc6190d3a0e042c4511d86321f5a88dc5d50609446618d86e0a22b0c6c30686e2a1eb1a5487a47fb8d36187c3fd51138cfa1fba888c29703ed443e187822d1005443634d831f20bd441e0a58302a2071a6c82f49ef8bee27ba87ac2ef0d7d43ce34790f1899a1aea876c61d0df5439636c90250dc14356088811f1c09434e34e8670a09b186482650c98e061a3c37c50c78bf21b6285cc703171d42de34885909f1f17dc7c749ef8bf227ba845c68b03b643ac84582b0a15b157c34587eea1330c2c5a950918456421a842c17702f6375a834c72510090ad614a82b4a0bf187437b505b82221a348345059852a0bfa828c13f023d40be10c81faa017175427242558886119a057caf7015e1c24585825515ee3f5c57b80af0e122c2c8178aef15ee02bc3848b0b0e1e2c1c33d900b0dc11df630e86fc85031df41404fb180ea10f26dfc6990df92b9e1de84ec95cb04ec08c4adf84560a4c1814ab78cf619cc7d844c3820e135a057c0af156e2b845858dbf15ca2c240578ab715c22c2c2618af715be2b9c827c69d0702110c25d84a29b7f146c28e8aef15ce1b3c6df4f638b661af22c7c6910b1d130e057869115ee130c55b88c9118a13347b186bea09b0e042084dbf8d3a36fa81dc5a7095536fe1de844b070236fc2514ae18d2e185c37a4ab78a2a2bdc29385210a462c2c5778ae7156e2c2456fcb0708821a147d5867315be10a47d8903b1f562b7c82684af15c1413640c87cb0ce6147c3554fb19f6213742e385cd0db2409436e4ab78a2a2bdc2938b0b0a422bbc2918ae70d0a02bc34884c3099a1afc55b903aa0933ef4370504586263ee281dc6e1205f0c4c5685021a092120a2c7c5a70b1d3d4e7a984791ba13c561db85ff06de091429b83ea8b1f16242c785d90c3640e478a81f4a03b12bc3554fe5888a11927e5d02521d13e060df81d49e2b06ec2b54b018a0e111412284ab06de0eb426c814108d52bfe0bb84828aa743a483f82fe898713542d886ba884705dc6ef436b843607d21b4c1c303e90d8e0788784815f2bdc7eb836915de2c040578af7085e2bbc1b48aff1f26130c5738553160e2c241c28fab15be108c1b587a71f021e4c1b14553971e2c2c83d85531611130e57b8369015e2bfc78a84c320393d561dc84dc9603146428d8f548a6b0d743ce806286d32c2428a80af15ee3f945738369160e10bc2908aef1f562b7c1d9836b0bfe14341f5436995ee14540578aff09aa149c585907b085e14845808aef0a6a40b456f83b306d211b40b383ec9f5f1f3c3fb4fad8a260faa7b7cecf1d8211e46cb4df98b6e3f2a570c4f7035a15723f6c6c706260a4c37287ed102d1fae38b87ea8a07024405c44d781de0462057cdf915ee02bc26b8b0b0a3a146c2818ae689af02bc57b8ae109ad2f3e38a87f895c337e478a40af95fe2b84583867d15ee37e405782db1f5a3c54585907b10321f2c58486730d5e12bc7d74ae195ee37e45e78f6f16162c2457f907b15c2154e2668552a03b2c2c83d8b091f5f2b842a9d02d15be10a42868552979f37e47d78bcf15cd3ebe57b8df9015e1a4c2628f151616146c577844b1f5e129c078901b827a04627b7cdf9171d3d8e7f088c31d9b10cc2ad4df9815e0b6c57f851515ee3b34583867d0a4e2c2c83d88190f962c2433986ad0a3e2b7c8168df89d9b2bdc28a80af15fe149c585907b156e37e62908aee956f2c2428a88c9118a40b42668adf08522c04461c1b11fc11f4e11285be8edb1db4391478f9f1e13822cdc3130f1e1ef213fcecd1bf206047b740af95ee1f4c057827f09af2b9c28c8ae084ff3c5458582558a362b82085cedb1d9e1aa475040af8fa602bc091807500f62bfc46188c71eb6042c58385bf1f422adc109859b028a04fc76c8e0502ee05fc0c08e5d1a163ddc04880b904aa09047a180cb0e461db413f410b95fe02bc57b87d302162b9c34484d7171e1b0c7cc8b0b0b26182483d881b161242242bb84791c0a04ec87a855708522b7c816850515dd042e03d810b098e2c1c2df8c09956e3e823e9caf7015e01ec57f87d3160e16fc58485150a4e2c2c83d88190f96206c84486090a462b9c2908aef0ce640b456f8429099e147c580813b18111f4e57b852115de145457f8527161641ec05784d7161240b456f8429035e) (ReplayFast.packedGroup 6 0x6cc7538389072e3a9475782231fe506ce01e80b11d0a116c754863f070a06cc11186410102012c0248d89197e118c69680e722ba10f429b81ce83673ffc0588e85070a00f431f804f0102087473282171cee06d41108e9308b63aa4231915e816302c475283891d4e06cc62383871d460f8c06d834f08b63aa40ef88091d61077e0588ea507123a9c0d98c47070e3a8c06d834f08b63aa431f84631a5a159473281cf20e2086c1128e771d2606d48b341cf9d5a012c02491611b1102c622d8ea901623a9c1c78ea308ae0d4c02781b3188e0d3c31f8bef06c212ec266839b0b0219c40e7822503be1c9c2b085aa8e4f0a6417c45ab806e452c046802a83bf0a5c17c41cf88b63aa40588ea7071e3a8c0d98c47069e0d8425d839b0b0639dc2b984631a5a00dc31f80611d2615942d58e651fe60a740da80d1039e32fc3a782470eae077a1b0c0b11d4e06cc623834f08b63aa48aa845b1d5218fc1c284d906c210d465f83fb81a2451a1b0c38f06de3a8a058c1b3188e0d3c22d8ea90c7e0e1405883f907f60ff440984291d621adc26c84930dfa1adc38940b18366311c1a7863f006e036c7f9821b1cee0fe41fe8cbf048e02c4696815b197e45a475640b1869e0894749821f1cca036c02f805b053a040c39a80ab0e62020c058434f9d5e3ffc1cb83931d4e3a8c06d83e307f20ff47568cbf0156022c8b441b38e4e399401d826f0c7e0e140d9801b069e087c0408361197e035c753838f22b10d8600d8385007618fc10f8081013a02b4071836108b63aa431f8385086a1cca853c0f70ce11cce00d803b043e020401383830866169c26c434f8366039400f8025069e34b43938e6500be016c5f78eaf1ffe0e5c1c98ea71d4603fc39a873107fa32fc0428435073618641fa8567016217b4120823283671c9c73281b31d5e3ffc1cb8ea7214e08548b78e771d5e0e4c7518fff069e34b431f805f00b6021421a8247073618642c580b10d3e1ccc08e87391b12456e07380fea14f3ffc75783931d460e5c753804f007618fc1c28bef0102035c65f8567086a0e6c30c83f50eb317b4244c1bd03a910d622d8ea9091a12548b641b38e4e39940d98361a2b63a920d9c7271cca087c1a7803b04de116c754863f070a3fcc0d986670d66160424985bf073613642fd846b0a8a429a0d9c7271cca45643938e65043e18fc01d8ff3071e3a9c06b8cbf03aa02143938e6508b63aa402d8061070a2fbc01481b3037606fc73b8671048e11542448eab07060f4c2b980a10eb2077a1a7c7271cca00ec22d8ea90c7e016c1c28bef02ba3834043846308c211647518eab07260e1c1c783d31d5e3a9475380a1043e013c39580810f260d3c2c08f810ce10d3e1b0834f070610d48be4727a2fe3a8c8ba82370e4e458c696917b043639dc0da845b1d52016c03084611d560f4c051872b0ea207328bfd1631a5a116c2318ea8a2f700e422d8ea90c7e3fcc752838708c63a8a397c05f00b601840e587550e7a1cbc8b9c1010012027a8b1d1750e4e08dc31f917f001e45ec75283871d4641c402580491b1232fc073808522e5003e02f805b0016003c8b1517b8e4e45d431f804f046e45fc1c280810026116c754805f22f61cec07f80e71b12460624a811aa2f701848bd517f80be018410d82251cee3a4c0da829d020645940e55175846e116c754805f00b6018475783931d46118c69691750e56027c004800b01fe1cec8bdc753039945d622d8ea907263a8c2318d2d00be1ce407f800922e91c9e11b87271d5e0e5c1c98ea71d46035c65f808522e91c9e03b917b1d460e3c75380d7197e02141c38ea5046e016c030809f0e561c9c3a88731039a06cc0da8e770b0607dc1209156a2fb12fc2df517b846e45ec0048085197e035c753845b1d52017c02d846308be34b475580ff07a21cec39680a2a2f701dc11b845b1d5218fc02f805b17de118c22b91731a5a039c04f8d890e561ce4081829d1d261ae417c917985820adc3385177858e19c28bac05b00c245cc00781cd0ea21cac04f517388b63aa402f805b08c634b48b1c09f0afb44ac07f445ba2c60e2c75283951d4e45bc1c88ea307323abc1c58ea506a60e54753857d1d56158422d83f91d5a00f4027863f17de064c70680f10f0a046433882970056026404b83fb0bd945c607480fe8afb0e54753838b1d4a0e44751857d07fa32fc1fd839b0942126c1fa835307f23ab427b803d009e0e6475784af17de158423386710bda03bc0e2802b012e45a60c98e0c8afb0e54753838b1d4a0e44751804f07323abc31f85af0af91d6685487588b5f10cc2d590708afb0e2c75283991d5e16042be83951d4e0e4475183f90dfa013c31f916920e216cc2d787131d6145a61ca8ea707163a941fe8cbf07020e6475785831cee15f40708e8504d6091c2d38a530962298a8b1c38b1d4a0e5475391631b11457e8b38d2c8c7f18fc75483911d460dbc31f8ea9072a3a9c1c2916907323abc03a915ea2df0ff465f51698c7e3aa41c88ea307163a941ca8ea707323abc033838517de041c69683f907fa159473291690cde199c22191090b0639dc0da916f027a3a4c8b3c29d22cd45be65f916d9d5a06646c4516ba18603fa8b4c63f020e143c233516780be01840e79165020518fe260863f1d4e0e3c75183891d4a0e6c1cb8eaf0b06)) (q (ReplayFast.packedGroup 6 0x48b63b5874aa427036c9094fdd84463f7204bc099012e17b2915c0e10446190414648c181be10f23b7c76f05450f562fb83b109f20f52399c699118109ae03c873284c709ac2f28262a453181c12552278b4e0d3a912ca6715fa3e945de52238a4e2bea910c69524411d1640e86e2866f1df419b8a68833f067c3a2881d1fbd41c62fe82230c8241c41f5522185de0b4a90fc5f122b14876339919ea2b704948ad521b8e0e230290cc13d0576046290bc0cd217948562fd856aa4270f8c0555211a3b20e0a853c0f9214d483e1e8920d810a48327e1c5ff1f85483605e80a0a41706d40ee5209806a0e3c8375207873e0202902c7ab0849480e3588fe2a403021c06490bf23f145ae3c082e8a2cf00940fa81f70f670a648b344b7896e45ac3d951ff828e1ae417c51fd8b0607e21bac35106e947ee1d08382a3f303241e780a0a3ef021c05051f58d3214b43be51f38a1213ce22284f2a3e316d42fd8644a3df3f8c08d51ed858a0b2c33851eb8e8e068a8f4c3cd06b9479e077811a8df31a6c37c51e58752153426c51e38026006c04051e1837e0a6a8efc0110032020243ec87d020547761e980a0a3b71a4c34883828ea3011c1a8853480c3018411b800f039a1d443a9872b0e76027c00480fea3b318642c551d7825a45c2047c08d011e17b28eac4912399474e01881a30e8e1d2486190a1000a03fa8d8c2152361474603d807f0236047c26c86951fc5429601890a4a39f00c4098839521490dde1a8857506ed473609f9124a397110c25651c98752152c21e47a1870e0d441ba835d0f2a1e82808c6212021095e203840d0bd9094612882570bd90406074829d0201471e03d807d0b0616fa8e2c13f0922046a8e1c7230f020b8a862c13101fe431425a51c1893203d408d51bf81e2232a8dec3bd09e546ee0fb91b9804202e28dac443097e11a27eec0e11fb945de01a839120dd45ce0689011811202e27ffc0c5010e027a3e6c7cd0e39228e850871d0e56430c8b947cda186040a3b7cfd30edd1ede854809e8f530e8c06d83e308791db63b6827a8f071f0c84682fe8c77053c0a6802a8b0f181433d902883d7010c0f58ca68943404425a449b8bb2177c13441eb97ba011c0228cff19b6126c2c185850b0e07ac35d86bd092a3ffa0f5cbdd008a336c0238cff0936161c7f185830942341445182c703d606cc8bb44a1808a336c31d8cef17ba011c67f849b0b0e3f8c2c18d0d0ae6014c02b80550d52168c3e687a90f061edc25091b5023a0a9c17344d783860a6a24dc04519b6011c67f804b17ba135c16682c70936011c67f839b008a336c5ee910900fe0e848bbd1b10add135e0228cdb008e33fc5ee84d703f200940e1849b22ee04728dbc29d1911228e09f84950239135e0228cdb1fd2335c0238cff00fe01ec26b8d05092a0e0c013811c89af011466d821919de086c686807b095e1aa436188a3053a135c64451b580a6015c09f84b91a0912860238cff00a6015c2378495096e341224dc49b094219c28bbc07d00f60e0c7fb8357059a45da8d9c21903f11e163c29177023146c60dd81d4a35f16441b58588a35b15c410f8568a357034c28151a9888213928d3c64b068a1b0a8d2cfe1010216f436151a38d0e40a28d0c69505a5467e7e586dc8c9b426c325c64d0bb2192a8cec5fd086e190a8cdc13b0235406680c84e2a3331c0c37b51978db22f3c35551958702447c8c684ad0b22232c10d802503e9464e1b8841d0821464609e811e8f9f1f3c402518f901a1f64315518d87021a7425150e18d0a438285ed0a12179462e20e91898b2618aa8c3c8190f961aaa8c2cfa720f5460e846881d20511d9e0fb82d084fb027c3b3827ca303031c13d809f0ecf42a43b3517fa052173c17e517d8d5a1f2c3f2517b8a4e2b828bac2910e4945be32a864f0ca642c43d782b309060b6c25786bea2db08ac17e51698b2609bc31651678d3e19c251cc3b11471458e0dd81f4833f0c640cf51618a260dbc255846d08d60eb48afc44309b145762ff83eb07e215a406d85b90b6e02028acc67721d145561b7846a86d316cc1b48590a2a70b14465514b887a035c20d514781e603d4818c6b30ce1072e14e81ca9fff04f435c86b50b160afc08e8fe381ea03cc3384ea58c36099273bc0250042034c09d80b903da04621f9c13f23010fb6073810087d30fcc2ee83ec87bf0fa41ef85ec9bdf0404171887d8f021cf222dc38706a203fc22d835c8f6b000c050463b827a086415f82f888330eac21e863b0c6e17b202ec06100ba01643da84b48827104c20c485f808e010c6f7485b8c2e1bf2409c87d10be0c3442d48098b7e1e7603d84d88e9f038421e473380ea1362393c2d7087918fe1db8fe28b57199c23345818bb2178c1f7445b8f3a1cfa21ac14509b10fd63148fa087b71ae42df43618be240c21a7c69f0c3607cc2c542d787b60f942f642cf85ae19a416741cf89b21a4433841b388ae19c2058c05b00be18fc22d8ea901623a140d980e101aa03647538cbf188e0e241c780851d4a3a8c231845f1a5a3aac21a83d101421cac39c80ff01ca039c08d8d88836702c4742863f03663a8c1c98387071e3abc7528ea704463fcc01b81cf07ea144c0efc5ff07e1073e0d98ea307263abc0588e85071e3a9c320845b1d520e148a9843c836702c4742863f007a) (ReplayFast.packedGroup 6 0x3eec1dc8f14a60b184c20a53038c0a18aa4f9c5f313e549de0119276a2373f1c26c507989560dbc2c9901d08c940de367907886db11ac233836d206d3c5688d84e48c7f3c5431f455b8862156a331c711035a198a980c2950456200a91bc675246d4bf6365822b0bea1f9a97ac3a508d5418e28790628cc710c43314a558a2a1322239d2fd25ea11cc55947bd94aa1ef297fc51d16fd4bf67eb92f508e62aac0a5847325ea3f5c5558295061a0bfc52ad08d103a295297dd08d103a1e3438b84410a2e1b942e684e4a5f317ac13352f58d0219cc97444738cea11ca331c50525e9172e25d918c88e71a0418682950b96198c3e590b10ee20b7491b82a30d5e0acc073839908e6431297bc38109594bd62908558a5d30a54186924321d24ba497552f3881217b2978c4370ab14a76355862b095e4a72977c5950fe504e609c811ca5db14147e3512385ba448a975d2431f954ba640285cf1fa6407a307c22d0c1d08ee114827104750f9e29583bd07ce4ac2307c60f05f94b9e848860fa0fe1b622d2c60f0b494b963838e30896f181425b527b8c2e1a5c93d5267a4ce1642971c5f10db14b4603a828ca25f44bc40552af8d3a4aba928d2d10b0d460e1159182a2d3076c3c490b1056143ae7f181208f6349443d850ab845e45a23efc5950fbe42ac87545a58bf61692970c52b1f6d46fe34e8381231a46fc25652df843607ea96ec5d50ba23f6c401528186160a540a59280a5b716542bb52d98cf6418296bc60521c14a7e34f929ea5ab0c6c81452d3862645b257fc51d15fd4a1e149867b229f0c44306822d229d1e5e3cb8424a21f052c365910f25021e2494384e4a5a3205c7dd916c8b4b169432241a585da06941a652cf850e098a285c50b1f8d4b360f682d089eb053c1e184f4a08318248205069852641a48ac52cb8a2a1df292fc5f9248d0e9e0ea83a724bd4b261879246a58f0c7c8fa521b8d360c7c90d5121861e4482946c29725194b1606b8502a5871a6433852c18456492a95fc52b0ef94af61c0869d0c3246ba95dce851b6e05fc66e52b98b4a447a95bc0b504c54ad628e8b7a8b971b1c2e5517f8c0a17c47e546638f1245fa2e5c5cb0cc61fbc846917f903245fa2e5c5d30b954ace7678d0502fe37ea958c52b14d14abe93391aea2eb1a048ba52ad8c2e1622955c03d007615c2954c69909454a9e1db83eea54b045c22780faa5471a7c16852a18b4a0d3a889c55f22251dce3b988108e731ce43d3529f8c32162294ec41d0aa94a6e3148f74a2d307bc8b4424d808a010412652998b260d3a94bc04d009e1642936c60324d94a560ed87e8a52706ec0fb52918c06165433e8578a51f165433e86aca50b157c942528d853200aa945c4e30baa0c0283cc62120f14a263108410a50f17443f752858d121fba941c6170d2e162a940c6cb0f7e1f0c3f7908d0ba60c1293fc5270ef949f630f83230bad49ee0eb858aa4f30f243185277804e054293ad0a702a149ce06c80aa9da303c490c4d91998e36440cc8ed099d733ac74e8d87033232f2675cceb1b9a061c64a527182ee370a937c1db24b149b62ca862c87cf199c27a43dd87ba0f9c2f6526b8c0e18b2902c6910b15018e9028062a4d3164c0e3856aa4cf013c1bf802aa4cb18841325263827e046a752c1f31d49449e34f9126a4c346c42b85007a00e232c256525f8b7e15aa92dd1ad0b7e15a21d3d25300fe0e9c92d525da07207da92dc1d50ad5496633e86030b2a15e47d786aca4af40e492ac56b1f6615c2929c571235a0752928d08920813d5687084410a2e3d5440b4779845a0a540ed82b104921d943bc524f827a046a926c1f30d3e0d3c168859305b61ab28b4c61b04ca45a42c54fc18b2618b2278c1110a323812276c5251f81114e228863b09de13c422983c30055114622883c109d9492e874907f210d41f630d834f03e6164c83e5245900a173c9224a558a36052c37186e10b9e173432c8a54a22b166481291148f1f0ec427c878ea2fb45f431647638ec620427e5cfcb205142d621c90b4a48f456483f87f4a2db0a4c8b6523785ba1a0435651d3825a474a8d2c70d23491c9e06d87268133179c04c44b78be2491a098c131096d1d461c387509bdf04bc6f743698cd20da2884c04f2211460e3439182a43b04dc91b51518cf648720cfc51d033d20261d688088b97172c8a84f158a1a3c522cdc51b0b35468e30291a2a13b1a6484e4729825e1ca2080c12f02010dde1c98376a49304b407f41cb8416072a1edc22507b543ce38090f2a47b04fc91e51e5828a47928f3c13923cd47fe11291fea3fb086c8fe515381e6454a89bc69f226d455e05e9156a283030c8a0513f819e44fa53dc13d14f527be2f889ee90031a0c40047f38d061fca3efc6cb0fbd40460689010a2c708548b141eb808207aa42dc69710b5460e1869183203d0266853809902a133ae0bf818319d5491e7e591a2a48b3f4c17e4fd19fa21b92921c5c10b92453a920c5b50e1a432a91fc69f0b21427630b885b093a164283bcfa503e641da110c221213948f624b811ca4770e54067871a88bb117433852398c42140a91bc6a905cd48d60da81cc84bf08c412f86d08f27188420a4007806a1e4c850800706b948ce06a8502a46317942f5841aa45f003c3974729853a040a030c7290345016e02f805b00c1)))) (q (q (q (ReplayFast.packedGroup 6 0xcc10590bca13f0e0c2085075819641b2004c0092491410630c9348a06b0c741a650078752427a7e6cef91e8608dc63c4ef5a0f640d48204a359ce2315411b8e9091ff3cf477a823718e523ee9468fcc91d311048a248e18bee19cc2ca918f14691fc62dd85bd0101153e47887f1009e01242a784290825153e47887f1009e012402588fb121a104c20e854b11c24cbc2a748e191e23f5c47485170976238247dc907156e147c80388fb11ba23c43f8804f009212bc2098bc70a9623a45c784f911fe2d363398b4ca00f012402787f121a223c25e3c3bd178d385630e83b308351fc63f888f09af341ec28f4aff8c26013c02483b320e92ade30b8697252d1fc63f885390a76006c00c852111d205442668aff0a3e0124034806b11fe2adc30988fb0b7e1654583d1171db52ade0278049156d2bfe02780490c322ade58388dd09f2241a3f8c53b0a62145425785230a42149c47088e9121a11043f8851f0c324a5c34888ff156e241a3f8c6890a2a006c00c804900961484293815111d2243470a86091af21b943f888190f5e2bfa6bcc18102f635e27e2c39f075210427dac3210a4e3ed25e9c04b009e12b25e5c669200d2d0621483e88a0b2cfc2828b4116a63f1c28e8b28978b1a8414b867096832cfc30e870907ce2d047e24bbf84a21b4a2b6c31322323ef42b647fd8d2a1ff25d5c04f240d2e462848fc6969f04f48924a6f969e29bc38c8fd70f7a2eaa583c3b308521052537c7191fae2eac5e98709169e052c5df8b0706160a542938e3122f63edc5c88bcb14de110428c81db1e2a1dd415a4bbf863e2efa305c527178909263058248a58308ac18892b98c1a405a8a6c5f91f95436e27c8a34977f1b6c34d8bbe856b0c2c15a501f82f233da5e3c61d08350c1628b844125f63c5418288170b9e1b925e2c70921d92efe93f8bd2977319548744ba18a122be622293148e332f14531871917422be42849314970b1a0c3724b418cce13a437a4af98e3211145d04ab18bf24b02504c1f1247d1c665e28a090bf22d041158ab1052619dc97485538e320c0a270c4f90bee0ec486d87171682052c27084e32596194c33083070aa5298e53185f91411298e5e39355229a2efc5e38b4126ae173c3048bb914c62be480f908d102220747df92b91709298e5e393570c122ee43068a63229a4a845df5357978e2d0480b822b141145365e393571411405e80b93590caa45329abd357168208ac30285f126aa4d66814864f202d4d5e40b8715243e2ac29aac31316814d4e2f890e8970b14745c253518d0a147437250db94122f1440785991561435e34d86cd0bbe08c4825867124a60d9c94642498612436c0ed90d704914ba60a58b40a5974b2c34c92e8a69f0d9c235534d84360b3a9a5c36724a54d261c0923ea48b490c975924521d14d1e7d281f30816098a9a2d07f260d4d0e66281971b1d4d068fa832d1c614cfe6778dd102fe3a8299ec441029613921f5c3eb07f20d6299dc5eb07d509ce2828272a6732f3c2e25335a66a147a99bc3131f954b5630692d48a9f153c2a5854d1db1153e7c9854f1d894cd62398b0286f70dec208506d8266068c83682e2a667148c2515025a23e147a371d0250dc54cc697b8381209a44dc08b9046a2871b8c37085cf22854ba628c8b848a2310dc28852298d0e1b923a1c0e7024a1d0a3d8c7b10909465e30286e2a32b08a413892289e43146479050e18d0e4ba2847c31f257d420e384871e9fa318648ca4f9d8e123c0a6fcc5dd08212d3633e85f10b2a465a3e7c5f125221f3c36c47f18a2e3f443f84b4b899a1afa321c6110d1e190a5a4c61d08212d1e3029082967b1044599c39f07052c9e0f6822f04c9147e28f8b3c96330cb48fa46438bf616d48f891011bf2190c84786bc959f025c93a4a89a256456a4f0c0f111eb02440a848f3820e11b228fc8f511e62784384870f0e222d2c5a68b49168e17c4302867b0ce62a2496c881b10321f643e58fd7166640b458c851f0c561aac356862d072a083c09b80cf00c52a264f08709169a146c99849e1a66206b456789e1100a3e9c7ce87bb1512143c28a8b4b202a2c6427c8f211daa1374593817b0cb214943708b4ca1ab17dc832c4f90dad2a265679065100a27865a58a890b322782832c5150f763e9c7ce84e50882148c5934f9d8b9a148c2938b2721c22d32567c50f20ca3e745a693330df22b3c59390d50222133c70291390aad1be618f86f8a1ab2c9c86a8acea66738c47eb8b270a322cca7cec50f1f3a4cc67eb8b32a65f342c0bf8e049f3b2d2c28d8f9d09f22c640d69316a65b1a148304ef3888a3bca995c4cd0ab94ca628b8faaa64f145c7d14fad8bf60ecc1b7842b1f594c960e2829aa06f08bc81b44a7888612fc253513da27a4382991c68f0df94c861b783e8a63f14647d151898fb246223f7c5fd0fdd4c7607390a4a43b0ec43f347bd86261ef2580c213243918fe31f8b00a09f148c82750418d0641021edc3ad07b54c6e7f980810092104a98cc12d214945a614a916921b54ab634b92ac8fdf10dc32445d38f7e1f0c3f7908d0ba60c0a973c5f925cd4c5e2148558a62b14ac57347d18e0e1f42989c30b06094c461848a2aa61f3aa40bf8cf4a61b0c848fa530b8e1238c286dc29521b54c260d690578a46415a983c22d05f94bde34e92f69e2b) (ReplayFast.packedGroup 6 0x177c2bc862d110f075c137831d04c920ee913802c905f20bc016803d007246d4270803b11a222dc7e18477116623143028913117920de01e8477131920be01e802d09c220bc23b898d109a240c3029182905f221c48784e10c0a00b401e8039236a00ec7e18835105e244c41b85011075243e016803d08ee2112443c02d007a00e48da84e10bf2221c4a88817121e4364849908d10221b5c27b90e708d6111446b490f805a00f44874951805a138401e8fbb21b2243e23b88f6910f243c443492580864c72443c4e10c0a460c443490f89c219dc18c84b68bc71b6c2f1851d1255235e4978517129122f645e85011171191e302827d8be2467a016c27d005a240c280895b0f7a138213ec8d7005a1404323890f0ce6249413e88d7005a140427086470cf601bc036807100e6202c40287cb1f4e1ab4421824f25b225b44a9492589c219cc33d8039007a436c40587cb124a1aaa280c039007a1114280846a924b12bc287846c8c8f00b4287890f005a138401c803d0c8e24ec4b6899708d629bc222860512ae244e1d884f91ea9243e0168037007a243c4a88920921f00b4270803b007a01c4039895d0ade25b449285930b7e2474339860512ee13dc280891311d2413c48749778cf600e401e846d0c8e11ac257890f088a1aac89e891285430b7414882a0904b13dc236402d8e32235c49384e10db601b401b802d007601cc33d8825122e25b43898973128625ac21e867309ee20ec3028361218e09bc13b82791016201447f87cb1f4e107c35586ad25b204dc28e84a0924f00ec7e145858ce60a7497d44e1807613842c28fc3124d257601b803d12a314345a0494380de00e401e807312ed161627088a909c2250c4cd899f0ce6235c4a8895d076213e486d880b100a1f2c3dd858491af00ec01e89368b0b13844a1899b0ce601bc0368039007a01c4039923711ae093c26e843f0cb216124bbc46d22be11aa4b6c03b007a17ec2b849519fae250c284806f007200f4039911b08d9250e3ee84e112ed23b60378039007a01cc47649378b2615ba48fc039007a433a476c6670d32223e26c846889c313844478039007a11b4037807304ea420c47644e1926e144c287850909ee1382476d30d09b113864a4806f00da01c403988ed122e09d4270891f107619cc12792e7117924de2878972923f1c644a488ed12e6245c0a586730f1f17dc3c748f98326062c6c948e59992063c64648c78cde11aa447c039007a21c6333846a90bf38348988d8890973c0c47648478a560542421c8b9111e0b744ab483191a2229416e89968fbb143c8734585a03a11a2127ca55049e020428a927d0b0a178c28d89770e43143c323c039007a12ec23645e38a3614644a145858a2a49f44ae851d125649f44ae905312a21824341895b0b0a255c33988e5266e20da2c2c039007a46d22c1c31305264baa13ec673119a1b549a9891309ee1f744a9424f8a2a49f40258049009e093c7ea83bd12c214644a2906712f5095e02680490bd6178c136424f809e012402585151faa0ef412786a12395093e28e851b125907ee0fd85ff03f617ec0208ca310be095c1278e0326ee160a127c27d1866093c0fd8041194601146d7821b0ac2158c6f38da1079e20c411b8dbd01aa0a322c1c27d1866247c1e88dfd0a1e25b2127c24f04fa30ca127c24f0082328c0228daf04a636f411b91b11b4109f6028805700aa05ac0b78d9323a63462127c0451b5e093c0f9927d008e214c77a8842849f01146d7824f1fd236840208ca304ba376c1298dbd04fa08dc619816102d635ec0bd8d9284fb09f41278041194601146d7825d03f6176442f8843108e160c42986fd26461a6442587210b2a380a2c1c045008e3bd213ec0451b5e093c7f48da10082328c1298dbd048207ec001805100aa188c2fe83fb186608dc13e424f83f617ec42f80451b5e160c70180411946097442d8ddb04a636f4127862904af0ff46f9424f918e0c644c941fb8082328c9bc80b50082328c9bc80d71be6034461980d51b7a01dc0228daf10be093c0fd91630b0a160c6d08e030c8e08dc9bb8846849f0104651885f17c2095c0208ca326f203540228daf26f6035c6f9807710be17940e081f70b06380c323937710e20c7c47c89930702093c3428936a6f74dec0208ca310be2f8412b537b8082328c9bc80d51bb6035c6f98077008a36bc42f85e50382175c0fb85831c06191c9bb887113260c4447c53798082328c42f8be126f210343695377a6ee18a46de53798082328c0228daf10be2f8412c8256a6ef188c0208ca3008a36bc0e5c0d5042e094c14641018396459408053378bf24cda9bac4590ce14dce34d8f02a0eb083c83a53718d0e0a541824009a152430c004536f8196068a895d12b23ed4db68f5915aa6d70e248375369871a41ba9b3c10323d7430c8f54009801202829b2c0e9214948b60d1922d04f54d8e023838b21794d8623c84a0a6bf1cb404f531d824a4c729aec14126ab0ea426c475d82520ab49aa82e70eba1dfa9adc74721861ca29acc3fd09454d5e05c801f02314d5610282ad03b91f8e31687e326a54d260439180a6234c4454853398a1e157297dd3390d594ba610d81f6a597202c2cc524982e21192903c1e7044d0b8e43e82e2a28b0a4c8b6822b02f60c0a88cc29d1bdd445e3878b4aa1a3)) (q (ReplayFast.packedGroup 6 0x13c02484130a5e0ef420a86190f262114498886d12ce043c40b871526a625d2425c15d08cd21164ba8677113520567008d0902fe3b52372ce0103163422179c8431f8e25ec024804f082614544a689190dca25bc30984151096259c40a886d06360bcc8168974902b17ac14391048dcb3f1c4a68049009e104c28a8605108a18843c98257060e212c4b38683102a1b92425c69d252d21160088fc7129a013400d8019003a21b442289670c324104957484586360bcc40ac81512e9210e1d9900c9083110c25f84669077013c0258693097e110c25448378bb2177420a4835830a065c6c6445b81ce049422d482b826a04cc3574825830a06046514801809a0124025831d059e0d1c13147dd858a19c2080c1b502011e3620792f28ef312448284777827a47048bc8119023e127c7f1472180223f8237dcc6718f61aa463a435f86a20e1c1af46dd871e00d406681330e391a2e1a891e88c1f00bc05e871a86c303140668c72866f01e403b85be84470b3c88882d2844319ec3418ba683ef00c40178c1881371f2c858868105ba48dc158859324f501ce0488a2e80e300cc896406180c23ffa037c231016e026a036c78d211a1c5c40884e30b8e1b5a01ec0110102088411186bc807300d41e7838f0a6900de384917a805b05fc60640179996091c73f40158cee183a009c67725c500460fb896d006e00444cf8991243e00dc008896d132200b443d885104e2181c40687d90e41004601680390022005443a40118072004c00881f704e221342f8803d0c3a005c401403d8be24b2447e403b8be24b2201cc013002200b401c87dd10ed00e630e803b002617c40fb8675002200b401c803d10ba2004925403d8be200e4138882a807300b442c92c9115d004e01c896d002629bc016886f03ee00f4462829105ba1a0447b87f522d21e243bb86dc807b187401dc69b063e49fc37b91f50ef100e64b6802d10de0c3c47b401392da20b44b5401192da00b4008801310de0c7c46288f7049225fc34b8f9d12d5004e19b81f70022004c00a85f1002f0c1c923868f0e06212a00ac82d005a21a2009c3370be200440fb802d0026005c00a8f9d10d100562f883070cee491c303802d002a01c418f81f5115e0b74340926f22fa147c2c99282802f0c1c0168875248e23f2009c03b007a01cc4b680710d2e16fc2b740118c3a004429387090df50046008868f11d9004630e8011005a01b405c877d0a2a4afc93f883523ea07dc19b867712da01bc01d803d00e6200c26c8013126a21843038039126e0d82009c06f00e61364009811d00e200b400a81f503ee19dc4128441002e07dc4b6802d14de21bc46282dd0d15005e01c801700e617c441b880d100a1f643dd84dd075e17341b086310b2610749088414904b00b443288430d1622e201cc039007a209241bc039007a20949714835a3ea187434d927f0dee1de619e8778906306140cb8d848ef31a6c37b801300de046c169866f0e0601bc01c803d00e6223a19bc61d066e1de440188310d363e744b948038d1e46623bcc02d10ee07dc183831f11a220c448182910d1e1c0c5c7822d256238c428a895b127a1104401868d0222443c8b78788866f25b44c683370a4e25ca345c3150222377c6db83471b850cde008802d00da02e443b86070c3a01bc0098835060e0c7c468811912061a2c4c3869715c20cdc1998cea8d171a2c3bc4835a1921bec37e870911d920b634787011e0507de01b88a903ee1c2444b41f7912e07dc01b8f03115107de4b6889f005a215c01b88a9002a01c403986970d1e1a6c0fb889d114216fc7cd8880905700b4153882b248e20b2417c2ab1e1d20a634d831f0ded09261168248900300b4116822b10511f76138884c8e4300ec01e92ab0ade17bc7e0457987a23cca01bc579006e22943ee89970cf61c8448147dd806e1f744b947218526453a2bcc037005a21da280c311105d00de01b8579122e144c2804579806e15e430286db007200f43908a63236a24bc489891f12911c8601b802d10d2140427b85790cf619cc97188011009140601b89430e4200e401e80370af246d4235844511ae140481689488e4300dc49389168bc71c549a94501a65a24ba01bc037007a143c5a0803d0a1e140487385790c0a00ec4908673126e25da280c5e30af217c430285010e42244c9a986730fba255a390c5010e42419449545e38fba20147d385790c0a1c8428088351226178c49d4835900a3e9c2bc89570bc7178c96c457992da25ac4b685790e4224d22bcc02d12da21bc306857912263f5c4a9482f845a4ae2400cfa725a915e64b685788dbb00b400a8935257a25fa2d6c51b1af115e6493891c89c3489c28f424f8c0a18b2016c82f0af2138401e802d007246d449e8685049e206c3ec9089007620dc2b785710b4e18142c985d90bbe17bc4c3862d110e2002127c07100de01b4039824f005a138483d86dd130e18142d6898c8af315e448785f1007a00b401c91b50af220d434a82ef222e43a433b8896906b01c4037806d00e6093c27088051f4e41ec420883b265a20d241dc02d0b5a21122bcc02d007a00e48da807100de01b4039824f09c220ec2bc907b12664cb423b897e8af300f40168039236a20ec2fc84e10076206c40b90890fb21c542cc888b113a1a14304856f08ee15c42c9889f0bb2) (ReplayFast.packedGroup 6 0x4d9a82bc3931249229606b88a4823b03c408e504b9a1e05ec68a5047a406046a820c103124a1cf42cf916a99070604641503381b610f2171c12f05c5408669a89251b2940761cf8495027e13627abc38f24013c9e36686cf0a5d3c1e0778f271e0e130a793c2cb24793c1e1629374997301140208cb89dff3d5c3778f589dfb3bfc77e821104063c1a77eceff1dfa081c7934eff840a084c1078efea0373c241018f28a033081c1098e749cff39fc1028e9e988331041028c44a02f17b42758acea01704cc86844698cce11a2803c01f02413fd6129821703e920fe342883e9fe71a7425447f78abe16543fb4fe19ae238340bf8cae9947328c0c8817b031a3232651c85f02f205dc64b47dd89161f7247cc8e511f205dc0be8ca291cb3f8447c88e49fc332a46b581991c2d36a6101820f1b512a26544809e9eff04bc8524f7d9efa3dfc63b83cd18dd3dfe1e783d11efd3df67be8c7307a63e427d4c20b041e3b8a5dcc38f007125de1b2802a914b0e8c21e46ff845617e45dc82fc8877052c3dd8fd320163ea221cc977087210ec452872105120d32321c6ff0c853f7e0a5937089bf110428c84de9fbb08ac80b4fd58bf24b02008c04900213f4600f80b89f83312411b8e66914700c44514fb58d8a41a27d8c0af05ba29ba47cc17911f13e6e03d92d099d732ac704817f1ad926360108cea930f261c4c64f0f838607e24cdd10913360e0a6f1cdbb1bd6378c68b80cb1e1d3d5664d8c7d19323c3e023838726c9348e71c8d23053a3882781c293052a2a02766c237020130ce1498c32931b26344f44e7184e2092272fc0d50101380e6d28cd702fe39c26f9cd371a4a05dc68e48038c3a200a5e3cbc7171214645d24de789a6451c08d4dbd81a603541a64daf8766186420a4da1809601341674d79838a08cc675c01f0535336629182f698eb164c8654c3385222b32606c04d043602025e5c433085e02025e3c51b2569269e18989a680f301e403f828c894f1a4c2534bab9c6639543148e5e934f269c57e49c7832a066c6bf49a786162d124c6c9a7062e271a4c3c98713192e9e18a830f06362b5a5c2ca4b063228b25a0c6870561298e19386be944b03a40738d70933f3a4c732829d1a59266e01380290535265e6bd817f1969264e6ac829d1e992646563829115051d7656b8291152106d60da875c931b276418489b0930f0c4418689a4930b19dc870497f8a1225f61de84f2916f0f041e1802a8c9b12ec82b44d58ed2377a0d8c1b1035e22dc3f884d50a9a193245bc1b1035e22dc3f88439234d25de21d84390e421b0c320834c839b06d410081cd22ca456a0cfc149033d25ce14a82b5029625ca3c3d1b719ad149629287090f0d25ce78a877492db083c85e457782b23a42238c67f20461f2c889857708e21aaa357c2dd0d021aba10cc1f50432086c35e496b80fa3ec200ac3090029258e94b898292bb4bd4233495b897e12ec38c4957846e3ffa4a9d311061a0c5c50f495181d244624a7c02f018e41ba4a4c5f30fb249e43f34943819247da49ec311226524ee34885a70d7924de33082fe926b29145689053165124ce3048b84925f1a6c7ce492b8762436c27c9018924f49741674215842a4a4a490c08f0155247e1d5843c88331a7c30c929720820e0488f81f111ae19ac22683bf209a106c06b80930da617fc20c48d7a23e410410d81f107021a7c30c929711ae128c97b8117027e227c008841a923b18742eb491b8736105248bc27124d5243e364921c920700940ea423b8bea08ea380c4cd0e0223f634786be915330d463a847918e120fe28e8111204220fa2dbd2f90f250bde38784c50d261aec35f85b70b720bbc17b88fd009e22a444b48fd8d2613141aa48a991523b3241fc51d1fbd0f5e38782ef0d2a2d2a11fc985005e00d411f891b0bee20fc1eb894e847f08fc7d6897c847f08fc4a7883f9fae258a11dc02f006608ea11fc6230a3e25f42f8802f006620fc115823f0ec2203436b84f912c6405448d43d789f20ec436b903307ad0046008900691f7004486b47f180221fc247bc011175523b600888fa91af004499846438022190a326c0110c990db6008836c91a3004498d48c58022499a461c0112519114e0088452917b004485a463b802218ea45cc0111fb922de00891a4916700448ae444d80221132457c0111fe922a600888c285e3004417840dd80220372452c01114492286008909a913f004482343b580220ed244ec0112095225e0088ff280570044015408180220202447c12b26c115e61e985789117080c1078f0490af080c1078cd88fef48dc42b87f6910f1b34961488184d6472243dc6670cd643aa371c6e326a507660ec8197030a365a426c047109901860628060801303140044015852600523aec2050eb90c16342830490ef19bc5e548758a32416a3e7c6730f9d0fb609283ec86eb0e1c1ba406f877e01ba437c201241521a63848fb490cb14ac5e3486185324a920fdc04303f52176187910e90b31a747e848578cea45d23a8c69f20ed028601a875080730f3c003872b0142000c006803890a30afc80d484d819a4daa422c8451d623b640ce8ccc908b21147bb81851a1521160c4818719f50bce38a8fbb052645642e482fc85b30b6416880f5249d043e024804f08260bcc29783bd082a184c4b7897b05e6))) (q (q (ReplayFast.packedGroup 6 0x39d203cc0791f3613626dcc05902de05cc19688710ef936ae8eb915b1ae935ce73f88349aa33a546958cd5871e2492648c043192132c6658817f1ae5322e0c38c8a993b070c0154835a14a24940748d6a882f354466a43bb993a20d46ea43838c3a105c20983bb0705367e06683972179360e01a80cd1b55333e0218cce80b30dbc02c4d499bd605dc7254d138196033479d4cdf8196337a651c39b1c29217e42f8ca31952065c6b54c7d9b3e34c2443c20719bd016638480588c6b05dc0c081831c8512b6065922c80b31c0c25680590c6a0fec31187a90156221c045832d1631309e0968d1296332c646138ca3030a3f82613cc9d0c52329258cc17703023f82443c6cd0ac2433a31ac63501b20fec0b08d488c6b0fec055808b065a0d0431a40598e1201623a9cd871a2236246c08d8305520a7417141d1924a456c1c4873b1d2e39a43a9829d03a1016636680590ac21c0c30e8921095b2c64135405980b212b410882091ffa46c473744ad8c461ea402c83fb095a0cf461344ad88ae118c381807704d612b434c8887091a312c7c0856a9897176419686fc984f016431187a907f6081c23186cd0156022c1968c272362159c167808f131a1b9c0d94c27984e36346988ec71d3239ac094829d2081309e13786291b3e34ec6ca8e6f1c323abc3dac2ab12a1183e104820f1cc512b61358699040e12b43778cc30c523ae229ad1e10ce1081e06790c880b31c0c31185350e1207fc22b84630d9a1ea41a080590aca3ecc73083670ac22adc30b8feb0416023c46191ff1d05016602c8e8f040e46c47fd45358e1214d423186230f520d046948d851d1244144928565083e398454b829d067a3a0a29ac623017647241a083fb19bd001e00387b50019027e099800d013e32842308c7d26ca059464540418082027a006c03521421cac1e991dd001a14d204fc085005e4284307872b04e2027a607c0bb0196033c06080c7181e31246118c4d23920f1420083fd18a2435c62547b58e561ed21c9c41d1cf20e4c4928c27124a00e46dc4eb9a0420e2475f4eb3812e00aa73dc41d0192441273cc38f072e3cd26d5c38f2179368e1048ee89b3f34a43148d349aa310748108629220934ee74186291d3d33b61058cec9a7340146988e6b19db0a741744731931a0542191c323059d183e398860e99ab3ad44928d8c999f011c0228daa992301140208c90805b05dc0164c95984600e46c54c25984a35441068d38984b082c1098d3a80e301c41cb8c25053a30a66e7817f19d901c638e8055185201c46e7820d1b3101c68ad873b02fe33b40388cce9853082c1098c259b4605fc66a471d8062249438e829d1b963254614920f008242fa38ec925006230946478d9f07a20104004871c9ce7339c0c08c949c57102c79c4dbb9d1238ac0bb8dba9aef3a440bb8dc09aa735dc670cd53192633840c086ef19b935de65d8d8503323fb44188e849a4f2e2c0ecc1d919f63ac40bf8dde98ff443c63f47cd80621f3265ccd7703023902103cd291ce63a3c103910486ef3b1c7598eb906ee39ea620c021004a0542081c61d159d000660a81f7197200046888d311a5634bc6938129055a0e3c10291c2800339fc081873b1cf2000473d8d8d18823a6273ccd8b1d2a39e4620c0e7055a08146f740018f321cb41c7920900023102773c0cd1dcd39fe097812d024a361a72fd0191cfd352e8ef81509a9318d437790669a8f352479d8f331e4a415c6dd4ce9999a31540428ce89a87012472f4001879e00048fc4c1d840a39ca1c9cd491a9630746a183931a8d415e10990568e631cc48ab510fa21e05e40bb8c7ca21f34440c58c80872704cc109839300713e566518fe1030a06046454f8d861628ea172c2ad05c93e0e7c68f95071a3e0a7c6c39707123e32873cc6d186a063461e4c5da1ce03140668c5ca1cf310c0648e889823304465d80bd1885305660a9111221d330e8738cc2a22303240618c0ea21f313405e8cc2982b031406680bf1829442670d8ccd0316365a882ce891d1e36141cb8924a1cf20d47534dd9830a05fc6ec8c2b241e3752670c17f03063382870cd0102fe37da689c133024e344a86bc47d0f41420e02480d10101419e47c8cea8dd71b3408f811b0dd61a6c8074ee7817e34026fad0671a6d337e8a0913f19bd354e418817f1b6d304606280bf182118d66518cea835735346e08c611512021467241a7834e06ac0404633875a13622e0c6350b8218ca3f1c5f10ce61f8a68bcce51d2205fc6e04ce998aa34dc5448d9698cb3b9c632823719d132166988d1702fe32126a7c0b501c533a66a78c6519d2420c6e34d1f9aa63744633908319dd343e10782e890fb39546fa8ec885d304bc43e82e898ff31fc68f817f1a1d43466988d2102f63552368c2310da2099a867c61d124143260608cc29beb05dc6fb46eb8d9a046c3758fe2985f37d40c08f6892af30bc6ce89571ae9426e6aa81811a2d326e0208c9a98a7314c063909aa16b03040638c0e8227039c089509b9cde36546298209046e48bc492435786ae11aa447c043111d41a606590689a2b34546444d0d9c0e05fc6865083810a2a2268ac18702fe3462641cd15190631f268ac17f030a345283bc1811949346e0bf81851bb9321e68d817f190d41a60608ccca0cf34740bf8c88a0cb011c9b4505b825a) (ReplayFast.packedGroup 6 0x1a94366871f221a0cac19390510d7a314c200840b07f605d422a845f183e04041b4838f038608621c7c71d0e520e3c44585351a4238dc6768e1e8a6b05dc6f1438f9be60e3c71d8ced1c450e3e667817701d237446d4838f1efd0da629a821f1205040634786bd0d9a19c4205861d0a2a1b346bc898d06d21e3405c80770ac63c3c0804c5d843e3e02629c001221a4144347905f0656313242bc17902ee215c7aa4c4da212312e61c8c43996e05fc6bf4c3982f205dc6534c3799d630dc0bc8177192530de65d818b1b0900f606a803c82033a8470d8a351d023fbc0808d36985f0cac37b4c279f06249260fcd771c6530662d98080982b3fc47484c0f88aa19c2081c61d0d9a0e0c36980b90bba008c7e28b330205231e4638e4502ee37725a4cea71b1a06347084b199d0a063470449f3806242f24c9c08b015525de606825d01c50ed61da8977037d255e163826c827303bc09c49279fd209b2038c04300e111462289276823b04fc08e4835828e0be23cec13f106901fe03f879c8207187408148c782f606046be48818556404a41ac6cd0236414434d8fe28f9b0b240fc46e7913a1b9a38ecc270e391bf61e680a08dd70b3c8d886ea8387070c33846eb9b42481c04046e7a69e00aa1b2c2d311860d944634457a3c6352a20bc515244628c420b92c9158d105e38c8aed1f562b8a000c34300010e7e4c98eee87270e347bf4001867a00020dfc02b113a0d62000c32d0001040e8a58b488003000409f91f50dd501662f885f513e500e68f591d680030cf400086cd0dce1bbc374803908b204148d882cf0a6900e637386230e06040c289803908aa1b3402c80010dde1ba422b86ed02ca0d048d88729059e19c40df8f81131a494c03b81ff043e177c20b8265184e02e458c839282071b34381805900021b9c37786e908ae05d48d8839f0ac6040a1cfc8c70dda1ba436686230ad212ac23590a72006177401c8447088a23d420a839f2421115e231845f08ae05d433890a723c246c416746e78e121b9a1c9c3931a8d1b9e31187030dce0004196885b0f6a12ac37e47b5875a41aa37ec62310b615a42ec85dd0dfa1a643da8fc509b201ec0ea8029213d1e660188035005e307a373c70908c60164000870308be0d04196885b23ea05d43cc869b1fd21b9c1d2826b09b201ec3e681d5037a099428147cd8e060cb48fa862310b60e6c1b784130f6b152c44047998ace216c36686fd0366429c30f81bf124e0a6a000c33d00011ca669c8c5286bf06040bf8cf28003188c3818c4b00023f0c01c4071808e326a01cc5390a5a2202000c34118961bbc29c80590c463f0c000846108be05940388c0f007230bc39490d11a9236ac39d872d0f32255c1af818102ee38f2394cd311d4e3a647358d8d1c220b8e10787b4807300e46178c270e52412c1c782e323a50e3e1c4838f1bc11ca60c081771872387471e820917710b8e10782091b3100e601c838f083e3f044f640398e3a0b8c0218729041e20d401c8d2c8e53398c1048d508e3b39fc68881291a5500e601c818d05c7361c1078c9480e336ec62e81231d0639846c28e871a52082c66a40018e06312c29c8071000205042968632807330dc7058e0f041e00e2091c12302f605dc6db41239c5206046b640018e06312c29c80711f860d0437686e90dde01643668175214e310c2b888c708d617746dc82d3088a23d460a8c870002048c6428151004210548fe8dad1116319439482e30e760a743968dd919a5048e0918623082a471c6488c830e3a215c0bf8da88e3b306438e838f083e1c6454b8add05ba371238ec71d0f9930660bf892503020e3c6784001982a00046268e991cd63634698875380b6083c4924001982a048c3118415238e00046f587531aa2338460c8bb91a5d3386492829d071e399a643c6ef1aa5310e2b08102985f102c42f407180e215ba4cfd1eb01fd01c61a0805908c6310c7258d3908be05d462586e90d9a429c22b86710dde2e8447a8731054e33844cf8c2f190e01c482d499f842218a4632909b05c60a744cf81811b3931f61078da282072e84366810302e9105e6298eb5082e31f273cc89f0821392e7258127026636d43148dce800f0f4c0034729a2b61ca46ce4e6fa14e23d269cc0cb18b9314e62e80cf018e3132621cc43200a31f46298629189a3a646c680c71a72167c4924c1b806200cc0178c1a9cd306046ab4c539cde3a7c7478d35053a314a6fcce851d1a066c6c24dbf83860b0c14d438388260e7c1c14c4b8e12312a4cfce7f182a267c0388eea9897188c381832d1b7e118c22f8c4a9b7f216c2b78571101217646df4c4b8c461c0c196885b189637e42b7846b088620226fcc62310b63f0c36681b323ea1b9c440839b101237e42b54c43a00a31f47448e7b1885312e42d866923ea312c404856a9b8f332c6ca81971d5d36e62b790030c6501660b0805899033444696819719010fae0c08dc680b336e4377805922e6217a02ccdb90dde0d040b9816f0dda1c2402c87030d9a0fac20086ef07f605cc3768e6904ca0fec73ad1b11f850fae4638263093609a402685eb011a08bc44e80fb00560d64246826b07d624826d6cdad1e8e37541568f0a9b5b39d46e382a91b5939d615582af1e09217e7ca885e9cd3177c99d4e4b824e04cc6e34e198d36088a6f5c20f0406)) (q (ReplayFast.packedGroup 6 0x3edc13588348deb0004006810315c2187437a8ca310e1150e000800d1f6e0a6c570877a82070034000810308ab1be48284103800200348768329001a0004570829b1f6e1dec311810308aa13a42198543106b140c0ba4543801a0004570829b1f6e1dec08183a90c3a28bc3118a690cce115498a90ed02ea054419380e50e3a105c2a186f2820700340008ae105363edc3bd862302061ede2878558820709ac081477b8c3a47941c180d30172008c1df8b3c8de7365c76c81991999150e0d18747218603fc68a44e98752314a273c0c701923cf222ac3a90a86314a17fcfd305fd105e6488c1080e301c44f643699afe060c72e40a78e3a029c1b48e3b1c92083c6c1429b801a00045c7428d87520fa20dac51f137e26ac9238a1080f326a44de8a0b2592277a006c00d02ba01e2006c00d02c201e2006c1b5001a01e43118513051a215c30b869705360fe473a85908537215c34b86170d9a17fc9538ace851b12ac0da42519a1a3b6a0dac5270369071624485670bd906d603c86cd036a1bc418f852b038a303c0068079036a0c843118c650de21b3418f852b038a06cc00080590a2a3df454b84170522240a0dac00d00fe09ac3118c6500f2475400086cd212a202414d861d0a561bdc93b9103166620d41a6816510e20a3422a840911ea094412980e50ace306c667871d1f0606d41b090bd133e309222ac415106e17ac4939254853700340008079190a05641d2821990e2417a0dacedb017621720d5cdc103023cc205dcc551daa0f44764400d8a4e003204fcc151a1a345c3148c94801b01e40b0800c811702fc0628c16801b14ac03c868f0116000427483a920be1bcc18f8275245610048ea85150d9a07141fc8455214e06cc567815104ea0c7c34780210432020c35c84d30d4a16e42ff856323be0cac05d800c80e3294458b8b6f1ce22b72006c00d1a2e09c40da805b94ca296c27c8a50801b30e438e80711a3e33a40d58fa909ce0a6c156809f1a3a30d46d2805b0019115622a903089d31a3c00086bd064e266a273cc1b0e3a01c46748d1f05363ea452c82e7070e1dec3db8c70853733f40bf8de8836b3c7477b8e01036a3bfa0e2c0f70e61022e4cd831f0de6022c34780790d9a23dc27484e708d6429c818829b0ac2071480b48f78b4e429c47a9277159e2ccc41b4847a12a4d34136408b8d1e23dc03c808b0d9a429c42348f798fe14ac000868f0d7a0bd403c86cd20be187419788f71cde038a47bc6bd0132051c47b8e6f082932568708ec898ff266c000868f06621af24cdc68f0002417a03cc52700f125767508d97055a3a0242bc3ad0b7e087c7e14727838207d22bac125025e3742119c3b30f25077e2ba8f448387070c78040a79d6e31547488e1b1bd63d5a03cc0790d9a18741d981df014e01fc11983e50bda12247e1423380f2144c42140a780f2077c05483b30c3a0004366868f09a2134c82f8275221a45cc828895d082a188c3d486a50152029c0b5816f064e0ca435e8727181a08cc0de8c3718fe1c74884933f019633b442b8e2292bb013c47b899b0e423d8a0efc0790a26187400081df192a25740ba4c95a6ba310e23183e883bf01e428983b300021a3c82f8c9508c6077a050d33f221204cc0508c4302ee37c264ac513065605d2016c02d1869324606590b4990f381c6e086291bed15d678085751e7131ee3148f78910f337c4434c73855e0ab47a74c399dbe35046768f089863377c6d982a91ba126360c68f6a90bb1c642ca8b6e8f9324644ba84f912991b966df829b038a099a22ccd011caa062c6fb43e7888221721e6c6e51cb1040660a8bab02ee21f460f86291c0d01e603c91e7020200040b4832906ef108c70d8d97031a3ac2080c527020105c66308c7b0c5231ca080c0010c4604046328079028218cc22c826b0d9a479c1bb816902e10dde03c91e70002188c0808c65028218cc5d5816918723052136c7fb1c3101e603c853107ce05b4080845f08aa01fc3118c65000209b40b9861d08160f344048329067244340e5905106ee108e2118e47030235fa211c17b08450dde667871d1d6a315470d8d371cbe45c46b9873501921e7c1bb479d80d6019c26c43e78002040403c853100fe188c632845504d61b340b6826d0f3a187420583cd101205c60b886f10ce24434190898d01710f3636690950d2e3fac2c8825d22ce36fa136c07902da00043ce8c4c83f330c46a6408d819a48241e687c909fd01e62938623000204041f3833f00fe05d493983fb00f2008404683290ff6187c136909503f12efe2048bbe985f0fec626495d990a0e944388c2e87cf149c1f3417182e230521f3c10107ce199c4ae8c850de2000426c81470699321629d843498cb0ea429b8c5392d61362618cd690c52358a38fc17919f50f9e000905f065605d438f831f22e6414462641719756048c463817b0c523daa080c10102e204041f3853708020004311838f01be479c626409f80e237b46188de51b9636a41c3809e87cf000408084630d1e13340b7845907ce3df428a86cd0ce20a3c38f910d12072a5c58b8b7316ca2d745288add0cee1104346885c91173e447a086291f3d14d6658817902ee32621c7c3a908790da63cc81771b5230d47ab8de8838701143cc8c611e6e3ca471982051ead0406347800120be0ca4347800120be) (ReplayFast.packedGroup 6 0x3e0480186710926452a041c513001101c6508800902ca05b4632405b86d21004884402d97ce2fc45f2819517dd002600481570c4612fc0168009010628440a2816b06760cac03881690352210c1d68c0d0e6e110c223846b0aca1584081901d0126125c02d40939e8231dc6b28e591dee3d647668f1c80b72f4c02c8c250de63f8c08c88ed0826024c04a85ed0c42016a081c903138e377c0c78e46810705a40b840718c46284425f802d075a00240a2844302d60cec1958491091e12340b481a9181a05c48b08e31021e020410f846b0ac20b8c873810309ce15d466782cf021e020481f81ff00e2103c1f180b90da6020c5f18bf515110f8e273824104ca0f8c2f4822f01ca43721f1c0ff0e761cb43b590a507c60f444a183891c9d0f8e79e827b91fe09ea038c2cf04c611641e8807082e30eb4221915511810026004816107c605c400484bf142205bc1b4901d07ca0fec20943e5898245821f1c009005a0eb425f862301b61ea481983e503a30eb426083e282e30024508849102c205c44218c2e82e300240b78487005a0eb431191552065002601684bf1422188c2118535088613042b884510012012c80e8b8b0dc61b3c27a88ec8013188c50884bf005a108c29a857102ba3f1c05088f50b22110c1d6862308d615942b092f71f661f4c92b81ff214e124c667871d18361ca40b880091a6e365c51a81d08013068c85e87470712107c0048d608b23301c5f9818317c515c6260844302ea0da45f4849709861f748bc834c8a6b110c260853502ba45841c78c53066d14d622181750dea14d41c7833725ee235c261453588863f0c57c87b5043e3e0486944239f8e12fc016848f0a6a2844260842302ba4584248848708d615942b08571180a31c22b8c57117b2300c5fa83d113d915c602c90a7159e23d4310805b1a2d108e246849102ea118c1f48f7d0a2a11bc71885e7152e21f460f8423060e189229ac48f0922121c01684bf1422188c200853502ba11ac2b08fc707fe28bc567453588021234247849102ea1bd40828535071e0cdc1ff85912362217c2b88dbf0bb6400a29acfc315f2087c7c0900282e325f4764402d805a05ac01684bd142205846328623095640ca016c02d092228440b8832b02ae14d41fa8bab184a065459e46f3980e2fac0ca8bfe82e300b42488443142205c40ae84c30de62fa478346f3869a45e45f38bf282e300b40ba84bf203a28447e38c7a805b2844016832b06761bcc445816902ae2eac643817113191bce0168535897a188c25588c087a7249465341039ab634940c68d1c805b28440168c150e52321c093810102ba4db40fc402d942200b431184ab071e035c050c6f302064cba03ccef9053a359a016c02d02ba10042478a11102a07641288d170c4e28bc2558fc700b60c74398405b80f209c402d402d8c46100424684bf14221bd440a80a1223e2c1c884853510ba0f4c01640a1882e0f1461b8b0710be442429a8211064e028263dc0f1027e124424b88f50bc21f7442243e387c6303481f4c71a14e23d440a4c65982a2eac080817d09220fd25dcc8c305a51f767f187dd02311b8e4f08412819303245dc466f8c0a1b8a16cc66f05b123ee11788fa98a7235c8df485991ae216247cc14911f130e61868fde8ebb3c0c3ae41b18e1a06c2616c30b2601245e2fa89168d170e1c3454113824a044a223c447269d081e06582068403080491a45838cee160a470c60311c1231634e88c487d70fac7a34c259e6238cc0ca8f4297d32fcc5f5817d180d2f9e5f4817d03122f9a5f4cbfd02f62fa2608ce63046e3112607ce811b6605fc66d4831a57620c4649818119752f7618d831317092e3e0c1818719411cc60ba9003214e1cc259ecc7b1ed51e866e38d1b20ed179e76087a11d6d17862f085e708352be62ed85e707e107068f08226837b07040de822694d316e435e491b9ace246c7ad4a598ce64d4a517cbf317c605fc5ee445b88b63cda508c4bf137f188c00087129357308c11b8d809337311c11b8e6492fb3e4c0c18df6924f359c8ad8e048c4b18945ba8b730cee1b8a48dc29d1df10b8e6b28f591e8238047b98e5905c63bda0b8c1f9175605c42ba917107a2032489549039cba3ddc0c68e0487eb3e4c1fa8f4291ef0b3c60690ca916f25f42974353a3b60d4c43845a3872e168a004d0c322b60024616460f8c1e39841058e8290af0d0c0ba47e1a0561f8412748378266049c6e648359ece4a6c79646f588c61ea40ba45819dae3a343148ec48a87230c95144f39a763a6222ac5f122a10e0e45b84f2813f013c8ec837d193901ce1d9858112360fa2006c09f000200342308ae115f2041422a861d11ea05441c183a900e5115604f8001001a150c8f3836988aa0da40bb817d1c09115670d8d97031e3b621f1c3ad24b50f7e0ad8c4c813f027c006800108a90a6e1d68bf6813f027c0068001065243b2081c1870306329a04fc5430206027c000800d0d9a0a6c808917321da096c1ef83fa853700040b18c4c813f040c0068001013e29a41f1800d0002040c41a829b013e0034000861d0752040c2a186f515c228bc055409f80020034081829b0a862b8431185591012027c41acfb722e50f8e1f188708ef7030c0678ce48deb09ac06d85588207040c2898001001a040c2a193170002150c37a829b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4a172c12905c90b6633382d883d3186c0f444dd89f240b4830864f076219647c784dc8f630bbc47b44398e1a10e2344c6890f61223e1c5888e8a8736842a1409f8cd2027a638c5f91fb90b9610282e492a3082c4a84c658a26312a62fc1470021314e23784a08b6f18842db4c4b80d6019421e4c1d841e307261fc29b09b130c60178c3e855f30c415582ae988704a40998d968273127c09c4c37842608141058edc983304cc60c4c2f913a119a614c6cf1ff102f605e901a8fbb1f740c2817b196d306609481371b1d2fd65fa818d0302382a5facd8702f635ba58cc123163236125f5cc291d3d2f4e7888c731bbd1bd667c8d1b1d5d19262fd86488de72f4c7ae43a38dea1bcc1d18e9a97cf1b3c1de91348013002400647678236047c01280f30ecd2f9601880351ab92f4e14e8efa855f0abc784424b8c1a092a507c9d513ca26b41248a0e97733514791829d1dc12e3e1c583911ef5070626b81c096933b0c3548ec6967b3a2c3548e8e8deb04d437a45b18b623062599c719156a29e42398a8695f3087c0ea4af7872a1282560c44508cd1d6610f85ff0eb12a2618881f1260d1abe33a86ae8f831b1c30682290f812846255918b108527b633986771541271e5e58e7883871a7c94f91d906fa070a1f7c4370bfa0fba4d3c673158619dc5eb423d8bea09c4114823c8dbf3ebc94745d3845a0c4436f45b38ca2174a0f4c1e90b66481232fc6730d55174e32e86570cbe174c271499794fe11cc5604937829215b204dc2910135203e49b928a878717fc1e144e58ba6139238bc717101e369a1e1c36f24a5095e1e183c104ae00aa182c2930609174e36585d2931b185414387f38e1a47c23f1c5950fc511d62f886730c0a4d4c8cf880d101642243e585950fe611d435547f58cee3ed20a0c14109b105ce18881730fe922ce1b788b292fb134c26888ae92ef3d2c6ed82ad1e1924f633486bc924b079413149218cce1af23cccb3d1e610d5e599839b06ad189631287991d5923064308e0d033635aa042c085048e2302481cda1177102f6102820f1e01022e04580bd199923e6728817b1ec923963da8b488e9f1d3c7098ea9031a363a133c6210912158c3c682669183083c8c047d38fa632f23a2c74511823aa2059c0b31db123063a28e1303223312178c04b027a0bc408f48b9811245cc0f6802a84cf46c413346258f3218920c5ccf71c86062c6ed488b852e46822b7c56f268521de43b817b203d21de721818519691e663cc887690fb0a1c91948778c6a35ec0c48d7081c30384320891e90c3063c0ca8d8890bb49cc0108ce28fbb386c66681911d611f4e70581911d251ed63da817b02ee37523dace3f030235d23ccc17b02ee376a3a7d08519711d163a28e4102f233d23a2c17b030a32ca39bcf7703023812398ccf71bb605fc756472d84a60b3a37fc9a7168a0c6456645538cee0a4c2a946f5825604dc6c346f38266049c6e446e39f2e380423c8f868c4b385c0c68d9285a7199433682d28bb7039c98c45718ae2176a2f3c9d9061627a22edd099015d088e34a82228aeb07cc16742678912099a2b8c319015d15be0c08185193d15a67c68b84874704a46c7439d82fe37fa1acc3a3073a0d6229ac31306322b5227ac67321c913be189831b149113062ef8266897b08ac48744939f761c5437f448f888a22dc277448d81b6248210ec21d1685121e6ab8f4b053a3bb222cccc9032e364a10ec21d179109b618f909504da0b3c10b834c88a32f0c59f847315ed108e620927701e23aca1f2c5f90456154a1f1cca7048e36ca171ce691a310b0e06580c518bd0a6e1d683a90c950a361d2828c8507079c167421d88e62bea0f8d08d0e890746024804f0825070e0f8802a837f40b483d41739f7a24f2049cb51062229c201ec04900790026004834106520cfc19c80930c4605cc0248dbd039640fc25e84bf09820a6c4578d43043a06fc1fd8503038605d4231856e838700240b984bd0982188c0e584bf207e0a6c6a1821d08be15ba0dfc5130a0645cc621817482e7024c004833f06520d040b9849103b105ce2098495014105c62258480816705ec7bb40a79b222e3c6fe817f1a0d024e26080a70166024c004834106520cfc0b8840103b105c61d48fc701c2115c1419233014102ce053800906520cfc1a083690802217a053c009027e012c45c83a90c4612ac3a740938c4600241d485130e9d020e0c98cbe80b70c2c18b8b84801300240b6805a80e301c4041818d0322329a041ccb7032e35fa038ccfb1bbe062c723405b80120594508800902e6016c004845f098201c41d684610c46020c1ed91ff10c20e0481f9137009a303444f81bf0166038a041c08300b6002422f84c100e212fc23080930e3a1e641d68623066e303443e81c306d2123466780a681270d34041805b0012117c260844300e20eb4718903f25ee024c80185db24c1016e0e886230012144c0b8805a83a3188c25f80710982110c00483ad092e124480e81d1087a05c419b92310c3221642f087dd04d10746311845f0bfe10b40e84083892e12fc80e84910982110c5f4808282e3035c1c74103913e4a2202dcc4b00b5025647c88e5132e060c645409392ee0b0c19240839fc61f743388877056e0d32038c62300e2020c004845f071e01dc22183a90ad215bc2ec85db0bba) (q (ReplayFast.packedGroup 6 0x12c0af8f3d01be020471981630e7a1e0416d81691a9a03a479f839104b60a9c89c846f0262442c60681b31e01068609d804b02be3cf406f80811c66058c39e878102d235340d08f3f03be047c153825b92a22c04771821f1e89077e0d0816902da09520d9c2a903570cac79841a18276012c0af8f3d01be02040148bf90342474424b8bf90366454c61241a1892247420b1c16922e235320afc1691a9a055c71980e906763ca4097816b02da31847a083d10afa250a014c1ad0051056e0a98d4c82b305647a0413d87a2109439c80fe824f15f490740ef82aa3182062c18f02a638ca014ce91004706840118d171b82060c7a184011e7a00a41b1812701de3d0406281a318c21d2c1e8879681df008c0d08c1f02be35340d080231a2e37040c18f4306c6049c9b640c5804637040c18f430342345c0d58c1f17f20344808917302b6102c12d8d4d1e72264c1e283dd08b500a61c48e2a8047058c0118f43030e05f46728e3302ba03c40b28ac111e9008e0b18f3f004611bc24e8f39005238cc0628d4d006204f41c58047024e03bc85e413d819a02fc79e840119c903be0b1802308de017479f40c5808e049c0ad8c61005e031402e85bc8053058c011849d1e72127c24c80ef17f205e40bd8ce51e62486409e80291a9a47b4261402982f2339479f812700520b1209ecf2903fe02f41098fa903761f3412e82c91e8a15fc8d74029819a00c49b1402380463cf420081631e7e008c79e81df23ce03bc08d813d1a9a04840f58ce5017e061479882c9017a00a20efc38b07f23ce2014c031024e42f2011d1e701de046c09e812102c63cfc09383950582008c01481df03d633940c28f31059202f415b41df9e7e0e54066813d1e52479c6a6803100ea049c5fc80b908163ce402381df04b21e3415b82131f52158c7a241df9e72011c1208f3f072a0a9c78080bd0e461d7c0f1886f03be2be477142c181de046c03a812100960b04798817b030a38cc67280912472140c593802a8583058c79f839501de046c09e91e70242049c1648f01017a011415bc0cd13e63532077c163003e039407780f11c6605e40bd8ce51e620d8c200840b1e7a3ce402382b714f60fcc08f82cb05810fce6a68f3f00ea02e412e80bd239d0b065fc8fe2856f3cfc1ca80ef1a9a039423790c482c70adc16081631e623ca48ea91c50ef238cc07280ef059205e46a68f01017a339402283630802102c79e8f3907123dfa1b1c0cd058b100479e4163856e3cc4160813f17f23d0c0c3817d19ca38cc0788b8b06c644941f982c505924dd40b18c61018a1a2a0b1c1631f8e23d2345cd4d017a3ca40188f39008e049c0d190bd26b60e341c38ee31e8a159479b42c1856e3cc453d8ed1092238cc0be8f42856f05ec0c48e3323aa3d0a093cbf9026a04cc093812d1e7e3ca46e08d4d0986479c16082b7091619c22dec38b111e12846e0846f23cd16ee6848cfd0d1634022adc619207e17b481c8726834f1c2c86685230b762d7c2de81a7098a1c2c2ad4b5f898a148c2c546f78c3e1bda5aeccdb055a329a589c5271149120e15986a709052b660888cb29143133c26588a087cf14641f348cb9fc6232a4f5c68f13d52a4e7188527001a2292526c4310a4e15624f5ce31001a1afa452c50f0aad225e87b91ee8ec717e44ab87630471162e02590fc8743106c4528410828731d431640dd8c3607cc2c5923f0aea08941d080dd0286225c06982628fc7180c3f141c3a53e013c0e1466396c227ac5af85f116262a4c3318b6316ba4b244348a4c93d72c4c54986770cc62d8c5ae870513d617e4115937324962b625adc6730cf645fa331c66316be1814589831318e227aa331cb130cc61ef45ad46638cc62d722aac50f0aa9327e23887e48877110428c843a868b0d1c1a281d8943b19dc897859892af17e487445fd8d3e4762288d2990a3d1436335846687df18148a841af852a287206cc50d07660fbc388850d076617f43098aff21c6467406c9071099e06bc28843e1a3da255a1ecc3e107b217b2059c0b31cb92e9e7ad8ea103063742173c2e706d118963128c9e90ef22bc81a46258a3614745be45699eee3ac40c18dde86f72e9c2b4409d8c4a21dc04e41ef913e0dec0154103889e07bc0814cb7870241341aa84130bba01d43694cb58c3241348c683811412113c44f4cb38d02448a658c5930b2a4092654c7bf0d1e45ba651c44325510b9e28180a08503083c14082e699434b1405047c18bf21f02642cc8514dd324618a929498e731cc6484c9f975e14645ca4c9d8632468a64dc1851b8532660908c4c99270c4c18d8a4699232e6c28c8bb499171da40ec4c85975e2bbc2398b3498ef4cd45e848e18ce64b8c40587cb101a1f642f88b4d0f9e2384936928f008a080c2108c7698ff146c26e46df8dbe31ee33e8bdc98ef04dc57b43cf984636341e78d8a825704d40958d9698e7146c97f4bdd8c064b6a544c34f0a3d230653a830f16ad18d636d8bdc813b189404e88c10c6a35c2171c2e31a6523de33d86ac90ef06244604083810621dc0ca8189033a32a243bc08310ee385c0c88cc8810723dc54480831c192a260be8187195d23de43b8eac8fbb0c1c3ee45d38c1a174a45cc60d1511218602488b880b70a9c02d410383a2040a21cc1b1087102760be8860811702740454659852a) (ReplayFast.packedGroup 6 0x12457f823310921f0443942038e1e074410185271345080e38481d1040609fe29189448407074413e8711133a19cc4ca85950cfa17c4301882700d215cc03585bf0a8214e401f8049009622b414782db06660d1c92c86df22fa09fc6e3888704060dcc25990bc851f0a3c16e88db1002368443f8307248e2432147c04900962faa13ec7110e1e074428a804f009209f455b828f133a14842918daf12c225144948fab13450a3e0e8828f1332263c28a804f009a186491f858d0b264b6440c87cb11aa48dc453428f83a20a7c33d828e853f1454027804914de14846d7895909ba248a147c1d10a2a013c02680490a42148c6d78619247e16342c9829f1032205c3e583b9051e22344498f2111110a7e96c912906322322147c6730d5a48dc7d888bb09ba22d213ec5150a4e26244c1898b0cf62604302867304f9096e027804b131625142218ff284b340fc29741df8976162a0d7c595009a012c0ed926f105e36c20bec67b230e161a070ceb11c8e05f47bb4011a23e0eb481f821b0d3a186494b844325ee04fc0408011082602d442c401188864bdc09f911f207e086c0d780110bc203820d9c66b207e18644b583b30bfe106c2f682590ab506be88f903f04361a7430c9297226e235c046844f098e271a0d5d11f207e086c2c58115179632d20d0c39b0741059e14981ae82c7204490f415f876605620adc049009e074470a8c4a82b312ac3ac8fc282ab45645e786ae82631c640988fd7155104c60ac8ac3151a04c40aa8a270ff60f2c1908a7d1542052c185811109aa391a0aaca8d045a056456181310e3205549b98a7c82ab2a340a58719026219643c487af035a055458941598f7a2a320aac4af12b621d455041539e4213e438b413182622a3209dc78b1036450a098c71902622aa438487bd158504c67eb8718824f133c47941258266032c4b6411399860d7c1dd40ef841e084c31640ed8c6a0dea047ceb10e3e391a037c08f00dd039e7428cdd02f238a2070c8cb092e414206fd34521d10236829841881171a8483e81f31f4a186c855823106fe23144618117224d001e0038cef067633340038cef0096329c193818119f5001e026804b194e2d7404680df000e03b4644400781be0234026804b16ba336c1028ca702520b6c0278cff110a223416786a1088612a4231846119fa34241c380e1182e001c063808b066a008a070c04b02ce0f7a06fc01d00d20384025829d191205a40ae8c4c811b01340258b5d194e013c67f847908fa3414685808d01be14dc45f40e183aa335a06fc08d02261cec0258ca701be456c64440df9a02012c653804f19fe11e4682804d19b6081409481eb08c6118467e85bb0f2a032436e8c1702ce3332046c04b194e013c67f847d1a1611e4682804d19b6081409481eb01be34041c4808d0a6214ec6848ccd1dce176c64484630dfa33f2046c0df01c2012c653804f19fe11e4682846f05b61e7435286950d7a023467e84630aca1e1a06fc04b194e013c67f847d1a1611e4682846f00ce037a070c04b194e013c67f847d1a1611e4682846f00ce03bc06f80ef01ce33f40258ca7009e33fc23e8d0b08f23414237804d19b60814033806b03d6340407084d90a6214ec2dd8ccd0f2a1b72089c04f19fe3404026804b16ba2084653847d1a1611e46828cdb040a04a44268ccd0a7622fa077c04d00962d7444240e78096329c0278cff08fa342c23c8d0508de019c07380df8a6e037c9aa40e78096329c0278cff08fa342c23c8d0508de013466d820500ce01ac0f58d010712038426c84630a76322466680e71dce4c62070c04f19fe0e24025804d05b60b3c6538cdb040a04a40f586a505ca1dfc40f80e120dd0236680804b009a0b6c1678ca7009e33fc66d8205025207ac01a808d05ca1dfc90480e1909a1dec19a8ccc811b013c67f8d010096329c23c8d0505b6013416a854f059e0c1c147808d18ba335a046c04b194e013c67f84791a0a11ec23f804d19b608140948bdb03d60a7414f8c890b8611840b487f51a12023466640df8096329c0278cff08f2341416d86950d7a11f468580650a6e037c1c780e10c6e47c206fc04f19fe012c65384791a0a019c237847d1a1614dc9aa86a5009a336c1e280df19de04a41028b5d06de33f41c3835106ba109c3cd40ed8e86044a06fc46f08f2341435c9354818b0e5409b87228053184c3d4402380463a440148dc1018a38cc0c681aa818b008c748815900463a440148dc101be3d0c0cc8ce5018a3534073819b1e620cc479491ab04ba3c041568129017a09040aa8c6101fe1cd439f87410eae1e4408981e308de11f428c85731e7213ec1cd83fd0af1037e0118e91005237040768f3901be03bc7a0812719ca05542008c611e7a139c0a983891a9a049409e412780463a440148dc1032e06aa06fc02301be3a42076c0231d2203bc06f80ec81df008c2bb40ed80463a440778f4100463a442058ce502a635340118e9100523704092812707f23cf206fc0291b8203b4073815b1c6500a60ab81691a9a00a409780de805300a406fc33b1e5100a60b48d4d1c6603a40af8f3d05b6058c39e878100520e141d483ab1e7e3d148858b0102620a9c2379138805338cc0b187350f3e057c79e80df0276012c0148bf90102068479b81b323a211bc24a83751e7106ce0d08f370276))) (q (q (ReplayFast.packedGroup 6 0x17942ef80d70da50a7e09f9046851f3e94926837d010109fe7f1878484fb14cc2a385490a8a1552015c3670055096e1eb858e81170a5417e4007800e022a123c0071141037600380dc83df001c0f74243800e21da119c007185d081e00385b083bf001c4be41d1800e22ca0dfc007084506de00383828363001c1b241af800e1b9a0adc0070769056600384388257001c0d8410f800e23ea077c0070fe1037e00388ec8187001c3214095800e0db2040c007118501c6003845280d7001c45e4069800e18ea033c0070b5d0196003844c80bb001c457404f800e227a025c007113900ae003802a8093001c040403f800e1c8200ec3b30c3a1b340ac401b8ce617c436c880b0f9620343ec90890abe180c2ca87cf169a19f4936928f003603bc3158137075e48ec3f38757048606dc0ee401b8c0616545ee91930c5500668c785c4802f060c65f4007802e001c0d6801b00320124025801d02a2025429e8c4c803b3f5c003c03f1262001c027894d0a2e110400e805d12ce18242af868512ea23c444d86770fd9007601f8931000e25d438c804f129a23a43e4801d0785013e4ba80070db600fc26485090a2a22dc0a4904511e1013633b8130807f20ec01f804f0096013400391cb0d4204aa01fc04d03be01342648007007e001c032907b223a259c06188be80cb2534027804b009a12940038819205a1f2c48c84430a26256c33d867320f1013600386db009a145406f81ad00ca019c294825915fe253448c81bf12cd019e06f81ad12e9019602480df035a01a4033806b002e019421e850b08ae012c087832b00e1043e06f81ad000e1b6c41d871281bf037c00d80190a52054206fc0170092012c06f810f1899037e28a80170a520ffc4ba883b0092012c42f8307000e1b6c00b8c4d0e2610ac06f87c909ea17e42fb88328257235448384731331043e2a5853d0b15030e027804d017f186491f405d8c320172053c67b24890176027804d216d00fe28d894c800f005c024804b000e017429e85470aa202fc01f80a6817f01742148016807f00fc49480bf12c213e44d140bf9fae01764bd803f800e013c026801b00320124025806900d62adc38487070e06056c2df88650dde054442f8349069625d46d082630e3219cc0d740078186001c0d6804f00360064024804b0a4e21940a88094800f00fc06180170092012c003805d017e14dc6fd817f1d9d02fe01f805d0092012c050405d8092001c0618017009614fc2a68dfb03323e6201fc0c3002e10c4061850f095e012c0d6805d025600fa02ec5570092001c027804b017e3dbc13f403f802e10744ca80c3134622b433b81ad021e26740e885f1095e209c033804f009a00fc025806900ba19fc7b790bd0b420b7c7a986ad05f21ffc3ec862b0c02180c91f898a80bb265406181ad021e26740e884af104e00fc034806b04b612842b9859500ba16fc76d41d18092001c027804b0716302c6f8410f8186143c2578017134606b40248007009e006402586a51076043c4a2896103a23dbc27c8135017e068c3a38749215242bc90684b91152484c5c7410f9fae030e4bd8017021e38c4103806701864d5422f84768187043c027804910ca005c2158e310466091c28a8931018625d2123c2070092012c0b680a084671a3c880410f821e081e4ba86cd009e012430e8865129a081c0af90ba840f013c024886500360064025815107990746027804b0dc5043e6328017802e081c123810f03a208cc0b6810e8467012402582331899091e00b804b009206b462680a100ce0194034806b0a42115a103c017009e0124209820700ce0194024804b00d201ac30e852b0a5a20a422b807106520c84011804d0092012c49888bf10da04441f142078a4e0742101c50f2655037e4ac8923205a41ec370867912c5030e38c89191f56253200bc01701be030c38187188187005c4bd80170186081c38981d112de080c289810e8407080c28a883b048e205c9968930848f1f2438a80131135081e06f80170e1a1c6206fc0c3002e074406f86a50e261bb428a804f009214ac2968415076624644a68fab126106be4b78967117e06bc43640df8186005c0e8832d040e1c1c087823301bd081e0268049259d037e33980490096217c1a48da101da081c06f42338036006486f420791e211cc45f40df921a21fc46d8855052a17e406f42038a12043a061c975002f005c0618711131d030e387801713320744291806904fa15cc101870f00d6188c2df80170a2a41ec40d87d92112150429c853325de4a442ca823324da17042f989410712012c10380c3084a1e943e284ff073a3b4a119c04f009a012413785b71282081c1238878840f01240258ca508f2340a00bc1d104fa080c387851520f620643e5881b0fb2422434185730a8214e4299804f009a00fc024804b00d201ac11986230be216fc2908523051e19cc977928f0b2a49b460c86ab04de081c2db829f0716218c411896d002d0a7e3418474851f17c483d881b0fb218244ac84dd1422248a119c1d104fa080c28a907b046614542908523127224b457f902d122108ce0e8827d0406182411989130a421c444aa423383a214840e8827d04061c3c28a82330b8e0ebc304804f00924c148a88a6e8467074413e82030a2a41ec40b83b90d06157c11989152352052c46e4233809e) (ReplayFast.packedGroup 6 0x2762081c9cf020610a44e4843113a615044ec89d725da31fc4e6410393ae10c44e985470a82276408182c586da272a081c1030027205c38a8012820715044ec8103139e0b144e886830a79040e2a089d90862274c4e7838113964bb44e6810313a21a0c00988051f4e146c830401393ae10c400989d28703275c21889d30702151e40b871500250e062a089d906db10c45a389d282070db481f83810a46040a218c547139a10c40d689ce8863273c21887110a8227644eb850f0ab2148c4e588e9040627522a3cfd7139d15064e781ad0a82274c28783548a83113c4e7453f8e122a4a009c013136514f696a89a48a7714745c3411985920462299cfe324c514ae3de8aa48a5314bc76c452188fa2c5a27ac13f09e90f3618f86cd05de1a541e645078bee2ddc0e8c50703a10f3687a86bd079a211a0dbc5090ffa0a6414b81b68a2306b4213450b84521d844a4823c810302043fe44fb861a43647de87d688c311846c38cbd032e3a4a23cc6c908f113d6828869523dd0f8e28e851b07c504ae2c98595025513b62fe851e82572a2409544e7a24a479c0ba44d59962245a263c7cb0ee248dc93480968983142c31f409f813e1622182c14b060912e633f83e689533f6c883449f835a22921f3c67505260f9a24ccb0f14322f5c5588b56892f0abc057449189221cdc76c4491833606246cb41839b863a4c0c18f4a86070174919406d8daa1b5c32986550b9201b4181447f96923a6223ec35d06a111ee3dd844106e617443924479852a0c2c22092dd06e6110494040198be200621bfc7d306fe38d40bc8ce687d713cc23c83eb0c523d340c08dce88f336d40c08f2288ef2fd471a92711d2511d60c2817b19551186739817f1935117e0a386b90c65116e1858ad888af2834229c719139e11cc4ef4387870e4032037c62100dd113e38482fb835a2a4a162c523035640fc1c082c5257a104c2528e770aa905be077864a811f1f740474029806200cc0b78be51a7a15942558031006605bc69e8be50aca159c0178c2110ba0bec32580290c890bee018803302de34f40178c2117ca25a43d4856503f105be019802f02de316401a8c6f05f6159423186c30df61c6217dc16f005e225416d803102ba30f41938c6d107223ac4b882fb143911360bf8cd6887b308414e8c5884bf08c4368825f04d110e614b92cc885b1764260442b98120fd453744278e1e2292211c3450e1a0d3220dc51d0cc510660a6932518510fce9878dd687db304c615817f188d0f8e1f6862507c62f1c2188515035a1eda1f6cb810c0a31cc1ef80eb16450f8e3888bc687bf0f7c28d851d13ed0f7e502851913fd0ede81d80da848b11044b9411d9c0a04747cc41d1876e0744269824487bb3b9461b8f4c868b1c34145828906720ee42da86c2866b1c2419a432f865e0d12150c40f07b9025e33a82a080df025c03740dd8d3e03721aac70514990ab62e885b2843717a4156401180224632060d11f207e086c1c08011094a0b2430c841b04ba07d434e835500ea46e2020c0c100810f7606a8bbe879b12fc6f343bb96ba33ba1dcc4d109a601221bdc31306360d42157c2af17a5016e153805b06f50ed618c830b15210c56185831506a10eae7a78f710d523de21d0cc9311810e7618f85d687370eb410f88d087230eb46064387875610b402440db8bfe0dbc8d684ab0766144c7d683f120e6036c1d585bf0092134c4794061846e01821c2d0a90fa90e0e311896a8327011c1c58124831f320c696418b83160e0c0c9818f192d0e0e65781991ae10dfe3e9817b030a32b2105d26d0a21002e021820b053a228c1f6872f0e76002c9af4375986a305c0bf8c54851f3a94118828e81d70c4c63840e981d603a427143738a324cf21b6c5230b950d8e82884c30b5507c6969831303e10d761ae836d06c64c34592436386e609d42378ba106ca0d8a1b9c36d06ea2e84598436d8e1209d4970837316aa2cdc0a9836c86e70d741b9836d06eb19cc98f437390d22cc21b6c3cb165a0db41e58b2486db13b45d08b2309f2143c3fd835f1c020c840d68f7303023b521b2c6770ce604c21b1cb2b263e2cda1afd1e720a221ec233435d90d22d0a1acc69b211d0d460958a42866b149c876832921c504ae19a8a3f02561c243888a4b14923f5c520851706a104ae1ac85211482149c5258335147e04ac80a8a3d265229221acc335147e0d647eb851914810d6650f8a4906b23f5c52043598d8a04ac33a8335147e11041ac8a3d09f23c6447487bf14961be45708a2d215a147a1acc12b066a28fc1ac835d149623a427b81ad25e10d7630887d106521fba1acc335147e1104362812b148a0d4452586f915c228b43fb851e86a329142f883ef02550cd619a8a488367185c366869d0a5a0e04008808d10b20d540d98cb6866b0cd4521434b91c2413c28f433586960cd45228fd71482146c26e900914790d2e9858a4a8693143c81e43359486148c52181ad0e22418a0acc70f0a1e3f62095ca471486292419a8a4b099a0f5c5168325170a04ac52291a3202a3f5c51e8a410a3640b2095c70f0256056499c4335905a290a198c52b21710be6032835885cb1a0c2c142d582960a4c3c191a8859708ac3b141ab8702148c16281ab09490b162918010858319d433d914c80230e0400842b785863a340638c50855b)) (q (ReplayFast.packedGroup 6 0x1340abc73324360a2c19f825b10fa02e48038376809b0d04194909504de055c537804d0c3a20a4507415786820ca484a80ef06720cfc47e800902ae09b47f3849682af0f343bc414583b24754047411b9e920e547a340fb8cce492423440f39c4e38ec6928e471c460814154911881df0d04194833f0112124442284c913c101c60d68219068605b40ab8529116e2f1c6038219035a05140b781570a522f1c0b6843502d20cec0d4834307de0d5c45b816b009207fc195833f09ea07ec3d8807101de03cc7a58d571e5a31ac7ba8a251ec2031c1c940f3931a03b2038c1ad028a05bc21a834303520cac27a87b10432055c2948bc702da05a419d83ef06ae22dc03886a500920cfc1c780f3043e0d146b38f5b1236343a079c93d0d7a248407d887101e606f4918815b016e086a079c3d90c420792038c16d035205140b7804900e203cc0d6843502d207a41ab828d082503ce08d81ad02de10d40a281a9067603cc1c8834321961522079c071043206b40b78435051a0cac19d80f3067613d489c866d229103ce167818a80e308640d6816902de10d40a281a900920a340388bc7065603cc0e991ab22e6215c3d881e581da3dda0e9c32b02de06a40a28049035a10d40b4828d067e07a41ab8621082217ac3ed8264823706a40a2816f00920cac19f8021023602e40f2822f24c9046e0d4814502de0124195833f124a06b421a833b004a046c4458219051a062e0ab80ed031501c60388fc90bba074a146c1ad0432055c45b416f874a0ea41d68219035206b419f814509a20a6c389816d02d6055c45b8f7d051a123c0b7841b16ed0a6e26881ad06860a6a10cc219035206b419d8145086a0124381868f14d108661d2832b02d20d0c0b68218891f00342a38509001a123c2a3454d976e24cc5ea454983ea07f403f86910d79151e2978bc707e9105e3948401082d15065ab8bd702620a4c1b28a1907ca3f5c0a58bb288cf1424233815d237914f63499116892312442b445298a12123a285c23701b111d64158d9e806700cc618443192f221ac18888ee842f2acc5118a87156a3f544de40d581aa094c10b808d23750fbe34882070d790f5617983af902e450c83f8fbe847b08f450b89ad13ca00ec4e143859f360e141d7427d84fa1c4a0bfce651b3605fc66843af9a4e023a1a2c34306890e161a08f9b246603549ab837684e70ca41968022847b01341ea85f5047a2f5c09892c916ad08f611e83670a3a09cc88a813084e708f41b3851d0c0e04c40f88b54847b181c2fa823d16aa04c40f8851b0ba61c645d883af04e508f618d813103931b1c114860704e217d42cc8677101a3f2c3b187610eca1f6432b8683039208f412589170c62142c1c243d586a2013453a83d514e50136026860b0e310e1690683850b450e069648130809b0cb4194831f004609c45398a3706a201345584367972e2cac1b38b9913fa0e0453783d58c0a03aa1c0c3810e221c621c0cb9713fa0d9c5cc8b2b1faa295c14385a5171a1824075436d845617e448784f90f1620349838655218d0d9e5958b970e32182c18f8ae913fa27b4558435b8652182a1a5c05d06990d1619f8022866b2cd41498aa681cf039c23a8e0901ce11d40c88cba862b32841b4425b9916023a0e3c25b162a0b6c5908315163a2c7c28d86730cf60cd458d81c7158e2a0c4ed85f90b3244548cf880b06a218243e5831d050e0a3c28f4315862a0cd658b8335038e0f5c563433585b62c8458f86050be22c7433d867304b62c5428d919e84b73f5c58b41c7838e2c7412d83159636184c17dc3450fe5096e0e38b1d162e2c7c66c825b0cc611047eb8b1485f31c3c87841c793b62c5c5418b1f0b32202c40287710f963e9c04b9237038e164c17c921516350be62c982db16421a1c8308cb10a2a409c3318ef325ae2c52178c4cd0e1e06b435d918b26710b6e16d8b170bf60cd216dcb1b089e2c5a14dc435067e0a6a12dc3d7158e096c590827521e61c041a883150b26264416d908b0b4e147a12dc25b19b2198a12dcfd7162a4b5c40c83d7158e133438786c50a1e06b4541855d114a19dc85683f904b6147a0e9c5b903a615aa162cfe506ce01a212fd0150e1e1c443848b5716b22d4c4d38b211fae2cec98f870916b23f5c59d84f912120d2c597420d99624a72059cb5716a602cc56b41998a1e05d20cacbc70a5103ce08d811f05e203cc7e881e72291045e013801f022e240a0b7c63302de0fd45b8416f82de30fa00bc199002d040e30a85fb04bd03a63889338816702cc548408d83560232059c0b30a1e2d12059c2dd052202cc5ac80e9095e1abc3fc8715243d03a607e846d01d20dbc59040e996b219dc9a9877301fa11b41ad8b590be21a0433b890b26a6025c406880b100a161410687a30f961eec3578ac116760ec427c83d501d210848e740e1875a051c02440d9818e4302059cb5913d22874548408981c202cc0c481951c35013e8b981e701a201240f690110112046c430804f05f207ba009c9d7139e004c38889d30be21c244ec82c50e1e0fbc4ea4013939e004c7eb89cc8027040c4e98013139e275c27c80d91391040e17d8103139627644eb82c5265a205c38a85f122b226ca17dc2fb139d0b16081851d1395040e4eb8013139e4bb44e684f9139212ec27b93088027040c0098541058a) (ReplayFast.packedGroup 6 0x3c4c206810b1c4a13240fd80211e1a016c73e804f061e052c433405b808a000c0108f0d021605ec712404f86a2034c05c801f06362b942eb890a8043000c022832d1e3d000e0fd800304ba0082001c10b099207ec06082bf059a1df400191b100c207cc027805a80c307ec8f3806512be22ac030890a80cb010c022804700ca147c46f88e70c12110434440658626390c243814b1121016e0fd800323ce030415f91b1059a1df4153810b00ca016c0778d2302f643ba032c1fb0006479c06082bf23620b343be82a7021613240f9813900b60c4c4af88ab00c3052c691404f81a63f448cd4003a362042c03081fb01820afc71c80d51c5e019424a8e57059a045c08a804f18760ff47298379054e01440298e21046e000c0698c0d1cb61aa431482808007042c06080d500c238bc0fd82bf059a045c08a804f1876388411b8e4300ca0ff43be800300aa03cc120918080c307ec032849507fa103406082bf059a045c08a804f01aa02343be82a700c207bc05b821525d2050c07a834301e503d602880531e5a3d2c7b68c6b1dda3dd441a82370d520a02030c1fb00ca0ff406082bf059a045c08a804f01aa1df40298e77037610e40798f2d1d5a3bb40308c6a81e707ec24a8555086101960fd810b008e39347b080651cee0462032c04703f6030415f82cd1ea23d840858e4d011a1df40798065091602dc7c292e90d823e2435483a081e7011c0fd82bf1ea2300416682c7054e128c9ba8d5f12a246c477840c1821607ec02380c11c9a3d840ab80f310a2009407a8011236503ce02380c11ec2042c726815723ea03cc05b81fb0986357c7a8816f1cee01940088fe91de20a7409d416f808e04647b04157808e07ec89c811982f63af2060c1fb07fa04648c8811f2272414403e807b1fee216c8d880c08233101c1fe81fb23ea413424a8fe9023200947fa91fd236603041a181438c961b0c215413b876a220a09cc045008e147c77a890a8233101c1fe904d1fd207ec24a91f515ca2144060c55503f6130c37f84871131008616481190172008400f83bf03fa03040904119859201dc03a81f5004a0462085c4c913c207ea079c81301e622c418888d881e7204c18b8309121503be1bd88aa80b7001402a8d571e96121c6f7404d81e601345a280f3009a2f24077810b01e601341a08329134e016c55a8a0d05260a1c19f85f907ca4b240a4814b0bf6023c53086cf0541016e079804d156a03cc0268bc3052603cc085804d134e03bc02d82a704de00ec5338719141a1f8c1f28bbd244a05240f98259080a47ca02dc10b01e601341a0833906520cfc137805b0276050c5ea8a1b0bea04e4562414382ae19cc0a18ea11e9e179c0bd815b8eba0f920a1c67302862c2c00985f126a608ac16588051502154c14e8fd3029245b41bb817b098634da0abc9a70931050e33982dd1562271209dc05b06820ce4194828701da3d3c09d8bd7158a0b74588413b81da269c24c813b138a2ac4540413b85ba004c92f8a3a80b70d0419c832916ae2b5c54882dd1e9e02cc143805a827308ac588830b210e3d3c3c5876104720a746ad84c302ba0dda085c33f06520ce421180f3009a03bc1a0810b0272042c87d852f04b60ef4129813b0ed247ca09dc2af15f904e6077834106720ca419f869521f643d479381450a661cb2085cf9b070a1a5449d8a69044643ec3b340f3867e0ca419c813b084604e40778515068203cc0a18b5113c62a2c085911506a20a140ab41438a2a2d0c337864f02b503ce19f8329067204ec211813901de14541a0826f06f60c6414281570c0a05bc4f385350bea03cc28f907b10361f640a1416f8a2a43ec0ad86850d062b24079851e82b717c4302919f0cee2a1a0abcb5113c62a2c568859901e620148c28bb6827704e4077851504de04ec1bd8287167e0dec38c860525b2206c3ec84550c0a279c29a85f5041618b209dc13901de145409d815b102e1c540ab8b4282b7465c8948a6e82af0d94337895713c504ee14383510c1a2d0c38c89df05822a1a09cc0ef027211cc189851506820ce4194833f04de3d3c758813b22521f6440b8fbb02b6055c3028b5b02de05140478f7102921aa418085c9049d05be3118f4f02662ffc13781cb05423c442f78045040a18c4316926d019a0e5c2c981e30eae1c6c46785fd047d055e137851506520d0419f83131d62056c89488170e2a2ffc0ab8655052605bc7dc90e9029217bc150808e82df2af41438a2882b70c4c09d8765045a3f3c0bc824a82af44a440b8fbb0cf622e492182fd0b9e08ac8a88a15050e26ba09cc0ef0a2a04e40ab8a1702620a4c0f888b90c0a29cc1438a6e82af055c09c8a0a82af0cfc1948339084603bc28a834102720134559831325a607c48468605103a24ec2a64139827203bc28a831307aa26f209cc31301de145424983ae82171a1c08589e3151617e433b919f0c1224ec5db410b89f626144e040f38d2a0d3c2ba90f7040d01361a08329009a055c1a0910d009a0d04194833f07090136077804d06820ca484a8339067e09bc14383cb0dee1fec0ad86a504b6072c15787790272047c3b4812100fa00940728bf719c6042c1d5817b01e5056e05780130bea05bc0ad8ad482df1f8c57a415b8d9642cc53f8b0315d619d42ca8603193e49b2026c04d04ea1c62026c3410652)))) (q (q (q (ReplayFast.packedGroup 6 0x7f610e8718833b024405c80ed00ee03520c4c0170312067464641fb8cca1afa021c043110107be8e0827e83d31314452418582fe06140c08c8e83cb18142f881590406145420e842f08664cb401f881b231240020f1c31f23ea247430e869b0d9a3e949a381f308160df41a3832305b20b441f082310a85041618e828e81a71114233402b8466012c082802b08c9024e31180928023034c008410382060042059c6230165076e92080108187030c00841b38c4606ca0d0c6230341069e0d3801083a74b9400841d186aa00420e5d05d002106f6324801083770bec00841a98c4613a20cdc623123d062e31183a6830f188c19b4179a43600420b7c5a5002105ae950801080d701ac00841578c4647220a8c623101104f631183da8277438c0084139900e0042096c6230b7d046630a8010822f184c00841158bf60042086c7070021042638880108203192c00840398a1e157460a84cf0976008c065810103f204b401c812d021104068f3815d020100e6643912500722eaa084c0cb26d903e633a8673145103d65328a5b14a63eac52840e18f421bd2057c11f024201d47e8409f8cd2027a00bc19b002d029e36d83e281170744260406d844a0382029c21f04cd002e094800a806f17cc51c401181ea022c01b8011022e2d4c402814b0f763f4c5e181ad0a1e014c27c83b102a615ec40784e3172a14540c4819d0ae210fc25d8349198e1a849ac405381ea029a008c06d01f2045405788050f760434045803709f20d740a98f19165210fc30e852d073a004402940af811600dc36b84f901f101b6045803700da13e409d80af0c160c1c084930b023102be045814b100a3f4c09c860b060e0c7c82c80ae8273022c01b806d09f204ea036c08b029600dc03688050f763f4c26f880f060e182c8fa8b82822b00dc2fb80db05b5042604580370a32054c21d8805022a0b542e3915880a702bc1a886cd0a3e076c084846f022204e4537868f0e06225c0298db28273022c01b8fab01f10436045851902132cfc9858b2881eb043459f8037021a04245458677054e022c28d83d714de19ec07a89e3233e4454304851f126a4c9c07c410d8f7a022a084c151027a04e4084853d14dd04260a88139027a12ec0d681090746022c28d80af006e447440b871510321f2c8588771205a11bc18c86a50ce6055c14885990d5e48dc6598fb116820e6425a810d0f7243143aa82010549055e0d6850f02ad042609e81ad0116146c05780370272447440c90b1205a143c18c8109098621045378cb302af193454c41518116146c0578139027a447440c90b10632050c537847302a204246598a8a82a304f409c808b035a12ec28780af0632146c29185570692129419983fd0e61050e28788410986148c253413d815e022c28d8037223a40b409dc0db16e104e606d80af0116146c01b911d205a198c61c81c6823300dc54f859913f5045e045803721aa029a07cc0db038d03d607c8036814f036c5bb408b822e029c153808b01ea1144537411797422e7c045cfd7014e0a9c07a8c8514de00dc59a860b0642297411683070ce6022c8468811022d03d607a8331023103d607a8fd7023103d607a81190a0a2d4c053911d102e1c5401b8a8b0b32278a07ac0a7054e15c408c80f50a52052482c8119006e04e4283908d1022456455f4139814e00dc4c28aae82332a9c0538b3502322ebc4c28036823320b45cf40f5972203d49858b9e81eb2e4459a8b91175e029c01b8985154d029e07a8b9115de046459a8baf006e2a9c19a867706262e7c1eb80a714dd046607a92c715dd03d607a8aef02320c7c3058b9e823300dc5538b35066a2df408c8a6f0cfe19dc5d781278626491208cc3d7173d045e01b90e90bee036c5b3411581b62a62085c149036d03d67eb80f481f3036c4f740f5806e2e0c5578b3f17422f0c28e80f186260f5206dc0f11f8612ac10f836f0bfe0ecc28980db201a0fc48aa8619091219ac16b40f187663f0c255821f0a26041c1c34037806e2f02049c713028a211201bc0370e122f545a880f10f7a2eb201bc0370a46127c25d8037806e2c240498bd5063e200c5378abd0d3603e453880f5172619fc1f38b5081272e4c28e8b9301f229c455e8b5101261a14149856d02920c144bf8bac81f32e4c55e80f917aa14743428b510626285482492d281f300dc584831d0c162f0207ad2bf175903be3658441095100de15380ef17aa00dc5e040f3829214a2077c0ef01e33f5c5e040ef97262eb461c8b50806f02bc5c9860b060e00dc5a88bcd1fae2eb428c824503b60c8453840e98902054206ac0f101f20b4c8b382ce81a70a2419f804d0682091c074850f0c8218e4035855701a60574093850d07ee071490a40d3809a0a2419f824701d201ac31c863d086e143c08381990a1a1232060c1871b1102de5628997151d01963428aea80c3131429188a480b7110441f4057889a369202ac2090a15014e96f902f0d790146026834c809f26ac6c24047826604dc76540219296052c47740058c4609f2001c045008e042c0018f131c4a0ff478b8021000a3c34027804503f6014402b8055063a130c8e98d3e809f011400180471e26042c71283fd1e2e0014786832b1cf90016022817b1cfa0014028805300ae01140b4816d02d634fc78d813d18b5008602380450006) (ReplayFast.packedGroup 6 0x111426884d30d9e01fc0e7815d077a0d5c3c9407f8c421b9201ec00d1fae14a40a7814d0d9e010427a8071007a01fc04581c3065a1ac40a78509044601dc1a0815d0a0606c40ab8112811711140208fd7001a1b3c038803d00fe0684294814d09ea1a9419280ed09ae47841ee834109920574045840107d6024c6ac8d450c523552049c2e919da0e7c5dc86291dd5022e0bf846119da030203fd0cb064a014201ec00d0d9e010427a84d109a601c435a82ef067a0c94076807f007a076203fc33d05ea01c40ec8c5f0f3101067eb8071001a09ac8408529239a01fc281809306520c94011808b04a218a464a935505da41a499f823d02ba05841078c431bea0dd42cf804107a5022e006807f1fae01c4294826b0a06024c1929081239a0b9c22286cf02a21a7c0a0867080ff00347eb8529029e0534284844502ba01fc0a881af08d608bc2b08be680ff01c40068fd721021424294814700a209cc0b080c702ba013410491cd088a062403f81c5011606a20e2c2410d9e0fd46438101037a13ac8ad8621038a1cec10886f30ed618a413d4147801a42040a34209801a3f5c29481490a1242040388131028f051c9aa84d9074a05840de4131826242040288307063a02dc1b2935316b62014548875d05fd065e914935115d5063e038800d095e04c405b84cf09960d942f8820b06960174405830700721f2c3378593154619fc32f404384260304018804d02c23e044188417031e065c021838d1981081e4c980ab07f6007c9318c4c837b0fa40de41e3813a14e41bb4045808a24144d088d3048e24fa0e8c251192a0cbc10c41c7840e2bea0decf7d00d5069e54787bd1555069636d81b30a7504ae0958b42828740ec03540fd8d8a110434687eb1e4102360008b59179202342e785cd0c062f447eb8bb501fa2c448278b9b02960dcc84b865881fb00045e4808d1fae2ed43038a770c062f442e68b5920a606945cd408d80022f2407e81a70d42000403585f30a1e12ec2218ac50a4602349998bd106e20f5c5eb86750b2a31ec33e902321121f943ff81ad253903f60008bc9034e050c0008b591792069c7eb8bb517ae143c25d825501fa2b1433a8b1105ba0a5450d876f185906ce7eb8c72834f3f5c0008b9b16b201ac5da83b1034b052c1b980010f8642345ac8ac515be286a000c00106b20692000c06b0002113c0d2859716862e1c5d1844107620dcc18f910d10061efc0e88209156619d40f18293250a2eea0d2cba1089e2e8c2278001034a14645c341a5889e00045c381a5089e2bec38181d1040a2d0a0d2c44f15f601ac22783b116860c2c3468111040a11e40e88ca906e5000634c8f9d261a069496381b317422eec8fa8b43216638c438181d1060e14b42ca800119460dc436f867501f2422c53f41a5974247d45a18321174629940a58e31063e1c0c57d81d103660b743ef8ab880d706945b9806b034a2de42278132834b06940d681a70a7e04ca0d3c06b1536071c149867700d63f5c5b6814b07ca27d20d2c1a500d62dd20d2c1c7034a069c33181bd018605e438c820515b906f633181bd04ea294401d8a96837b1b141018a9703770d9433f8293243e11ec40241a7838e074c54b803b261a29420d2cba116c9045e08b81ba82b306b40ac406b8472069c1eb81c70466069407881c700d628841198fd5136d069611c8fd7034a146c54a41a5838e08e47eb806b034a146c52741a584663f5494389f080d708e41228515035a01ac38781e9083501ae0d38239048a01ac7eb81c70466146c1898b5b16d101ae18e81ad02120464008822d034a0bac03581bc848b071c3de81c7047208cc07882448473071c1898238836f112c3678bc5097e142416281b6847308cc0e3823907aa2a5a11cc2390cc6071c119824b16de410c40b82f3152d092e28a808d034d08e611c85150a2e13245b242398466071c1ea86850dc2205c24989b6834f071c1198239130a069c54b4247a126206485882b4834f071c1198239130a069c122cfd71529069e28d81c70472069c61c8662834f071c11c8233130a11cc09882452126206c3ec8693034e18142f882f0848b08e40e38233130a2a5a11cc1c715ba1ef47eb8ada84672dcc0e38fd70f7a2daa108c21118f908c674992171e8d03367328c571dd6033401790bc845b0044084834c843b0c1c6fc8e9d18a2364c73682ab046e004a10dd0ff179105160a29338843318a40114215887a319a105c36521d1054e59881c702a62c92104c71917462e1c53284b91565081e56e8ae31f462bb2102c5190296110433f829508f204441858f150eea1eb424140dd83e61d4484e829901ba1d3c47a856e84071c643058321047907465d8861d0e321c24292853f0a4e24bc1b3913909e22c32099c1ad0a1e074200bc017026505062848445237a0a6414b814f09d601a401581af21f20502100c95d146a004a0c4c51515ce2f1a02fc05f133e02c20bac1750a8a022200bc189002d07e62b783f28183320c6404017802e030464b418f87da063c3a9817e80c7109403187ab1bd61d349b741a18d6219c2099c1330e61044e08988310c520382023c047106e3a72099c82508b1032e5a28afd1562283200cc6030b2a0062063c0c701963152097c6730cea2a3a094c5dd0341011e0998129008e04bc5f88d931e0e34ca080c1f90201)) (q (ReplayFast.packedGroup 6 0x3c00280e70e061c245d08719268200a41388083137e1d1419e837f0d4e1bb428a800102a603d45588269021e071a002c00d0e061c245d089bf02ca05742369341004e0034384800f0d9a005c37680050ac206fa00bc027001a0cb4381800f10b6005c0189124804f2e849a0800d0e121c0c10180270053165c4de89f913be282c0dd8a00804f0034381802904064d0438489bf067a003c01685f5041620147e98039004e12ac0a9403994462a948908a86805b0034196849b04c646c42b540298db612ac0464027a28a009c6658cbd0d523312013d16d03222b7a006c00f001a182c02881d9011e47d45a7400da682009c190831f064e0c1c00786db001a1b0c011823d00521654313802d2506075c8d8803914b23f0c046403986420c7c183880b00720d441388013013626d201cc8051fa6202c8588321063e0c1c01c801301360ad44dc403984e208ac0b382fc805b147c0da8271045603e4535924b146500a61288769160d009e227801f00520024190831f064e003c366861d1c622e84016836b15f2009c34b8ae1235e0fe487580bd03d631341d192b3192a05841ca92170401009e007831f1c622e84013861d0d9a061c01891fb02be047c0cd8c4d014210543788098806301f403d812c804f009c93b8c98805b00946208c98803f0c9c4f5400f8656003c296800d068605b40b485ab20bd003e1a1832b21d90016297870304061ba430e86ef1e4e000c0fc885f067a05940ae84610d5203842368561159d000e006800b001e000c29c852e8007003c0388003065a005c8e680828007003c0058071001a0cf41968341000a05248e6809102ba310447a801f2102000c05c819d00ee060c06a81d503ea00c424389771e5a41d4756401f800a002c47a80f7001e0244620804b239a0cb4038800d0e1e2f1c0d08bfd17e206045f04003803e02d4005800511ea039403891cd001e0cf40ae871d02c205241a0832d001a42042a584cb099e00c4394804900060b8c0ff80ff214a430c02f8747034616041cd821c803f02d4002800b11ea03dc00780911882012c0ae8165239a0cb419e800d24420a0c04a9080800b003c1968071001a0274016926323ce0a7c00f9081000a152c0ba80d1108602aa018c1b3014e0f7c1b2815b04bd003e0078071006200e482891cd0576022201cc031001e01c419384908063003c038803d014200f4038800f001600340188369174e05240ae8c41007201ec03a84cf03aa140c5e38079026100e6038800f007a00c42c883690122002c620804b09220ca447a815d02ca003401c8559062a0ff4201825d063a429c23586a300ce163201cc00b001a00e2018c03d00e2003c005800d099a13445e38051009a011c1b48ba704e60654603816502ba058447a90a7041e0b0c4938d670d660d4c39d80311f4241947c5403d801e498c22491cd20a201c45f491ed011100e631993550a8d003e0058071001a14bc2988537001e04fc82891cd24c6479c8e084e7004a1334265803d048645cc0f58145065209cc01c8af9008601dc80a82068087012409680a90f6601ac5f98bdf18062fec20f8124807b0aec1759083011d003e005800d0a5e14dc2988071099e132c007803d081e102c021837700ae0ca484182250071010e265803d099e02441818039027a01b48ff8225141202d406880bf1086012c47a82b900d6459c05d8bff03022f8a01ec32f03a231340ec8a2f00da47fc15e80e3014a49d2007c00b001a14bc26785370a6201c40218c4d03d64cfc0ec8c95102a05740b08c43065209cc0678df506ea06f401c80e300620f442b2839100c601ac01e8c0f00e6028c00780850ae61cac1dd875b03c1010e038800b001a14bc29b85310086015c42183fa80af066423181bc808701c4005800d0a5e14dc26784cb099a010c194803904e6102c2988515188205740b0809111ea012c57c871d1836105c02b824104ba0c746678201017a063c25690bd042a23fc1c4859c80af0c94281818710861ecc0358c0317b20f446024043869a078c1a59232808318142cd8b2d00b62b5201ec375004608dc02b8a34801701047eb86cf00e200342228529029a00f435b845f20620144026800b008601fc1924043808214240068fd70a5205740a7804280170104284800d1fae14a40ae814f0016010e2238080801701042228509001a3f5c294803d08be01c435b815d08d61b3c028814d206231740c48325264a098400585611851002e038816102ba01342578d67023a31e47e682b71df2002c7ad403d801a3f5c294814d0d9e010422284d1007a077c02186b505de00fc33884d7256e02d403f4043808200f40ef800d1fae14a40a7814d0d9e13d426884d30a121114352807101160d340d084c90c42057404f8357008602d41dc86eb0381010e38e849b04c6118407080c1083246c40f38ced030a010c6c0408b808200f40ef800d1fae14a40a7814d0d9e13d422286a500e20c7404583bd01d20ffc20086e50342057404991b1267e37d46768e02812714242169037035d022e01e831d0082077c0068fd70a52053422284d109a61b3c038808b04ba3bf404981a123c2089c1dc90831a9d024e020803d03be1b3c27a8fd70a12003422281890a5201c41fa8c87182a05740b0840b06c2309c080408b807a0c7402081df001a3f5c294814d0a12) (ReplayFast.packedGroup 6 0x1c6433d80050ce6007c0068a550c8d007e002801d0bf21c64339800f21d220147d3880b0f9619ec010801f009a0412010c005003a17e438c867321d220147e992d30a55007e2d68b30803b1c6433d80050ce626f44ef8293024d003e002801d001d005e14882dd0d021dc4858809705460acc0e682b0801f003c38c80010ce6032a007c0011666000438c867b0ce6003c149801e801f00040078719159a005c03585ff098e4b2c22b4017959a233440587cb098e48dc6588114801f00045998c33001e045438c8673002e008456684c71016255c2294021800219ec339801f8dfe491200bc00116661c64339800117122bf43468b450dfe11e422d8ba50eea3eec0799058801f00040078ab51712000457e82910e320b744bc90810be219cc5a28155243e12c4259880b100a01343b88fd308ae008c1518adf04ee09e49b2400f8be21c643028b5b22a2005c28a85170992003a00ec0050002007455a8a0d022e2d1400f916d211a058a00fc0010dfd0076000801d022e181400f86770dfe12da00fc9bd23062a1a00ec0130002045c57e8605159a1bfc6384017964a0c34571400f94022bb48c18b30800b00040078b4317921814559800503e2282a005c00b01a5003e0008ab31792003c5d1801703b61c645a1867b0526007453280010436052c2b6401d8002005c5a1800f17462f240b58bbb0c12076c38c867b0b35003e0078017822e00040fe400f80022acc5e481db0e322d0c33d8293001a29941de8001179247cc0028936801b1b3c08a8011063a040c00685eb045e47cc9a58068801b000408c84450d9e17b40e583c103da037c0348528800b000428a84c9043500060008133000a030c38c4005800204cc5d0800d002e00145528b3108b61dd47dd90911401001600b8001021a00440068205000a157c0b7851e800b005c0008133001a08145438291001e19cc086801101fa001200bc00f0ce600040bc800d0cfe04cc5d08acd15da29e40a582930882146427285d50ba203ba007c00102662e845d1800d02f22d0c1028afa801b00040e9800d000204cc54e400da68200040998b252682003433a8001026605e45718ab113f10036000813326822e1a004c661220d001609c806a8003113c9a08009002e0084000800f0d9a0034002801d013a24740008009002e008442d800d000a1b34057811f0242130c875887b0c3e01ec012913b01f604a40c540178e061a3c53188028003002400680050d9a005c000801d812205940ae85ab158249d2000c027001200340078021000200a40188271003e1484289801d2641007e01080010052003c00680090062009c00f8ba1005e2e8c0a5802c805f17d4010871904160d94405880515621f2c7e9802e806338b4795817b1d1500be1158ba1001218a4138865f0cb619fc33e82fd220e2dec5768a5b01ba2e72014cba10e324d040144021863e0c841398021137a277c505803b1351008638c827101f229941a88ab114610006016800117420082000c027005a00f438c800d001e000409a817b005e1aa4021801d0e52068c3a390c323ae00c41ca838b0f6a43447af849d23cd00c609a872903461d24857874b201612d42378031041e253c06691770aca31a2018c12323ce3512017c02d000205ec09a8027007a00240068f4702363c8c5d0936f009e1d1c90b90a9003a09dc7ff8c62800300c4016803d001e0144374800d000a1b3401c801d005e00cc0008035043e12242b1878c806b3114741860f182226f44ef8a0b00764d22019c02700120034002800f00a900be01a802f03ee00cc6248c5d08b90006007800d004e00b401e804b026e00743948001008e012458c404b8c1e46c460e4049a0de2bdc39d846f22e2479c6944001826e00c4013802d001e00341078001008e0074394404791ca41bc250873b08de479c8b890d08003083c38c86a7026e145400680051742033c8508af70f4e11bc014840b04e210941e2847d000203d40a58ab11f4a2bb2018c027005a00f438c8009001a0014007804700aa00c4279847f200a2cf409b86a91742033c7578021009e0634250906f1b2a11bc39d91e722e234d2018c00f001a00140048027008e0154016803d00a21ba43668031081200748f98049031a0084027804b08ee4d048f7405588163aea027c947029623aa025c1370e52012c58c81ef23de3074629404b826e1ca410784a108de47bc611872921421cac04380d923ee013c2b283ce80933a9c7428e93188e02c41078137005e021c0648ea30aca39944cd883d00a9011e013802d007a003c02886e90e32002400680050d9a04d40bb817b008e010c018801d0e52068c3a490af00924d048f7840b163230ac6e9802f0325012623b811b23de11bc25a40478b3e16842ca86a9047e25941184043804e00344638f691a263d347978395041e474c6ac934123cd00f600786cd067a0c9c3bb837680730034002840b255900b628a800d000a10248f987190d9a18749a0815f005201ac000815300b20d94115878f0aa62a9200ec00d000a00741fd4027801a00142009341001200b448e8026805b003400280d7001e0cb418f83210a0602bc1b44027801e1df4333802702ca212a013c09d23ce047c89d8382803f23e476140178e06007c401400d86b60132002c00d065a003c366800501061bb40af800d065a))) (q (q (ReplayFast.packedGroup 6 0x6600380050e1e06b428a81e9014d005e00280070e1e06b40308001000a2aac00783130c0a2dfc9a888171f764b4c501400f9fae006400781ad000e1c3c00081e51645003e0228001800e0004006c3d70009000600b85350a36136c30280070d4a00140d6870f0a1e0064001800d032e109c99c881b1032003c20e8433085e1f643d7806b007e17cc36180410b2600042cd862f165a240456a89e704f209dc220811106be12141d190a2803333640034017802e006400180050a22001a00cc017000e0bdc00240178a36137403584db001e148c002400f808606b40074013876e001a007c0070006010c38784292671003634380648013008c138803c800f00240038019002e00dc00280130cf618142f886c5035a32742c392d90626145428d800f1fae239c4ee8a851596029c82986211962166428f880d1016006c3ec87cb09ee4a72003c019002e002430280370be2001400e80eb26a6203440287d91f4e32745a3800d15a60d9c1838fd7000e16b459b401d801200dc4f28313001a205c17989c280330d9401b4017806e0d9401b800900320c6c00b4019801200641898350803300dc00bc00d0027178c40b400f9fae238a006c0090c0a001464e91972052161c5a3851b06ce3f5c57881ab04410026004805f000a01b401b836526a6202c4028fd30026003400b8067001d005e848822b220e3f5c0144013804a01548488022801f005c009400d80e6002601b85f1001a002402383810091002601b8673001a00149a9880d100a1f647d380db00d63f5c007931f0012015c1a884d5009500261d884f926a620147e9880d0296448415680090042173c97e400f801a00dc2f8803300ea4b2401a400d806e001403686730482036c0359353101a202c40290890f963f4c027802d00b20034011801d001e19f42ca80190fc64a3c32f8421083e04dc16f876c803b3f5c81f801f263e0072016c06b0ce64d4c4069089100a3f4c027880b0f96014c016834f0b5201a411580091fae19cc18e903f0006143c017867f020a493402e810720a900260a58009125501a67eb903f006a4c7c025405380d619cc9a9880d211220147e9804f10161f2c18e82a7035a157c33e86030b2a00643f1928f0cbe10741378277095e4ce4131850f07f6097c21092fd078e0f24627914520d9013e0eb81f32522003c016c0270a3e2b7c0a58fd7005900de0028037202a023201bc03716aa013c3de8bb0809f3f5c0024037809e00dc00287bd1fae280a027c9e7006f00142fa80370a6a0c4c18d812b00a64b6440d88190fb2093c98187cb009d014e28d8044809f09e41378005006e0c6c29a8313025604bc33d86ab095e2a3c47b82e105be2414480831909de0c1c0d6841d072a03142aa875f0a2a4b6440d88192112128402793470a3d013e30286c7252211c40dc81dc806f0014034804f0b0e20643e590b110361f642fa867b00ee18140d6807100f219d40f88901120a2cb41a88ad915aa04ac18e87e1260623dc0be929d04de083c13c839505c204948508eaf17de3aac5f687c709fa13fc01b823500a6399203cc0051fae069a038c00500d2161c7eb81a7000a17d433d80770c0a19d40f8852310321f2c40d87d9035a0832034c51b1fae2ce49288aaa809f161c40c87cb10361f643b287610bea181400281ad047609c48ca89170fd218c4936824d015a075c20e804f0a2a0d240d2404f8b26090433d804f09da05cc2fe8ab8809f16842c9867b00ee181400281ad009e01a488f91d900e20d8c33a81f110be11d456a819f1659005e33a801680ef143c002407594be00c41bd8586808b3f5c59c400180020112039c001016501c600080b680db00042a04069800231da033c0010bcd018e000898680bf00043ae405b8002254a02cc001109d015e00089e880ab0004540405180022c12027c001064901360008a6c809700045974049800229d2023c00116ad010e000852e807b0004515403980022b5a01ac001167500ce0008aac80630004530402f80022e02016c001175100a60008af2804f000455d402580022a42011c0011389008600089b0803f0004502401d800227fa007c00114250036000885280172e440054005800a003c00681db05de1a542f8801d003e19dc87488051f4e0084367802313be009418e8439244e403c12b851f20f614545a38171164900960ed86a506a20dec0e44023800a003c00681db0be2007c33b801d21d220147e9850100464b4c4d44023801a001400781db003e0074302922700460b945034023801e003400f800503b617c433b801d21d220147e992d280430014007800d03b617c400f8677003a43a44028fa700422cc44ef851b222a41ec2708350804300743de801d000a003c00681db0be2007c33b90e9100a3f4c9698a00803f003c006801f154a06dc007800d03b6007c0058aa4803f2a1c3de801d80022ad40008005001e00345a281db243e203400f8ba50be21a54177801d14ce0c749138439177a0f0c506855f0c0612f4035401d8002003c0068b45003a001200fc001156a0004007800d03b600145a28a0d045617c40858552803b00ec0ed400d8002003455a8b450526001438c8673141a166411583e5100a05247e9910712fe2e92006c001000a1c64339867b003a17e487488051f4e3f4c006821725a64b541a8400d801e) (ReplayFast.packedGroup 3 0x2c2f88007207601ac27c90db101a201448787bb0cba3c6428a815900090026003800b001213e400a40098002002c0018007002e194433b800900aa00f4011805b0c0e09241b68143001d005e00085f10006017c00386d9101a20147e98019002e003c34885a705f2001200cc02100c64c1a00bc6030abe002c2f880070456243c00ac3b700d5002e0018001001600c401a803b0065000e003800319b20012001c005035a001c287870f0006155c99c842f0c420fdc219803f169640040fd80fb0ac217b4037822f0055003e2f880010a3e0134013801500a100060028fd7000a003c0008605002e03ac00c80f11375)) (q (ReplayFast.packedGroup 1 0x408480048003000c00080130119000e001800d000d000e00080030012015c01c802506a219dc005851f001e203490f400f8eca3242005c2290c0e) (ReplayFast.packedGroup 0 0x400880050002000c08a813a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26995 : (runProg 6 (evenMask 217) (s26995,get4 s26995 0) p26995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h94 h96 h103 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R (R Z5165 u48 48) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2012 103),Z6644,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2806,(R Z7289 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z174 68),(R Z4254 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R Z5326 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2210,Z6886,Z2210,Z2210⟩,⟨(R u57 Z3003 57),(R Z7422 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4413 u93 93) u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1471 u30 30),Z5500,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2375 106),(R Z7026 u64 64),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3296,(R Z7577 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u15 Z711 15),Z4696,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z1808 103),Z5795,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,Z7188,Z2647,Z2647⟩,⟨Z3586,(R Z7816 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3914,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z5196 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2046,(R Z6747 u64 64),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7317,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4302 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1310 u30 30),(R Z5387 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2235,Z6913,Z2235,Z2235⟩,⟨(R u121 Z3041 121),(R Z7443 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4502,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 Z1588 96),(R Z5531 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2429 103),Z7062,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3355,(R Z7632 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4731 u126 126),Z758,Z758⟩,⟨(R u68 Z1854 68),(R Z5820 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,Z7212,Z2684,Z2684⟩,⟨Z3644,(R Z7852 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z5227 u93 93),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,Z7365,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),Z4349,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1377,(R (R Z5415 u90 90) u126 126),Z1377,Z1377⟩,⟨(R u106 Z2272 106),Z6939,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3102 u122 122),(R Z7473 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4616 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R (R Z5569 u48 48) u93 93),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2490,(R Z7106 u64 64),Z2490,Z2490⟩,⟨Z3422,(R Z7684 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5084 u86 86) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R (R Z5848 u48 48) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z7237 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4218,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1175,Z5291,Z1175,Z1175⟩,⟨(R u106 Z2175 106),(R Z6828 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2928 57),Z7399,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4388 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1410,Z5451,Z1410,Z1410⟩,⟨Z2319,Z6979,Z2319,Z2319⟩,⟨(R Z3234 u64 64),Z7503,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4648,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z5678 u126 126),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R u114 Z2598 114),(R Z7157 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3531,Z7779,Z3531,Z3531⟩⟩,⟨⟨Z941,(R (R Z5110 u86 86) u93 93),Z941,Z941⟩,⟨Z1962,Z6224,Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z7265,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5175 u48 48) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2018 103),(R Z6709 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z7295,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4268 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z5335 u90 90) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2217,(R Z6900 u64 64),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z7428,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4417 u93 93),Z493,Z493⟩,⟨Z1564,(R Z5504 u126 126),Z1564,Z1564⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7033 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u96 Z3300 96),(R Z7587 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4704 u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1825 4),(R Z5801 u48 48),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2660 u113 113),Z7193,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3593,Z7830,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4122 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z5206 u90 90) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2058 103),Z6753,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2878,Z7334,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z269 78),(R Z4310 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1346,(R Z5394 u90 90),Z1346,Z1346⟩,⟨Z2239,Z6917,Z2239,Z2239⟩,⟨Z3072,Z7456,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),Z4512,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5555 u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u103 Z2438 103),Z7070,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3373,(R Z7642 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5066 u48 48) u86 86),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1862 68),Z5831,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 Z2695 114),Z7216,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4176 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R (R Z5233 u93 93) u126 126),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6785,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2909,(R Z7376 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z347 4),Z4356,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1384,(R Z5422 u93 93),Z1384,Z1384⟩,⟨Z2278,Z6943,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7478 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,(R Z4622 u48 48),Z599,Z599⟩,⟨(R u96 Z1651 96),(R Z5578 u93 93),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2496,Z7112,Z2496,Z2496⟩,⟨Z3471,Z7700,Z3471,Z3471⟩⟩,⟨⟨Z875,(R Z5090 u86 86),Z875,Z875⟩,⟨Z1928,(R (R Z5852 u48 48) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2725 53),Z7243,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4226 u48 48),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,Z5304,Z1179,Z1179⟩,⟨(R (R u106 Z2186 106) u122 122),Z6848,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z2938 121),Z7404,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4392 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1420 u32 32),Z5478,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2334,Z6986,Z2334,Z2334⟩,⟨Z3243,Z7520,Z3243,Z3243⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4657 u48 48),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u106 Z1749 106),Z5684,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7172 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3547,Z7785,Z3547,Z3547⟩⟩,⟨⟨Z950,(R (R Z5114 u86 86) u93 93),Z950,Z950⟩,⟨Z1970,Z6284,Z1970,Z1970⟩,⟨(R u117 Z2750 117),(R Z7271 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5185 u86 86) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2024 103),Z6719,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2834 117),Z7301,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4283 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R (R Z5339 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z6904,Z2222,Z2222⟩,⟨(R u121 Z3027 121),(R Z7433 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4480,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1568,(R Z5508 u126 126),Z1568,Z1568⟩,⟨(R u78 Z2389 78),Z7038,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u96 Z3310 96),(R Z7604 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u15 Z719 15),Z4718,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1833 4),Z5811,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2665 u113 113),Z7198,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3613,(R Z7839 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4143 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5215 u48 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2064 103),Z6760,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2883 u64 64),Z7341,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4315 u93 93),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1363,(R (R Z5400 u48 48) u90 90),Z1363,Z1363⟩,⟨Z2250,Z6924,Z2250,Z2250⟩,⟨Z3084,(R Z7460 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z561 4),(R Z4596 u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1638 96),(R (R Z5559 u48 48) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,Z7076,Z2481,Z2481⟩,⟨Z3382,(R Z7659 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z804 96),(R Z5072 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1879 53),(R Z5835 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2700,Z7225,Z2700,Z2700⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4186 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1158,(R Z5251 u48 48),Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z6790,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z7383,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4362 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1389,(R Z5427 u93 93),Z1389,Z1389⟩,⟨(R u106 Z2282 106),Z6950,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z7483,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4630,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5582 u93 93) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z7126,Z2500,Z2500⟩,⟨Z3491,Z7715,Z3491,Z3491⟩⟩,⟨⟨(R Z890 u50 50),(R Z5097 u86 86),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1939,(R Z5868 u126 126),Z1939,Z1939⟩,⟨(R u53 Z2731 53),(R Z7247 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4239,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,(R Z5308 u126 126),Z1186,Z1186⟩,⟨Z2191,(R Z6868 u64 64),Z2191,Z2191⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7410 u64 64),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4396 u48 48) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1429,Z5485,Z1429,Z1429⟩,⟨Z2345,Z7001,Z2345,Z2345⟩,⟨Z3256,Z7549,Z3256,Z3256⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4665 u48 48) u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1765,(R Z5689 u48 48),Z1765,Z1765⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7179,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3566,(R Z7790 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z958,(R Z5135 u86 86),Z958,Z958⟩,⟨Z1975,Z6340,Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R Z7277 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z5191 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2028 103),Z6733,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7305,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4287 u48 48) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),(R Z5359 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6909,Z2228,Z2228⟩,⟨(R u121 Z3037 121),Z7438,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4488 u48 48),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1572 15),(R Z5527 u93 93),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2414 15),Z7050,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,(R Z7622 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z723 15),(R Z4724 u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,Z7204,Z2673,Z2673⟩,⟨Z3637,(R Z7847 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4161 u48 48) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5220 u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2073,Z6770,Z2073,Z2073⟩,⟨Z2895,Z7350,Z2895,Z2895⟩⟩,⟨⟨(R Z328 u79 79),Z4338,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1372,(R (R Z5410 u90 90) u126 126),Z1372,Z1372⟩,⟨(R (R Z2268 u42 42) u48 48),Z6933,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3098,Z7468,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),Z4608,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5564 u93 93) u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2486,Z7084,Z2486,Z2486⟩,⟨Z3415,(R Z7672 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5079 u86 86) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1907 117),(R Z5844 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2707 114),Z7230,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4194,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1167,(R Z5283 u126 126),Z1167,Z1167⟩,⟨(R u106 Z2166 106),(R Z6805 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2921 57),(R Z7394 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4367,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2293,Z6960,Z2293,Z2293⟩,⟨(R Z3183 u30 30),(R Z7487 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z682 78),Z4640,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1706 u113 113),(R (R Z5586 u93 93) u126 126),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2504,Z7143,Z2504,Z2504⟩,⟨Z3500,(R Z7729 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z924,(R Z5101 u86 86),Z924,Z924⟩,⟨Z1951,(R Z6028 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z7261,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4248 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1198,(R (R Z5320 u48 48) u90 90),Z1198,Z1198⟩,⟨Z2198,(R Z6882 u64 64),Z2198,Z2198⟩,⟨Z2999,Z7415,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R Z4407 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1444 u90 90),(R Z5491 u48 48),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2356,Z7007,Z2356,Z2356⟩,⟨Z3260,(R Z7565 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u15 Z707 15),(R Z4671 u48 48),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1796 103),(R Z5707 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2635,Z7184,Z2635,Z2635⟩,⟨Z3577,(R Z7796 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z967,(R (R Z5158 u48 48) u86 86),Z967,Z967⟩,⟨(R u103 Z2008 103),(R Z6492 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2762 53),Z7285,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z5170 u86 86) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2013 103),(R Z6672 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2807 53),Z7290,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z175,(R Z4255 u90 90),Z175,Z175⟩,⟨(R u96 Z1213 96),(R (R Z5328 u90 90) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2212,Z6892,Z2212,Z2212⟩,⟨(R u57 Z3010 57),Z7423,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4414 u93 93) u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1472 u30 30),(R Z5501 u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2376,Z7029,Z2376,Z2376⟩,⟨(R u96 Z3297 96),Z7581,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u15 Z712 15),Z4700,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1815,(R Z5798 u48 48),Z1815,Z1815⟩,⟨Z2649,Z7189,Z2649,Z2649⟩,⟨Z3587,(R Z7822 u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3938,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5201 u48 48) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6749,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨Z2859,(R Z7319 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z254 u14 14),(R Z4303 u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1311 u30 30),(R Z5389 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2236,Z6914,Z2236,Z2236⟩,⟨Z3050,Z7453,Z3050,Z3050⟩⟩,⟨⟨Z546,Z4504,Z546,Z546⟩,⟨Z1597,(R Z5551 u93 93),Z1597,Z1597⟩,⟨(R u103 Z2432 103),Z7065,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4732 u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u68 Z1857 68),(R (R Z5821 u48 48) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2690 u50 50),Z7213,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4171 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R Z5228 u48 48) u93 93),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6781,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2906,Z7367,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z341 4),Z4353,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1378,(R Z5416 u90 90),Z1378,Z1378⟩,⟨Z2273,Z6940,Z2273,Z2273⟩,⟨(R Z3104 u122 122),Z7474,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u68 Z589 68),Z4618,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R (R (R Z5570 u48 48) u93 93) u126 126),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2491,Z7107,Z2491,Z2491⟩,⟨Z3424,(R Z7686 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5085 u86 86) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),(R Z5849 u48 48),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z7239,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4220,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R Z5295 u48 48),Z1176,Z1176⟩,⟨(R u106 Z2177 106),Z6830,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2929 57),Z7400,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R Z4389 u93 93),Z384,Z384⟩,⟨(R Z1415 u32 32),(R Z5474 u48 48),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2320,Z6980,Z2320,Z2320⟩,⟨(R Z3235 u64 64),(R Z7511 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4653 u48 48),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5679,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u114 Z2599 114),(R Z7162 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3534,(R Z7781 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z942,(R (R Z5111 u86 86) u93 93),Z942,Z942⟩,⟨Z1963,(R Z6232 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z7266,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5176 u48 48) u86 86) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2021 103),(R Z6712 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2819 53),Z7296,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4278 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R Z5336 u90 90) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,Z6901,Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z7429,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4419 u93 93),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1565 15),Z5505,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u78 Z2383 78),(R Z7035 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3307,Z7599,Z3307,Z3307⟩⟩,⟨⟨(R u15 Z716 15),Z4708,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1827 4),Z5807,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2661 u113 113),Z7194,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3594,(R Z7831 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5207 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2059 103),Z6755,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2880 u64 64),Z7337,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4311 u90 90),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1347,(R (R Z5395 u90 90) u126 126),Z1347,Z1347⟩,⟨Z2240,Z6920,Z2240,Z2240⟩,⟨(R Z3073 u64 64),Z7457,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4590,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5556 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u103 Z2441 103),Z7071,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3375,Z7655,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z799 78),(R Z5068 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1863 68),Z5832,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2696 114),Z7220,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4179 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z5234 u93 93),Z1153,Z1153⟩,⟨(R u121 Z2121 121),Z6786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2910,Z7377,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z351 4),Z4357,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨(R u106 Z2279 106),Z6944,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7480,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4623 u48 48),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1652 96),(R (R Z5579 u93 93) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2497,Z7116,Z2497,Z2497⟩,⟨Z3472,Z7702,Z3472,Z3472⟩⟩,⟨⟨Z885,(R Z5093 u86 86),Z885,Z885⟩,⟨Z1929,Z5863,Z1929,Z1929⟩,⟨(R u53 Z2726 53),Z7244,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4227 u48 48),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R Z5305 u126 126),Z1180,Z1180⟩,⟨(R (R u106 Z2187 106) u122 122),Z6853,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z2940 121),Z7405,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4393 u48 48) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1425 96),(R Z5479 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2336,Z6989,Z2336,Z2336⟩,⟨Z3244,Z7533,Z3244,Z3244⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4658 u48 48),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u114 Z1750 114),(R Z5685 u126 126),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7173,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3548,(R Z7786 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z952,(R Z5129 u86 86),Z952,Z952⟩,⟨Z1971,(R Z6292 u64 64),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z7272,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z5186 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2025 103),Z6722,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7302,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4284 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5354 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z6905,Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z7435,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z517,Z4482,Z517,Z517⟩,⟨(R u15 Z1569 15),(R Z5523 u93 93),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7042,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3311 u126 126),Z7615,(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u15 Z720 15),Z4719,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1834 4),(R Z5812 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z7199,Z2666,Z2666⟩,⟨Z3620,(R Z7841 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4144 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5217,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2065 103),Z6761,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2884 u64 64),(R Z7342 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u103 Z311 103),Z4322,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1364,(R (R (R Z5401 u48 48) u90 90) u126 126),Z1364,Z1364⟩,⟨Z2252,Z6927,Z2252,Z2252⟩,⟨Z3086,Z7462,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z563 4),Z4602,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1639 96),(R Z5561 u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2483,Z7079,Z2483,Z2483⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩,⟨⟨Z811,(R (R Z5073 u86 86) u90 90),Z811,Z811⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5836,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2701,(R Z7226 u64 64),Z2701,Z2701⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4187 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1161,(R Z5278 u48 48),Z1161,Z1161⟩,⟨(R u121 Z2128 121),Z6791,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z7385,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4363 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1390,(R Z5428 u93 93),Z1390,Z1390⟩,⟨(R u106 Z2284 106),Z6953,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7484,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4634,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R Z5583 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,(R Z7127 u64 64),Z2501,Z2501⟩,⟨Z3493,(R Z7717 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u114 Z894 114),(R Z5098 u86 86),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1942,Z5870,Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z7258,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4240,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1189,(R Z5310 u126 126),Z1189,Z1189⟩,⟨Z2193,(R Z6873 u64 64),Z2193,Z2193⟩,⟨(R u57 Z2947 57),Z7411,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4401 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1430,Z5487,Z1430,Z1430⟩,⟨Z2346,Z7003,Z2346,Z2346⟩,⟨Z3257,(R Z7551 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4666 u48 48) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1773,(R (R Z5691 u48 48) u126 126),Z1773,Z1773⟩,⟨Z2613,Z7180,Z2613,Z2613⟩,⟨Z3570,(R Z7793 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z961,(R (R Z5136 u86 86) u126 126),Z961,Z961⟩,⟨Z1976,(R Z6348 u64 64),Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z7280,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5192 u86 86) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2029 103),Z6734,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2845 117),(R Z7306 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z225,(R (R Z4288 u48 48) u90 90),Z225,Z225⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5362 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2230,Z6910,Z2230,Z2230⟩,⟨(R u121 Z3038 121),Z7439,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4493,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1573 15),(R Z5528 u93 93),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2417 15),Z7051,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z724 15),Z4726,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1848 68),(R Z5816 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,Z7206,Z2674,Z2674⟩,⟨Z3639,(R Z7848 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4162 u48 48) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,Z5221,Z1099,Z1099⟩,⟨Z2076,Z6776,Z2076,Z2076⟩,⟨Z2897,(R Z7352 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨Z1373,(R Z5411 u90 90),Z1373,Z1373⟩,⟨(R u106 Z2269 106),Z6934,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3099 u122 122),Z7469,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u68 Z577 68),Z4610,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5565 u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2487,Z7093,Z2487,Z2487⟩,⟨Z3417,Z7676,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5080 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5845 u48 48) u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2709,Z7232,Z2709,Z2709⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4195,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R Z5285 u48 48),Z1169,Z1169⟩,⟨(R u106 Z2167 106),Z6815,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2922 57),Z7395,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4368,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z5446,Z1394,Z1394⟩,⟨Z2295,(R Z6970 u64 64),Z2295,Z2295⟩,⟨Z3211,(R Z7488 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z683 78),(R Z4642 u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5672,Z1712,Z1712⟩,⟨Z2505,(R Z7144 u64 64),Z2505,Z2505⟩,⟨Z3501,(R Z7731 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z935,(R (R Z5103 u86 86) u93 93),Z935,Z935⟩,⟨Z1954,(R Z6097 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2739 117),Z7262,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4250,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5323 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2204,(R Z6883 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3000 57),Z7417,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,(R Z4408 u93 93),Z436,Z436⟩,⟨Z1459,(R (R Z5492 u48 48) u126 126),Z1459,Z1459⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7008 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3261,(R Z7566 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u15 Z708 15),(R Z4672 u48 48),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z1802 103),(R Z5789 u48 48),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2639,Z7185,Z2639,Z2639⟩,⟨Z3582,(R Z7802 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z968,(R Z5161 u86 86),Z968,Z968⟩,⟨(R u103 Z2009 103),(R Z6532 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7286 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5171 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2014 103),(R Z6700 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),(R Z7291 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4256 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R (R Z5332 u90 90) u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2215,Z6895,Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z7425,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4415 u93 93) u126 126),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1473,Z5502,Z1473,Z1473⟩,⟨(R u78 Z2378 78),(R Z7030 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3298,Z7582,Z3298,Z3298⟩⟩,⟨⟨(R u15 Z713 15),(R Z4701 u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1818,(R Z5799 u48 48),Z1818,Z1818⟩,⟨Z2658,Z7190,Z2658,Z2658⟩,⟨Z3589,Z7824,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3947 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5204 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6750,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z2869,Z7329,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4306 u90 90) u126 126),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1312,(R (R Z5390 u48 48) u90 90),Z1312,Z1312⟩,⟨Z2237,Z6915,Z2237,Z2237⟩,⟨Z3052,Z7454,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R Z4506 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5552 u48 48) u93 93),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2433,(R Z7067 u64 64),Z2433,Z2433⟩,⟨Z3359,Z7637,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5058 u86 86),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1859 68),(R Z5822 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2693 114),(R Z7214 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4174 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R Z5231 u93 93),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6782,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2907,Z7368,Z2907,Z2907⟩⟩,⟨⟨(R u4 Z345 4),Z4354,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1379,(R (R Z5417 u90 90) u126 126),Z1379,Z1379⟩,⟨Z2274,Z6941,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7476,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4620,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R (R Z5571 u48 48) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2492,Z7109,Z2492,Z2492⟩,⟨Z3467,(R Z7687 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5087 u86 86) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5850 u48 48) u126 126),Z1924,Z1924⟩,⟨(R u53 Z2723 53),Z7240,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4222,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z5296 u48 48) u126 126),Z1177,Z1177⟩,⟨(R (R u106 Z2183 106) u122 122),Z6833,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2935 121),Z7402,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,(R Z4390 u93 93),Z387,Z387⟩,⟨Z1418,Z5476,Z1418,Z1418⟩,⟨Z2321,(R Z6981 u64 64),Z2321,Z2321⟩,⟨Z3237,Z7513,Z3237,Z3237⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4655 u48 48),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u106 Z1743 106),(R Z5680 u48 48),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u114 Z2602 114),(R Z7169 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3540,Z7782,Z3540,Z3540⟩⟩,⟨⟨Z944,(R (R Z5112 u86 86) u93 93),Z944,Z944⟩,⟨Z1966,Z6236,Z1966,Z1966⟩,⟨(R u117 Z2745 117),Z7268,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z5177 u48 48) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2022 103),Z6715,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2821 53),Z7298,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4280 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),(R (R Z5337 u90 90) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2220,Z6902,Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z7431,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4420 u93 93),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1566,(R Z5506 u126 126),Z1566,Z1566⟩,⟨(R u106 Z2385 106),(R Z7036 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u96 Z3308 96),Z7602,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4714 u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1828 4),Z5808,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2662 u113 113),Z7196,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3595,(R Z7832 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4134 u86 86) u93 93),Z35,Z35⟩,⟨(R u53 Z1038 53),(R Z5208 u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2060 103),Z6757,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2881 u64 64),Z7338,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z281,(R Z4312 u90 90),Z281,Z281⟩,⟨Z1349,(R Z5396 u90 90),Z1349,Z1349⟩,⟨Z2241,Z6921,Z2241,Z2241⟩,⟨(R Z3074 u64 64),Z7458,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4592,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R (R Z5557 u93 93) u126 126),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨(R u103 Z2444 103),Z7073,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3376,Z7657,Z3376,Z3376⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5070 u86 86),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1864 68),(R Z5833 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,Z7221,Z2697,Z2697⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4182 u86 86) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1154,Z5249,Z1154,Z1154⟩,⟨(R u121 Z2123 121),Z6787,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2911,Z7380,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z352 4),Z4359,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1387,(R (R Z5424 u48 48) u93 93),Z1387,Z1387⟩,⟨(R u106 Z2280 106),(R Z6945 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7481,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4624 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1657 96),(R Z5580 u93 93),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2498,(R Z7117 u64 64),Z2498,Z2498⟩,⟨Z3475,Z7703,Z3475,Z3475⟩⟩,⟨⟨(R Z887 u50 50),(R Z5094 u86 86),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1935,(R Z5864 u126 126),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z7245,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4228 u48 48),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5306,Z1181,Z1181⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6855 u64 64),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z2941 121),Z7408,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4394 u48 48) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1426 96),(R Z5481 u48 48),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2342,Z6990,Z2342,Z2342⟩,⟨Z3245,Z7536,Z3245,Z3245⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4659 u48 48),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5686,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7176,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3550,Z7788,Z3550,Z3550⟩⟩,⟨⟨Z954,(R (R Z5131 u48 48) u86 86),Z954,Z954⟩,⟨Z1972,Z6313,Z1972,Z1972⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7274,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z5188 u86 86) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2026 103),Z6725,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2836 117),Z7303,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4285 u48 48) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1248 57),(R Z5355 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6906,Z2224,Z2224⟩,⟨(R u121 Z3029 121),Z7436,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z529,Z4484,Z529,Z529⟩,⟨(R u15 Z1570 15),(R Z5524 u93 93),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2401,Z7044,Z2401,Z2401⟩,⟨Z3331,(R Z7617 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z721 15),Z4720,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1836 4),Z5813,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z7200,Z2671,Z2671⟩,⟨Z3633,(R Z7842 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4154 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨(R u103 Z2066 103),(R Z6763 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2885 u64 64),Z7344,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),Z4324,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1367,(R (R Z5402 u48 48) u90 90),Z1367,Z1367⟩,⟨(R (R Z2264 u42 42) u48 48),Z6929,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3088,Z7466,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),Z4606,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),(R Z5562 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2484,Z7080,Z2484,Z2484⟩,⟨Z3412,Z7665,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5074 u86 86) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R Z5837 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2703 114),Z7227,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4188 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1163,Z5281,Z1163,Z1163⟩,⟨(R u106 Z2163 106),(R Z6792 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2918 57),(R Z7387 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4364 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1391,(R (R Z5429 u93 93) u126 126),Z1391,Z1391⟩,⟨Z2285,Z6957,Z2285,Z2285⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7485 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4636,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1698 65),(R (R Z5584 u93 93) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2502,Z7139,Z2502,Z2502⟩,⟨Z3495,(R Z7722 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5099 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1945,(R Z5871 u126 126),Z1945,Z1945⟩,⟨(R u53 Z2735 53),Z7259,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4242,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,Z5311,Z1192,Z1192⟩,⟨Z2194,(R Z6877 u64 64),Z2194,Z2194⟩,⟨(R u57 Z2950 57),Z7412,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4403 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1438 96),(R Z5489 u48 48),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2347,Z7004,Z2347,Z2347⟩,⟨Z3258,(R Z7556 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4668 u48 48) u126 126),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1787 u39 39),(R Z5692 u48 48),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2623,Z7182,Z2623,Z2623⟩,⟨Z3574,Z7794,Z3574,Z3574⟩⟩,⟨⟨Z964,(R Z5137 u86 86),Z964,Z964⟩,⟨(R u103 Z2004 103),(R Z6400 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2757 53),Z7281,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z5193 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,Z6736,Z2030,Z2030⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7311,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z228,(R Z4294 u90 90),Z228,Z228⟩,⟨Z1302,(R (R Z5383 u48 48) u90 90),Z1302,Z1302⟩,⟨Z2233,Z6911,Z2233,Z2233⟩,⟨(R u121 Z3039 121),Z7441,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z543,Z4498,Z543,Z543⟩,⟨(R u96 Z1584 96),(R Z5529 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u15 Z2420 15),(R Z7052 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z725 15),Z4728,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1851 68),(R Z5818 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z7209,Z2675,Z2675⟩,⟨Z3641,(R Z7850 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4163 u48 48) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5223 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2082,(R Z6778 u64 64),Z2082,Z2082⟩,⟨Z2901,Z7362,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),(R Z4342 u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1374,(R (R Z5413 u90 90) u126 126),Z1374,Z1374⟩,⟨(R u106 Z2270 106),Z6935,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3100 u122 122),Z7471,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4614 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5567 u48 48) u93 93),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2488,(R Z7094 u64 64),Z2488,Z2488⟩,⟨Z3418,(R Z7677 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5081 u48 48) u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5846 u48 48),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2710,Z7235,Z2710,Z2710⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4198 u93 93),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1172,Z5288,Z1172,Z1172⟩,⟨(R u106 Z2171 106),Z6823,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),(R Z7396 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4376 u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1398,(R Z5447 u48 48),Z1398,Z1398⟩,⟨Z2316,Z6973,Z2316,Z2316⟩,⟨(R Z3232 u64 64),Z7499,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4646,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1734 u42 42),(R Z5673 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2506,(R Z7151 u64 64),Z2506,Z2506⟩,⟨Z3503,(R Z7732 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z938,(R (R Z5107 u86 86) u93 93),Z938,Z938⟩,⟨Z1957,(R Z6100 u64 64),Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z7263,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4251,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1205,(R Z5324 u90 90),Z1205,Z1205⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z7420,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,(R Z4410 u93 93),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5493 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z7015 u64 64),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z709 15),Z4693,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z1803 103),Z5792,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2645,Z7186,Z2645,Z2645⟩,⟨Z3583,(R Z7807 u64 64),Z3583,Z3583⟩⟩,⟨⟨Z969,(R Z5162 u86 86),Z969,Z969⟩,⟨(R u103 Z2010 103),Z6592,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2782 117),Z7287,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5173 u48 48) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2016 103),(R Z6708 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),(R Z7292 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4258 u90 90) u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2216,Z6899,Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z7426,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4416 u93 93) u126 126),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1553,Z5503,Z1553,Z1553⟩,⟨(R u106 Z2379 106),Z7031,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u96 Z3299 96),Z7586,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4702 u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1822 4),(R (R Z5800 u48 48) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z7191,Z2659,Z2659⟩,⟨Z3591,(R Z7829 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z5205 u90 90),Z1018,Z1018⟩,⟨(R (R Z2055 u39 39) u48 48),Z6752,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2872,(R Z7331 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4308 u90 90) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1341,(R Z5393 u90 90),Z1341,Z1341⟩,⟨Z2238,(R Z6916 u64 64),Z2238,Z2238⟩,⟨Z3068,Z7455,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z551 4),Z4510,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5554 u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u103 Z2435 103),Z7069,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3372,Z7641,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5059 u86 86) u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1860 68),Z5829,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2694 114),Z7215,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4175 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5232 u93 93),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6784,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2908,(R Z7369 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z346 4),Z4355,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1381,(R Z5419 u93 93),Z1381,Z1381⟩,⟨Z2275,Z6942,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7477,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4621 u48 48),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1650 96),(R Z5577 u93 93),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2494,Z7110,Z2494,Z2494⟩,⟨Z3470,Z7699,Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R Z5088 u86 86) u93 93),Z864,Z864⟩,⟨Z1926,(R Z5851 u48 48),Z1926,Z1926⟩,⟨(R u53 Z2724 53),Z7242,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4223,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R Z5297 u48 48),Z1178,Z1178⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6838 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z2937 121),Z7403,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4391 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),Z5477,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2325,Z6983,Z2325,Z2325⟩,⟨Z3242,Z7516,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z689 78),(R Z4656 u48 48),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5683,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u114 Z2605 114),(R Z7171 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3546,Z7784,Z3546,Z3546⟩⟩,⟨⟨Z948,(R (R (R Z5113 u86 86) u93 93) u126 126),Z948,Z948⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z7269,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z5184 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2023 103),Z6716,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2833 117),Z7299,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4282 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R (R (R Z5338 u90 90) u93 93) u126 126),Z1235,Z1235⟩,⟨Z2221,Z6903,Z2221,Z2221⟩,⟨(R u121 Z3026 121),Z7432,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4478,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u15 Z1567 15),Z5507,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7037,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u96 Z3309 96),Z7603,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4716 u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1831 4),(R Z5809 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2663 u113 113),Z7197,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3596,(R Z7836 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5213,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2061 103),Z6758,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2882,Z7340,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z289 15),(R Z4314 u93 93),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1358,(R (R Z5399 u48 48) u90 90),Z1358,Z1358⟩,⟨Z2242,Z6923,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7459,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4594 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1637 96),(R Z5558 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2450 u79 79),Z7074,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3378,Z7658,Z3378,Z3378⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5071 u86 86) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2699,Z7224,Z2699,Z2699⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4185 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,Z5250,Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z6789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z7382 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4361 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1388,(R Z5426 u93 93),Z1388,Z1388⟩,⟨(R u106 Z2281 106),Z6948,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4629,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1659,(R Z5581 u93 93),Z1659,Z1659⟩,⟨Z2499,Z7122,Z2499,Z2499⟩,⟨Z3488,(R Z7704 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z5095 u48 48) u86 86),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1937,(R Z5866 u126 126),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z7246,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4238,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5307,Z1182,Z1182⟩,⟨Z2189,(R Z6862 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7409,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4395 u48 48) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1427 96),Z5484,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2344,(R Z6991 u64 64),Z2344,Z2344⟩,⟨Z3247,Z7537,Z3247,Z3247⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4660 u48 48),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5688 u48 48),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7177,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3563,Z7789,Z3563,Z3563⟩⟩,⟨⟨Z956,(R Z5134 u86 86),Z956,Z956⟩,⟨Z1974,Z6316,Z1974,Z1974⟩,⟨Z2753,Z7275,Z2753,Z2753⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5190 u86 86) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2027 103),(R Z6730 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2843 117),Z7304,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4286 u48 48) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),(R (R Z5356 u48 48) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z6908,Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z7437,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z535,(R Z4486 u48 48),Z535,Z535⟩,⟨Z1571,(R (R Z5525 u48 48) u93 93),Z1571,Z1571⟩,⟨Z2413,Z7047,Z2413,Z2413⟩,⟨Z3337,Z7620,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z722 15),(R Z4722 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1837 4),(R Z5814 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,(R Z7201 u64 64),Z2672,Z2672⟩,⟨Z3635,(R Z7845 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4158 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5219,Z1088,Z1088⟩,⟨Z2070,Z6764,Z2070,Z2070⟩,⟨Z2891,Z7347,Z2891,Z2891⟩⟩,⟨⟨(R u103 Z323 103),Z4334,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1370,(R Z5408 u90 90),Z1370,Z1370⟩,⟨(R Z2266 u42 42),(R Z6931 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3095,(R Z7467 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z566 4),Z4607,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1642 96),(R Z5563 u93 93),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2485,(R Z7081 u64 64),Z2485,Z2485⟩,⟨Z3413,(R Z7666 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5076 u86 86) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1905 117),(R Z5843 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2706 114),Z7229,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4190 u90 90),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1165,Z5282,Z1165,Z1165⟩,⟨(R u106 Z2164 106),Z6797,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2920 57),Z7389,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4366,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1392,(R Z5430 u93 93),Z1392,Z1392⟩,⟨Z2287,(R Z6958 u64 64),Z2287,Z2287⟩,⟨(R (R Z3182 u30 30) u64 64),Z7486,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4638,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u65 Z1700 65),(R Z5585 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2503,Z7142,Z2503,Z2503⟩,⟨Z3498,Z7727,Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z5100 u86 86) u126 126),Z917,Z917⟩,⟨Z1949,(R Z5872 u126 126),Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z7260,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4246 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1195,(R Z5312 u126 126),Z1195,Z1195⟩,⟨Z2196,(R Z6880 u64 64),Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z7414,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4406 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1439 96),(R Z5490 u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2348,Z7006,Z2348,Z2348⟩,⟨Z3259,(R Z7563 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z706 15),(R Z4670 u48 48),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1788 u39 39),Z5704,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2634,Z7183,Z2634,Z2634⟩,⟨Z3575,(R Z7795 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z966,(R Z5157 u86 86),Z966,Z966⟩,⟨(R u103 Z2005 103),(R Z6448 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2761 53),(R Z7282 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3910 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z5194 u90 90) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2042,Z6740,Z2042,Z2042⟩,⟨(R u117 Z2847 117),Z7314,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4298 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1303,(R Z5386 u90 90),Z1303,Z1303⟩,⟨Z2234,Z6912,Z2234,Z2234⟩,⟨(R u121 Z3040 121),Z7442,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4499,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1586 96),(R (R Z5530 u93 93) u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2428,Z7053,Z2428,Z2428⟩,⟨Z3353,(R Z7631 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R Z4730 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1853 68),(R Z5819 u48 48),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,Z7211,Z2683,Z2683⟩,⟨Z3642,(R Z7851 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z4169 u86 86),Z88,Z88⟩,⟨(R Z1101 u30 30),(R Z5226 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6779,Z2083,Z2083⟩,⟨Z2902,Z7364,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z339 4),(R Z4344 u48 48),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1375,(R Z5414 u90 90),Z1375,Z1375⟩,⟨(R u106 Z2271 106),Z6937,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3101 u122 122),Z7472,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4615 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5568 u48 48) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2489,Z7104,Z2489,Z2489⟩,⟨Z3420,(R Z7681 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5083 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5847 u48 48),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2717,Z7236,Z2717,Z2717⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4199 u93 93),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1174,Z5289,Z1174,Z1174⟩,⟨(R u106 Z2173 106),Z6826,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2927 57),(R Z7397 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4387 u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1409,Z5450,Z1409,Z1409⟩,⟨Z2318,Z6976,Z2318,Z2318⟩,⟨(R Z3233 u64 64),(R Z7500 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4647,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5676,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7155,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩,⟨⟨Z940,(R (R (R Z5108 u48 48) u86 86) u93 93),Z940,Z940⟩,⟨Z1959,Z6116,Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z7264 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4252,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z5325 u90 90) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2209,Z6885,Z2209,Z2209⟩,⟨(R u57 Z3002 57),Z7421,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4412 u93 93),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1470 u30 30),Z5499,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7021 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3295,Z7576,Z3295,Z3295⟩⟩,⟨⟨(R u15 Z710 15),Z4694,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1805,(R Z5794 u126 126),Z1805,Z1805⟩,⟨Z2646,(R Z7187 u64 64),Z2646,Z2646⟩,⟨Z3585,(R Z7814 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z970,(R Z5164 u86 86),Z970,Z970⟩,⟨(R u103 Z2011 103),(R Z6600 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7288,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26995 ok26995)
