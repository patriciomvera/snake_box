import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 7674584203072756809742) (lf 90117)) (node (lf 88859811084653856798556166) (lf 95668115193900) (lf 8560145022098342395936) (lf 88859811084653856798556166)) (node (lf 126457193447558) (lf 9371864822732938641460) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211023) (lf 846758100450377748) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 10604306544) (lf 8560009907512451268628) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 981897979068366926) (lf 8560145025396877279270) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 125351842578486) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523800663) (lf 1022418281623388198) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 98964972683316) (lf 7231844335302459260950) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 981886979388424236) (lf 1044936275599786040) (lf 9002857885867424759956)) (node (lf 52232909938767) (lf 112158239801420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 1022439174357893188) (lf 3482023) (lf 3482023))) (node (node (lf 12684796045) (lf 113258623844430) (lf 7674638252865355120666) (lf 12684796045)) (node (lf 16980091061) (lf 8043618181331607306286) (lf 16980091061) (lf 16980091061)) (node (lf 8781695141208057757862) (lf 9372081016405773746266) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 7231916387398939181068) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3441009) (lf 8191183109130111352846) (lf 1204359)) (node (lf 3825541157) (lf 95668115521582) (lf 1153035864554209312) (lf 3825541157)) (node (lf 13893198019) (lf 9371927873127721943092) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992464) (lf 846759199962005526) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797121270329483268) (lf 119855693643820) (lf 7674638249566820237332) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 1144034162723766362) (lf 7674692308155511570480) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 8486421110491804434490) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2072827) (lf 1022424879364341808) (lf 2072827) (lf 2072827))) (node (node (lf 1482901) (lf 1144013269854748679) (lf 6936768487716607623190) (lf 1482901)) (node (lf 31339772813353) (lf 1026933971449659436) (lf 8191291220809935880252) (lf 31339772813353)) (node (lf 1827025) (lf 1144026463994773580) (lf 1827025) (lf 1827025)) (node (lf 3162383) (lf 1044959923018727518) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 119855827861590) (lf 1153043560733065242) (lf 105014032031887)) (node (lf 140200551866527) (lf 981880382318886958) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638249700) (lf 9372081023002843512934) (lf 15638249700) (lf 15638249700)) (node (lf 3522875) (lf 1153024868095590412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3187075) (lf 936826793993306126) (lf 1220741)) (node (lf 1400875) (lf 1144013272002838580) (lf 7674674287159932289060) (lf 1400875)) (node (lf 59928551661581) (lf 918836583665713206) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 1022425977399590938) (lf 2023669) (lf 2023669))) (node (node (lf 7600770206283894702214) (lf 810743599364210734) (lf 1153024868632461332) (lf 7600770206283894702214)) (node (lf 97318457376912) (lf 837765192095219756) (lf 7674737344151785357360) (lf 97318457376912)) (node (lf 1728709) (lf 102262635151418) (lf 1728709) (lf 1728709)) (node (lf 2089087) (lf 1022421581366280248) (lf 2089087) (lf 2089087))) (node (node (lf 3825475609) (lf 139647037456438) (lf 7305757412386998288406) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 125351842578476) (lf 8560226106682844512324) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 9298185947122674466894) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1153002877862707212) (lf 3293463) (lf 3293463))) (node (node (lf 1319071) (lf 1135026961791287386) (lf 747685505248051232) (lf 1319071)) (node (lf 1441185969646010416) (lf 95665565597742) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1958125) (lf 1022424876948422668) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 6051198666989325418510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 9060139013) (lf 8559964871516177481748) (lf 335889)) (node (lf 33538124849165) (lf 1026922980225876026) (lf 1153049058962374692) (lf 33538124849165)) (node (lf 52232238784583) (lf 1144026463994478646) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121131061) (lf 1022439171941974048) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 95666572296238) (lf 140747421220884) (lf 10805715087)) (node (lf 31339638464533) (lf 98963563118636) (lf 8560136028093227171896) (lf 31339638464533)) (node (lf 52232909905947) (lf 9298194943326812946490) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 1022425979681292348) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698373275) (lf 1135009369605242938) (lf 140747555438614) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 810743596210094126) (lf 8560289163674697580624) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 1144039658134208598) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 720652912367501324) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 126452897808486) (lf 7674674284960909033504) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 7600896326860307644468) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389533805) (lf 1022420479036063758) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 7674521152677973508110) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3408231) (lf 7674593210272011567118) (lf 286727)) (node (lf 127005338427555) (lf 112160789856300) (lf 882793494069411872) (lf 127005338427555)) (node (lf 7047028807) (lf 927840486801653812) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 1022425976996937748) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 138549069406332) (lf 7674584206371291693076) (lf 10403029131)) (node (lf 97318524510351) (lf 113260301844558) (lf 1153049059096592422) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 1135033558256894006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986667575) (lf 1022425978204897318) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1026919677798285319) (lf 8560009908611962896406) (lf 12013723795)) (node (lf 34638441930791) (lf 102262634922028) (lf 1153049060304551992) (lf 34638441930791)) (node (lf 1576329145188302926) (lf 981896877006602316) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3178761) (lf 124807858061382) (lf 3178761) (lf 3178761))) (node (node (lf 103364428988556) (lf 1026933973664432206) (lf 8560117997202043240474) (lf 103364428988556)) (node (lf 4228341807) (lf 837765196256067630) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 9371981942711529554020) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 8191147079233580695564) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7674692289463813898254) (lf 1335435)) (node (lf 7046897705) (lf 95668115734574) (lf 8560289137286418513952) (lf 7046897705)) (node (lf 14698504331) (lf 9298185932829023305780) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488242360368) (lf 1022425977131155478) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 918813498284261508) (lf 7516553221) (lf 1153018271562596372) (lf 918813498284261508)) (node (lf 3288719405) (lf 1135032461027147876) (lf 1153024870511509552) (lf 3288719405)) (node (lf 14027448465) (lf 9371864826031473524794) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 936845487771353136) (lf 2072701) (lf 2072701))) (node (node (lf 10256632912558071889926) (lf 113258623778870) (lf 7674638250666331865110) (lf 10256632912558071889926)) (node (lf 8120639543) (lf 1135020364117164076) (lf 140750105575484) (lf 8120639543)) (node (lf 14966988961) (lf 1026933971449725006) (lf 14966988961) (lf 14966988961)) (node (lf 3293455) (lf 5460875833932270125068) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 8926396502) (lf 6789140497428692369440) (lf 122606218043535)) (node (lf 139650796044446) (lf 1135002771931185198) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638233256) (lf 1144052852273938552) (lf 15638233256) (lf 15638233256)) (node (lf 3408193) (lf 1153025967607234572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 122887) (lf 3416479) (lf 999877188910809102) (lf 122887)) (node (lf 3020251147) (lf 10603905078) (lf 7231970443788607258660) (lf 3020251147)) (node (lf 130306155323589) (lf 1035930175722176566) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 140752723329050) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 95666571755566) (lf 1153025968144105492) (lf 1187857)) (node (lf 3959857203) (lf 981880382318559276) (lf 8191291214212866113584) (lf 3959857203)) (node (lf 2007189) (lf 8486484160886587736122) (lf 2007189) (lf 2007189)) (node (lf 14093884496544365527102) (lf 1022439173552586808) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1270046982567772170) (lf 927843786880041018) (lf 8560136009401529499670) (lf 1270046982567772170)) (node (lf 94905178124557991190806554) (lf 126451354222636) (lf 1153049061109858372) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 9371981930616901648462) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 6789077436038792790028) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 1035953267547095140) (lf 6936768493214165762080) (lf 11208532131)) (node (lf 1441184869865881632) (lf 1144009971320422446) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1941675) (lf 1022439170599796748) (lf 1941675) (lf 1941675)) (node (lf 3457357) (lf 7674512145478718750734) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598057) (lf 10604290102) (lf 7674539170375017906196) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1135009371282964538) (lf 8560081975002093977638) (lf 90673421238059478307602444)) (node (lf 52232104501263) (lf 1144027563506122806) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549861) (lf 1022413883442593828) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456909) (lf 1135002772669693998) (lf 5903651740395191353366) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 102258474139692) (lf 8191210153817619808312) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 1144016568390123578) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067261) (lf 124807186972732) (lf 17249067261) (lf 17249067261))) (node (node (lf 120407194820747) (lf 927853682350473292) (lf 6936696432321592819738) (lf 120407194820747)) (node (lf 4094124077) (lf 810743598491795502) (lf 140753058463836) (lf 4094124077)) (node (lf 1892455) (lf 139646433362006) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 6493992581253686394892) (lf 3309863) (lf 3309863))) (node (node (lf 99517145063587) (lf 138547525812336) (lf 1153022670414479392) (lf 99517145063587)) (node (lf 15369543875) (lf 8486340042399976734772) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 1022431474152505358) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 7674539167076483022862) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3228009) (lf 6936768483318561112078) (lf 548875)) (node (lf 1035923583082487942) (lf 125354929586220) (lf 7674737335355692335136) (lf 1035923583082487942)) (node (lf 1663051) (lf 1026919677798563892) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1044959918052671508) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 95666571690028) (lf 7010510426915794632724) (lf 11476787339)) (node (lf 131404458762415) (lf 10604118102) (lf 7674674293757002055728) (lf 131404458762415)) (node (lf 1712209) (lf 139646433361974) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583224) (lf 1022439172344627238) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7748434236364146507923) (lf 98964972961844) (lf 738672808435154966) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 112155958018092) (lf 7674728343549600366652) (lf 34638307581975)) (node (lf 17114587343) (lf 1026932872743518284) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 124808529150032) (lf 3293449) (lf 3293449))) (node (node (lf 88521357582479) (lf 113258624122958) (lf 8191201130125690634266) (lf 88521357582479)) (node (lf 8523341871) (lf 918829989012013102) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 1135032458745413732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 7010591487311040937996) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3539315) (lf 8560145012202737745934) (lf 1597603)) (node (lf 15637749927) (lf 98966650142772) (lf 6936768495413189017636) (lf 15637749927)) (node (lf 44535388921869) (lf 9298194940028278063156) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 1022405086678351898) (lf 958547) (lf 958547))) (node (node (lf 9961593089371192508422) (lf 8053424133) (lf 7674674278363839266836) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 10604183664) (lf 855780692398161968) (lf 62125695672337)) (node (lf 6107619411) (lf 927843785336537146) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675216444) (lf 1044959919931719728) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134634630) (lf 125353251864630) (lf 7231952421693516349462) (lf 10134634630)) (node (lf 94300641405253634983526424) (lf 138546787303468) (lf 8191246185913173721150) (lf 94300641405253634983526424)) (node (lf 2105505) (lf 8486484171881704013902) (lf 2105505) (lf 2105505)) (node (lf 3227925) (lf 7674485122781442850828) (lf 3227925) (lf 3227925))) (node (node (lf 8191075032088930599054) (lf 138547391594582) (lf 7674584212968361459744) (lf 8191075032088930599054)) (node (lf 4228358177) (lf 9298140893534214635566) (lf 4228358177) (lf 4228358177)) (node (lf 893003) (lf 1022401787203895308) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 1153030365653811212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3539325) (lf 1153049057485979662) (lf 1171591)) (node (lf 12550791339) (lf 10604118070) (lf 7674728330355460833316) (lf 12550791339)) (node (lf 1062963875027697860) (lf 1144016568389681206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 1022418281220735008) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 95666572017710) (lf 8191246162823429537812) (lf 5435957263)) (node (lf 12148170899) (lf 95665565057068) (lf 1044931877553274928) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 9371927876426256826426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358953151) (lf 140752723574840) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10671579283) (lf 1026922978548154426) (lf 8560145016600784257046) (lf 10671579283)) (node (lf 103916399648923) (lf 8053981228) (lf 1153035867104346182) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 1135020364117508174) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 1153003977374351372) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 125353386180708) (lf 7674638256163890004000) (lf 12013854883)) (node (lf 13356277955) (lf 98961818304564) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 1022399588314824718) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 1153002877996924942) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 113260301967438) (lf 6493974571253223391252) (lf 1187973)) (node (lf 34637904994343) (lf 981896879556739148) (lf 8560118003799113007142) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 8053768246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443547829) (lf 1022421580024102948) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027202705) (lf 98965106638900) (lf 8559982887014198624278) (lf 14027202705)) (node (lf 101716973740181) (lf 119852807667756) (lf 8560172056890246201400) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 927853679196356684) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227907) (lf 1044959920737026108) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 1026932874152804428) (lf 8560009910810986151962) (lf 10805797005)) (node (lf 68723570860077) (lf 918829986595913774) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563297027211302) (lf 8486529214475047567450) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 8560027917512914272268) (lf 3457325) (lf 3457325))) (node (node (lf 810740302977712260) (lf 138547525812344) (lf 846764697050382368) (lf 810740302977712260)) (node (lf 47834058006599) (lf 9371783757939645825076) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315497005) (lf 140754333843470) (lf 7315497005) (lf 7315497005)) (node (lf 3244381) (lf 6789122473134578204686) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 8560081961807954444302) (lf 1204357)) (node (lf 3288670247) (lf 138549069316140) (lf 1153030366995988512) (lf 3288670247)) (node (lf 13893214411) (lf 1144013269855027252) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 1022407285433204758) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 112159246352428) (lf 6936768486617095995412) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1026940572411920474) (lf 1153022671488221232) (lf 131404458745999)) (node (lf 62127843434513) (lf 7600977394952135344186) (lf 62127843434513) (lf 62127843434513)) (node (lf 1024123) (lf 1022418282294476848) (lf 1024123) (lf 1024123))) (node (node (lf 1243022085866012676) (lf 1135006071070359604) (lf 7305658333195195957270) (lf 1243022085866012676)) (node (lf 93696104730989123407757334) (lf 112157702848556) (lf 1153029269363392572) (lf 93696104730989123407757334)) (node (lf 122610245034143) (lf 1035940071998275660) (lf 122610245034143) (lf 122610245034143)) (node (lf 3244301) (lf 140752723771472) (lf 3244301) (lf 3244301))) (node (node (lf 122608365609119) (lf 1144027563976278094) (lf 8560172040397571784730) (lf 122608365609119)) (node (lf 69823216672815) (lf 8486430111093989425198) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642281) (lf 1135033558256975974) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1153022669072302092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3424633) (lf 891790797719519246) (lf 172037)) (node (lf 12416589993) (lf 981883685417205812) (lf 1153018272636338212) (lf 12416589993)) (node (lf 44535388872717) (lf 1144013269855240244) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1022418280818081818) (lf 974899) (lf 974899))) (node (node (lf 96217938911371) (lf 138547391594540) (lf 7674692292762348781588) (lf 96217938911371)) (node (lf 97318457376912) (lf 139648580960376) (lf 7674728336952530599984) (lf 97318457376912)) (node (lf 1728707) (lf 981886979388653626) (lf 1728707) (lf 1728707)) (node (lf 1153060609606975724) (lf 140749300523056) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214797335) (lf 9060679734) (lf 8560117995003019984918) (lf 2214797335)) (node (lf 1515688) (lf 119854821228588) (lf 1153043563148984382) (lf 1515688)) (node (lf 827491) (lf 9371927887421373104206) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 1026940570734198874) (lf 6789149504627947126816) (lf 8191210140077751713934)) (node (lf 4094107697) (lf 9298185929530488422446) (lf 4094107697) (lf 4094107697)) (node (lf 909355) (lf 1022413881831981068) (lf 909355) (lf 909355)) (node (lf 3260741) (lf 1153043559793541132) (lf 3260741) (lf 3260741)))) (node (node (node (lf 139271) (lf 3441023) (lf 6493929535256949604372) (lf 139271)) (node (lf 837765199679471754) (lf 918836589168787514) (lf 8560226089090658467876) (lf 837765199679471754)) (node (lf 1062963875027648652) (lf 1026932871938015286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 1022424878290599968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1035923580867362862) (lf 8191291198819703324692) (lf 3288604689)) (node (lf 1482805) (lf 837768490630152236) (lf 7010609525898806263864) (lf 1482805)) (node (lf 52233044189267) (lf 9298185936127558189114) (lf 52233044189267) (lf 52233044189267)) (node (lf 140204310388959) (lf 1022421581634715708) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12550627475) (lf 102263507779642) (lf 936831192039817238) (lf 12550627475)) (node (lf 105015911211163) (lf 139646433427500) (lf 1153049061244076102) (lf 105015911211163)) (node (lf 134705812644037) (lf 119854821228630) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 7010483400919983849484) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338083) (lf 1144039658604183652) (lf 1153018272367902752) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 98964100005940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1663147) (lf 1022408384407977998) (lf 1663147) (lf 1663147)) (node (lf 3260753) (lf 6493929531958414721038) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 119857371734106) (lf 7231844334202947633172) (lf 1138699)) (node (lf 34637770743823) (lf 112160790216780) (lf 8560136018197622521894) (lf 34637770743823)) (node (lf 122609573945487) (lf 119854284357686) (lf 122609573945487) (lf 122609573945487)) (node (lf 8121147495) (lf 124805576359972) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 918833288956182580) (lf 6493974572352735019030) (lf 1812111379)) (node (lf 101716973625493) (lf 138546787041324) (lf 936849883737489464) (lf 101716973625493)) (node (lf 68725718605901) (lf 9298086866831360507980) (lf 68725718605901) (lf 68725718605901)) (node (lf 3318163) (lf 140750239850558) (lf 3318163) (lf 3318163))) (node (node (lf 12684845197) (lf 1135019265209892940) (lf 6789194537325686030362) (lf 12684845197)) (node (lf 68723570810925) (lf 1135002771930923054) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 119854821408858) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 1153012773467504652) (lf 3440943) (lf 3440943))) (node (node (lf 1026919682362613892) (lf 139647037456504) (lf 7231979448788838760480) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 8412634130898297126964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554371768524) (lf 1022407285298987028) (lf 138554371768524) (lf 138554371768524)) (node (lf 3244383) (lf 8191075022739054264334) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 8560027918612425900046) (lf 155653)) (node (lf 88859811120682653817520134) (lf 98966650126380) (lf 1153025968949411872) (lf 88859811120682653817520134)) (node (lf 126457663250566) (lf 8043708256622689763380) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584210991) (lf 1022420479438716948) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812062219) (lf 10604290168) (lf 1153009475469443092) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 1026933975342153806) (lf 8191246172719034187814) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 125352379449398) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800631) (lf 846767996055027750) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 981883683739484212) (lf 7674566193072293806102) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1026922976333217836) (lf 140749837140024) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 1135019264605601868) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 1044959921273897028) (lf 3514795) (lf 3514795))) (node (node (lf 87971266199692) (lf 113258758062158) (lf 8191147086930162090010) (lf 87971266199692)) (node (lf 138551150198964) (lf 8412553062806469427246) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870067985174806694) (lf 1035953266137808996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 7305703363693911605260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3457393) (lf 8560117990604973473806) (lf 1335431)) (node (lf 7046766629) (lf 981880386882322478) (lf 999887084515459104) (lf 7046766629)) (node (lf 14698537163) (lf 8486529193584326639668) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992432) (lf 1022420479572934678) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731940491) (lf 119855827861548) (lf 792714904452071444) (lf 9731940491)) (node (lf 8781505959783715618958) (lf 1035953269224816740) (lf 846773493143404592) (lf 8781505959783715618958)) (node (lf 12396716465226540187664) (lf 918836586081779770) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2089211) (lf 1022425978875985968) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1144013270459334708) (lf 7010555464011580047382) (lf 1237015)) (node (lf 66524279136309) (lf 1035941170838618156) (lf 8560226102284798001212) (lf 66524279136309)) (node (lf 2105567) (lf 1135019264605880396) (lf 2105567) (lf 2105567)) (node (lf 3211535) (lf 140752387334238) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 125353251864662) (lf 1153049058291286042) (lf 122606218076303)) (node (lf 140200551768223) (lf 1026916379263680558) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108541542568) (lf 138546787582064) (lf 128108541542568) (lf 128108541542568)) (node (lf 3244351) (lf 7231979437793722482700) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1351813) (lf 3219847) (lf 8191291195521168441358) (lf 1351813)) (node (lf 3154485291) (lf 102265185058870) (lf 828752497564123172) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 102260353220662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007267) (lf 1022431474957811738) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 95661135872005) (lf 7305766418486741418004) (lf 7600842263877932630150)) (node (lf 11879645328) (lf 918829986595848236) (lf 8191246178216592326704) (lf 11879645328)) (node (lf 1728661) (lf 1135009369000951866) (lf 1728661) (lf 1728661)) (node (lf 14093884496544902529118) (lf 1022425979412856888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 918836587491065914) (lf 7674692293861860409366) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 125352379449388) (lf 1153035866970128452) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 9371972923417646891086) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 5903633720499123699724) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 1135026961925505114) (lf 8560036935707285307424) (lf 1319057)) (node (lf 1441185969646010400) (lf 1135002771931398190) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1941731) (lf 1022425976460066828) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 6493920524759159963662) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598033) (lf 125353251864583) (lf 1153003977911222292) (lf 598033)) (node (lf 90671650296583557193433100) (lf 1035930179480633402) (lf 6789194543922755797030) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 981897974504865846) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 1044959918857977888) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 1135002771930857477) (lf 8560289130689348747284) (lf 11879456911)) (node (lf 33538661720085) (lf 98964099989548) (lf 1153024871048380472) (lf 33538661720085)) (node (lf 104576584825608357357961290) (lf 9371981919621785370682) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099733975230) (lf 936852083230507068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008776339) (lf 1135009369739460666) (lf 8560289131788860375062) (lf 102815008776339)) (node (lf 9224227823600260169882) (lf 8043591159733843034158) (lf 1153043564356943952) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 1144040757645852758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 8191075021639542636556) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 1135033558861054054) (lf 828750298540867616) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 837768492509249588) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584194637) (lf 1022424877082640398) (lf 7584194637) (lf 7584194637)) (node (lf 3473751) (lf 675618015605342222) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3424615) (lf 8191102044336818536462) (lf 548871)) (node (lf 783718705347707014) (lf 113260301500460) (lf 8191237162221244547104) (lf 783718705347707014)) (node (lf 5436416069) (lf 927840487338524724) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 1022431474555158548) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 139648581017726) (lf 8560027921910960783380) (lf 11476770955)) (node (lf 105015240155303) (lf 1135020366399242318) (lf 6936804530807277813808) (lf 105015240155303)) (node (lf 8781650092566125297806) (lf 1144040757645852726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 936839988602601510) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 98964972896308) (lf 1153009475603660822) (lf 14161207443)) (node (lf 34638441930775) (lf 1135009369000722476) (lf 7674701321951836094524) (lf 34638441930775)) (node (lf 14967070927) (lf 9298140910026889052236) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1022439174492110918) (lf 3211529) (lf 3211529))) (node (node (lf 103364831641740) (lf 1035941173053407310) (lf 1153022670011826202) (lf 103364831641740)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642343) (lf 125352379547748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 8560081960708442816524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8560136005003482988558) (lf 1597579)) (node (lf 11342766245) (lf 95668115800110) (lf 1153043561135718432) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 9371972909123995729972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312604388730732592) (lf 1022431474689376278) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171471) (lf 8926396460) (lf 6936804515414115024916) (lf 1171471)) (node (lf 62125695688749) (lf 1144039660281905252) (lf 7231979457584931782704) (lf 62125695688749)) (node (lf 14027432081) (lf 8043708259921224646714) (lf 14027432081) (lf 14027432081)) (node (lf 68727329235005) (lf 124806381666352) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10256777027746147745798) (lf 113258757996598) (lf 8560081966206000955414) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 125351037157420) (lf 1153043563014766652) (lf 3825639449)) (node (lf 17248805025) (lf 113257214558286) (lf 17248805025) (lf 17248805025)) (node (lf 3326223) (lf 5534662810227242549260) (lf 3326223) (lf 3326223))) (node (node (lf 122608365592727) (lf 9060614230) (lf 6936714450018637217824) (lf 122608365592727)) (node (lf 139650795946142) (lf 8412697177994545545262) (lf 139650795946142) (lf 139650795946142)) (node (lf 909421) (lf 1022395190134030348) (lf 909421) (lf 909421)) (node (lf 3440961) (lf 7674728317161321299980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3441021) (lf 140747018567694) (lf 188423)) (node (lf 3959808043) (lf 119857371365430) (lf 7674692301558441803812) (lf 3959808043)) (node (lf 114912724033677) (lf 102262098051126) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1022407286104293408) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 7674728321559367811092) (lf 1140973581)) (node (lf 3959873587) (lf 1026916379263352876) (lf 8560226095687728234544) (lf 3959873587)) (node (lf 134154513055892) (lf 981886980865081402) (lf 134154513055892) (lf 134154513055892)) (node (lf 115457101795695841518534718) (lf 1044959920468590648) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270064574753816586) (lf 102263507566650) (lf 1153024868766679062) (lf 1270064574753816586)) (node (lf 105016045559987) (lf 126451891093548) (lf 936857580318883910) (lf 105016045559987)) (node (lf 57731139018789) (lf 113257751642190) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 6936651388628737638412) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 1035953267681312868) (lf 7010555469509138186272) (lf 11476967587)) (node (lf 1597507) (lf 9372080992216517935150) (lf 1597507) (lf 1597507)) (node (lf 1958115) (lf 1044959917515800588) (lf 1958115) (lf 1958115)) (node (lf 3359055) (lf 666610816350584846) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 10604306486) (lf 8559982885914686996500) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 1144016570537721914) (lf 1153018272770555942) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 119852807929910) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072821) (lf 1022418281489170468) (lf 2072821) (lf 2072821))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 6493947550754970746902) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 112155286749228) (lf 8560145035292481929272) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 1135009369001230394) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059068) (lf 999902478013808700) (lf 17249059068) (lf 17249059068))) (node (node (lf 120409073901723) (lf 927853682484691020) (lf 7231844337501482516506) (lf 120409073901723)) (node (lf 8389107771) (lf 9297969756748374245422) (lf 1153049062854688862) (lf 8389107771)) (node (lf 57731273252903) (lf 138546787582038) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 6789140486433576091660) (lf 3375405) (lf 3375405))) (node (node (lf 125905424130211) (lf 139646903238768) (lf 7231970441589584003104) (lf 125905424130211)) (node (lf 15369609413) (lf 837768494254080052) (lf 15369609413) (lf 15369609413)) (node (lf 7315693613) (lf 124804099964942) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 1153006176531857422) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 7010555459613533536270) (lf 286739)) (node (lf 1035923583015338118) (lf 126454441230380) (lf 891800693324169248) (lf 1035923583015338118)) (node (lf 5302231115) (lf 98963563397172) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 140752723279892) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 98964972404780) (lf 8560036929110215540756) (lf 13624270987)) (node (lf 131403519221903) (lf 10604183638) (lf 828759094633889840) (lf 131403519221903)) (node (lf 44535523156041) (lf 138546787582006) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872496543863466164280) (lf 1044959919260631078) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 98964099989511) (lf 8560027923010472411158) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 981896874993221676) (lf 882808887232200764) (lf 93696104730989123407855654)) (node (lf 14966972575) (lf 1026932873280389196) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 999913473130086480) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282391) (lf 113258758340686) (lf 1153024869035114522) (lf 105014166282391)) (node (lf 34638576148527) (lf 918829989548884014) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227529) (lf 1144039658134372452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522871) (lf 7231952416195958210572) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7674728318260832927758) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 837768497341087796) (lf 7231916400593078714404) (lf 11879653541)) (node (lf 42336231399437) (lf 9371981916323250487348) (lf 42336231399437) (lf 42336231399437)) (node (lf 958515) (lf 1022407285701640218) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 8926461996) (lf 8560117993903508357140) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 138549069316208) (lf 8191210149419573297200) (lf 7583703081)) (node (lf 5839151123) (lf 927843785873408058) (lf 5839151123) (lf 5839151123)) (node (lf 14020088513050138345532) (lf 1044931878828441648) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10604437638) (lf 8926396470) (lf 7674674279463350894614) (lf 10604437638)) (node (lf 12416614568) (lf 139646433148972) (lf 1153035866567475262) (lf 12416614568)) (node (lf 17248690337) (lf 981897975981359182) (lf 17248690337) (lf 17248690337)) (node (lf 3277077) (lf 1152999579327774732) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 138547525812310) (lf 8560027928508030550048) (lf 8191210140627843104918)) (node (lf 4228325425) (lf 8486529190285791756334) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 1022405085738827788) (lf 892971) (lf 892971)) (node (lf 3178821) (lf 8560226075896518934540) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3359103) (lf 5682272796012252938260) (lf 1237127)) (node (lf 11745452171) (lf 10604183606) (lf 882795693092667428) (lf 11745452171)) (node (lf 936861435992506508) (lf 927853678659469366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 846764697520144416) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 981880385204600878) (lf 8560181044298291658772) (lf 2214731789)) (node (lf 12550824099) (lf 1135002771930857516) (lf 140749300269104) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 8486529196882861523002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358887647) (lf 140749837393976) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671579275) (lf 1026922978682372154) (lf 7674737329858134196246) (lf 10671579275)) (node (lf 103916399583387) (lf 138546787516460) (lf 999907975236386886) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 1144027563506466894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 6051252709085342334988) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 125353252028516) (lf 792721501521838112) (lf 12013887651)) (node (lf 13624713411) (lf 981883680853508148) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 1022401787338113038) (lf 1859787) (lf 1859787)) (node (lf 3178833) (lf 5903633721598635327502) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384581) (lf 10604306518) (lf 6789122476433113088020) (lf 1384581)) (node (lf 26941189316623) (lf 1026932875830526028) (lf 1153022670817132582) (lf 26941189316623)) (node (lf 114912858300615) (lf 139646433148982) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007221) (lf 1022424878559035428) (lf 2007221) (lf 2007221))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 1153006177068728342) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 125351036895276) (lf 7674737348549831868472) (lf 103915996995749)) (node (lf 1126021967331803290) (lf 8043708269816829296716) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3252619) (lf 140754334220348) (lf 3252619) (lf 3252619))) (node (node (lf 12684894363) (lf 112159112429644) (lf 1153009475872096282) (lf 12684894363)) (node (lf 4094074925) (lf 95663283421230) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777095) (lf 1026940569324912730) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 1153011673955860492) (lf 3522861) (lf 3522861))) (node (node (lf 1026913085091496068) (lf 139646433427461) (lf 8191201133424225517600) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 7600977391653600460852) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 1022399588717477908) (lf 16980484325) (lf 16980484325)) (node (lf 3277149) (lf 6936696425724523053070) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1153018271159943182) (lf 1335429)) (node (lf 3825541159) (lf 139648580960300) (lf 936836689597956128) (lf 3825541159)) (node (lf 13758980291) (lf 8412697181293080428596) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 1022408384944848918) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 113258623778860) (lf 7010555462912068419604) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1035947771666677850) (lf 7010609521500759752752) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 918836584336949306) (lf 62127843418185) (lf 62127843418185)) (node (lf 1040507) (lf 846773493613166640) (lf 1040507) (lf 1040507))) (node (node (lf 1243022086067363844) (lf 1135006070465789959) (lf 7674593214670058078230) (lf 1243022086067363844)) (node (lf 93696104730988573316399126) (lf 112158239719468) (lf 7674737350748855124028) (lf 93696104730988573316399126)) (node (lf 140202699612319) (lf 1035940072535146572) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 124809468690524) (lf 3260685) (lf 3260685))) (node (node (lf 87421577519247) (lf 1144027564110495822) (lf 1153030366593335322) (lf 87421577519247)) (node (lf 11732696719070832541742) (lf 927837188266770478) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 108807751456828358694338600) (lf 1144040757645934694) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 7010609501709550452748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3449251) (lf 8191246159524894654478) (lf 303109)) (node (lf 15637815465) (lf 98966650617908) (lf 6936804524210208047140) (lf 15637815465)) (node (lf 59929625501773) (lf 1135006070466347060) (lf 59929625501773) (lf 59929625501773)) (node (lf 811059) (lf 846761398985261082) (lf 811059) (lf 811059))) (node (node (lf 113811198697611) (lf 138547525812268) (lf 846758099980615700) (lf 113811198697611)) (node (lf 11879694504) (lf 1144052854421438588) (lf 882802290162434096) (lf 11879694504)) (node (lf 1728659) (lf 1026922976333447226) (lf 1728659) (lf 1728659)) (node (lf 1153060609606975676) (lf 140754334122032) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825410071) (lf 138547391594550) (lf 1153022669743390742) (lf 3825410071)) (node (lf 12416614568) (lf 1135026961187029036) (lf 7674737355146901635140) (lf 12416614568)) (node (lf 843875) (lf 8486529207877977800782) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 7674512144379207122956) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 119855693824090) (lf 7231871362397781671968) (lf 1318945)) (node (lf 4094107681) (lf 9371972905825460846638) (lf 4094107681) (lf 4094107681)) (node (lf 811051) (lf 1022418279878557708) (lf 811051) (lf 811051)) (node (lf 3293509) (lf 1153049057351761932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204807) (lf 3473791) (lf 6789077440436839301140) (lf 204807)) (node (lf 33538393350181) (lf 927843788423544890) (lf 1153035864822644772) (lf 33538393350181)) (node (lf 1695823) (lf 112157702848566) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1022425977802244128) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 95666438012974) (lf 8560226080294565445652) (lf 5436088337)) (node (lf 31339638579237) (lf 918833285130780716) (lf 7231970454783723536440) (lf 31339638579237)) (node (lf 52233044189211) (lf 9371972912422530613306) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204310257855) (lf 882808887701962812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 102263641997370) (lf 8191291199919214952470) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1144052852273938476) (lf 999913472794525776) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 1135026961187029078) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 7231844329804901122060) (lf 3227941) (lf 3227941))) (node (node (lf 55528894275619) (lf 1144039658738401380) (lf 6936804522011184791584) (lf 55528894275619)) (node (lf 1613893) (lf 1135006070465806388) (lf 1613893) (lf 1613893)) (node (lf 9224444023323630321834) (lf 1022413881966198798) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342673) (lf 6789077437138304417806) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1006739467) (lf 125354929872996) (lf 7674566191972782178324) (lf 1006739467)) (node (lf 34637770711055) (lf 1135019266887614540) (lf 1153024869840420902) (lf 34637770711055)) (node (lf 122609439695047) (lf 119854821228598) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121147479) (lf 1044959919126413348) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 918833285130780679) (lf 6789122477532624715798) (lf 1812127763)) (node (lf 103915996881045) (lf 139646432886828) (lf 8191291218610912624696) (lf 103915996881045)) (node (lf 191321265094732) (lf 1026932871938097228) (lf 191321265094732) (lf 191321265094732)) (node (lf 3326211) (lf 1022425980218163268) (lf 3326211) (lf 3326211))) (node (node (lf 10805747853) (lf 1135019265344110668) (lf 6936768489915630878746) (lf 10805747853)) (node (lf 12685107381) (lf 1144009971319881774) (lf 12685107381) (lf 12685107381)) (node (lf 135805189808295) (lf 1135026961187209306) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 6789194529629104635916) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1144052852743716988) (lf 7305766425083811184672) (lf 1368103)) (node (lf 127007486173379) (lf 918833287546896436) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 1022408384810631188) (lf 1957999) (lf 1957999)) (node (lf 3277151) (lf 8560009904213916385294) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 1153011674090078222) (lf 90119)) (node (lf 127004935774371) (lf 10603642924) (lf 7305793446681575456800) (lf 127004935774371)) (node (lf 4899528773) (lf 8412643138097551884340) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 1022421578950361108) (lf 8523735143) (lf 8523735143))) (node (node (lf 2885902347) (lf 10604306552) (lf 6789140490831622602772) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 1035941174596911182) (lf 8191291208715307974694) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 1144039658134208566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 1022420480646676518) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 981883683873701940) (lf 720658409925640214) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1035930175722176556) (lf 8560289150480558047288) (lf 9002857884217955877012)) (node (lf 69825364451407) (lf 1144026463994560588) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 140752723673156) (lf 3547567) (lf 3547567))) (node (node (lf 103364831690900) (lf 981897977390645326) (lf 1153018271965249562) (lf 103364831690900)) (node (lf 1564735) (lf 8486340039101441851438) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1035953266674679908) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 7674638245168773726220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1153022669206519822) (lf 1597575)) (node (lf 3825606697) (lf 1026916383156109358) (lf 1044923081460252704) (lf 3825606697)) (node (lf 13893197963) (lf 1026919678603984948) (lf 13893197963) (lf 13893197963)) (node (lf 111225344864161882050265136) (lf 1130506870629826582) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13758472331) (lf 125353251864620) (lf 8191147083631627206676) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 125354929684580) (lf 8191201142220318539824) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 918836586618650682) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056411) (lf 936845486160740400) (lf 2056411) (lf 2056411))) (node (node (lf 47832447000599) (lf 102263507337270) (lf 7231916392896497319958) (lf 47832447000599)) (node (lf 3825655849) (lf 113257214492716) (lf 1153035866433257532) (lf 3825655849)) (node (lf 1826977) (lf 1144026463994839116) (lf 1826977) (lf 1826977)) (node (lf 3244303) (lf 140752723886174) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592731) (lf 125353386082390) (lf 6125057710773940551712) (lf 122608365592731)) (node (lf 105015844126878) (lf 95665028513838) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108541542568) (lf 139646433427568) (lf 128108541542568) (lf 128108541542568)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3375485) (lf 8560226076996030562318) (lf 1613957)) (node (lf 3020251171) (lf 112160789856310) (lf 8560118002699601379364) (lf 3020251171)) (node (lf 114912724082829) (lf 981886979388424246) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 1022439171539320858) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581174406) (lf 95666437537838) (lf 7674701299961603538964) (lf 7600842271574581174406)) (node (lf 1466419) (lf 927837185984806956) (lf 1153030368069730352) (lf 1466419)) (node (lf 2007237) (lf 1144016568389910586) (lf 2007237) (lf 2007237)) (node (lf 14093884496544902529086) (lf 1022431476971077688) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 918836587625283642) (lf 846759199492243478) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 1135032458745249836) (lf 140750642446404) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 1035941171509903438) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1144034161046044762) (lf 1153012774809681952) (lf 1335331)) (node (lf 1441185969645944864) (lf 1144009971320356910) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056429) (lf 1022431474018287628) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 6789068429939049660430) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335897) (lf 9060614149) (lf 5903651739295679725588) (lf 335897)) (node (lf 90673421238059478307651620) (lf 102265185501242) (lf 6936768496512700645414) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 113257214492726) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566517) (lf 140752723378208) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 1135002772535476270) (lf 1153043560330412052) (lf 14026940559)) (node (lf 64324987297813) (lf 1135006070465789996) (lf 7305766438277950718008) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 102262635364410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099197104318) (lf 1022431477239513148) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120407194820755) (lf 1144016568860000314) (lf 1153049058022850582) (lf 120407194820755)) (node (lf 1548349) (lf 8412526041208705155118) (lf 1153049061915164752) (lf 1548349)) (node (lf 9003056068993060733092) (lf 8053981270) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8560009903114404757516) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 1135033558995271782) (lf 8191183119025716002848) (lf 88255274414894044026257412)) (node (lf 13758931139) (lf 8043618184630142189620) (lf 13758931139) (lf 13758931139)) (node (lf 7584194605) (lf 1022425976594284558) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 8191029986742780477454) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 1153012773601722382) (lf 155659)) (node (lf 8486285992611741450374) (lf 10603905068) (lf 8560172043696106668064) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9298086853637220974644) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 124804502618132) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 139648581034110) (lf 1153011674492731412) (lf 13624254603)) (node (lf 97318524477583) (lf 1144027565653999694) (lf 7010591507102250238000) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 8053981238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693419988264583272) (lf 1022431475763118118) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 98965107114036) (lf 6789140491931134230550) (lf 12013756563)) (node (lf 31339772698647) (lf 1144016568389681196) (lf 8560145037491505184828) (lf 31339772698647)) (node (lf 17114587355) (lf 9371927886321861476428) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 1044959921408114758) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 113258624057422) (lf 7231970438291049119770) (lf 88521357615255)) (node (lf 4228309039) (lf 9371783754641110941742) (lf 4228309039) (lf 4228309039)) (node (lf 62129454243913) (lf 1135032458745348196) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 1153018271025725452) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1153024868229808142) (lf 1335443)) (node (lf 11879653543) (lf 1135002774213197870) (lf 1153049058693939232) (lf 11879653543)) (node (lf 1679437) (lf 1035926877858742324) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 124804636835862) (lf 974965) (lf 974965))) (node (node (lf 43433863553039) (lf 7516553223) (lf 7010591491709087449108) (lf 43433863553039)) (node (lf 7583703087) (lf 126454441312358) (lf 7305766433879904206896) (lf 7583703087)) (node (lf 114912791199888) (lf 8412643141396086767674) (lf 114912791199888) (lf 114912791199888)) (node (lf 14020088513050675347548) (lf 999895880944042032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546404981246148614) (lf 8926183478) (lf 1153018271696814102) (lf 84023517546404981246148614)) (node (lf 8120639541) (lf 7516897324) (lf 1153049060572987452) (lf 8120639541)) (node (lf 2105553) (lf 113257751429198) (lf 2105553) (lf 2105553)) (node (lf 3178773) (lf 5903597691702104670220) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592719) (lf 8926462038) (lf 7010501426313609642016) (lf 122608365592719)) (node (lf 4228358201) (lf 981880383795314734) (lf 4228358201) (lf 4228358201)) (node (lf 893027) (lf 1022398488668962828) (lf 893027) (lf 893027)) (node (lf 3473729) (lf 8560172032700990390284) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3473789) (lf 8560289127390813863950) (lf 319495)) (node (lf 3959775267) (lf 125354929586230) (lf 1153024869706203172) (lf 3959775267)) (node (lf 130306155323533) (lf 102262634922038) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 1022408385615937568) (lf 2023603) (lf 2023603))) (node (node (lf 2214731791) (lf 927837189676056622) (lf 8560172037099036901396) (lf 2214731791)) (node (lf 12550840499) (lf 1035923578652311596) (lf 1153035865627951152) (lf 12550840499)) (node (lf 52232641470487) (lf 981886981401952314) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358953199) (lf 1130531062167699512) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1270064576834265106) (lf 102263641784378) (lf 7674701301061115166742) (lf 1270064576834265106)) (node (lf 105016045559979) (lf 1135033558256893996) (lf 8191291226307494019142) (lf 105016045559979)) (node (lf 64328745918533) (lf 1135020364117442638) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178785) (lf 7305586270103599759372) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 125353251962980) (lf 7231916398394055458848) (lf 12013838499)) (node (lf 4765294659) (lf 837768490630168628) (lf 4765294659) (lf 4765294659)) (node (lf 2056431) (lf 140752723214348) (lf 2056431) (lf 2056431)) (node (lf 3408207) (lf 8191020979543525720078) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187975) (lf 102265185673274) (lf 1153006176934510612) (lf 1187975)) (node (lf 26941189349415) (lf 927853684028194892) (lf 7010591501604692099110) (lf 26941189349415)) (node (lf 100949364581849158054887438) (lf 125351037157430) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980549813) (lf 846766896543399972) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879587985) (lf 1144009971924451374) (lf 6936669408524805292054) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 113254932594732) (lf 1153025970560024632) (lf 93091568025196665124454420)) (node (lf 122610245066907) (lf 1144016568390189114) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 1022439173821022268) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 112159112216652) (lf 7674566195271317061658) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 9371756733043346669614) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 139646433427542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 7231862344203410636812) (lf 3391789) (lf 3391789))) (node (node (lf 125906229436579) (lf 139647037456496) (lf 7305757417884556427296) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 837768494790950964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389501005) (lf 1044959917650018318) (lf 8389501005) (lf 8389501005)) (node (lf 3178845) (lf 6125039686479826386958) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 7231916388498450808846) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 10604118060) (lf 8191246169420499304480) (lf 1384489)) (node (lf 6107537483) (lf 98964100268084) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 1022401787874983958) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 98965106622508) (lf 1153012774004375572) (lf 11476885643)) (node (lf 105015105904783) (lf 138549069316182) (lf 8191183127821809025072) (lf 105015105904783)) (node (lf 62127843434573) (lf 139646433427510) (lf 62127843434573) (lf 62127843434573)) (node (lf 1693419988264484920) (lf 140752723427366) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1243006692703223812) (lf 98965107179572) (lf 1153011674626949142) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 1026932871938015276) (lf 8191237177614407335996) (lf 93696104730989123407855638)) (node (lf 17114587295) (lf 9298185946023162839116) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 1022439175163199568) (lf 3178765) (lf 3178765))) (node (node (lf 122606352326807) (lf 1135020364721520718) (lf 8560145018799807512602) (lf 122606352326807)) (node (lf 69823216705591) (lf 9298077843139431333934) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227497) (lf 9372081021903331885156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 7674674273965792755724) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1153029266276384782) (lf 1089541)) (node (lf 12416524453) (lf 918833290633904180) (lf 7674638258362913259556) (lf 12416524453)) (node (lf 51132458688525) (lf 98964100481076) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 1022408385213284378) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934074886) (lf 8053424135) (lf 1153022669609173012) (lf 9961593105863934074886)) (node (lf 7583703057) (lf 139648580960368) (lf 8560145030894435418160) (lf 7583703057)) (node (lf 6107586627) (lf 9298086856935755857978) (lf 6107586627) (lf 6107586627)) (node (lf 114852565098911132447113276) (lf 140749300326448) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86871553228934) (lf 9060614198) (lf 828744800982728726) (lf 86871553228934)) (node (lf 1515700) (lf 1026940568519524396) (lf 999903577189875774) (lf 1515700)) (node (lf 140752388227232) (lf 981897976518230094) (lf 140752388227232) (lf 140752388227232)) (node (lf 3293461) (lf 5903624713299868942348) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627843104910) (lf 139646903238742) (lf 1153011675298037792) (lf 8191210140627843104910)) (node (lf 4228325409) (lf 1026916380069101614) (lf 4228325409) (lf 4228325409)) (node (lf 909411) (lf 1022407284762116108) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 1153035863212032012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3383707) (lf 5903633724897170210836) (lf 1368199)) (node (lf 12550758563) (lf 138549069316150) (lf 8560172045895129923620) (lf 12550758563)) (node (lf 1062963875027697804) (lf 112155958018102) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 1022420480244023328) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 1153030366190682132) (lf 3288473613)) (node (lf 12550824083) (lf 1144009971319816236) (lf 1153043562209460272) (lf 12550824083)) (node (lf 12618104422856248573974) (lf 1026922977138868282) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304358887615) (lf 140754334187576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550660251) (lf 1035930177802911802) (lf 8191246163922941165590) (lf 12550660251)) (node (lf 105015911276715) (lf 139646433361964) (lf 8560289158177139441734) (lf 105015911276715)) (node (lf 130307766132933) (lf 9372081009808703979598) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326241) (lf 6493974566855176880140) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 1135032459349426276) (lf 8191147090228696973344) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1026919677798301748) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 1022405085873045518) (lf 1859755) (lf 1859755)) (node (lf 3211601) (lf 6051207674188580175886) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 119857371365381) (lf 6936696429023057936404) (lf 1384593)) (node (lf 34637904994319) (lf 1035940075085283404) (lf 7231970444888118886438) (lf 34637904994319)) (node (lf 131405666967751) (lf 1026940568519524406) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 1022425978070679588) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 837768495797583924) (lf 6051252714582900473878) (lf 1204243)) (node (lf 99517816152213) (lf 7516635180) (lf 8191246182614638837816) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 927853680941187148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 124807321190462) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 112159246647372) (lf 1153011674895384602) (lf 10403094669)) (node (lf 8389107765) (lf 981880382318624814) (lf 8389107765) (lf 8389107765)) (node (lf 131407277777063) (lf 9371972930014716657754) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 7674593209172499939340) (lf 3359023) (lf 3359023))) (node (node (lf 8412526037914533249156) (lf 139646903238776) (lf 8560136014899087638560) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 918833285802065972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 1022401787740766228) (lf 15906676941) (lf 15906676941)) (node (lf 3342685) (lf 7231844330904412749838) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 6936804512115580141582) (lf 1597573)) (node (lf 7046766631) (lf 918829992099020846) (lf 8191291205416773091360) (lf 7046766631)) (node (lf 14698520779) (lf 981883682330198068) (lf 14698520779) (lf 14698520779)) (node (lf 62129722499121) (lf 1022413882503069718) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652990688889487364) (lf 113258757996588) (lf 7231916391796985692180) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 119857371545690) (lf 7231970450385677025328) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 8043699252721969889338) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007707) (lf 1022420481317765168) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 1135006071204577332) (lf 8191102048734865047574) (lf 12147925139)) (node (lf 1515577) (lf 1135019264605519916) (lf 1153030368875036732) (lf 1515577)) (node (lf 140202699514015) (lf 112158240014412) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293453) (lf 127558583386204) (lf 3293453) (lf 3293453))) (node (node (lf 105014032031895) (lf 119855693643862) (lf 8560226083593100328986) (lf 105014032031895)) (node (lf 105015911243935) (lf 9298086850338686091310) (lf 105015911243935) (lf 105015911243935)) (node (lf 108807751488355205487591464) (lf 1135033558257041510) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473723) (lf 7674692288364302270476) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3473785) (lf 8560181040999756775438) (lf 565253)) (node (lf 15637881001) (lf 98966650683444) (lf 7010591500505180471332) (lf 15637881001)) (node (lf 51132727140365) (lf 1144013269855305780) (lf 51132727140365) (lf 51132727140365)) (node (lf 679987) (lf 1022420479841370138) (lf 679987) (lf 679987))) (node (node (lf 113811198828687) (lf 139646903238700) (lf 8191201126827155750932) (lf 113811198828687)) (node (lf 97318457376912) (lf 810743593928343596) (lf 8560172052492199690288) (lf 97318457376912)) (node (lf 14698569923) (lf 1035930175722405946) (lf 14698569923) (lf 14698569923)) (node (lf 1153060609606910140) (lf 846777891659677752) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214797333) (lf 138547525812278) (lf 7010609507207108591638) (lf 2214797333)) (node (lf 1531963) (lf 1144034160575987756) (lf 8560181070686570725444) (lf 1531963)) (node (lf 811075) (lf 1026933972255146062) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 158331889188880) (lf 119855828041818) (lf 7305658338692754096160) (lf 158331889188880)) (node (lf 4094042145) (lf 1035923579323858990) (lf 4094042145) (lf 4094042145)) (node (lf 614443) (lf 846753702403866636) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 5534689832924518449166) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204805) (lf 3506559) (lf 6936651393026784149524) (lf 204805)) (node (lf 26941055082509) (lf 102265185288250) (lf 1044925280483508260) (lf 26941055082509)) (node (lf 52232238784587) (lf 112158239719478) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389599349) (lf 1022431475360464928) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 95666572230702) (lf 1153035863748902932) (lf 5436219409)) (node (lf 33538930286629) (lf 927840484519739436) (lf 7674692312553558081592) (lf 33538930286629)) (node (lf 51133398278171) (lf 1035930176393625658) (lf 51133398278171) (lf 51133398278171)) (node (lf 140203773386943) (lf 1022424880169648188) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550627467) (lf 102263507845178) (lf 8560226081394077073430) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 6862999539014284247086) (lf 1044949469739319376) (lf 9224227824150620029082)) (node (lf 130307497435301) (lf 1144034160575987798) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260709) (lf 7305631306099873546252) (lf 3260709) (lf 3260709))) (node (node (lf 55528894341157) (lf 126452763590758) (lf 7010591498306157215776) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 1144013269854765108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 1022418280012775438) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 6936651389728249266190) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1812045835) (lf 126454441500774) (lf 720657310414012436) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 1144026466142371916) (lf 7674701309857208188966) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 1144034160575987766) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 140752723410980) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 918833289090400308) (lf 6936696430122569564182) (lf 5570256915)) (node (lf 6936804533563976614036) (lf 918836583665713196) (lf 8560226100085774745656) (lf 6936804533563976614036)) (node (lf 191323345494092) (lf 1035940071327055948) (lf 191323345494092) (lf 191323345494092)) (node (lf 3416479) (lf 1022431477776384068) (lf 3416479) (lf 3416479))) (node (node (lf 12684894357) (lf 1144026464464650316) (lf 7010555466210603302938) (lf 12684894357)) (node (lf 139100906021045) (lf 7600896323561772761134) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 1144034160576168026) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 6936768482219049484300) (lf 3522863) (lf 3522863))) (node (node (lf 56628540203047) (lf 1144052852273938439) (lf 7674701306558673305632) (lf 56628540203047)) (node (lf 113263053914246) (lf 918833288083767348) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584211047) (lf 1022413882368851988) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 1153009475066789902) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 7305658328797149446158) (lf 155655)) (node (lf 127005338443943) (lf 102265185058860) (lf 7674728328156437577760) (lf 127005338443943)) (node (lf 5436416071) (lf 8486430114392524308532) (lf 5436416071) (lf 5436416071)) (node (lf 7449927759) (lf 1022424877485293588) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 138549069389948) (lf 7231862348601457147924) (lf 9597722763)) (node (lf 105015240155307) (lf 113260301779022) (lf 1153035864956862502) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 126451354222646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 1022421580158320678) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1026919680013271092) (lf 8191075027137100775446) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 102262098051116) (lf 1153043562746331192) (lf 9002857885867424645268)) (node (lf 69825364418639) (lf 981896876469731404) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 1022431477910601798) (lf 3383707) (lf 3383707))) (node (node (lf 103364831690892) (lf 981897977524863054) (lf 7674674281662374150170) (lf 103364831690892)) (node (lf 4228341815) (lf 837765195719196718) (lf 4228341815) (lf 4228341815)) (node (lf 62129454243941) (lf 9298194966416557129828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 792710506405560332) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3539313) (lf 7231970431693979353102) (lf 1204363)) (node (lf 7046832169) (lf 1035923582410866734) (lf 140748226527264) (lf 7046832169)) (node (lf 14698504387) (lf 1026919679140855860) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 1022424877619511318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758505101) (lf 125353386082348) (lf 8560081965106489327636) (lf 13758505101)) (node (lf 1450033) (lf 125354929750116) (lf 8560136023695180660784) (lf 1450033)) (node (lf 14027448525) (lf 9298077849736501100602) (lf 14027448525) (lf 14027448525)) (node (lf 2056379) (lf 1022431476434206768) (lf 2056379) (lf 2056379))) (node (node (lf 47832446984211) (lf 112159112134710) (lf 7305703369191469744150) (lf 47832446984211)) (node (lf 3825655833) (lf 113257751363628) (lf 999902477678247996) (lf 3825655833)) (node (lf 17248805073) (lf 9372081008709192351820) (lf 17248805073) (lf 17248805073)) (node (lf 3260687) (lf 140753059471464) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 126452897726550) (lf 6493992592248802672672) (lf 105014031999119)) (node (lf 139650796044462) (lf 95665565384750) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638249640) (lf 1144052852273938544) (lf 15638249640) (lf 15638249640)) (node (lf 3375425) (lf 8560145011103226118156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1153035863346249742) (lf 1105927)) (node (lf 3959791659) (lf 113260301500470) (lf 1153022670682914852) (lf 3959791659)) (node (lf 112713566560397) (lf 1026922976333217846) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1044959918455324698) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574514024582) (lf 95661135872007) (lf 8560145015501272629268) (lf 7600842271574514024582)) (node (lf 3691421747) (lf 95663283355692) (lf 936845485690978352) (lf 3691421747)) (node (lf 1613973) (lf 8412697184591615311930) (lf 1613973) (lf 1613973)) (node (lf 14093884496544902398014) (lf 124806918537272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707979) (lf 927843786745823290) (lf 8191201127926667378710) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 1144039658134208556) (lf 1153043563551637572) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 9298194954321929224270) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 6493929530858903093260) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1144034161180262490) (lf 6789194540624220913696) (lf 2617548835)) (node (lf 1441185969377509408) (lf 1135002771931463726) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1941707) (lf 124803965747212) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 7010429358823966933006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598041) (lf 98966650806324) (lf 6493947549655459119124) (lf 598041)) (node (lf 90673421238059478307651596) (lf 102265185566778) (lf 7010555472807673069606) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 1135020364117164086) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852564533) (lf 1022408385884373028) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 1135002771930857479) (lf 1153049057888632852) (lf 10805715085)) (node (lf 93089501971846011145191444) (lf 1144013269854748716) (lf 7674701319752812838968) (lf 93089501971846011145191444)) (node (lf 104576584825608357357895706) (lf 1135009369001164858) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9408965512754617893054) (lf 103360737542204) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102815008776331) (lf 1144016568994218042) (lf 6493974574551758274586) (lf 102815008776331)) (node (lf 4094124085) (lf 810743597954924590) (lf 140752387293276) (lf 4094124085)) (node (lf 9003074083391570215076) (lf 138546787516502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 1153009474932572172) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414894044227608580) (lf 138547391594608) (lf 8560118000500578123808) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 8412553066105004310580) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501029) (lf 936826794463068174) (lf 8389501029) (lf 8389501029)) (node (lf 3391835) (lf 1153003977508569102) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3539303) (lf 6789194530728616263694) (lf 286731)) (node (lf 1035920284480454790) (lf 119857371365420) (lf 1153029267484344352) (lf 1035920284480454790)) (node (lf 7047094345) (lf 9371873829932193398836) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 1022439171136667668) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 95666437472300) (lf 6494001592850987663380) (lf 10403045515)) (node (lf 105015240155279) (lf 119857371365462) (lf 7231952435987167510576) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 138546787516470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466164280) (lf 124805710577702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 98964099989509) (lf 6936714444521079078934) (lf 14161240211)) (node (lf 34638307680279) (lf 927853678659469356) (lf 1153025970828460092) (lf 34638307680279)) (node (lf 14967070879) (lf 8486529206778466173004) (lf 14967070879) (lf 14967070879)) (node (lf 3260681) (lf 140752723689542) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615247) (lf 113258758275150) (lf 7674692296060883664922) (lf 88521357615247)) (node (lf 8523341879) (lf 918829987267182638) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243881) (lf 1144039658134306916) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424567) (lf 6936804511016068513804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3473779) (lf 7674701296663068655630) (lf 1597587)) (node (lf 12416524455) (lf 1144009973467955246) (lf 6789194542823244169252) (lf 12416524455)) (node (lf 51132727140427) (lf 1035926878395613236) (lf 51132727140427) (lf 51132727140427)) (node (lf 958563) (lf 1044959918186889238) (lf 958563) (lf 958563))) (node (node (lf 9961448974183116652550) (lf 9060614188) (lf 7231952420594004721684) (lf 9961448974183116652550)) (node (lf 7583703085) (lf 126454441377894) (lf 7674701315354766327856) (lf 7583703085)) (node (lf 1728595) (lf 8486430117691059191866) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 1022439173015715888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86871553228934) (lf 119855693643830) (lf 6936804516513626652694) (lf 86871553228934)) (node (lf 8120639513) (lf 8053768236) (lf 891817185998585918) (lf 8120639513)) (node (lf 1712289) (lf 1135020364117229646) (lf 1712289) (lf 1712289)) (node (lf 3195157) (lf 6493893502061884063756) (lf 3195157) (lf 3195157))) (node (node (lf 7010483411371519295630) (lf 9060679766) (lf 7231862355198526914592) (lf 7010483411371519295630)) (node (lf 4228358193) (lf 981880384332185646) (lf 4228358193) (lf 4228358193)) (node (lf 1007725) (lf 1022399588180606988) (lf 1007725) (lf 1007725)) (node (lf 3522881) (lf 1153029266142167052) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3506557) (lf 1153043559927758862) (lf 581639)) (node (lf 11745452195) (lf 126454441230390) (lf 7674701308757696561188) (lf 11745452195)) (node (lf 130305886822541) (lf 1135009369000722486) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 1022413883174158368) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 95666437799982) (lf 7674737328758622568468) (lf 3288473615)) (node (lf 12148170915) (lf 95665028186156) (lf 999895880608481328) (lf 12148170915)) (node (lf 52232641372183) (lf 9298140900131284402234) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358953183) (lf 140749837197368) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1270064576834265098) (lf 981886982408585274) (lf 855766398747000854) (lf 1270064576834265098)) (node (lf 105016045559963) (lf 1144040757645852716) (lf 8560226107782356140102) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 1144027563506401358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 8559964867118130970636) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 125351842578439) (lf 7305703374689027883040) (lf 11476983971)) (node (lf 5570601027) (lf 918833285130797108) (lf 5570601027) (lf 5570601027)) (node (lf 1958091) (lf 1022398488803180558) (lf 1958091) (lf 1958091)) (node (lf 3440975) (lf 8559955861018387841038) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384583) (lf 102265185689658) (lf 6051252713483388846100) (lf 1384583)) (node (lf 26941189349391) (lf 112160789938252) (lf 7674674288259443916838) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 7516897334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007269) (lf 1022420480512458788) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 98964972421172) (lf 7674539171474529533974) (lf 14027071633)) (node (lf 103916265447603) (lf 5771804716) (lf 7674728341350577111096) (lf 103916265447603)) (node (lf 1126021967331868874) (lf 9372080998813587701818) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195139) (lf 1044938474623098940) (lf 3195139) (lf 3195139))) (node (node (lf 10805797013) (lf 981896877879017548) (lf 720660608948895770) (lf 10805797013)) (node (lf 68723570860085) (lf 837765192095285294) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 1144052852273938518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 7674584201973245181964) (lf 3440941) (lf 3440941))) (node (node (lf 125906229469349) (lf 138547391594616) (lf 7674692299359418548256) (lf 125906229469349)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 140752723230734) (lf 8389500973) (lf 8389500973)) (node (lf 3195229) (lf 6493974567954688507918) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7674638246268285353998) (lf 1138821)) (node (lf 2751782949) (lf 10604183596) (lf 8560181050895361425440) (lf 2751782949)) (node (lf 6107553867) (lf 1135006070466068532) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 1022405086409916438) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 102263507337260) (lf 6789194534027151147028) (lf 13624369291)) (node (lf 105015105872015) (lf 139648580960342) (lf 8560118009296671146032) (lf 105015105872015)) (node (lf 62127843434569) (lf 1144052852273938486) (lf 62127843434569) (lf 62127843434569)) (node (lf 1693419988130267192) (lf 828759095103651888) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10182836929063844724740) (lf 1135006070465789957) (lf 6936723451720333836310) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 1035940071326973996) (lf 8560172059089269456956) (lf 93696104703966975552176150)) (node (lf 140202699612367) (lf 9371972922318135263308) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 1044959922079203408) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282383) (lf 1135020364855738446) (lf 7674728324857902694426) (lf 105014166282383)) (node (lf 69823216705583) (lf 9371864819434403758126) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642313) (lf 126451891175526) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8560117989505461846028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3408249) (lf 7674737325460087685134) (lf 106501)) (node (lf 15637749925) (lf 927840489888661556) (lf 8560081973902582349860) (lf 15637749925)) (node (lf 51132727140421) (lf 1135006070466281524) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 1022413882771505178) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 9060679724) (lf 7231970434992514236436) (lf 96217938927759)) (node (lf 91882494582086001678942224) (lf 138549069316216) (lf 1153025970023153712) (lf 91882494582086001678942224)) (node (lf 1794259) (lf 9371873833230728282170) (lf 1794259) (lf 1794259)) (node (lf 141304224653501) (lf 140752723509296) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 8926462006) (lf 8191183113528157863958) (lf 1677910037)) (node (lf 12416614568) (lf 119854284357676) (lf 140750239793214) (lf 12416614568)) (node (lf 1859683) (lf 9298140911126400680014) (lf 1859683) (lf 1859683)) (node (lf 3326229) (lf 6051198665889813790732) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627843072142) (lf 139647037456470) (lf 6494001599448057430048) (lf 8191210140627843072142)) (node (lf 4228259873) (lf 1026916380605972526) (lf 4228259873) (lf 4228259873)) (node (lf 909387) (lf 1022408384273760268) (lf 909387) (lf 909387)) (node (lf 3227973) (lf 140746884349964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 3408255) (lf 6124994653782087483412) (lf 1630343)) (node (lf 12550758539) (lf 139648580960310) (lf 1153030367264423972) (lf 12550758539)) (node (lf 1062962225558880396) (lf 981896874993221686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1022421579755667488) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1035923580733145134) (lf 936830092528189460) (lf 5435957261)) (node (lf 837768498751226002) (lf 98959670804524) (lf 1153049059767681072) (lf 837768498751226002)) (node (lf 1794139) (lf 1026922977675739194) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 855787289937690684) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14698143899) (lf 1035930177937129530) (lf 1153030366324899862) (lf 14698143899)) (node (lf 105015911276699) (lf 138546787581996) (lf 1153043563685855302) (lf 105015911276699)) (node (lf 130307766132901) (lf 119854284357718) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178789) (lf 6789122472035066576908) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 1135032459483644004) (lf 8560081971703559094304) (lf 1351717)) (node (lf 14161600707) (lf 98963563135028) (lf 14161600707) (lf 14161600707)) (node (lf 2056363) (lf 1022407284896333838) (lf 2056363) (lf 2056363)) (node (lf 3244369) (lf 6124994650483552600078) (lf 3244369) (lf 3244369)))) (node (node (node (lf 92368641507460) (lf 119857371365383) (lf 7010483405318030360596) (lf 92368641507460)) (node (lf 25841409253391) (lf 112160790151244) (lf 7674692302657953431590) (lf 25841409253391)) (node (lf 114912858267791) (lf 1035947767908483126) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 936838889090973732) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 918833285130780677) (lf 6125039690877872898070) (lf 1543675923)) (node (lf 103916265447589) (lf 8053506092) (lf 8560181064089500958776) (lf 103916265447589)) (node (lf 9224371956382669815962) (lf 927853681478058060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 1044959920871243838) (lf 3293443) (lf 3293443))) (node (node (lf 12684845205) (lf 112159112495180) (lf 8560036932408750424090) (lf 12684845205)) (node (lf 8389107757) (lf 95665028251694) (lf 8389107757) (lf 8389107757)) (node (lf 135805324288199) (lf 9371981937213971415130) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408175) (lf 8560036924712169029644) (lf 3408175) (lf 3408175))) (node (node (lf 1026919682161262724) (lf 139646433427463) (lf 1153024869437767712) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484301) (lf 1022405086275698708) (lf 16980484301) (lf 16980484301)) (node (lf 3162463) (lf 7674566188674247294990) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 7674674275065304383502) (lf 1138823)) (node (lf 3288670245) (lf 927837191353778222) (lf 8560226086891635212320) (lf 3288670245)) (node (lf 13758980235) (lf 981883682867068980) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 1022418280549646358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 8926183468) (lf 7305703368091958116372) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 119857371611226) (lf 7305757426680649449520) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 8412634134196832010298) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 1130506872374657072) (lf 1007675) (lf 1007675))) (node (node (lf 1220755) (lf 1144013270325116980) (lf 6789194535126662774806) (lf 1220755)) (node (lf 3825655861) (lf 1144026463994478636) (lf 936852082760745020) (lf 3825655861)) (node (lf 1144036915530023070) (lf 1135019264605814860) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326221) (lf 17181728860) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076311) (lf 119852807929863) (lf 1153035864151556122) (lf 122606218076311)) (node (lf 140200551866543) (lf 9371873826633658515502) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608659625) (lf 1144040757646000230) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506491) (lf 8560136003903971360780) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3539321) (lf 1153030365788028942) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1135006072748081204) (lf 7231952429390097743908) (lf 8560118009301034123428)) (node (lf 51132458639373) (lf 9372080995515052818484) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395718072385586) (lf 1022424877887946778) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6420178585566483398790) (lf 139647037456428) (lf 8560136008302017871892) (lf 6420178585566483398790)) (node (lf 11879694480) (lf 95661135872044) (lf 1153029268558086192) (lf 11879694480)) (node (lf 14698569875) (lf 102262098280506) (lf 14698569875) (lf 14698569875)) (node (lf 1139548161054703804) (lf 1022420481854636088) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410069) (lf 139646903238710) (lf 7231970436092025864214) (lf 3825410069)) (node (lf 33539064422427) (lf 1035953265466703916) (lf 1153030369411907652) (lf 33539064422427)) (node (lf 811043) (lf 1026933972792016974) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 8559955859918876213260) (lf 3277079) (lf 3277079))) (node (node (lf 10805829777) (lf 119855693889626) (lf 7674593220167616217120) (lf 10805829777)) (node (lf 3825606689) (lf 1035923579860729902) (lf 3825606689) (lf 3825606689)) (node (lf 109412288176133264657432618) (lf 1022421578413490188) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 5903624714399380570126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3539327) (lf 7674521155976508391444) (lf 204817)) (node (lf 33538393350157) (lf 981886983952089146) (lf 1153043561404153892) (lf 33538393350157)) (node (lf 44535523139599) (lf 1135019264605519926) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121131109) (lf 124805307924512) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 95666438078510) (lf 1044916484390486036) (lf 9731956877)) (node (lf 33538930286613) (lf 1026919677798285356) (lf 8191201146618365050936) (lf 33538930286613)) (node (lf 51133398212635) (lf 1035930176930496570) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106334) (lf 891816086956720188) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14698111115) (lf 102263642062906) (lf 1153035863883120662) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 7527082325669036064814) (lf 140751447752784) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 125351842578518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 7674566187574735667212) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 126451354222599) (lf 7231952427191074488352) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 7527109350565335220276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194661) (lf 846754801915494414) (lf 7584194661) (lf 7584194661)) (node (lf 3408215) (lf 7305586271203111387150) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2885787659) (lf 10604290160) (lf 8191075026037589147668) (lf 2885787659)) (node (lf 91277957880799342247591950) (lf 113260301566030) (lf 8191210143922015158310) (lf 91277957880799342247591950)) (node (lf 122609439694991) (lf 1035953265466703926) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523800679) (lf 1022413883576811558) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 927840488345157684) (lf 7010483406417541988374) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 102260353220652) (lf 1153035866164822072) (lf 9002857885867424759972)) (node (lf 1826911) (lf 112157702930508) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 124807723843652) (lf 3449251) (lf 3449251))) (node (node (lf 12684894349) (lf 1144026464598868044) (lf 7231916395095520575514) (lf 12684894349)) (node (lf 16980091067) (lf 837765193974366254) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394278) (lf 1144034160576233562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 7010555458514021908492) (lf 3260721) (lf 3260721))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 8191210140623480274976) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 9298077846437966217268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523751535) (lf 1022418280415428628) (lf 8523751535) (lf 8523751535)) (node (lf 3375461) (lf 6493992582353198022670) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p38266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afaa14c8570dfa1f9c4298707108a13e4356863109c550762ff940d8d361b129c3c2af0c4d0a161428a3ca55b05845fe84f9183d0a16a068569122a0a149c386a7255a0944a0b54198a8219a42f98560a81b24542b48285255a4e1c353820d039e505a956c39d04210a1633f85ff0d36081c0fd822d28860a145b48eb3a8521b123bec6a7282d0a1605e8251073a0a82103c285187a510c1038c3b0efa17bc5714799a826214a3bec5c10b965034118822b040e30ec3698285187a50e434c85fb0d8a214c38388450d5e1de61bb8ae28da7196c3318561184d0a161038c3b281a08b403a85fb03f6245430b86190c22302c61a8b69185e17845ec8213005200c406183ff071a0a145f686d30e0b0e8451e46d3986a18645b4861718160ab480992ad08d24adc36992b2850b1a1c34c824b05960a141a0846786e22b8a142c53b0f321e7437e87010eee202440c82850ae2119c2df445f8e0a1df2103c20715c509fe30d8c0a840f081c13f9439187909fe1038611285a30ba103d40d045608c4a0e8c270bd614e411685fb03f6081c61e86170c3218446058c3516d230bc12182ab287e3acc2b788071012202c38386fd0dfe207440b87790c4a16fc22f827e840f30d434d940d045608c4a0e8c270bd617ec15794430d8a214c42d87070e0220743bd86232832161c5b48207185d510e1c78bd8a86f1a6ca1b544187720c4aa1ac83b101550662fd81fb28315096125827ca843090c155827ca81b07eca0681c9284a307ca1a8b690412186c30c8c0b187a1414a10541ba83615baa1fc5850b0e50746135421986a30bc33f853b0bf61b0c42c86ff101615bc2c38c270cde50829c6d38d0b7d50f61f98570a86b09aca1a8c3d122a1844108543b901a20943f15435a84a307c34e81fb287250d427f85051816184c6178c35055a0e4429d85fb0b9e1b14429885910b61c1c37f8701103a202c3bd857104fa0a0c1f785b30156121c2488626a8731a0c5ec5435a86a30d2a1bc24307221b2c42d87010ef60aa413e5435a84a307c34e85fb03f62f641cc86830d9650a642d87010ef65066a0c824315c55096a0681d1284a30bc30a86130c222da46058c3d285250ce2878a3ca85f0b2c1a05429a84e2f64341869b285217ec36588570dfa1e6425b8bd90b9e173427b8143285e2fb4a18c16b147950be12582cb06915096a12942d8d0e2f62a10c5cb0b825082a12c569284a309c2d3942ca84b509461d8c350bc214ec2fd81fb0b0e198c2b788070e0e1ffc40e88450aa2178434c85fb0d5e188c12d8ae2a85b50340e485cb0b8219bc2b054258a7650340e881c90bf607eca12856f0b0a5074613942b8b0e30d2a0ec5cb0b825072a14c5d10b9a50a2a12c80b0dfe2164a125429870a0e5c51e8bed02d60d8aa13c507182950962fd85cf0b9a172c2e084b70cd6196427786b90d9e13fca11cc3d0d871a6c36154218b4e1582a06c9152819506e34d941aa83f19ac35c541d8cd21582a0dc80b0dfe21643615419855a09f2a0bc15506c550563f2941390aa2112a08c8250ef5503e3bd882510b550361058615041d502e02a820b0c2a4f3aa04c81b0e1d501e1e883fea80b0114046844701510c1e021822b039207d217ec2fd0c8e0c1aa01c055045a0a2c105414f8e5e0536421874e820b053c006814c820704140818658a8030b341ad53ffa7fe471c11491d6a7ff089411391e6a7fb010403b53dd8af24f729fdc1c903e607c43388300a7f307240f953f78ce60c029fac05707aa10641fe53f38a8215141f653f1a7d24834205921ea7df4fbc2038405240d4fbe908840b24094fb672d84071cb94fae9f59217080a48329f5c409081a481223dc47b07aa0ff29f4c40f081a481a9f3c01100020f728d2c219043e46929f2d3e52386085c8d953e5843a088c8d253dd80aa4f729f1c2270446469a9f0c055045e01da9efc3a50c320ea283ac17502f241d29eec20f006210029edc05700ed4f6691693d78c3e48829ead1d50dae47629e9c5430d461a2c32c53d182f605fc182475990861d629e7c22b00aa072410753cd845608c492253cb8516015411682108f7f21043df53c9908a1c1c3cb8829068216ec31f53c78b5a16cc31f8341278b20b441d879aa78712dc9d3c6a50a164e9a0b4c61b091d05960b2816900654f0642a8796a77f1a6c165868306924e7c36253bd8dfa215a9ddc65709ed4dbe9b784f68aa714e433385eb0aa54ee61668304a76f1a8435f53b583660a3c0d853b38a82157a9d8c35d06be191c2e486bea75f1cf44198724a75b12dc27853ab824206129d4c69b0c16105c361863709c51ebe38287aea74f108c27753a58a820fac2b353a38cca17bc1bc86aea7431a6c9d0539b8d364e6c3838845272e1e6437e885727431b1c364862d0b561aba9cbc3430c664e5a9cfc857273b21243cc539b8d361e5c42983430c721b1a9ccc2c90681154e0ee8552a72f0d142d986aea72b1a6c3f287e70e0e1bf442288570d5a16ac36153938d36183412186c5272316fc9c7c857271b212440b538b8cba17b4357538985960d1a9c3c2d3041d4e1633d93838cc20cb43485381855218341c883c10d8a4dfe3d3937d90aa214a9bdc5ef06ee1aca9bcc12106014dde33586bea6eb13d432b8360a6e712dc27a537189ea4dbe25e84bf00654db6125824715a1) (ReplayFast.packedGroup 6 0x1b4c60f869d050a0afc1c29499066a2f64983947710a61c1c40e81c10a6a48ac24883bf186a17843135499a92a0eaa3cac7fd0f29525e25884d2a92b0a1435387050dc9524e353839f0dc95236383876aa90319341ad54738bfe1b0aa16c37f2859518e40c85bea85b0a14a4046d382c21b4aa14c6990d021b1a759c6a70cae0b4c16a8eb309ed4c9e353932709e14eb6353816109e613c42ec93278cae0d8a142c285183e058414286d3183d211e37e8846a307125431346d38d4e4eb235fc69d082a17b4a1442858d3a0afc57186bf17fa10542f88285285a4c9a142cae30d7e2ff42f8869d2306050c3698c3d259e1a9c2e085c928c60dfc2f98c3506c2309c2ff8285055e193436488530e0e207431185850b0e51ca993cc3b09f24c9c1b286b3108a1c1c3f29461a91a138a993c2bf06ee4c9a35fc69d2306050c3698c3d15c64b3c35f85f70dd54b3e15f86a70a82150c2ea8655184e30bc1b085eb0cfe18141b2837f0d8630ec42986630e0e211435746bf95c61b4c61e918302861a74a2694930d7e30ec2f7837728c21b2235fc2bf0d4e0dfc61a86bf0de6191c967836104a20aeaa49c6d3187a51348c181430d3a1a9c26f946306fe30d435f86c90bca191c334885706c2309c37e82410a72205c2df54638da61baaa2ac0a700ed513635385fb0c1618346058b6908323abe12885da8da7460c0a1869d057e1ba461a8c3b289a17848c88b69055a515427c84df17fa2b8c15d837704863abc75685bf102a1c1c3b5881d108a099431194470d5e075c2c286d2a8ab460c61a814328c646463538251073e1864373864d06c5460e8c89455230630f2a31cb69055a0afc15d92cea30730d415f86f3147a460ca315491817a122aa45c3eb08a15156360919128aa1aa4375546fa8de1f828c8c69d057e1a9ca458c3d232230ec9bb8c350bee17fc5fe86c9082a215c37e87e7291f13aca46c4b11829464615f8ae306ee51ac8c8548b857e1ba4a448c3b186a2da4156948aa30709441a982bb2305522e57182bb06ee4a92a44c6a704a20e7c30c835b0c9a1b9aa43c8550fc9513635385fb0bfa180c6178b690d160e7c37344e78d3a139c27285b728991b2615f94430d91521634d86c8a9070dfca40c6a728ff19ac35d547da8ee2f62a3dc60b0d914ec635393b0a8f3211c42487a8a8ef1a0c36354758d32214c42b87070dfa21143f384e709ca16c431886ac826b041c09a546382aa081a93fcbd9071e4ce2103c2bf0d4e0e841b1864d27762f6410386190c222da493f8c2ea84f131c0c2527f83fa0e3493f5417897212ec01953bb8d4e0e8437342bfa776095c12a85d909fe1a9c48a8911057e307c0b0936e857f0afca318c3c857f4eec12882550ba21a9c3828b6915c613fc48a86e70d162f64617821303fa0aa41c6926705770afc03a82baa7774eeca138c3d09fe1a9c51e83a10dce1934a0b53bb982a509c61e84ff0d4e173c30b8c0b0a02307c51e816b07424eec1b154738afe30ba3bcc7790d6551c6306869b0d060e64362546f90762162a36c425084200caa18d431183d51ae0aa8a3ca8d31a6c35694678f32519634d867f0c0a1b122b8c53b0ae1509ea138c0b2786307ca31c503182951863cc86b2a8bf0e7c370545d846208ac2b0545b8a86151c1065459a7221b0aa2bc707102a16fa3f4c5bf108a215440a47038e061fa2a2ac37f1875513e2f684f90a0a1a6ca0d86ad108a1c1c3f288532751506e28284170c161a6c31686310d860c64271540f90921f9a142c911050a072411581f0a77b10a4759523d873a28f2759c4270065106e20f841b00650c669de87e6850b07ec142831904a22b8c5b485ff0d36509c1c886c9281e508218cc31915c514de16a803286330a142ff9427122607ec1428eb3284e14dca2785ff247a50e418c523d90a61c1c40e85e50a72506a18cc8530e0e20741428eb317fa48f460f944f0d4e081c0fd94270a6e176c20d841f082e17942ff83192837309c33785610b0a514a18cc5ff10ae1bf440b85e50d3616fc1218b6910b21bfc40588530e0e211435381fb122a2444a0d8c2f041200cc16a815906c20d941bf83191875514e1578622a837161c2b745378bfe14dc2a08543184e30bc33f858728355146a1a8858a89f2ff4a1385e50bfe1a6c48985f71876214c383884506ee511aa26c6370d8548f60b0923ca89715142a38032a88f17dc2fa8c3b0632309a91eceb317fa107435393729d6717942ff8495055e189c40e870710a6243c60a4913a8721b0a487c6810a0e1b0a3e4c8250f911be60b1816700650a1614286f3855e2b8a18cc6630d5d0a1610386a718160a1461785431d662da4128944d0d3617fc5ec838f0d061b1442c86ff0f1e214c3838845103a1e9c19a8209288e07ec18c86230c4e161491e944f0de60d6c1af864d289615f2379cb6904a2103c2c286a7181630bc2a1944d0d36244c4878365078a036c035870d0e221bcc37c87d71026166c2a480db06ca127c1bf842d187617e436986aea89f1a9c16a815906c551362ee85e30bb610645fe544b922a24441fd803302ce28f2759d4391d6551264238849103d3ace1c885ff0d3607ec759523d8452088c91e54478bfe1a6c0fd8385147a0e745b48bd90d063aca18cc327063204e41e35445a6fa2072a1fc855103950b633586a706fe)) (q (ReplayFast.packedGroup 6 0x18042ee853915c6091c34f85bf102a215440e86210b0e30bc2c28819104a216c2e185c1259e0fbc2be86750d16508a489c853183e119c61d8ae3048e17cc6138539186a1a7c2ee877909fe145c61e85ff0b7e4e3c489477990a61de29c4c4b709dd214e60a8467187617dc5fe841515c6091c2f98c270a7230d434f85dd247a30f49c488531816180424a85bf0c4250fc40a48538bba1a7c2338c3b186a17cc613853915c6091c2fb8bfd082a48f461e851110a54e2642984ff08ce30ec2fb8bfd082a2b8c12385f3184e14e461a869f0bba170c2e085850b0e30bc345857d07de4b3c9b9c51118154b3e30084950b7e526c23552ada68e152c92f4853982a119c61d85f717fa105457182470be6309c29c8c350d3e0a142ee85c50b8248f461e86df10a61a2c3ce8c2f104a17f4a31523d8bfe140c340945890a72b8c123869f050a17142e086e5070a2f6416583690681203607880768d7f1ec43d0446788ce2b8a355c791104a2032233ca3d0d7e215442283710d3e1774233944717fa13e460f850f0d551b1634f8395285d1afe51e8797048e0dc434f82850b8a17043628c3d0a2a1b941c286be8d8b48f412383710f2e1a7c35fc34105962f62142cc35050a30f40568bed0d361774362885310aa211495686c510a6215442292cf184e14e442d882510320a1461e85ff0f96307c0568bed0d36177420a86bf0b7d4b3e3e58c1f050a30f40568bed0bea17cc5fe8c3b09f2119a362c285187a510c2ff869b28721b12956cbfd0bee511c5718371187548f61ca8bd89e47214c3cb88178d361b1431c83408f9712dc2e385c5286613ba142c285183e14341428779983e12dc2e385c509dd1c1e9e088448dff192c37346ab8b8e17140ab84f2850b0a145f686ab0dd230ec233884510aa1e5c1b586bf17b21bf634f8387285d1afe1238ae288cf1a7c2ee84670d651aae1428bed0d3e17743748c3518760dac27c8bfd288e2b8c1c1884d108a0abc123882510aa1dc43cb8267013628f40e0818702864e245ec42858bba17242e28285057e157c93f86d71876307c34c86ab09f22ff42fa851115c6309c60a8c0b06ee14e433184b1082e511c42588451076215441687e509d6050c1b182c517b21a2431f46ab8abe30ec34c927f183e0afc2ee86ab1816105c60a84b10ef2505427146ab8a220a122afc0ad187a1ba4a41453790aa1f2a273c53b287902b605687e70dfa215c34d82bf288651f2056c81718761a6c10382bf0a6e2ff405686ab0b6e182c60584e70abe518460f455f815a1aac3058c0b040e146451e44e789f2142c60f40ad8a6e2ff427380ad0b8e205c61d82bf0d4e1afc9b98c1e89cf205c61d82bf0286157c27346c98cfe1814361455f902e30ec9568537815a177440b8c3b0d362b8c61a83770bfe511c3cc86c884ff038c06040ad902e30ec0568b6904a21a9c791923d0abe09fc2a085430caa309c61783630cc6179c1c2946884ff1a6c7918365247a157c37f8c1f057e1a9c0568b6904a209fc27186370c62205c61d891512221ac4422870710a64ea435586c7181617ec1c285db06c6108421282d30a6d1bfe40b8c3b015a2da4128869b0d4e4b3c35588530e0e211437f52cf8bf6182c2ed84231815157e2af8c1f24ff50cc10346f387e615b22afc365102e30ec34d84f917fa2b8c2f792cf289a1b244298707103a2114357865b0cc6309c1f5855f0b0a30d4379862289cf50c4a3a84e69e473c8c91ec143015a2da4128869b057e1a9c48a891102b205840ae8c1f289609fca4751a187ca00ca791c817187602b45b482510d821a6c10382bf0d4e2454488835f06c20e141ce865505a60b545ec9477024e307c35f8bfd0836176c30d851e84ff104420b827f0bb5205e1bf946b015a2da412886a7247a0d7a3bdc239067502b60568a3c8e03106422846ff8d6617b45fe8527883a4dca093c6a70da60d849ba82d305aa4ef2056c2bf0722183434d8bd90d061b2c42b86fd0fce02b4093419986fe1a9c2fb9376824f081c15f85130a1e302c60f8c15082e12c427140ad8dfe1a6c3068391057e2f6434186cb10ae1bf440b88530e0e1e9c3f382070a1e307c60a84b10a26302c20b84eb02860cd442d87010ef61dac19e8ae304860aa4a1b8527050206640d58083015a2b8c154814304d6061c04d8f2323420f1c93f8125024e06f40a493718e9a1d164208744a4ff0aec88f51a1861a0eec15d90f89e470aa412182670bca30d237fc69b0c1a0e4415f8bd90d061b2c103850f183e305425888590dfe1f841b28ae3286e4e0418684d29df350240354527840e1a9c48a891106ba4ec41af82d305aa30ec2e485d904ae17bc27c80330b7e2ff477c83e50a4e1142369c6a70bb2095412b93708d571a6c3644207a4fe1744a3586ab187a081c51e46ab857e49fc2fd89130da6307c15f828526ce51ac8d084dd1e4649fc2e8942d18761a7435388570dfa20aca4a932b06c21aac16294390c7d525642b86fd102e214c38388450da6307c15f828526ce51ac8d084df285a30ec27c8bfd1e4649fc2fd85cb0b821a741b28ae30bde1abc2df865b0cc6090c6138b6907d618542b3855f267308dc2d3527fa67248f415f8285292a49fc61e5339a92a30f45b494992671526e40b88490f994ce614282bf07224ce2a4cd495187a2da4306942d1876) (q (ReplayFast.packedGroup 6 0x1e2e42a878a8deb206c37a47b990361ee23b3c81b0ecd1d7640d875c8e37206c38d477f90361dfa393c81b0e4d1f6640d87d88f8b206c3e246f190661bc23e1c83310211ede41987b68ecb20cc3b2473d90661cf2398c8330e611ec641987c28f271ec43c947898f621e223b9c7b10ee5208e41294629027209441147f5907620e23c2c83b0f091e963d287f48f7b1e943de47db8f4a1f6a3e3c7a50f8d1ff63fe88128ed31ff43b4475f8ffa1d7a377c8430ddd1fbe42187ee8f6b210c3da474790861d1a376c8410dd91fde42087f68ec321043b0463f906218fa389c82f0c7d1c46414863e80d71c4c035470b8e2201aa384c70b00d51bee384806a802b1bec00a46f58dea005237bc6f700291bc637880148ddf1bbc00a47e790ae21243f384eaa8f71a6ca3d43418d3e0d021a4c69f06910d0e34f8342868f1a7c1a346ad8d321ab235ac6990d691ace34c86b2a7171a649c546cb8d361b2a275c69d09d5138e34e84e289d31a7427445518a721542a49c051296909fe028827ea8ff1864a49540b8456502a350c6a128fd51762a0945ca80f015ca03413580a604d2487c60b121d5006353940088f7015c23d53f984564fe29eec23127b94f3611793cc84170154105420d80aa0832107c055041d084e02a82128803015c20043ff80ae0ffa1fec05707f9100e02b84028dc71a8c37146e18d461b82372c6a30dc91b7e35186de8dcf1a8c373421180aa08420f9c04303e513ce35284f289e31a9427843638d4e0d8a27bc6a509ed13be35284ee89eb1a9427a53898d4a4e2235dc6a10d7507562a381d487b315141ec40c380a2030a063c051018d160e2a185828263014c098413380a604ca062c051018902fe02880be8183014406040a9807e02a2097c053025d15862a085608acb15042b245818a8616022bfc5430afd15f62a1857c83e3010c0f841f9808607e20fac04303e907de02181f687db01141f6435b8d4e0d6a1aec6a706b90d7e353835e86c31a9c1b053a38d324e8a2b1c5410ac5159e2a085668d7b1a8435e46b98d421ae2293c6a50a4d516e02a945aa7e701149f94f7384be096c7b946ed8dda0052a62c0d901ba4782a61c3bf2459024605f80910127024c2ed5289a512187c94354c18b160ca498454bfa97e0ab41578ad2a97f2f0c1548b52a97b10042a283d70cb152ee2ea85d30132512aa5cd1f725c60efc95454b78316061404480a8a96b024c060549b80a2015414f4a959516141c54a54098bd6077413250d180561094a044fc79f8e431423190c29f9b43647e6846321a11e863d087b1293552ce9be87fea96314ec3048687296152361cb948ca96307f42b7548d8c1a3c8e34c8f228f2f52343cb54af8cc6179c357c6990d5d1e1e3c38771904a1dc2a56d24d21820b84971537fa6fe0f0aa55c745029152a6020803f0305529e12586fc8d631a64358539984964e62a09c2a903ba48e2272c4b10a061392791c6af28263c8a3e8c8250fa1529628186c2a94721443d783c0a8cf1a64a3386aea94305b40c1480383ba200aa4fc2c905d1527616b8658a4db0c7c936549b90be5192a4cc65709955256166837b060920161748805104a1e1aa47c24706d21bf2401c6670a7217ac154824306e61544132876f900620ec3b7544d85525132a41c2c7063e0c4a9e2d3c50c7d1dd642a8774a9030774737547d842e3a4aa1bd43700d551d6144828f06c551a603594370141518603880730571517e9e087a6a89b090c13e5447896e132a405c80b10761f3aa21c82510091c8602488410e4202c2386c8330e1a01aa3aac7db037a1e943aa491380d6244c0ef543f8cc6179c29c83030602075c1b285510d5e50f6401883b109550ee03d8049016250e639088410e9a06f2145c28b04191ce6420873890572124415863e8e1f1c3c0354d37837a34dc39e472f90861cbaa1bd38f0e151c5e07b812a829b053438b54098802123a5c5d40919de0e445c5540987165022a19c2c905962f6a3c7c83b0f1d50c6333882d907620b431f478390921e0aa17c049010606f4057942d8e9a356e42087209a6f20cc3a847e59a6e1f946ad4d378a06141c69b542387160e3c627541f8d0a1344a1d856ca8130e245e553bd8faa4e3e4218716a6ef03b403b537386e20dbc44952cf81de01da697c37506d62f9a694c5030a0a34a24edc06b03c2244e3ac870a8e1f1c3c08a881b0e65214e09e81bc8eb720cc3ad481993b2276c03b481581ca01da3f5d37f07811f962828d2e8f9704ec26947058d424dda2dfc3450b7e13aa37fc6a509e613c42e786fe8b8b1a8c30c945e8b7f1e843d887ea88cf1a8c34586110dc10afe34f839528ed0a16352941e840f1a84a0f40ad850a119c5f680ad290630ea056c70515c60d943e58c1f0d3a119c5f680ad187a081c14285dd0b8a170461a82bf09f22ff42fa94470a22309c4268c0b0a72209415784170c02206441186230b7e161c1218c2f16d21a2ca2f42bf8e0a0d943e58c1f0d3a119c5f680ad187a081c2ee86b3108a21543f282bf082e4dca15fc7cb183e1a742338bed057e5182382c46717da02b461e82850b9217142e087050fc35204370477990761f82233c467187617dc5fe8853183e20542098c0b0a161de240ac853183e171c2e2881509fe4e2240ac467187630d42f98c270bee2ff44898c0b092a) (ReplayFast.packedGroup 6 0x58762e485d908a9586e2fa8794ac3319c42b347438f8e1d0a246c3cd07b9121e243848cac2f1844373561587220e241c68c5093b7013401d81c713b608043b087570df6164c0f05613a58a11a480d5611a5fe0eec99240138252004c0ff560fabfa0452b06c2390581582e99283b925fd582625b960782ae13c2b02c719013d580e30c83a30dc958062c5936aabff17042e78454ab67136cad955fd8f7a1cdaafdd2b725520eb494c55f9a7821e9c1e149db807616342c389daabef020c39055f588121c32af9c5e10cca0dd435755f18cda4edaaf7c445089a176aaf6c2210076012c09d8ef88f2b08f42d44331838e017c03087690f2a1d7c10183310b12078aaf5c4c1098a1962af4c13701ee0454af3d5dd0161579623b80c2abc700ac05455e189b6292aaefc2cf066d564606f9590abbb1cc439255db821a1962aecc0f70229571607b95c4abaf07340f955d5839a07d2ae9c55b0b511c76033806300d2077c3af87350e3a574608b800d013957360338063001e004cae655cf8e320272ae6c09d2b97559408a55c981f20452ae3c7270ff5571638b95c38e761cbc08a55c1801a027aadfc06700d2078c08d95bd8ebe1cd2addc30d038e080aadac07b2b6956e69c78722aae3045cab8812aab6b02c4ada8722ab6f03ec0a5812b0e7a1d22adad38f013d56ce03e809d2b63052c3a28714ab5f021c06f80c0902f4df49e08816ab5b1ea43d3939d26fa205aad5c69f2b52208c3ce885b102d56a631a863b2b4f5034ad2d39f0681568e11981f4ab4351b4ab7559f8ce60484acec301060a08d40f9559b858e0c7c1745599808a01daacbcbef06d22b92acac3732b270d9c5855591810e02a2ac7c3a7017a0ea2ac6c7f50d1d138e28184e2ab171c4441a543da87a153aac4c6390681561e07d8128ab0b033c06691d0ab07020c058558181b603447f75087807200f401d9086aaff0444019557d8fea2162abdc1c703bd55e61bb836b06ea2b622d6c5ad105955de3cc86b2aaeb03840625573822e55c6397873aaadf184c2ed556d8f0a0baaab5c2512a8d55a61118ef8aacf0e7c12885c50c9a0d8aab2c71b0e65558e1648367068555861288362aabf19dc36347e1873e1f82aaec5ed0d65556e18f82c7062955662e88362aaaf07743338550aaab0b1c41655538b7a0d22aa8c36f1061553e06980a0aa9b077417454b18bda52c2aa5c5e70bde2d02aa4c619073e1b9a1d5c37b059a0eaca9b554786f65002a9bc37b2a6d4fde09093f6aa8b211c35a554386521a42aa0c6ad0f321b1aa96c6e30dca1934a96553f8ce24ecaa9cc6650bde54e2a9ec087006554ee343867d1b2d537e2f694dea96317bc58c46ab8d0e07f4a5886ab062554e61bc86b4aa6f0b341ae53978c1e4e5aa9ac5850afd54ce3fa8690aa630b2c1a147898f1218faa97c5850ac154b62e8835a8fc3186412887e0aa57074c01955298b6a1b0aa93c2a907815496090818aaa470b3418055218e5e1c22a8fc161024d54761b482470689546e3fa879aaa330d3c1d443ab86c209441d544e38cee197427153b186fe4ec2a8bc25504ae505aa8ac41d27110a169c485c70509544e34586110dbd4e562f783770d5d138e9ca84e30b6216dc35687990d8554463d887d6aa1f4df427185b70d85543620e85f507d61484228550b8f321abaa84c1cd03e1541e2fc85daaa0b0f441fe51a182420b3c8d084caaa07184434585830afa540611885a8a9ff08c410554fd8f6e0f8aa7dd40f09c553e61ee87bd00d553de379868d100f201c41a54d78be6535aa7ac08f017d53ce07f812ea9e3211c41b54ef846a0ce2a76c65f0b121a3aa75c1dd24b553a611e85a6a9cf0dec1b054e585420a8c127820ea9c709441ad40c7811e031aa70c5cf09dd537ea0a86b4a9bb1bbc39154db86fe0e92a6cc66f2765535e33493b2a9ab129c20c948b8bea522aa69c08f0181534625384190909533e118829ca99b108c9c454cb8c321b92a64c5ed0d594fee2fa93faa98f17dc10354b58be6081aa3bc65d28eb17b427c943f282a1ab2a34c5f70d79518e2fb86b8a87f12c427c841509c5508630b85110dbd507e11981f8a7f719bc1f593b2a78f08ec2d353bf8c2e1b7a3e7c7cf27531de4268539981c603129cbc2431045121e2e78486a7030f44200537b806e51a29bac699287d16fe34f85bea47b1a6c91e409180a20242868c01f21a14dbe29d941ea0eb1a949b7485580864fea2d7c5af278d212634c939690871a6c9c046f38d0a1bca3f0c6a30fc121063539374907714149d44839872a4efa419c6a728e920c634f93988e2f012c38b428b80aa0a2a272c69b09c920be34c937a9053180ca1048258d3651da40dc17120e9204607482c2868b1a7c1a2454f8a72153a2b6c53b0ad9079601d81e483c300ec0f041e38076078a0efc03b03bd0f7e01e83de87bb00f41ee43e1807a0f8204ec0370139027e01b809e814300dc050412d809604b2095c04b025504a60258128822f00e408b40af809202ba059c049016502c602480b0816b012405a4201809a0802101c04d040507fe02681fe823700e408d43e3807a0f8a0f3c03b03cd046601c8118822b00e408a43f7809e0fda1fcc04f07f10fd602783f48d8f1a6c363456f8a7615ba3b6c8490ed9200642488008e232154388480790aa201a3eec8550fb9)))) (q (q (ReplayFast.packedGroup 6 0x5d0aba8c0c920225d4407592a108ca5d64ba491c9037a1d34ba98d5b086e02c494e800d098e5c1484c5753aeb25d248e4975301620034b8287552132102c263929caeb35d248e4813d02724264babd1212eab03fc09857538e56356c3ed874d2ea6127aba8d749239240440648f7d01e601ec254975108d24a7c1fe950507964a7421f97350e324e3c3db874f07ba5d4e03381bcaea301ecba491c92b6a02c421f8d5b253a1d3426381bd027a4262ba7c40b25395d3625b84f0911b22344458076ae97185c37257498a624aa2ba3c4cf2b895d1611e833aae8710fc1ee97418022027ab9fc04f2be95cf600c802100ed5cee0e682d6ae73005c00f8076ae6f101c230849eae6b10fc04f573387a60fb2b98c7d70faa1cc49c795c1022d5cbe02783cd29f15cb6034825d2b9a07843ad875d0e321ccc04e800d02295cae11e85a4ae530f449c083fd2e4f184c2bf5725827a5722b91c08b011a176ab90c70d000e0452b8fc46501615c7613d80aeae3708acb55571988c602c2387c0390e1d5c5e1e6856b07ed5c560d094f4ae2700fc07380768f8310141e683f507ba1ed43e057118c2e1b9ab75c48708321214aff861b2dd520c61b3838910615c3e32e86ae902f0e2c1238816ad671a0c1c7831f0fd6503228cc6172d661b92241c51909dd11f623e84830bb55c3614482930bb5067e0cf813484d303e4170811684c7098c2d98268ae17071c3b4875f03be0aa40ff5709827203ec69b812888ff11fca495707842e071c0f144818902534aae2c1372b895c160de814f02295c0e24095049f37020c0574f919f220eec1da8f9a9f233e3c1d88f90900320044045701ae023a741df8ebeae030eec1de8e98adff023ca2556fd80a201b415282c0adcf5b9c7358ebf05c637fab7dc0cd1bd15be630f8e5c980f15ac60356f785be04fc08b56f5826e5bce07b8128ade3161c68d56e58a82150c6118c270b163092b71c3bb1bfd3c0eb718f0308163c5aa3ed6e528fa39eaabdc2e32af55bbe3998114addb037cb75c087017d5ba606995a380fa0272a15c5410a8e568a617d42b185d5b9eb738e0305ba37e2b73c2df05c239bab72c223043a399ab71c40f081a3bf2489c1c712255b8606980db1b89574638687090e321cbcae84d458b96174c2428d451c1d5af617c96bcadbf021c06156dd9cfe3ac410c8e929cff089c10e8e7eadb71cfc0954d458a8638447058dfd1bf6187c70484610ad63512b6cc07506755b5e30f8eaaadab05340de56bd8a82151cb5e56d3a7821e02b68ce391c660b846fa56cf8a963962b66c13902555b2e027804b1c5107d62a08547046e07d2b64c4792b5d5b1e2a18545080158a60209628ad8b39ec70882e11d955b0e03587bd07c55b0642b939d06855afe76583bf1d615af611a81f4ad73394472582e11bed5ace0d0848eac530404044944a9be319a49db415b82be056c019457b8bfe19dca06430780963f9c6f78df1009a4034027903f2d7215ec183810a9213074416b4307809e40fc026900d2d7215e4828857b2d6637c46f786470cde58a41839025200a57ac264903512123f42b5dc02d02615ae6027903f2d6f10040178130ad6719cc026900d009e40fc6f88def2d655ad625d813092130b842a58908ad6704c401781090af61002b58d01b077e4092b57c74f0e5e045ab56cfd105c24092b55c1c903e15aa6332866316c95a9e169825506b553fe2c194ff0af95a962b382372765590e32f9642ad430384a7a41b980a601440dc4eb382d63accb5056a3883a13cab50c16b20ea0d8a759c6571d6541d62ec825504ae41d2b4fc1432d3b12c42755533871e2094194953310b15a6e341940ca9bf1c9c3a5485d89d61c0c42e890ea87f50fc27c94dead33542c361566983ba59a2379c53b0de513b632b84ed0da60d8ab4bd41509d15a5630b851d27755a4e4099452ad234e54a249452ad1f1ab4b46d4f10d195a2e16386890e21276e11189daad134744b43d1fd07664782a7bc6010a76162ca7b5685909a204c3104eb389ee10a475954a58d025292b41c5910d195a0635f885f28194e9633793a4ac8f17ac19681dd2c8d59fe11982b8acfb5904346567b8d1a201c2b6567985a2040c1825677a81a16e41a056758d1e59ce3fa8820ace30abc132549f865a527aa29c5e528a559be21a82668e27208c389566daafa5032b35c5112a2559a6acd82c70f11599e28686deaccb08dc0fc5663858e1c42998c3f3266159862ff838b2b55597e1f9890f0a0e216c3e8846aacbb0ca41c3948f28bf517c1e0565b855e0f02b2cc2470681595e2c293faacab1ba410356538392082ab28c23d06711c062538700ac9f107421383ecac7b58f442d564d87d617d42b382fb0995592e400881eab1b563442c56498b22591e2a89645ac821a3ab21c5910a9d59064008836904f1dcc413563f85a20474180563d9026188ab1dc66506de1abab1cc1610a4d58de1f584caaadf10041fe93f52add042e09881098216042432c56278f8e1caa37dd6270df5116607b811688a711642e384528eab036c3aa849eac6b0b4c12a8360ac6710141e681152bfa0f72b18c75f0f7558be2b58200ac5b036c3a881bcac57001404f5629845e0cdab13c7390251589601b80d70df5588e2b9848307fd58862bb8400ac3f034c01b804b01ee1c3aaefc23d2bbd) (q (ReplayFast.packedGroup 6 0x53fa9c8c53b27225192bdcc367055a5ee2bdfc375055a528caf955e785a2579abded50b2d355eee194868ea93f1984a4f57b98712517c41857b7837e01dabdad3c106815ece18c86caaf6316ac2d995a6af5f08e403b57ab8c2a1602af1d5e307d95dae11982c2aec308cc0f8572d847616a2b93c82b0f1a0c4ab85c66f0ac959e62fb93b6ac47021cad7861b017d54fe0f8953f03e5588607284792c37068ca6955df8b8e122aa95c61b0911509e232849ea28300f43db870d00160f727a5c5d10bb2123a001c0010006052a059c0b3227e102c7a5471dab9a1c7289ec2e1023544861398f9aa22f540c2d040b3816645042038f4ba28614b48a5449380ce018cb9640b3892602cc2979426901b0394061456984762032249c493098e417204bc097012a176a249c0b3092614bc87e44938ad23d2c059806700c65c140de800d0e9e4e3c04f84932a0a11dc7ee4e258382062a2b4c0b3011211ce0759726816738948a183d1081e4524b108e23016657ac2b4810d098e41741f685550a9211cc8878057008a445c0198097012a176c2b993808ad3450c8a284c720ba019c03190ed01f20454399871b0ad25d847a5456988e6443c8a1840f229202cc71283d12c42388caf583ed0a92131c82e90ed222e019c07c81150e5a356c2aa84c500ae0114031856900665c8c04385731fba0ffc22d9582a22f0714aef95bf05c244ba2b4c06720ba43b407c81150e661d74b10910f1c4a388c01680272cf215a403a80a88ad30cdcbb5912f222e156e170970681670f448a1840f22921314b108473221e015c0228e251c46156c223844f098e57aca95802701ea043c0599713030902ce876905d00ce01a47128e2300ea08c411e823b222e44bc89081c705c2045c39687351ab61d84b858309227a06140598fdd2c46065c2ed8295017d02ce031806904e6020c10080b30ad2116c1ff552b80ae55bc045952aabcf0b3c019455b88e658747a59143221e0f440228e251c46131c82e855b2add575e12e871c8ab710b4207914900ce018cb0d912f05c2046c399871b2f0602847ee825d2242038c11d93da88e70f447128e2308e6156c8a1447387a2579caeb8f4b008a5414263847320b9579e224855d07d911ce02b806700c63894711845b08ea11dc23985db1fba072c03d95e72f55575e1e88e251c46575c8a180eb08960fb42ae950508ea5eb6b9180a8abaf0f447128e230ab7103c8a4855b046e5884aeb95eaaf57572408a90ed01ea0254019449380f6019c031842d037a1d343a78d5b271e02c404e845b0926450cbd480af05524482bd4c0f109595e9e1ba832d295e53c4a76565d86d25972bd2c15d02b2512abd1c2af272a5e86a248626af3f0ab4311579d952e2a342808aa0af371a8c30c86df0c92176a9d7d58301f64eba151cd5b0e7202c4006812885370a8c2e8829a9be317cc6f85401a80219b4bccc5c9276d5e5e42f9484af2b215c9ce9530af270384a6957918cba5a6241cc24b10715e3e2e086e6af1b0fcc2c4936eab8703dcae14f7d88160f342308f7caf1704dcaec47b1ae6e11843d85789a71e5d7ab93c44b0151576e1fe97270801043e08795daaf0f10f4bc1c07b2f055e162d093a58bea4e92bc1c0cb013d5e060e381feaeff00f42058ef8adab5b5404f571981065c62bbec43d2b695b260d496c8aef711dc1fe57799df25dde3a981bcaeeb009c054577383760612bb8c13d01ea5c12bb7c74f03795db63a183f8a75f4ebc09445758aea169abb5c579041d5abeb5781bcab8f034423284db0162571c284576981ae10e404f5767831a04babb2c43d013d5d8e06b9761887a5d7e03e809eae8304f494f47b18fae1f543d8938f2e82101c1fa4d37827234dc095575d847a01dab79c4b709e9570e09b95c32de55d6e2e3848eaeb3032c21c975788ca56d2ba9c18d02695d4603d9749819602c2b8ec3b5251515de2bb92a50a464aa294fc0f72e0945ee21b83dc8aef15dc951419b833604d2808c3cd1efb133c1fa4577ae9247242bb80db254214b49544e9fab5e0e74b6f4577ae924724bac81bd2ea25d248e497592ea64a84296975b253a5c7484c8041098613242bb8079000a003c74f901100f6020c7be817522f548c611b93da9d3f00f43a687610ea2014403b82150e1a103420292a7253e08c423b926501863a7c2014577808200f43a7938f0e9a1d843a897351efa15dc808805100ee0854918870d00965d5a918c215081a1014953929f046e08c423b923124ca5b7c20181c71d3f09ac2b482008aef00f43a68d5b0ea213fc74e8e9f009202c4057845b08d209ac94f8057080601dca8982150e1a103495385730aee15e432c9265095a09ecaf7929b06aa0e9ab8ec03d0e9e1cbc9c7874d1ab61d4408a972501ea001c00680f722f65cd48908f7d00a604bc0ce803f00ee066c94d821520225c743869265081a08c4953575b8e9e1cbc3a68d5b2e924724bac84c721320454b9280f5001a03dc8bd9121025e066c80880b108b611a4a82929eaea71d3c397874d1ab65d248e497592ea64a742639099022a5c9407a800d01ee45ecb8f91212022066c09757538ea61f643a787b5081610dc3aa83dd2e6e116c1e583fd253d5d46ba491c92eb20324ba880df01ca3df4950843d037a1d3c9c7809f001a5c1484c84c7253a102cba1d38f0f6a) (ReplayFast.packedGroup 6 0x550ac70c41d08a961ee2f793950552090cc3d884cb1bf1bd43995527871a549ac6ec7310fad636e0aa9536b1b30dac34c838705961a242d793c90d5d635e9e0863ab1ab174c32c587382d661cac69c601181d60f6289983c8c7716ec31d8340b1a31ed43ea5895b12a4a4ac67d3bd013d539e16694e6b19b103c38658cb8c36122ac64c58507b64ecac63c40f093d60f6253983c86bf0e741af58c5863e596ac61c2cd2ff963061ce9802b17f0504bbc4283809a012414158bd8e0e4e52c5dc413104562e63078822b16f164c77c58b5863e0baac59c05500ae160a3b3c1ff0ece1cfac24c5fd309162c63a38148b15f28541548a28b12b625495858ad828613a2414c1fd10514ef69de849eb1574e0424258a9849e0752c53c37b2a3d596e9ca94792cb55b5603e80d32da96296ab98128ad5f03e409e96aeb147053c0de58a18b1619e434745638bea158ac4fc49515b9596e1bb965ab13b180431158718a7661c2bb9c1432ee5626e211850b09e552760178031293962663fb8508a78b1a7c165948f0d124f12c4bc1570a1e13cac4ac3b523a5624e1c4824b068962461ed809b08a5623e2f5854eb11b523ca8d97baaa630e1ca98588b82ae143c27858898a76181c41158878c0e515ac42c03107ce6002a4fc24706ce09943c3949eb017602ca2945bd89d216f41a258838c0261e2c40c5f72be161fe1dc83bf23e961f606d80d3258e112c7c3587b8ee2099a402c5e503ba1644b2485510c722012c3cc4950c4161de287987582ae5a8ac39c50f2d4561c6342882caa6b07eca9a586f875e480237fc1570dfd517e12582ad28be0d0237bc75f0ded61b6308868b0afd61ae30b9844b0d31c34b1658678d16619628897108dff143437f584588326112c31c2af2cb957e6afc9530b0c307ec2bf44318862189ac2fc52d257134562f185df1a296176253841908a9616e2c89452b0b329a41c48a2cb0af00bc0b65855821e05b2c29ca6906d22862b34c5392cd155ae1ce956aaaab19f4aaa585181d202a2c27c5f1104561361e9842aa30718048c1456f83fa15bac25c075067161262c58622b027604c61d831f1925604e1949812b08f45e494a84db25256116253848a9b1b368c6c685891b31610e2c88d9cb0830d8c2e885d90dce192c27b583f888e113c2ed5561873e5582b93c53b0d0e07f4b9356498bbe592296cd2d9251a0ef48ee564b8bbe1644b21964b0c4560f620c9490b07717042e78450b07308e419c58378bee1c02bccd79906c160d63018622b067062c07494b6b05301ac3ed849e9aef60a46bb8b54b063609c61e831f192960be2e784f6b05b055428a9190b0570abc6bb5829855e0aa45e24d898b163622c13c32d06522f72c12c05300a206dac11c0f1058560860b5850f264f4c9c2ec84f2b03f35fc6a985011ad935de1568ad49ac714046b44d499aee358c2808d48b03b0a7413f82a4b0375a942d393b2b03305541af456f8cf217f42c5856f100e1a3ac0bc5e504cd6056a2996732f75604e1968bdab0235174c07c5a70ac160361da9070b01759cc346580986720c0ac03c2a5300b038c16158038a2602f40da58018ace5a940f854918c365242bffc38f2d355ff6128839d06c553eea5284b10a0653ec42b57fb8cbe5fb4a8d9530aff3514ca08d45710391e462c885df28861dc4409964304ce10e4315427d862609f4a088790afef1614311563d855a58f2bfac5912f3d5fce0e08186afe31a0c9be93c1281a16e437e57ef8bce198c2a857ed8b225eeabf5c85f0f5e21643c78327078604e418a57e98a1e5f9abcfc6032f3d5f9e25e815b097f13c427984bf085200ca25ec4bd084e13babddc67d2f755f9619c82feafc700cc02b94feafc312ac03b57df8bbe1644a2188132c8610dc31057dd8b225636ac6857aac7b17fc2ef857b0b2258f2b69c36703ba5964b69949eafb70d9c2ef97d50f2e5962becc5ff06e60abcb5957d786e60aa41219408afab07741239670afa70dac357884527820e2c34186fd0b72542abdac8450b725ed2be8c6090b0e5e7abe7c6670b225f2ab3ad6750c455f36abe857a8ee750243b98850aa17542ca065551ac761c1caa8565985920db4b2c57cb864619f434755a18a8656829c8c69b27215ef62f097bc8f63035c3d8572f880a5cbab7ec06f2df954ce33b9532ae0b04f4b8254f78d0a53dab23c6672c8d52f602b94bcad031a0cb40575781a65d5abd1c5e12f455e7e2f0979e902f0da440b4d3781f634daae3c0832b8d5e4633b9790aefb0344bbe574381a65d0a28cc51d0a31597e09c81bcac3f04e4b0f564d8c16597a338c6712c9956a62da95a890ab08ac42a57c185965f02a7fc61129fd5a6e2ff969aa27b04fc89e52cf80a64b3a134c13f04d15c660689718ae3f0344b8f5717881a5c5a2bac2310ae955ee10b957aaf9304f408a55b5819656d2b17c21d2c5d53b633c94ecaf8f03a4bb555f1870257c2a00c37d28013a7e06f8e9eaba708dcae944838846120ab21c5df2c8512060d184808de7181c37957c5846607caac2c0d12b09560606e9580a9631784a58554b8bc2552a38bc1370e2d0a2e116828aaf8708e4408562381be588ab29c22b2ca50c1e0248306adbf037cb6f56178d16585aa05c5f70e0907260e4940aa7f3010c9fc5681872a5a0436257c1848e0e541a054ff8d16))) (q (ReplayFast.packedGroup 6 0xe0433659618dd252d2cabc5f331d1654e039804300820ce417e56798b8e4eda18bc67d009a012c4908323062d562e29c958b2d0555c60ab81b0a30703dcab8477fa73a13361258340857f178c8c1424db2d21dfcb3c82bf072a19f4a0685fb32ae15ec12682cb1be21c142e48329099a140c5d28b2d1522523cb2e80bd0f360a9cca9829e899b0ca4cb083952cf20afc2bd867d059635cc59b865f291e0da43cd991b0f1e0c542668d56b2d365841ca867d2cf2503430582bf0af634cc281996906d265aacb0c77f2cf20afc27f824d328f4e24c77c5c70e095196bc590c08eff65c4a329679072a15ec15f877f2cf20e542bd8d7aa8cb0e5433e9679281a16e4ca399712cf20afc27f83950cfa503430585fb28ca1b0419e99611a8e2ca44cb89952e9a5974bf38157054e093c10483a9053959e642c878f072a0b2c33e8329062607ec42b939d291e660412686c1067a6634b3c8df1276e17042e498ef0cbe198456f88a5024228440e0818b296e60ccac8984b25b20a7c1d358efb1de2162cc6c66b330166261b382e8b3036604cb8c36b32e16606cc08857273a09341ca82cb3312523c59884b10a06554c0a193ab03822862cc5c3d107d9554e9ce940f2aa5662642b939d10b21fd4a47998515c9661e3fa9984b303215c9ce9981291e2ceacc2c6612a85660642b939d096e523ccc0598386ce28facc0d88b143165fe2ff8620b1934fec2c2868c8def00ec37b970686370134025831a88871884c648442aaa7554c27558bb8bda62eaa86d50d2a2965f61f684cab2f71a7c306824b104519b633686bab2f3197c165832303ba59641b6995d0f355f2e33097cab2eb1a7c12385e510454e4e29c841527255a0e32f9682acef1fd4b3b57eb8a2614d2b03c14303612a56ac89851084a122a362c15732d90ade1ed84ca849b1b149e18a952c0e0d94cb882b7049a2cc428182beac0f0d94cb882b716752a5636293c306ca65c415b82472f825a0435f85ff10be0afc6bd877f8a06359a362c36532e20adc3bf9607152a09361b28857273a1b14126839510be1ebc165867d2cee1fd43c795a732e9581e3bf836532e20adcbe086bf10be2a563f282be8eff0d941ca82cb0cfa59dc3fa878f32e2569c15b8a9516520ca4bf8860b06261e9cb40940d07820f0c12697eb0efd2a5625b97c10d7e217c15f84ff2c0e2a52cbbc6bf10be1e7c38184b10a061b2c2dbc5b709d5637ec6f978ab2e7176414f59718cfa1974be942b787020adacb7c58b0de565a62bd940d0c162c9215bd97132de19841b28395059619f4b3b87f50f1e569ccb483292fe20c5418987a707820f0c09c80d932e6093415b59738d8a5a0435f85ff10be65cc15f5969b2e265bc3308365072a0b2c33e96770fea1e3cad3996910ae217c9ce87af0d8a0934cbac3292fd60f041e183130eff036415bc1bd04321d343a987610efe080415b858b0d2965c61b297c10d7e217c15f82472d0217fccb786610cfa65c41c09973b28e30742818c12b2e30d94be086bf10be65bc33083950cfa0e04cb45947896e108cca3596f872a0b2c1b2867d31de59dacb6c50f2e9965aec3182472d02182c69559698af650343058c08b2cf182c28286cab2cb182c28386cab2c31834cb057d385960e54be959638c2a15facb0c60b1739654e0fd99529073183441c43e78bea106c01983e708a159f61ed967cb2bf5ec4a8546458c8a1ae2a9ad53506255ef62ff97bcb0c318443459860b2bb1e14174595b8bc21ab2cacc05300a206baab6d56d1095655e1cc99208c8b19142775947872a0b2c27784f509fe050cca386c6b2ab07f43cd99538f1e0c4aca8c2310535653e084812eb29b0a6c11894e4b297092cc9e567d8b2259f4b21594984a260661bf9818b09f104cc275947a73e0d22ca2c58b0ad9650e33b947286330c64a5259418bfe5292c9fc5430b423c9a3b7c76f2811569e1cb860d0496569a16dc55105b61a3a3ffd3c10ffd64f6307841328ad62e620b98b8a7534ea442c593badbe06d2c43c53b310d52361b882470bde5232c9cc185031602240b659378c8615049fc82fea243033c8905935839a19629cdc38b273564ce40b876ab263075c174592f8c16645ac96c32d0cee6472c84c247321164ae33b9926b253010c0208304b213182c20995aaa8f351e4c84592787226482c92c3630c9a1b9ac8dc69b32355f4ebd897d2b24717949c3590d8d3e4e74c8659218c1a5032c8fc5ff0bc2542ac8ec373108559de3cd9676b23756a431f882d0d7e59de42c9676ab5316ecad4591981720262c8bc5ef06ee542ac8ad22726060efc96942b9845a0ae2757c6a30c323abac89c2af25a564461bf86bcb21f058436958418a360e840b59840b21b18ec41558758a3661d2c85c2cd06f6538ac84c3772a4d641e35894f12a8564160eb86692a5d640619483873202550ac81c1af0dae06c2c80c83f0f5e0f0ac52c0f7026e6292c7fd5312a36550ac7ecb410b122d22b69c3872da563eec7d9542b1cf0cb4c7358fbacc620d2a71c39f29c5598e33e9662b1f31a7c165867d2b16550ac7bc6110af960d61569834b01717f42c58679301563d633498f38be6159ac78c51d2c2d63ae15698eab1df1fd4aa158ed865a5ee2c75c6030c4d63a602280430acd639e1b98804b1cb0e84c6d58e38c320e8c37355438cfa) (q (ReplayFast.packedGroup 6 0xdacbdac38b2f62657cbda86aeb35319cc02180410605669e0aa94e6b01319cc039804300826022b52d3f92d4a15fabc6c6072f191bc639886f100b6045acd2c6790cfa3222489c04d1225668e1df8696b05f60bc373567b8a2a638a83ac67b07e6181cb3d435986b241d2c3cc60130f1663629c998cb2971a7cca559a18bb21142ccfd2bf0a9648e215cc0e3051a0ae2bc9c18f2f255f3633b97ccb33b0dac1c5950aaf9b5f34b41567b8b1259eaccdc5ff0cee2134425884510261fd49be86230d1e0ecc2bd592f871e64bac3cc59130f15a3e409968eb3330dac6555997b32e14b4297922ab32f4d8c298921caa1f521ca875995991e093467357dfafbe53eacc6c5eb272d65e633b99432afa5a0acb2c615178563be1c78824ab130e2cac447998f325212c64c24327195626a4286c70b725622c5cc24b317155ce07b81372ae551ee282947a955f161c55758ad8bfe5212c2ac5870de55f4e34197d2a8f351e49ca57b386d64e2a383c36b31261c1cb8756a5846e16a2b47c3b90c4552aea55872ca8eb19e42f0858b2d1d139628197b309c951ce20b94729b230e8428a86e299c718043018b9e99bf2134409979e99bb162c2c38d9099a7185c2424cc98846145c2774cbdae9a4e240bb98ee995f025cc2a4ca181da0b0a624d5652f152e16047816c94c719bc1f584532d4a5f824aac95514c52c16a228ce092ab255428a851319c662b4657495592aa337465e98c9195e120c6648b8519c617fca52885b0ee2204ca3a8ca10bc61054a7d8b0519be0abca2997df0c4e1614669843d1be250641b29772970b255466e86e92c0652d45c28c4919be334c58286030b22197cc0a58c992aa337465e98ad19c61914374960319922e142808b0505760aac96a58ad997a3374300890f10b6204ca3a8ca119c22c12a3accdd28ea514c582550d865a1984347547599be65e466e54738c1653ea670c2af057d2fa6340947292ab25546704483896e120a4aac1c1197a337466f867b0cba25546508be9272a2c125f4c84b0fea63224aac95519c6337466f8be90a2a51d45c286190dce192ccc69475170a25546718cdd19be2fa432e8cbd0962105427c8957299232bc4229803290e62b2a3accdf32ca33725f4c3a332ca2e124abc50128e925564ab8ca112aa61dc664495592aa54346574955997a1a04258895519a6198c28181c10bce182c20b890f2d32215c1b2940f09d6050c9d58b0506f22fa2a86ccbd0d02255466986630a06255c65085e7307a2e14582860d06ee5a624abc95712aa334c3318cbd28ab140ca3a4955997a255465793c31992140ca6a8ca128ee337a4aac9551942513c4abc6c51991255633783eb0bea5434b528cc9197a12c420b860b0a0e1a044aa89570d86215ca07884709d607040a1999528aa060accac12117d24e8c58259938cee1b0acc8c66f0ac16636c458cc8b2cb31241c69964b1935a0cc648cd2b2f316142c893fb19a565b63749462b2cb1974194965b1609595637486df0b825952cb1d57d2949244e10b891280271cf43b28012b2bb01ec0575931808a014407197aeb2330334b2f942d1f35643e0b5996cb21b0edc976590184a26462c7fd90f108163e637a874b02910d7e128815506bd637e3398304b17b0c74c465539aa720de40ee995d109562361bd81212a4719cca91577383ae098ab3ec3db0226132ab24c197053d5906280943eac1b050c0c141db879e076a31fc0f70e1d076e1948387067a076c1d3824d0c7e583415d8d77251a4a6c1c083348c7f0d9c1b48365049a590431f8ae6ac1b2f2c3758da725da0ab4c25960d256d59162c297ca8f1b0dacc7f478bb17a523a259c4151045076e0ed83cf86d6640218bc4b131b1076ecc6824d03b61984cb241dbb31a076cbb9964106ca0e1c1268329059619f418b986315ce0f3c257864b321a12cc3c688370a760c4c3478b4f03f61614cb143cf849a618c59983cf09622cf4c458a1a879f0e1c165867d321a20dc3484317849a0b2c6c78b5518726234a4785850f3650643c2993083b70ca4165869f0cfa14e432f967d2c8a164401e868f106e20ac1e782cb049a197c33e85910d1e20d43c583170d3e14e441b882b0a920e1cc31997903b62b9a259c66131f1076e25997cf106a1e2c41b8783273a19f432f964903b60b2c1c383672ff60d041758315010a637acc6c63f2ee60e04b205773849a6632b20c24d2c82618c6c78df11b4d59065ad8df1168d18fe31f84af0cbe19cc126867d2c825dcc1c08da68c7f197c29c824d05961a7c33e882b0c7e20dc35f97ed291e2d52bb9c65f0ce6093433e96412ee60da45aa59018cba550c41b98ffa73a211c37e85b30d5d5dce09098ff2ee66402cb2cc3930c62b9ac9fc541327d64de32a9936b10b17d4c42563d872258f2b3cc68132c934562f08d14aaaf17acaab46458dd21912420c37f02c20d8432396791081663e02686faa343191c8d0598d9b4e618c5ad5645865219f4b3e85912c8a590ab3ec24d18725b4c5aa5641824259f426554ed8bd61624aab964129d964162c48d8e8d271e143fa82e9320a1a4acaac2cb32aa529a322c50d331a1ae432286410b9e599acc6c50d0b82171cb33864b09dd660628a9602b2f309346b08b3332f23062c7bc68b31ed65c62488454b2d71b7c9ef86e2b2d3162c2c48c248cdb) (ReplayFast.packedGroup 6 0x4cde00697c8a4db041cb7f50c9a19242a413a8fd0a09317bcb874d979b2e4b4a6d2d2cd24b609747da4d97a66e0edc913495f8b82577a4a9c2af23a5160615482af11b5138e1b586b2884712c427142858846365c02b80510cd60a144a484870a5a1ae42e0975a850b108c4a68d9700da015c028845b0b02531c14284ad129e14049b745818846256c4a6895f24da1ba44b38507121e65e442c89530fea37c49c1838111e9108e2c0805100ae365c21184831292258c4a6936d129e14044af8da526b641242319352a6db365ca8a84228b03014402b8d970846120c4a4858110de25342809877129d1606296805100ae365c211848312924d9c43798770b02253a241c4a7090d108e4b18d9700ae01444a2842312ce4db44a484870a5a51349b384f910de120c4a7544d92924f0c4a7850312994db64ad89451b2e01b422d8495095a4db4a269362a6db513c4a78d9700a2014c298936c8847258c4ad8f7512aa108c4a4895f0cba53dc4a6544d80ae0144a20d04708d24d42211cf7512aa256c4a28d9700ae0144211894f09f2257ca12c65d28e94dbe9b1935708c6413a9b6d57110dd108e211944ca4db19dc33c89671eea2552933c60b3325365e6cb894f0a1e21ba6d1c58712a9365e6cb89491b46148c27f8580a463077419692468b03257c02b805500de25342588da512c652d410389530b521704bc6858112a9369625884f9128a36944b38f7512aa0fcc303978d26de595c4a94f758c221a2cc594da58cba19ec30594a510b21fd4346858527f6256ccbc89529b47368c6cb89489b4721bc28a850f12ce2534a39894e9b2f144c43744bf8cba17842ff8677097e365c1d683af2ce9365e25f865d0bc217fc33b857b2b1a5a3c42d44bf8bc21974ccd970e82cb12f40b284be9b1717bcc644d79808648c26b2c131005e0ff26a5cf751f2a08bc1054c8d8d060e3ca414841931e26340194359991a0d644208161156a626c68eca910a0e2a1a672c4a708a53236c878840986b5374058484186b233a44208cb10a0e32fa420d89b02ae29921acc6c506b2299237fc16131350d6637f8c3509fe220443f8ab306b2210261ac6ff073e28a4528831717831974194947914291bfe37f84ff27591bfe37f8a6496a305acc20864d0cae60ba558c43d105f1194ada480f877a0edc9874793861a080a22fc60f05960e1c34481fd09ce2024407939d08be1e4ca539441284906760ce81348d970e2cb2c4571858e12c4c384317956215c467286cb191a0e1c6d2857119ca32341658515062e368c37495132c0619b46cb953b178230d45a8936d03fa182418f82a904f90c5e646857119ca5aec6bc836b105e30d433283171ac920be5a886730ae233946d28c8d05961454b5d8d790d3a091c1a0879d0f361afc3b88851105e585c9368d970c96359425898710cc604846c59267099613e41f58d1c905f17bc2b88ce5048e36941d18bc1055209940eb96bb1af2499ca5784f91b164e9468e46cb8ae233943658da316a2091c1b885ef31722f044178d1d307a352c30595a4905f15c4672838b2d7635e43658da309f22d442b88ce506e220bc42297f1191962e63658da316a217bc2b88ce51e470dc412383970c1a3c8ac16c68132ed1b2ec1681430ae233941c586cb10ae4e740e0857119ca2d44b2c8c3507024eaa365d6bb0d9635e2c16c57119ca0e2cb5d8d79305a1afc42f86cb8d96140c6b2582d871662e22b8c571329260b46d259498ae20e746469949338e30d4360838f063e1bac19a92ecb38f55ac2b859498ae20e74ca445718ae2671c6d18bc1191a67346b296bb1af2140c5e0860d16a20aec15499cb254a0dcc61a99a70b9257c2ce6d47110b61834b5d8d790d3a144c6a5841716a20aa4cc68d8b1be2672e1b2837d2d6630d22b8cda50a2a0e84b0b926d0ae23592ce3cbc1191a18341cc81c102aa671c6468683322e2d42ce4c4f92991671e3328c35338b0dec9d559c386f25a62c5cd51d16a15aee25b988b1561499e93386b2aaa71434bf3544d8c2e123a933c5ef16a11b2e4128c8c8693140c25899772aa60d2442b85b90d9515c66468d970cea2f04304838d03fa5134407857116a20aec15492b324ce133c10996bb224551361c6845f289a2d42936cda524da3394ce2869f1b4a61946a586e32c2e1b9c3748d970b8217ec30c8da30a762f041b5824b0712671c426884531764f0468e84cd2a2a670c3198d791b16179cc5c59c78496365c29d869f295e362cce18d1d0bda62ec357879d0c661332ce1c66f07d6606a936cda524da0554558526db36a670c5e099c52c2e1b9c6cb85d1191a084c0fe8363071a0b3461a833524d9671628a8ab0b38759ec55858cb8832632ac6ac6330d5d139e34284e689ef1a94c6a84f68a2f108c28b9388b2ab1a1ccaa58d7acb24e7cb3c57f98bca5fe2c5cc69f0d5e213442298d731711fa629c85e70fd252bace0c5430a821692cdfc24706e256961c58f239e4666fc31995a4b37f50343168f22b37b0e54b4d59bb8bc21abacdcc633068d0f562c183d507f966de11b81f2b36b0b4c12a8362b367172438259b18ce60c14a778300b35f0fa426545b7a6fa521c25885030b6e5292273c60709cd54be35b952f0c4566b63409698af7f0e34bdf59ab811200cacafc60d07221b2a31bd6352b3d18c631e86370c62))))) (q (q (q (ReplayFast.packedGroup 6 0x34c43028747036a060421d842f020a0e1476e833f27212dbe77f8dc1169e050c5b78de301063bec78084db1b125126a6f814a9df737045a78de31dfe1484b638efd30823bec782c4632b692d3e5a78f011c4f148c7824b4f8df23bf45a780db32ed2d3ead28e2728920144abf8e07169e38fc69b99778a663962ad2c6f91dfa0144abf8e071dfe010407f95a528963c0403c80871b82610406b809f0e3e1f6cb9b96c71df51be62968f048a673bfcabf8e070ba6194c2ea86550b8605ec0b7817d038213d422b8e3f1dba1be41b08533308229ec782852b1e02136c1b58c9caa7b0144a9e594980923be2c9bc0ff2895569607f95a49d4301445a74e7384c2097c739944d1d4161de2a38545007e66aac17c22d051a516ac13c07d01aa0272bf7c29f07495d26113973ead1f01ec04e5649851e5c52b23c43d014155fe08996ce9bb703e46ed4e1f8ba6170c70f54bb871e2ddaa40c39512a951d606d81bca893150c2a284cf08023bea9bcc04d043a1c22778c121285539ae007809c8a6714cc7824e1f88a256426edc13d022d362603d85430a8a5d2422d846907fe3bea5b7c0f51c7e03e407d8e071c4e010402994ba83ff086c18681fe9247054ca25488b871e2dba3bec6670cca2d1237cc5c30c864eda2a7c0cd01b2376a180c5890b0e0c5a17fc2ff0602248c6c4430186020e142e585d51cd61df451782a51de21be42a7982f0caa259c4458a4106c60c7c9368e1f06223a02778c5cb0baa23b6028805505491df6180854f0efa1be41c38bf1063e23b23bec301070a175432a877c9cd7153c1c683008df3153c180838d1cd60c041c286f9145d39ae18083850b9617542a18ef1279e39aa9bac623289266ea778d82f0caa190c18199a90a9e0c041c285cb0baa4dd402a8ed905422d3c1b18ef0a6eb60bc32a8643060666a42a78301070a172c2ea829d054a01445a788331de30474a2580b912cf0e1c53548ed961a150466d982f0a8e07dccc98bf085ff23b44b3854f06020e14c1785d50caa15042a3835b19b62c341c68b8d05fe07dcccd8bf085ff172c2ea86550c8664dc17f8e6ba89a0a72645cecb06123a4a476c301070e153e4768c970a823214331854f1b362bec9ca884b0fea51342a18c8b192a162433c868f304e04849ba4d9b8a82150c2d048ed8a9e61c4476854f289a2bec1808541190a60bc7658e7b075a07747358ef091db150c645854111da32122a7c543191615046428301305e153c4768ecb07663ac22a7c301070a172c2ea8923053a2dec49f894106020e142ea86552c2a0d8cc3b8a56860315041808c851b36325c2a785850cc6150c6458afb28ea32426cdc54f06022bec6cd85850a86322c2a08c85192a19e4b238e6a9b37153c18089410a823214c1786550a8e190c57d99b705fe2f74ce694808a9f150c1808c8b0a8232142a788ed8b1232522a7c301127e15046428ef70a9e325c57d88ed1b3639ec0ee8e6b87022f726cdc5410a8e51340fb837d1cd60e9a476d82f1d960c044a086550c863bc4ce683b932920bfa2a7c3010a8232142f3866311da0d94a57884d28865fbc2a781d71b364dd62a08c85305e195432196c526ea2f726cdc3db0ba6170c0c08f1d1b96115c21f8c6091db0c0449f89411de20dac4768c5086030c042a085430b42366a180c3010dd53b662a18547045a083a75fc6630f1539ae2ea85cb2936194c32a85430a8e15149e782fb053e0a741d480b9034e0684abf4d898dd6366a5a7c0410a8e1514047810100650c061808967870260c44b38541168e150c5a7982f0a8e07dc735935b0b0e16847654967b0621504c17854703ee39ac9ad82af1d3261c4c178d891d95248e2a185470462083a180d82f12463afc76c83010c8660bc2e585d50caa0ea41d3983105fe64dca26964928e50c06491982f1d7e259c180831f123e23b2180c6550baa0d8475f89670a86190ccd482ff060261dc9e799c692cf014c02a99769247170c9bc99cf12461c144ff837906de5a3c4b359cfa6f26736ce6891f15ce0da44768bf0b39b0dcc1b388bd11da2c32ce5ce1b1c5e15ac7145379b05e19543219378b38f53cccbb599b863e664e0ee8e6ab2ef388c1868e84b2935134758582faf9260bc6cdcd9b1e4d60be375982f06696326c648e5ab20b116ca034d9b9b1215042a18317320a366ac64ce4d0ad6398a74acf271d2a15ac78758b9887e4deac3dc239304539f67938f050a9639f2aefd5df1cc561de0b1816728955d6e15282baad1f175432a975b06c14d6e6c7935b187123b62ea86552d1d1be62ea86550a8e15144758b7b11da0e1c5c686f906c51ffeaab87ff2cb161c611d99c0b083370421e8efcb05f19542a085470702567abe4c5410a865caabd3c11303155e366d98e4f04ba392abadc8bf117a5e9271cce371c720efc71857018cf25e9ab7fc23104195be61b18382adaf112c1f656cf8ca6190c26556bb86ee61eaa51d4a3295d5a3ebd28360abbf5b3c72555a5835204baac6c5c30c861ae2a9dc5c30c8605fc9db54f7adae3c72a6ece7d1da20b8470954758bfa5a426cfc5430a8a0ffa6c4c5431b1216442c38d9e9b1315042a18d891b253ade30f8eb6a8e75c0472a8e510772393aa26c5410a8e5f129b6ce632df2393a9adc1dd16a91e1e1648667048e0774a04878705d14d4e73c854b1dfd) (ReplayFast.packedGroup 6 0x4f46ee8dd31bd2375c11096c71bca013c2038e5693bf056c09e805300ae3c04ba0833f27e610b40ad8e291ba2101c4ef4c2d81d2151c2a097c5067e2dbc263815b008a172c2e986550c860c146168e0332625ebc617805300ae122478093371c52374470c8e2308c60b8c47f5337ae82056a8c1c37709f93c060ad8c2f2e8238aa77fc4071df13b162048ef89c070cfc616815b027a151c2a097c5098e5b9c08d873116de380c76283bb1dc9380eb16815a985b0cfc26380e902b601147018c2d00a65ebcb714c2d82b60cfc2638e031be65b8c0ad8139067e131c5b78e0b01d24fcc216804532625ebc02b8e09080e30b277ec5410a8e5b74be2947c9df7038cb244ee9af121c2276ec0e32c353ade99b809e9caf03e43874e5180a664da6fbc0d901a636e26f7cee107763b0a6a0c21528b651f2617c0db2df530b66e78e091c16277e2318754939f00e401d8df8915b3a9c1df8ec48b3b38bc2048e288943021c04781888877084c11f41f58a865b9421d83010b2230b20adc4a10a6212840ad833f1baa1674c3897c903ea0cfc250815b1baa131c2ce99c11ca2393c1128e5d01ba37dc09f80390a8a15041f68051008a174c2e18547046208dc72696b9009a1154043803301ea045c3998ef92d8e4fb22cec52d098e16722d2c38b12a916767318e5d081e37dc2ce8db301ae1694456813f185d22b64e78e4b305e39340268e63044600ec02287090e5e22b4ae48e30915b60bc72680e300a2151c2a2808f24da00cc70b80f5331e0c44b248e568b4b39742ce8db301ae37dc731840f139e392c1118051008a4db4bc688ad030649b431f8e168b3b37dc02880450a82151c2a280df010e00cc07a85a5027e3944c9883ed1c9e4db42ce45a580a215142a38045010e00cc07a8df71cba398c4e78e4b13be0374727982f1c9a071c2d2826b1bde045c39687612c5e35026f7c2d90ef65ae22d2c0510a8a151c02280870066037c32986552dbe02fc6f785a5022137be2e585d30a8606a4c5549df9cc6273c72582231cba103c4ef80510a8a151c0228087006603d43878df693bf013c6a049cf9cc6014402285d30a82170c2a185470a8a37bc72e840f29de394411484c71bee51349f9813f1c9e4db422a80dd010e00cc07a870f13be0c044e74def80a201140728def046a01da6f7c5430c0a396c2048b6f1b6600dc2a085471ca237bca2681f727f2393c16c8e4d01aa097c72a82fb1bee04fc08d872f26f137be72882290a86181472d8409009e15042a283ed085a2dbc6d984c71bee513409f8e4f01aa4dea250c15b09423992617d9311ca11f0e11e93fc83eb2dbcc3887c31b66393c06a85410a8a0fb421684c72f9237dc728813f01421c64398811b05b207d4b5c47c38a82151ccdb978c8b3b10b472e8e63081e15042a180dd044e12943eb87310f86046408a813f00ee3944b63822f046a63247258d830b3a0774c7e44a1867e14bc250460588ee501a250c4c727e601142e585d30b86150c2a3854508aa14949c084851bde014404395af0066194c32a8191031e044221dc543185e5b920adc33f02b6128419f852f0a86116ca03843b0a4a1812739cf1708c63c3272cc39505fd381e18695c29b1304dc8c144a18a86116ca038e5b08c611a472e8e610a8215141f6842d16de36ccbc187190e62131c6fb81832f16067c70b415b82b612846a0d6c71cb5128619f85410a8a12845b783ed085a2c8cada8dc2964715042a283ed1247150c3e9c4a7280d16960a8892289435b1c19f84a10156174c2e584890a82175432a85470c8639cc2d28e09336e05c40bf953b1cea4f4477083611c0d12863e980ab0b96174c2ea86550a82150cb6384891e1a16949f9842d02e205fca9d8e411dc20d846a084a11a8e25541b88b229a83350459083711959128620780d10b0e362425047d3ad8e3c1a0adc33f02b639643e94e7382f6169272cc52f1c5938fe0c9812e9c67064c0994e2d8a623c6231fc1370c7d1ca63b487289c4f136c26795b68fa715042a28e5d16de0fb46d9842d2b69056e3e9815b1cbd1f4e0ad833f0ba60fbc2e580ab092212242d285d50caa15042a3864302e254ec0bf817b06c23ba4706959d0a82151c0fb8e071cf1056e2e983ef0b9602ac2488489080e0cfc2ea86550a82151c3e9815b0b4a05c4a9d817f02f60d8471e8df52b3e07dc7198e0785c6378e5f08c0d06e22b724c5c2230e1d16962e985410b86151422a83ec82b738c40ad80d11b6601ec21e98ce82b7174c2e580ab0922122402285c30c8605e49db815b132e61dc0a88a8a82b714cc70b81751bee174c2e580ab0922122406885470a8a16940ad8de309f25e2cc6e849e8b4b174c2e580ab091215042a1806f00aa262c2d298c89bc705e472a89872f4a66623e9c5410a8a1f4c21683ec8fa7101c068849f0fa6356cb8c4dc181a2150ca03845b093e3626afb87d299e73c9c75b8f1896df15042a296d6969f3c6c78484cf1c591be61cb82fe8c0b3c542318f0a8a67014c0839876887711942348f06867f55fc703833f1c7e10ec0b78e588877389c780833f1c7e2d3c6f1957f1c0e03340bb81751dba3704739807b1b1210beadc809c867f389c37c8eff0a662d3c6f18f0109b62dbc32985d3028613d4041957f1c0e172c2e185431dfa1144245971f08ca571c3918a8119e6)) (q (ReplayFast.packedGroup 6 0x32419f80c3051e09ac0ef8051007e512c07a982f30e2151c2a097c500be01847178e931cf63bdc7288e110b3a045c39687612f0261ec645459d8a8e1504be297c32d890cfe2539590841f069c14780be828f056c01e85410a86071c2a586ef028e35c20efc1f5010e014401f944b0ca6195409181110302151c2a097c501ea0cfcc17805f00c603240ad859d0186116c23c847703be3a4474483cd099e04ae107812a83bf03d40fa805f0192077cb668129061a5cf411c8ec9099e3b0a0efc1f500c601843a0873b0e7e1d7c3a387c50dae1cac7858e751dc2136c0e3810506d20d9c0ef472b82b60f341fa9717099e61c479046d782b639148088e408c0b0f341fa459d83ea021c028803f2896194c32a812302220a3c2ce80f503ea60bc028805f019204a43028311061a3b0411c88148c0b3a1c1858e8104725cf22cec1f5051e09ac0c08051305e151c2a097c500c21d042ce86051d0e0ec47424605807e0324188830d2f5e3b022cec7690b3a0ec473897811d0d167674297811cdd0cfe0fa982f00be01840648e791d1e071c19f80c304d60a3c77a83110a9f1d9c094433f8246017c031815b08b611e423b8b4f1e1204ac1e6820f8e7e1f141fa41f59bee153c028803f010e512c0ad83db0ca6190c08f84ca82b7056c2ce813d007207d419f93f3085a083c5b78df70c0a1b5c395874f0ea214cc6dc97491b851cae0ad833f041e2dbc0fa8df710a6167236bc20f16460cfa302c5410a861684302815b03ea5afa302c20f2f9214b47934533a71e1cbc75b420f83ea0cfc9f985d30b8611543028d9b041e1b5c78b8eb10a66089476546d7841e07d436b872b0452089c74c46d7841e103c36b472b8c0a16740ad872b000e5c12395c59d067e18140ad820f0b864fcc2e98455027a07d421681bb0e56395c31f88ad13be38e2107c5c31b36181419f93f30ba611543e9820f139e14ce491804f080e14ca107c1f50a86151c10a820f2db914ce0ad859d027a395c31f8e470a6638ba4e7c7d3139e101c02785c303ea366c302833f27e6174c22a815b0b3a04f42168045014e4f8477e8e570c7e22b471b89df8a6638724e7c7d30b8607d46cd8605067e4fcc2e9845502b6167409e842d008a150c49180a727c239fc45693811d45248eb638f0c915b00e4207861f094a1f5c39897208fa7170c0fa8d9b067e4fcc2e98455008a150c7538f17044e029c9f08e8d009a1cac20493811e0d1cae0ad833f0c0a170c9f985d308aa167409e8e570c7e390c2998e2a8daf056c0fa88ac8c0b07d40ad80db01b23a9a2cec33f0a864e0419f84c727e610b40ad8e0d1c12167470581f51bfa03642038605094a1f543f784fd0d52170c2e98455008a0efc1db8dff1c0a384cbe486eb014e1b5c9f08d448c0b07d419f84c71bfa15042a1861f0b4238422cec15b03ea0cfc2638dfd0b3a3844be483bf1bfd167619f84c727e618146ff84ab0b3918160fa833f098e37f41df815a8b3b10240fa833f098e37f41138b6f1b5a056c02780d927e610b40dd80450b3a373c0288815046a37e412e937b030604e49368df28b3b0cfc263804527c237ec2b58dad03ea37f49f9842d0b9617542a180ab2f0609cc14f871911b21d9403b962f046a071c6fc41f5867e131c9f980450ba6170c395845501e261c40fa8e110c0a38242ce8229043a37fc9f08dfa8b3b056c0fa833f098e16746ff81410e5636b406980370b864fcc2e9845530e23844078842d2e7e1c641da97832ebe38146e796491be916760ad872b067e131c0fa8dad01a600dc2e193f30ba61154c388e1101e210b402299312f5e373c029804700ae5e0c6f98e090e3204e4afa41f5867e131c395987102b61954321859d01a603346e58dab326251341818dbb1b6a0b840fa459d8b3a1c64398815b027a046c16c942b0b860cfc26393f30ba61cac22a852d0ef65372302c33f0b864fcc2e9872b124611522cec5c3067e4fcc2e9872b08aa150c6e08c2d0b3a1f4c6e1459d9b8230b44ef815b027a0cfc2e193f30ba61cac22a9871085a01144e79783013e01e4002800d0e1e5d042ce80532d8e512c0838e408b3b150c2ce86051ba1370619f93f30e5661c4216815b008a372c4e797831c8e37b4028926d2e8238ba616c04f02b604f401c85c3067e4fcc2e9872b08aa03c421680450812277c31f87090e1e1cbc006811b013e0b646d7942b00a636d4bd7913d1b75277e2e1833f27e6174c395845501e201141148223043a277c6dd93e11b6d277e19f93f330e210b4bc1944d28fa60bc6eb49cf81a65c94ab2975e8e5730b40bc833f16de131c9f9842d02b6011432986550e56036c6178f111c16390c02880872e4a512c39b81110f4a13ec26d8f15035204ca395cc2d02f20cfc5b784c727e610b40ad89df1c1637d44e78dcf1ba61cac6ad87db0e9a06f4033849f1b82118c7044dd3867e131c2a197192b06641470449cf8a8e1504be2833f098e277c6fc8b6f1c16273c0ad982f326237ec6ff804d042e0504b638e09180f101cc3449df867e056c02289df00a2021cbb8944a93bf30b40bc80e90a8e1504be2833f16de056c02289df2f5e374c6f485470a825f1419f84c701d20114bd78c2d02f25b445b78e430caa190c18185cb0ba6150cb638077091208ec1168e351c82391c2318c069bd303e4b824dd382b6) (q (ReplayFast.packedGroup 6 0x13e4a7d430f8ebe00fc021804500e60c3c4bb93a50dee274a187c75f0086011418787dd12e21754b85866f12f216144b9865d0bfe249e33b8041008a132c4b684b70d1a658c4b747dd8d8201c4020803f006a0074021804500e64e9422984910a5a148425385a9139a268c1fe872b1f72665c9b590e5268e4d5c09e80d30b325cba187c75f007e010c02280730a920c3c37bc4530a5a148425385a92a2a1b5c956936a8daf1b0436b86f6861f197c29c875f0cee0c3c41a968312e50c3e4b6875f0d364df43ee890f12d24f0c4b787430962525c3638711061e249a174c323058e0ba24a3c2cd301124fe339866b123124c63af894b049a24b2494c947049a24a2434c329078120664dd859113711d7e021807310d227d44f588190ebe25f49d285a9123f00fc02284530a5a14842539515138a1b5c9b5475f90d227ac039891f0baa16a44fa88190ebe0b644fa803f008a01cc49f833706464bc47cb843f26011d7e434875e923f21a402080451262247c3398985288e27124c2c86913d627d44fd865d1032672442587f50d1a19f449f493190d227ac4fa89fb0cba206449889c53392212c3fa8984903301c4021804500e616142c8970b10312616434899913e924c643489eb13ea27ec32e8043008a24c4cad884b0fea2614b85858513335f2c49f498593ea27ec32e89eb1262656c42688130bc62764c3c93c3133124c625b842d13d627d40388041007e011403984cb0cde4f0c4ec85a9133212b42c88495268210fc7d9475f8ebe247a491c4b700820114441c66b099521b629c943090d3273c441893110da248c4c289df0c8a221c1e7886893bf010401f8019002e52824e7c9232cf527260208045288d26d62f086b2930b1494298996a930310e4bc14965a3520b8c8ed493792ca244418f893692cb0ca419688ee9263248c2e285232a91248e0208045115b190432584ca90a7088c206961e906725442ea89608ffb24c42ea893a8fa7179c2f788a48f4324bc4818323137d1dbe49d8919064627ba3b3c07b019610bccae475f93ea24fcc0481db059a25923a5c9a30a0626e23a1c96d0a0625ba3a0c53928ae1daca04473fa9e21a5a395c8190a0e262237cd55706da1dba37bc99d0a0e261236bc6d70a0614044cc46d7936a14144c045d58cd2655a2d2c7a12cb1167602a80510bb2173c152459b90e6141c43844f7af06118c9de426981ca09a21fcc2310af2168a1b0c16305aa5ff2134c4770959083eade826883eb02a40c1414781a25dfa08ec2e1217d016600a815b07b6194c32181f500b2385c0bd84ca80b307d400a811702f6016472e80d107f1016600a81f5022e05ec2a3854109ee5f1472581751c6203ec32a85d503020d8472a85c30c864edc02c815b07b6150cc3895df023a375404196c71cb60f340a38ed91c9a63240e3895506de1bda0a3c5410a86151c5548d87035e0a2cc64411d8a8e1504be2815b07b605ecc3895df0caa05d42ea818106c239542e18643276e150cc17820f028e632408e895518460dbc6c344f783ea045c00a817b1c9e033c1fccdd505ff047c107c03f0a8e1514a9e41f583ea0354065801502b60f6c2e985c30a86083c29796c70a42385c6ea8e4f1cb6397c7309871305e133c21f98c908ae33f2107c0d7002a38b472e42038ba6170c22b41f5802a36cc2988dcc822f056c1ed96ce802b018c0ad80d3019a07d408b96e11b5661c4c178dcb1b6e051c6e183cd0ad600546d782031b6203ec10783f90e865b32107c1471b86133c2908dc88407056c0a38dc3079a3a84b108dad1b92133cbb68716802b034c08b81f52dc261c46e580cd1b5660bc6db81471b8615ac101805124da0052101c15b0a82150c02189c90a9636d200ac0150082394408b80d303ea03346d5982f1b6e5b84c388dcb028e370c2b5815b0a82150ca268db50a96080c0d38aa2840719242e585d50caa15042a18dbf06c6255455181a901721b9c37c8bb2802b034c08b8db103ea03346d5982f1b6e5b84c388dcb028e370c2b580c902b619242e585d50caa15042a1944d1b6a152c00a820f1b7e0d8c4aa8aa303521b9c72c8c7e802b045c06981f5019a36acc178db71b6a071c0ad96e130e2372c2a58dad01f2051c6e1856b079a0164031803d0a82150c03c80150dea2a8c3e3874b03525c5c1fc814b0a02372208bc117185e056c1ed8e1e822f033408b96c71bca056c0fa98711bda151c2a097c51bae152c01f80c90a86080c6e88ed91bb215ac4e597af1bba0c3463f420382b6033408b96c71bca0f340fa98711bda151c2a097c51bae152c01f80630192014cbd780771bba08b46ec856b03be1eec1f041df838e018c03087690ebe1ff410197070646166a095c05f00c604aa0a3c4771b3d045e08b864302b60f6c02896290ca6132a08bc051007e021ca2581f5305e61c42a385412f8a016406486490caa150c0ef833f04fe030c135828f1066045c6cf81472d9213dcc718e671cea39c417f856b0b49051e07a815b0ba6194c2a18e151c32386c71499cb038e0f34b17895509ea051c3b144f782b6045c2a5808701920cfc06181f504fe00fcc1786490ca619542a085430c863944b6484f731c65b1c17f859d1c1e37ec7048d290ad635c22cec15b0a96014401f8087289603d402f8063019202a4216960f07c6056a08bc1f5010e) (ReplayFast.packedGroup 6 0xc3c038803f00e610d437488eb13b227d44f582c10b52180c15685912c96247c9688f8b087e25f221ac5d5061e010c039866d067610d446a88df118248c44474435861e5184039866d0676175421a89d3120e229419682a9253110d618794610cda175403984351222224c15485a911424b5a21ac30f28c201cc336833b086a22cc19688ab055a4a6221ac043282510ce2f58740806b1fac21980350d6e1d2c21a46b7806a10cc3f586d7115664b435b890a806b10cc3f585d50dae00d4b1e87fd10662294c9686b7120d1ff636b84332c7a00d412687fc88671b5c21999270d0226b2219c7eb0baa274c36b885b0ee210cc4ae88b32fae244435bc37d32a510ce18b86d7055a1fac2ea89d3061e01c403982c1008601142ef885b102660d4ccf8857273a1dc429c824b106265ec488995311660d9435b843304cd206616f908a886b19dc36b8959121610d41b688aa8fd700d44f386d7055a00d44f788b90cee00d44f386d70c1a58f4c96992713aa246442d867310261f76021804531d215942ee97f68ee710f495c475f8ce64ee221ac2c92b4d10ce208803f008a115c3b9843508661d7a3b9c38111f11d2e1c099528daf1b5cca98035061e23941c086d7861e236c18788c1061e00d4472888f061e175446a866731ce237a08ec2dd0239158e02180450ac517a642399ba806b010401f8035003a010c02280730fd617a44e486d70e964e9422985a90922129c2968521332e0ff49b5925f1f7243949a3813d26ae088c069972e8e9701143f585e913921b5c3b985ff008625dc32e892732f216143a1d70b12e117a62f4866f0ce61fac3b9874b0dae1d0c48893a311651d0e33799790fba25c236bc03f008a1d0c67286d68e971dcc42588450fea4df440c86772d061d2cca148198ee617fc4d694a5137d17a633787732786206442285e926fa234a40cc6730cb6233ccdd47eb8ee61fac44f865b0ce619bccdd99c91032233e1b28041007e06240b0957890331aa440c89be913f1fac3b985ff008201144e4889f0dee233ccdd83650996195cc9495f31205233e32e89be913f27244ce99c90cba26b23f5c84526fa227c33788cf0fd64f0c2f488d3935a243c4c845e9908a4df442587f50ee61b0403880730cee650cb4185e8919f227c33787730bfe1bdc35489ad1246268a44fc84526fa1dcc2ff830f13921fac37b88cf325626b23f5c84526fa0c3c469992b137d1dce4d4830f11b618343b9869b0dee26ec4e493c30cde26344e68413121e22accc6885a8ee722ac187804100861dcc33988db12e64e944e68663291a25649dc82cd06ca66a415483910fd51dce187804311b625cc4858243274a0dd49d182a90ee6273244dc65d0cca2442431c52108a51fae18e94a28fd30e3c15787eb2ffd1e8602180450bea159a3b7c5ff0c451d7e02292ba8e5717fca29463f809618fa2f4c72b134516fe2ff9453288a5ffa211c5ff0bc25a6219bd85f257d0c3e44d85bf084624fc337886313aa0774339830f0086011403983370ede17a4921843f247d17a601f804300e60cdc3b78f6a8847226c18785f10b7e196c339875f0bd2227c479884526fa212c3fa866f0cee108c34887e927861e82479d3a30d5e0dc447947e98ebe1a6c480860b0826243c4a589a3048e4dcc3f4490192521d7a44fc5bf0cde19cc32d889b0846227c48189b927460de40ee884b0f0a566c497489f808200fc0b081830a4a5d32211c5bf0cb61d7c2f4830f33922134a2184f9084619bc339889b1202268c49695568b7f17a42df865d113625a49ca45bf9392226c431830f0ebe27044d884150a0612c444f8961048e0e2c1b485bf0286221c0e094a8913f1d7c43189c9138226c4281889f0bd219dc49d8947071e2464363957d2f9525a644f875f0bd219dcb4649318fea1a3244fc9c910c617a4187889f0ebd24b602280430b0a5c2c431875f0bd219dc187869b125a140c258947713aa14e432f893b049a0e3c4b086c7128e2164aaa8918925b011402185852e16226c43185e9061e268c4d8865f126224b44a3832912020b1c27c9538913f011402185852e1620644b484f90846268c2c889a89137218c2f4830f0ebe227c44d48a1920e1644485489f917213e4211889e9137226c33789c91141226e43185e911361d7a40cc819137612fc4e0496993aa16444f3489b8cee22e43e988a10cba4f0c4e4889b0ce6182c44f88930a0e0dd4b4c49238cbe19dccbc96830a0620dc42399c91361218e43189231142218c02080450cd6132c32b84af0baa17a44b688a490c70104022866b0996195c25780730baa248c3af85e90cee0c3c038803f0be20b0c4b4841512da218c4e689a30e9617fcca182af29f6216c42c88130ef2514c31384d30b2e166421e849d0c7e3ce24b6c75f0cbe25b44d485032a6624ca4b6c65f0a721d7c33b869b32f25a0c281883530122404b31892c92d31d7c4dc88191376197c2ff9815125d17a6187875f008201144d685e913a6175433789ef09960c5c25b85ff0dee26fa2f4c9ad061e1d7c020803f008a14e42f4896913de19ac49184cb062e26fc25785ff082a48f428194a510ae503c275814311660624123837f12b925a618785e90a9226b4216875f0cc622cc4b49455137d25a64d686810082007425b93c332fa2644339860b0a0e670c48846f7882a)))) (q (q (ReplayFast.packedGroup 6 0xbc611782f106651886205803d01b6050438445d5879a45ea2c0c477018115b603a85a68ac719ec30083f30b1615b4405846a8883141c5474435a18642447e390c70ad62a12191c0d32ebd0c76205840f26790c4e01c80371e690c3e2839978860b1fd43c7867d06465f2c189858530c10b96209860108d50af604790d084f30b1c19186b684df09bc90183b323d109be1df990c84db04e40a08fda841b0394af24073807655a2038c67305a20c12022c25301760262021c79f0d7e1c0c42884e90b621aca020c17502f645a201fc3fd2bb610042b9848a806b005c0298076803b034423180b4803700f421c8019881653e200bc30f007e006446a801711bd006601f830f11be0064331830f007e2314039801b041600d446587eb0f1a20dcbdd4017803201c401a830f007e232c1b5801700860114b0c85dd003a1754020970e80e300d4187803f11960e1c462403f80e200fc459820d0032005c02180450bba58643e9420d803219741c4836b0496005cb87884b108a1fd49e08341058a18e4cd4831d0d2101c601f8035112d00fe01a803f07120e34492403f807e0aa400c8377006a01c44a894a3124a0ca44ae4071807e090c154801906ee17bc020970f295e274a020c017108a21449e087af06820f04162831d335100fe0208389007d01060218045002e19cc2b285850f42090c154801906ee17bc01a869912b2250c30187dd2d22207c31788470eda362cb3786b2807f006401f80410f1624ca020c0190cba0c5a01fc043008a005c33985650b0a0aa400c83770c061f74b48881f0c661dfa01ac947002d007618785810dae22aa00cc0170ce601040219495086a258400c83691171006621a89ef086a258449d8019061e239412586fd27821e9c1c98868803310d418788e5055222e200bc435061e006c039803500e208342c2801713ce25e42b189d50b0e20cc4f14017841a16140388043008a005c3a18071002e25cc106859112ed005e10685850ac6005c45588a50b2222ca00bc20d0b0a158c187801711b623542c888de802f1a6410685850ac61f4c4498379002e180c332803f008a5e8c2488452802f090c10685850ac60c3c01a8017110e224c00c801b003a21044e6860f0b021d0420b89bb30ea21fa106c0711126010c106826d12e622ac40193a5139909b61068071112610d4021826d12f222e440193a513a909b666f95f2841b0c3c4438893086a239446d88cd0cca1804b48888e80e3221c1878071119a26343018435132a17b44498043008a57cc156884d1026188c2c289912fea5c2c4c4407180e20c3c46d8601112610d44728665092a5e8c4474071841a17c4121826d082600d44498435061e01c424a89e70d320de49d1884d10a262243d789dd2c2e0e1418b832d0b020f02038c071061e01cc15e8887085a12b400b80c3112600fc17282ab04de097413c8f3085cb17c41218071061e01cc15e860f0826221c21684ad112610d402080431d52428491a8ea505ca0b8c9c6984f103e213431386af13cd09b6038830f00e60af43078413110e10b425688930082010c02284ff0c4209b413c820d04860aa475492b9214248d475282e3309e2134220420d886a22ac10688b88c4300d44498435092a279c455866506f214344d49641137511060218071110e10b425692351126010485082e51d4a3aa421a8045088210fc3a0938d103e1ad44f389d50c4a1614b854279861e010401f801b00863cec7b78f8505c209cc6a5426d80e20c3c03982bd0c1e104c443842d095a005c0618893086a010401f8043008a40cc79890011f9209b480b846f0882097417182e50f9a551445c426f886a279c2f688930cca1a643078071110e10b42568035002e0c3c061803f0086011473b925120023dbc21f887f2992213442298bb329609e44ac83a1249d083624a85e300e2221c21684ad1126010402180450d32199410686af0d5a09bc21f925105c6432a137c041007e010c79d82e31edd09b601f8045206610fc798420d892a178c307841300e2221c21684ad006a005c18780c3003601cc42688450fa2204c31386210b0a09bc2368de707de64f4c7b826d041a4022137c4950bc60c3c00d807304de09ccc9e820b1d15221e4438035806a27ac21a89fb061e23ac44995f3109a204cbcf85850086011444d970b13b1226e01a830f11d610d44fd95f3109a1dc4beb88bc910f227c44d8887061e0ab446f489f9126198444d8887086a0c3c00d8073055a0cb447295f310961fd4c5088d704162314b22986c9137221c18785811155221e4498435061e01c403982c1113623944f38887066624ec18f838d251a0e84bdc8960910f10d4443889b91260dd43328699061e01c403982c10676226c18b88db065a3a5c9e1893313760e341e089a90f5612c4aaa489b91260dd4332830f2be6212c42887f50f5e226c46f832d31420f0446b838530cd226e44995f310a21ebc42688130bc201cc19d8375061e01c4160845b008200fc022979f31d6103c49b9097251e3dec1e48439027a1d52449c435061e2464460890b11de0e3444d89372cb6224a419c20b30d91ff625884e88fd700d418788eb0b0a1624c3688d68e974aa47c6826124711b5e1878581055a223a35bc6672a991756187824b048e223a08ec11d25c20b8c85944e783fa139a21ac5d5006a) (q (ReplayFast.packedGroup 6 0x1f2c1e1813909a52d065678af507262d2258bc029162d2cfe903843f1ebd2cd6a5e877d08012cae16482cb17b92c8e18693ae96432c8479d80db1e692c8606b80d320f52c5e01382d6962b01541188076960717fc3068ace95e707340fb4adf8c0618042fe8b98959709842a584b294c746148cf861f2345284682388e51f6923b62e485c111d9279e01e803b006e3db23ffc5870ffd1bce5878b170de62c42453d1dd235a0b8483b477d805e00c416b456f98a20b1c5f844b393ce2c0c0938155142109de33982cd06fa5e62093c77d168a2d0435589e7160628441ce8acb055a0aec2b78b4715e65ffc42c878f10b617fc3418127166a0e140e0837f338a061ca05870516860cd456f9591162a1774194900f1d2e520c13b84b28b5b16b4357477d94221aac4f38b03073a2b2c2b78b4715e651c442c860d0d06049c59a83850d36070459584b1338a2b7c3328375058e16b4a85412793ce2c0c2b78b47114e4f0c293974d024e2c8458a84ff06ca2cac305868114c62d142f696990efa258456f4a639646279e2b789e7168d27be332836f2fa527ae213842900651aae5a08b430ade2d1c5798683071e507442c87f5049a2c0caa1865d0cc22d14a008ade8adf15bc5a186ab167e298c57946ab938a1aacb0b49c58ade1ba45a28b430cba552c36889c50d5e21149e089eb16062844b3d89ee96472c0c4538968951f04cc8af456f8ade1aae28a8a108adf15bc5818af3070e2d0c19482cb2a262cfc5a0858b0d562b2ccc08a108adf2bcca3f8acb0d822a3c2b78b20951f544c50888ef166a2cac2808b43167e2d042d0960094c71ba45a28b410cba552c4e283290d5e53c4c5049fb8a3658224fac2c906ce0d024f3cb43049a2bca4e2c9c516060dac1b38b4515be1ba433649c586ca279c5a286e9138a28424f3c37513cd27be56594a715e515be5a38b4313de1ba45a28b41065219742b78b3f0d165a5450849ef8a22185c37289eb874228424f3cadf31ca28424f1d7953379277e9c1951b2ac524c62c3955686bb19ec498416385aa058c1ae46f1a5ba4c2c1849276886317fc12382af07160da440b89bb2b56207421844e3871e1a0c1b582cb11665ec442284e28be308dc11e8302801717c49c3400984ba5ba2003c00b0012001c00286f12b9d277601b80d51df127662f188130862208a4eac38f26fe63ba447c36f111d274e20a85ff294a5f7c42d49cf81f6052a1a2c24732ea1e741a249cd855e0aa45c8454f8432004c39280af001a003c2a749c988ca02d24e2c515074254b24e0c0cb287223924dfc1b32b1e06c231ec63d068526ee12385ff055e64ccc0b49b98b821b7a4d8d8b10e4526b620a99c909f25a5a4d4c633337512ce34e84b287cf112c05283e684af17d435385db04ae621401949a389f255724cec03700760abc131499981d612b24cac235066526461c4945e931b0e3cb3c49898de651444874985b2e654aa4bec50d2a2925e60a196f292ef00c40e5983f07d925ce1ba836b17bd205618698a48f9f55ec171875d0e661162342c21300620ffa303c68507e6181c280841709621f3c2354017802e20524b8c0172aa525be00b97b682cb005c0b2496d802e298a4b4c01731fd0f9e00b83e692cf005c7594961802e629a4aec0173065256600b97e092a3005cbf3494b802e5f8a4a3c0172fd1250e00b951e927f005c967493b802e579a49bc0172f5d15a600b856889db005c2764933802e545a497c0172b4124b600b91a09253005ca5b46d3802e1b4a093c017024d249e00b946c8837005c20d4925802e505a491c0172895247e00b93e09233005c9ed4033802e00ca03bc01700ed1dce48c8773258e10e495d4773887e1dca48ccf871f0a10dc7c0490384ba240a489cfa104ba493215bc653056e056a488d7cb119620d23ccc79933751bc601c86f09137013c44d476d8bde1db2299c0d30a65242e069965e920f1a646c543498d020d22481c03b1225235632f907489cb1a0427247878bd6235236bc04f0dad0b9624a82e4828f01240a346f9848e1be21b6c36d0f0d22f61c7896687ab173c1ea416782ce64021c9c39332a9181632f88bc88b304dc22c458181ca1602212c4050c090116212804492030ddc82448f9842e5e02479c0cd1f3523be1d08b5091d717fc67148e58196657246fc6732c7d063e0c796a091b71984c7d48d7870e5fea402c661100923561b397d491a70b24cc448cf8cc2639a466c5e52ce1232e3309662918b0364c3e48c18cc2555245ec6772fb922e632f97ec91670e3cbf848ab807a5cba452c0552df9228600b823b26ed227ea1c971e803710e48a08719013e0014008801a9137036c77f43f5826e03dc26783f52db5225ec29836b06ee281a449d1f7076a4b8a447c847273a0b24b1d85b30681221e34097b490ff650ca59964290d30dfc6f848338b82171c244480b8242219a401c96313e2093449e47eb81ee04dcb1947dd9ec2486c21c92088fa717ccaf847cd82821a423e2d15508c6456a3d0c05700a248747fc846324291e365098a0b07e628323bfc4a729a2121cb1195fe8edb091c1b899b90d5d1d0e00b805707fa51b401f43038ce60c0a3a0c25f304d1c9e00b975c8dfb133c69b46d7881201ca35ac0371dd11ab60668de88c730334a1743f58e4e1f14058801107e918961e6840507c1) (ReplayFast.packedGroup 6 0x36aa708c2af2b45382e206863e93bb164c0f3409d92de04fc16c811b0e6e1e94399871b0e5a1d141df8013044e187c0908e0b27ae486c29199971c220e046fb86eb03063d7c06a809d09824fa490389dd000a5cd204ec0d50ce604fc16c811b0e661c6c113861f09963834881863f055e165c2c68593013a12cc5a588b700f20fa449d93d29bef05e48b680f909b613ec21695911bee3fda708c61f1c1f0ee48f74e0b92de04fc16c8013077e187c0908e0b030604fc08d87330e36089c2968f6701aa0abc137809d00f2001403d89dd1ffa10240d085812431383608381309c170b6408d87370f4a1cb43a282271c0a05e4705852d244e45cc29084c101f2665c90784db081a13ec2169591060e3ff4067870e9c17048433984cb0a5a1484239922b244e45cc03c84db01f2052a702c1210ce64fdc0c28657011211cc265444985a2048433984cb056e112404b892c92df0efc009861f024207fa46fc8b51df107fe0ff852f0a6243720ffd07b0a5a420a0d2c18d242102fe7a0852d1e75004e09082d9002606948f390b301b204f408d872f0e9e0abc15682b3076e4bac05f965f227102fe09090b3027a0b6408d87330e361cb46ad80d91d9a3b2c0ce9189304e23cc7cb902301be021cac881a7017e588c14b829524e260fcaf7804d25e24bf42058e56834b069400988df055e0ab415a8121077e42041d99201024608946fe82d9244a07fc8b8978b0e5a356c1df83b3240238144b788152385381655f832915a107febc587330e361cb43b081791eca027405095cd00f201ec21e81ff1ff6487c8e181a1052e039405f496f84d60a5c7fd80cf1f35237e00982ad056a0ecc1df92012212048484082d9027e046c3968d5b026606740d391711f363fea2bec6391f9d069600981a523ce14ae1de92e0834b004cc3f40958dbe06940b683a5011e025414f418d80ae06320e4c0d9019e3fea0c6c1210316061432b81210ce6022426583d11275004e09082d90026015429590b3031a05fc0b98f9723124c0406a80f902321ccc38d95a32ebe097421e93cd25fa03bc03b418d824242cc02a93f705fa4b8432681c904564f3c0c697130afa44e47cb825f01aa312403c807b00fa24ec811918907f65e4a295c96f0242237c0bf81730a565e2c399871b055e3814c138531234538160bf85311f7514ae79f906b21be035415790e71c0614ac8714e0381f656ca46fc96f0026015409093f711be0bf43268657059e072411593cf2ca615f4b898e03052e3814bc587330e360abc15a83b91f3e5a3c8154e05877242fa701c2a702423814705978b0e661c6c15783b31c05382e1d990c69c0b048433982a109960f440194e039f4e609c8ca496f82420b644b78e03027e046c399871b1c0a05fc0b982af1c663d3cc1390f09c0b06341dc91489c0738cc830496f80260b644b7813f02361cb46ad82ad056a0ecc1dc9151261a38240b990311f3646524b7c055024241848638e091f9e09d40c6817f1e7e1d9c12e908b045625bc099418d91be04c2009c0130a624c22009c18d05b2004c15782b50772205493c817f02e63ddc8bb807d1891004e0c6813b054e37940909093061a0abc15682b5077242fc0bf81731e7e41ac03e809d00261c620c6c121031a42cc83083b31c66431a0c6c2d9031a380c702418d856a0abc16c83b3027e0ee408d872d0e66356c38d818d229205fc0b98f4f2b4643c20c6ce33031938260c88132831b4a040998191031a40c489091949c0b4bac71991389c070abc1d782b525c205fc0b98f972312568c07c8dff8e321cc408c4dfda10218fc8844dfb9a361c626fcc03d29f137de041814a9beb33441c38c7c884b118cb8c9627084937ce8f291d5077247ca6f3c04d00923fb26f2cde51bce089c10c92709bcf3794931821d252d379610d8229044a49a26eec21d045246e26ecd1c30436479a6ebd1c10436478a6ead5fd0c49346e11498cc97273f740c08fbc90530c5c58d8d1b18ba20a45c94dd387d200ca39fc65d06ea0cb439f970e8a9f09cc2a74dd188d20fd22add05521ea43ec2ad90f69b9f04e409b90708133173c04c4c49989202726e4c13f0e1d370e85890b9077242826e0c17d0d7530b62348c2c9b7f36fc6e08fb7086e3eba6e0c439087a4d126dfd3431f6a10fc9af4dbba036118c9624db7a6de1194230903e9b673f4423190d49b6310f47824daf8816006a489c40b0c7d1d2e3a58f73122536b6b0592cc9b570ee49924d8b9fa243548728469164742d47e8906d20c6425409d8b22919b0ef41df92dc8f2f091c1b4948f0f2e23326a5c3290fd135161f280329a530fa42b24ce3819a40a266fc3d90065322e288974a86830dc412385ef31aa0d0263fc0ef0e4d30be2f78f22802f014400b4c2d81960fd20f2c4590e661c6c3ae81e703ca01847354b99886e102c06b849f0fae1f543db938f27ce5cd23f6c4fb0fe21fb43db874507ba00440a54b91839607c25b7c4c7237617548e044898ba6172c24442a1811e02541504b5181a62d4420692ab098e5d0484d4b518272012c06980372c3e1c2484d84c725625d0c9554b4980725742191c0e500a21c9a033c0d32daa0c8c03393bc968f036c21e890b0e9a1d3c39c938f2b825b325a2c0f72d99221e16483670cca221a5a1c6eb0a692d065a08b068f97593430f89888787))) (q (ReplayFast.packedGroup 6 0x97e15a8daa83cf17e4bd6418d804e04c2050c013000e003c090817302e20534050861f044e43747da932501aa097cba9915f0c7e3124204859300f64d44249904700ae496c070823500ed028616c8fbb21ce03549b29369265a10f412f80a10e321cc422c811922ca03d4bb3414d8a62001e007814d054e001c53193d901b2004c09082d9031a187c11390dd1bb61cb43998d5b0eba0bbc17b925b08ea457c31f8593055e079a23ac2ad076e23cc9999047034e04ca177c00f029a4f640908e4b031b4f6406c82d91c26439a003c00f029a4f6406c8013054e048416c871d031a187c11390dd1f6a04f408d87330eba549417b925b1b4a079c0038474831b4f6416c818d05ee0bba38ec00f029a05e40c642ef81b23eec873813d055e0acc0038b490e3a49820c6ce1927b10536090814d030605340078121031a0bbc3f9861f20f6440cbc5872d0e6e1d143d288df824241ec29193ab332e37dc90d47f385de06340a6800f243e442409090812f161cdc3d2872d0fee45c429193ab244a48a41c084db0dd613ec36084950a110bbe06c818d029a004c00781210ce60b6415b818507020bdc17786eb0a461b0435187f30c3e089c70e8039027a046c15783b70e661cbc3a78e2f0da257acb8584b30b26164446f4e2facbe453270ed05f20d2435c86c813909b61bf40de90cf0e9a0f5c3fb845b0a111fce3608e1320c2437c71790e320d604e41eb84db037a116cc4c874c831b0534009800f024219cc16c82b7030a0e041bd82f70dd6148c351813313b6585c0da80df010e564448f8131085a00b407a84bb02125adc26586cd307e0964135818d0fe6187c83d91b1237e484408c81c70e5a1d84b1747f39c62487c8409229242e0464c6e9736831b0b6406c8e130fe606326c4d06921ae136c86c49db8d4604c436881088fe7187c1db90c4831b0b640c686c121be41ac87195c709b63f3c06f9591123e10b4c3684fb2d6e1fcc86987d92e6d06368ce96af21b50536007801302420634706814d05b2062c17b8e390c3e089c7af907b220646c406a8e370c7d0536009800f031a3834090814d01b20b640c582f71c26089c30f80d91e76417c8448037009604e412e890b0e9e1d443ac89dd0e19053606c818d001e004c09082d903160bdc70681a51c26036486f90611e7e422c21e89db029a242a0d2d0db2e8245720c6c013001e38cc0c6861f02f2148cccb8e452206048483d82d91b12133c0d28e1c9c8b003c30f91ef033a0ebc8fe418d82f2391488481790a4648a4090908105b23624267921706720634723c23531bd39168fa819d30dd38ce00782d91c66187c72281790242391a719c0d902f204847028e329c7338c471c9080801346747d9800924b1386670c8e4b8c3e0ef49924e47877a42e25c2c1a3170938ce1de90be9c63036406e921e801f14bc0074b4b896616442c38b4a9c2f3d4471a8fb093b7097405044758b262d22217c0491fbd07267b280d51c71003e0e4845b0026385c17b812105b212a4253852d123e391c23a842f1c8a4f940078477056a38ca007c00f1207033c06a8f2c801f38c4007910b236a3d9caeb863e885f116c24890831206036423b842f1e82418c7e8908d212a04e412e827313b511d6254891f0a4214b4253845b06f60b640bc80a92b2201e404584751c8a0ad4718d10b2bd23ff223ac1b1054e420c7188475053e0e9483690631fa24324c8c4e479c1a04c4bba8182885f036479f908b1f9e38a412e842f2ea1391606c8e129c832e4c31c90528afb15f4835412d81ee04b271bc5930925072600981c91c6d38e68d991091eca087c12e871d0c7d38dec2584ac9c5b09d43b341c98026385c17b8491024219cc16c842d27f612ac0e481831c1a14b448f83d7120638b471980d51ecd38ce9f28e332432442c71ac4090c7d38ce9f28dfd23663d948e181c72bad38b606c813d1c5a046c15787331f761c6caa749039206420a1ebd50507fa0f5c265490381b2439c86a9063211a02fc84a84090272240a716c227007204f408d82af0e6612cc38d8dab0b26553c31f8f4c9c3f638c06141c989564fec0098e1705de0bdc090867305b205e4052844b0996421c2968521097212ec48f83fd026238c471a81c9060e38b406c8e1e9c5b089c716813d02360abc39998b7024d38b69f58e2c839307247194e3580a2030cc5489249c6748b4ba091649c63420c06c90d520c641b437e90e49c5f438c83590610dfa434a4e2c2af138938b631f910a9c533f3c03d8f3e9c3f033c7fe4e178a5e385a70ed4ef31bd224615782ad1121386eb9c84729c2f004c2968121031603ac48f81851c1a385c70c8227055e0ad470d91f7238a442c3e7863f236a102411a89192431386e1de97412295386691683bd2659385e090852d21060ef48604e159f1e1d9c80e4e11875e476a6d5c04f1d89027604195e880270274009861f1b564bfc29880130c3e02748f094c5024242c4702c13d05b238426d5c52f013a048416c8dab1c0a14b48f490b51c2704f4708d8a30235381606c80d51ead36ae6d5812105b205e429691e9216a462c06c96ae9b570484702818a92df187c1538fb5264a1d04531409d813a25bc09f82d902361ccc38d80130c3e0a9c2978e130a623ed406a8dab02e638445314dab8c3e36aa709c013013a14bc30f817f0a62) (q (ReplayFast.packedGroup 6 0x574c18182d1001e04c40378651008a004c15d838106ca62342c282b7000e1bac298852d0a46168c2d0855507d20fac49d88f30306025c0a985fb0daa1fcc561cf7f2136472c89192af01ae5d02479c3810dd61b0432882bb06ca05e471c95910bf61b540d7989511e61fcec2c871d0fe628aa479d2b322fa4abcae390128fe70e341c48c4c8e3b178432e93748b47048433984cb2ba60c0c1678013311a167ca7f96173316168c1d243a7874e025694c91d9076a4ada007c1210ce6132c2d483eb07d215542d395d306060b3c168864d008a004c15d988d000e04c404a84bf001e070c292861392320a8225fd42107ae53fa007c2bb000e048416c83a7001e060c23a893b011e026223ac0510133406c8ec90a9019a384a007c2d1026219443398121056e05e471c800f1bb6173c30985352de6147a04ac1210ce6132c2d483e90aaa169c1c082b70dd614c4093894b08ea028c0c140458242011432b85f10b52169c04a8339060502563258da50242195c2f8855703da23cc38e8924808b594409086730996574c00382fd0fe6007c01380950a6222840bf8173008a026409785252a0a0a8696290a9225a5d1c96a4095824219cc26595d306060bf41c087f3311a001c25f823104760a8404a861927be0a64375815312a3406c8ec90a90d5a461204ac64d0ca20e04090867309960adc0498095092512feae98121060619443f98673056e16a42d385550c2a38bc25f4071855e0ab4564400f81d6386a003c0072ca2003c32b8007024217c432585a700e2070c03b8da5112101c6090800f0cae0c0c00385f10b5207b42ab85a70ca6193cc46807111e622444928ac303062544b914ac3812e25463088ac291e7194c325864f0c2a36944928671ae4612fe04b818284a752bc331943c801f01c433684bf297e0484339800f0996001cae983030c9a62342c281c10a4a65ac5a441bf855e0ab4568409984a606fc05c8b1501320a7a25fcc49001e05fc0b98121000e19cc26587f3008a094cae983030c9a6234038866d0b0a0a9c0e081c30a4a14bc58a974d32d60ea414e85fb2bfe0d9433882af1616178425f979d1c6519c61578b5916722d5c58d86f7165d195623386e10b421704c0d4575855e0ab4562400f801e048433985750995168e0908e191bee054c0c14575824201c4c4680072ba60c0c56182cf0c9a19cca1083d7222e53fc9d2856d095a14d428a83a504dd057e1578a16812b0b4409089510b46060c00f8253011e112414f80f31629003e4798c49000e01c4153800f05a219543268651311a19b4090867309961fcc01582a107524f7c04a8493012e38e40c14095824219c405285a9030608c40af80948543048433984cb0caa391424982a1030638bc04399508543023c1508575053539160908671014a16840c186150541003e0038121001e0c0a2d1c6710b4624b23f9d5d30fe60c0a71cd7ad2e4638de036893a92a319c40a685a380de36942d148f3800e0484339800f09960c0c3f9815312a2060a3f9c7f30b4223cc2d347f38c2a1fca6fbc2d10ce237dc49649518242001c007830305a204c4328867309960adcc458071330231241b2988d0cda05e470c84932b2206c427f85210a2638bc03a97ad0bf60abc4a8861d1c6238cc585cb0b03b62be2719d7910cba2c7c59e943f166538c658d8495164d38be32686510b52169c1f486151b4a5c8c49d4e198ce205346fbc06f0b51376ecac81af1ba70534ac849ad854e26b26d2c615316531260038121001e0bf25a4cd77055e0ab425f8ad095870e9c13749ada9720ef44b7c3b923d1254697f83bf244123ce03783e912751fce32698b312760f441f495010b0501c6003965100e11d0e0a182af055a1d065688ac3159219744d6471d83865ce223ac6a30c22025c4a5425f8a62062a038c07107020a9c003852d0a46097c0908531030611d4a5f988d055e0ab45688ac1079e2afa23ac67302420e0415b86eb0d46623430c84750cae192c25b83030be259ec65785570b5111d61c086eb0c3219cc09082b70d46623400784cb0606193416882cf2cf611d42498caf12a24e242ec949a892715542fc44758ce254541f285a9222e05b4118808f0e85024e1298093053d097e003965104bd0bbe0678ff684bf001c009838102f205fc375852304be08dc00785a90b4e049c25c84bb03da3dd4051803284bf001c09086730606195c16882cf0996097c03a806d0146374c2d4425f85a204c409086730cae132c35182b7000e049c037814d2b22578c0d885552f5a186410cc2af055a28020a6c2d10cae029449641278b4e3dd403b40a1855e049a038c007002704849fb82fd0cae003e09086732ba6132a003c2a702420b64009800f01420534531800700e2187c86e8fb501f2035408c87330e3625bcad182f71b4901c616c8fbb21ce035407c81190e661c6cad1874104ba498417b932c800f003c05082a7029a298c009800702420b640bf80e70432187c11390dd007203e408c87330eba01c48af813705de08d448c825f26a10bbe99290dd08ea496a10cc00701ce05fc00780a1054e0534531801302420b6487380f902321ccc3ae807126ca03748b28493046a24649ac84070c7e08641774493a65a439c930847584b655ec177c91f251101c6090800702fe004c0298071046a5c4a038c0710261) (ReplayFast.packedGroup 6 0x1cc291800f0ce60b6415d826b1ba6026400e820d08e5007600e8dda88e731247fb420d81ae034479641099ebe032c7fb409981a6036c0668f3080e704843398073010e026408484732d6a132a084c0990242011403987b90ce256447228179001e001c16c810914c642a407c81190e624764966813d2c59042609086711c8a05e4293842d070201d433982b705b2148c37586a313b6585c2be822f02625adc07a84bb0212132c3669405090a083485390a32142419c852908f213e136c2b584611a61083621681190e6e1e941068e1301b623148c081e9259115f633989db0ce20b6409880f50afa168a23ac475212d15f608c87370f4a083470980db08f34a441da92ae841b474c8b391d503d3136c27d40998242011403987b90ce256440438e4502f201d40378673056e001c04c81e9060608bc0ea85c90bae17442ec824f01225b7c2be820d08f214b4150457d82420e0433982b708a257acbf5855b8dd61b4436781b28133249426581111a8901ce0228e4502f201cc04c8121000e25441c0867302420adc37586ab02650266039800702420b6404c852d00e60114722817907020854007800702420b643f985230dd61b042ab83319c2638e2039c045024219c41688131008a19cc03a806f024219c43268073045a0534054808b0576003c11986570996578c2b085c1054a39140bc854904d608e41bd82d90ab61484b94833121062d242be8fc90c7241a22bec0db1b662c8a198c3311c26036c0669009203e20547f0433186621c948b98ffd24425c6490c455b83621b7c1d441ff8afa41ea039c00f008a391411c81210ce20b4409886570a5a08cc3398075099601bc0a695e30ac217042a480a900f20aec135822d02f20e041b282d90a461bac0d88a950d8201cc0ff83310e4a1d243f888df0ab61cd624e849914d9156e0578dda86631cc43ad978b0ab507fe09e811b0e6a384c06d80cd20124114800901f1fc20c341984073824201cc0ff857d9f7e41f483f95c720c901ce0908673169239042be804b00e6036c0668fc880e7387420781bd0e9a1d4c6ad8073015e3f02722c07500de0484327814d125138e68e891d721f238de207863e9bf7012401c8f432212441487d9787027e37ea00ecc491c6e11643968d5b016a239400e845b07ae3d7271bc04900723d0c88490fb11ca04fc68d87249c67407c1da902e9c535e1c207804b027608a4a1b4b5184520ed45a88f7e9c0b4a5c1da92b48f83447c1da912288eb0ed484d4045824201140c58183001e001c23a80510336005c03b80c901c61f0485491d905ef0b6409e811b0e6604f496692d71f1a44b4207804b2c3e01cc114923905ee4a623e0c05100ee038c06480170242060c0cd867305b2148c5a38e0523a63d548e891d723aa43e421e840f1b9e5cc4b9b849f0f82473a5a3d0a72146428479c9071214a41642078b47087a373c2678755213e1f0622d83d688eb0b643e08e2901e601dc23a85231c663fbc8e98f5523a22ac48ea4e339c5e0b640a74e2fa146428479c90711f86429421e97569c530b6415d82c3019237dc29a819f1c32386c17b83071c26442c9169221236a04dc4c5c0f7081e262a70dc3071c26442c916922123d204dc07b8229081e1c3a70cc2bb04d63f448418f4120c604e44e04df784d6148c19c8e0d16ae374e7098dd31bb700e47f88ff71fa63fec09f804b08b208a420795209ba731246d284590e5a356c47289c91ec536967a191051562441a624cf5f22062394aee845896af02fc0ff8f351f7e41f4558907e817f2d240de874d0e9e1d446ad938f16ae00140008e29017e3f1468d8fc8817f01ec05a80bf08ca3cf25abc0af1e523f24bb28fca9693050409c905a96170e8c0db47c185b214b4c1186d7a152053c8ec404586720112309d0a321424164852909d213e184c21b84cf0f8101165628811001e19cc09082b7000e0b6436b838102f225442968523008a1baa562c05101be01da022c6c10d561fcc09980450aae12fc7098fef23a64744ae393d48aaf2b1483340458fe612fc2ab804501f62b14b8298a50616471a562d0a321423f0cae390a48daf04840c280890dad23ce06690468fe75614ac090168f7301446e9476d81a218aa36bc1210ce60bf49fb8657059e132c0f993fb07d238dc49446ad9e563f84bb28fe2818b031491c46ab8a2a06c44ed81b48ce308cc11c83028c9f048472393f68c2742947e18469213d053e09e811b029e184a315c11b0dae1cca314c5e10c4e207c9ce8847295e66ec355865d0eda335a309c1bd0be3034c0668f2e8b47425cc06909a8aaf416487c86ad1fb112fe8b39067230243acac09740818b5c1c9354097838601da022d09b23961ab480940138c5616ac314400faca201143398121056e001c16c801307020aec007864f0cae192c25c84bb0be20c0cae985a90b4e15242ab81ed012e19cc09082b7000e07040e185250a62653c3094097818a1bac94c90a9257e04fc08d87330f72189496280570ae6025a062cf750c22025e3388032801f003c11881210ce6132cae9830305a2011415d988d000e0b640988097018a07041d29299215249ac89692b7074f0c24c5240c5812e048433984cb2ba60c0c0078075059e193402282bb311a001c16c83a7284212fc2d083eb095a14d428a80c50131025e09086730996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103411180d3087e1ad2429d13321624bf4977924110a63e5236bd7c7098e062c36b8182962f2c5c0b64dcf87764c426d9c03b0a961034b614dab8efa0fb215bc2b70c5134c69f8863f220534a6cc583d12add3126027804d223124ee02680491fad24b6496893b0816036c591c437228258b2590d24304464c02558c06900ca036c110822924ba49547b88aa9ae865dba547c14128e925961dd924892770eec8a2492d877644fa479c0db24ea46341869708918b04ec19588c489773d4c8d780d70035071e24893f1220a442425d81c691bf1d640f148d7844208a48d94815a85608ccc9a81f08be3012c2f846cf89224fc48f18f5723ce1b3c8d491df087a1c642a594fc8ce3279c248809927e201ac38687bd0e3219c446f88d7102a006c7a948df9ec2006c9044815902a235e7ad97871fe923162488453220a3d0c88490f5220210f42a58bf8902b152c21b83e28fe301541168076838f43d487b9101038e152c21b81e32c620f8a315c62b221a0b8c89747b992ca0b7c17091aa856f0adc3518179057656441c1861905125584c1f94988ca31944859822321091946110822921150c4e328907d06263efc82a8f3520e638a48404749903641cc16e906e8ca3034406d8fbe86430c8420784970ca20b847cb943b204519467b8943b20050c863288321253e44e4111910c8643088411483212b86444a328c0390c7e194417091351fb63d24bc38049286d1b5e11981f105760e0cb8d824f0c320d3c15246518c7e00e47a28fd5222210f402485330e11031624880990ca25e2c399871b0ce20314367d1e31eae5e1c7f84671a44a3fecbc38f648ca3124404c8dfb1fa518ae16f82e1221d12ee87a90fb05ba43f2146c215051a12ea314c2bb10220e0c30c822d04a20e7c15245fb88725da400d87190b2a53f22f8c0491fa5175e83891b723ae087471c45a3811e06840b645998b2a0f8a2c7c0db11e515f69f88de709761c22293c13f027a04dc87d44bb9bba3762250cfd92032403c7ff9015081a57b2239c40b07c107be85092cb25724a440f79128889304ec00d43d38b3216542c78d84874f425c1dd909886630eec85b42d1ae7202a20a7d0a1214e3ce484b814f21390a3602a8076841b4b2c20692b883df08a4705419b87763e720a7c1410452103400d41098622570a05dd239255244b493587cf215101ce8ec801da5520eec94c4007800e14bc00e404581ae053c8c04007803a01cc070805100ee02ec0398051003a001c0908045038214c42928f8d021212840c4864f12760b4416684bd02d904260908007001e02ec854801d05b205cc53180f902321ccc38d8108829f01f402f80d7258e44a49608e2725910426966976325a502ee00e807301c206ec00781210ce60b6415d82c3051e0a341498215008a07bc119867104720e040b9864d0cae04242bf84cb1c1201e405c80bb280e14c4292819b041a0a440a79063216a438486a90e520da04ec713414f8c7e053a148c29126ca10249a8414fa2ca44ec8ab814f22290a46207840726b1083602f80d7233e665c547935f1c4e4d420cdcf411f323ea47bc83a71ea1032e06580d7202d031620782290c7d01ce00e80c51942048400381c300e5031600e852f0189053680d95b51f19031610a80c5003a003c0908007029a0624ba9825f0a4a07bc0cd92d5259a406c55892d283df08cc11c82fc8337066c79c414d803a05cc062800f0242001c16c81c10a6214940f782150ce60adc16c82bb046608e4116867104d619443268657329e132cb94814d1fa23d040658d8a829b08340a680f902321cb46ad88e51fce40fcba3904e841b3ed47998fbb01a2385a0f7ca6321524b3480d8f8d25a603e46ff9786829b45d48c5919b234605340a7419b9e5e3e2c7c28f4701a238da0a7c13f0c55053606580d71fd1031600e852f008a007465080e7000e0484039c5310a4a246403b80530541011600e80e702e205fc0078007024219cc16c806f0c9e195c0a684cb2bc615240f782fd045e08e42988a63215203e408c87330eba031200ec00f000e048433982d9008a0854039818b03060e0400e808f033604240a796210a5a0834148833120b2429c79c909f1b9e00dc069973f0ea2242a198c039027a046c39687330e720cc40699741225636ac89343319e8e3e247c184cf16890a4623b83d6841b001c8ec414f801e0114090807303160e0400e8183011e04240cd8215000e054c0a7820d2151053e0a981210306066c33982d90a46053a0a9c15301a6036c7c241539eaa035c8e8410980de19cc09082b7057608cc33886510cae0b44496893b099634a41e985f92e1900760398121030638340908073000e0b6400e852d0dae0114039801d092204840c1814303160dec1c0836500ea01bc00780070ce60aec11686710ca2193432b82d1059e132c290972902d212b49fd892d0212054c2fd82910c522adc52a8aa911ae29a20b4c92702d10bde2f88fef01963d52084c657089100760908073031601140078007003a042470c90a88213026410a82d90212083617b8e388213026411c8e1a813302641068108803b01cc0228215001e001c090867305b2148c00e82390fe6053e1988b46803b148c0908073001e001c00e8b211c5e2d5c13582ba803b01cc0228215001e001c16c801d0fe6053c71c401d8242) (ReplayFast.packedGroup 6 0x226c18e44478096312221ad01f08d24bca212d18f2636450c37e932087cb29e453a8a7311aa29ba1aaca8b150a2a2451b970115050ade43e8873110a21c446a887a84b3482c7fa9209240e571c8b5423fabb6121c21541cf8da21b54074852d2f8e1a8c40882bb30a22a5411d822d2a92638c015808930da5c2c1ff86e90c52079c0e7815b112e37bc71e8e231dca378477684cf0849073e44b8e5480c3148c030415181b21fca030c007066a0184a8a823f07ca113c22380a50896029c1f583db02b6131426084c70d46001c1aa96172702168412c80510f722b1470481b302a2073c0194259ac2e4e043748483036e0facb0b85a12a2a0f942278447014a112c05383db02b60adc0c284350aae2b7c12c96a702b200cc44888852c9621ea12cc185014a0f6c0ad86a3327200b408782591691155e0db96170b42056c757829b12ee225c11585570aed10d60db96170fe20aec7579939112e03d46719705086a0ed48554ce381b6338a15bc6c1000e0d940bc82b7070639d48c8815f297e02842f0859104a53826b7595ae92ef585c30c94e4847f148c11f45d79c1241ea11fc007066a01841f58007098e1304262951506aa585c2d093810dd20f942278447014a112c05383db02b61a8c14685d7304a06dc0d9807702a200cc3dc81cf839e08fc5798e4b12ed073e1ed815b0d4607440e795eb16931b34c1f47b9ae1a0aea2ebd515014e001cb7595af169206142eb9939112e00b40fb876c8baf585ca4496a70576084c2eb476d903647bc8fa8ff3235647b429387b90ed92d26360800702f218a40ff82ef1c6a38e21aac44f014a0f6c0ad86a30daa1b44738983f0cb206141aa81d3195e0e8c12c42ef85de1fca3a4c7b90e91175e2eb82b50fe5175e71a85d680c3131c26084c500c214b42918b489cf70d5c16b43a7874e39debc580f70e5a5c1439c80db0e2e4b0426792c896931ba400383351692585c9c08e7b1cee257473fc7c1077e0edc96c4e7b897e39dc4ae8929019206f43a7872f2f160e9c73cc3bf076e42b273bd6172b221b0400381790c52121c0db8e75077e0abc1db878d25c939d63f981c49693001c1ed815b0dd20cd425f86a30da239c432c818512ba24a40868357011201d403680c92a122d240b6967b037a1d3c3978e750c56416482e9579297d39d625f892901920614044810d00ea01b40039509169205b40de874f0e5e59ec4ae86e92f160e9ca5f80712af21d0c85d84d921792d269e189712712593c0e885c707aa603a315c62b0235155e15383bf076e14ac97344bf827a2d220e2c5571bd212fa030c4c50982131c030852d0a4607123aed10320f6665cba39210838b1ba415383db02b61a8c003959105de0cd43ae95d31cea01d42b685a90d1618449e996170a9239c40c28357021e0b5c0e281d103a6469414f94bf2af2206c87e91ab0c7e1ee4adf4e758b0a564437482a7015224a458a80891ce20a6c3558e6ba97e057c2f08dab855e1cfc501475dab220bbc15383db02b64ffc735807500da028c3ae9617270238d23aec6e907b6056c35180070daa1b4432c8e71030a0d5ca8483db02b61a8c087875d0ac236aa3aec2ef0b8e17e49c4848b07d205b4a8280332cf61d740e894bf0f9e0ddc8f74e718dd239341c14e6b854e4ffcac882ef0dd2001c054892900560e0c726961708021d74b434e4d8d461b441a586589c6b1d74908910320f638d490f4e4b8d9a57aa3aec61f1c950bbe06e82ee80c3131c003875d042a14b419d828d01d201848e395d30442469a146c215024e0a32030c06123ae175cb8d93e28ebb131426380071cd614b43748e4d20e243e48e88e392f1618fcae997450e66101c8d391c70eba473c170998b270215242bc9707236d39360748e4c9cdf08ec0934e6b8a5a131426386e91cd656443f94e6b8192001c726c2b712511f3e881907b23de46c43e791be9c6f45047268e50844f089c10f82251c6e4912733cfad0c3e3eaa730c61f1f2d396e30f92f09cb3432c30f90cc9ca300f43868719087e5cd400894f88d6b056c7c091250cb2012c35a937b02ee4a745798261246517ee106804b000a3d1c894912b0bf64492106ce2f04192a3e0a087730d6a00f48a094f90ea21c640088a8f013e3e1235acf810d6a45fa224cf55239a43e49f8844923a1393638c962a829f1244717814f0c7e39347a34e0ba0e2473487c8e0b23ad393e71b8e289c9b18fc00d91249c9737f420392169317262c6ff4e478922035c71c454ba8e60abc1de865909664b84579854b24751666206803d01b610dc0de874f0ea21ed42cc870c9c8b2bcc0fb8e418a8e196271bc2152d563792717c40b081e4af2591c0db16464a8a714c221045248da70ec3bb2539386e1dc91ea9c330ee485b4e17a5de44cc97e840d044e18fa704d0710c3e42026fdc4911bfa187c71c498b81b65d0488f452b9bfe149c6f380db1bf605e44c5861f0a55262e88f922f252e012c4c54dffa12e187c8594dfb9bce036c2938dfb0c3e5d0489c4dfb81b6447c917929722f2012c111840f1cad379e8e3861f23cd37761dd83bf254127768e893ff220641ec90f91b105c244f439982b5055e1d744ee95ec9bb761fc1dd92a69bb344cc96e92fd25de49047ca92f9009604e4130840d0446034cc5c4dd3a2664bf497792411f2a4be48c3804b0272)) (q (ReplayFast.packedGroup 6 0x1d768c69027262a571c98946578d82001c0c28365070646442488e750c3a187c0af94bf0cba1abc42587f5334512be24886c12f8e2044314823b045a0aec10a818530da4644c65811308061544257889704b32e4c8a291472b8e43b20ffc4913206022c05280a7085a018436080070be2096420586e9051a195c1778a730eba07fc08f81810ff201043f68897291222423fcd105220e43a4ae38fd28fdb0604205803d0082225cb1a803307960f74a7c87b502761f548f294271fe11d7629389768caf1b04248825908165f1c4088629047608b415d8185038e464444b80408663036c25f81bd2e0a1d4c198804d0096415a198c0db2efe0cc41df90ae81bf037c0438e1f2b5d079e09c81bd0e9a1fdc6ee918725f6079c97c462b9cb64a3a2bec0d901b6460489492c725224b2426d85090ff21cc4bc590a103023772265c405269d12be09c844f007a00ec4b2923e8117564404544a1a1f243ec1dc90fc838b04ec0e2920922de470401e80fb061a663a11fd0f90c3e44220e2c04b027607143fd823f007a10dcc144421a3a6187c912408d839e018c06e849d239a474c87c91d5011a459a1d3c0df010e56bc061855b2cf508fe905920922d6079e26d8508838b04ecbbf95ed235d01068f591f1008247cc046c0fb09b61fb2045c061011614b404681c502ea12fc0a8808902f21ba400381bd0e9e1d4c39781e708b64f0c30b848b090e10842ab85d90d1608fc2bc829f0eba154425f81bd0e9e1cbc3a68d5b0ea60e9c19890a0874f5c14bc5800d01623f62198d09d212e423c10d977e847f12fc11f971b0c2619446e18dff066207e40a384a083cf05d4044817902860e9c0f3862b00aa2c54118856d0b5219bc26584af096e2494104857c8c5702a403a856d0b521a2c30885830cde0f5a0f3c17502f2079c1d341f98c3e051c7e741a5897e06f43a7872f0ea261b46f28403088e07e40d2862b1cb2433c01e973e8c57384cbc58e1705be450a0fcc1bd0ea65dfc22780391cb1079e0ba8151000e07e4b8d81e683f305e40ba892900ea12fc0a881bd0e9e1cbc0a1800730da379420184470c562e440fc866f3036132c2e084af096e0a7c2be462b897e421c309844f1b850e9e0a88007074e1df2309d78b0c550e9e25f8151037a1d3c397892900ea15b42d4868b0c2219bc26583d70cae160c30983a710aa18aa3bec4bf037a1d4c10681ef13161df4b8d9087094238a4ca4477d897e61b46f28403088e184c01c844e838b0184045852d011a05d4177834d02f21ba40e293c30c2e122c24385570bb215e414f87410ebb24a403a85a90cde132c2578743297d1d068e390f9236e381c83841c582ea05e40e24599881647aa0e2c2ef069a050c003892900ea07142d481571616055433784cb095e0fd42bec2ad055e1d04a5f43f5a392471cabc9812869b23542eb41c585de073c0e285850b5229ec337834d092a126c1eb920b1fea440490283f520f107169ff81c51c151546025893a8417185c24584870aae171c2ec80570416585a1f1c3bb1bba5d3c1f1452b841a0f8c948911f252e4a4c947804b027216621f1c1411c3a0eec5918ddc83cf0efc2958e172161071630f987f1bcd0236c8186e90a5a022c030808d03ce185c24584870aae171c2ec80572c2e082c0e281848417185c35184c90986047c9e9892f05a60744bf741c582a21b04003836503020e0c25f81c5232206f40af94bf0e9e1d4c32e85e10e5e1abc426884b28861fd410585853345082ea5f85e102be1974b0b986d2e365c2c4e285910aa2590c53d8697034a088489e8147086e3f2a0f3c52d01160234374820b0b0a5d34c81800714f60d5424a81e7065737741f192dc83cf640c36080070302079a105c52d011602340a8974d32061ba4003832b0992130c08f8181041615f2312d1990c3e465a2bec57d06a9082e201820b27a515f6c7b809d092a10946ee83e3877a4a42105c40307fa61b4015803101520b5c03a820a86ab282c5408a89146e0abc19698468657640c3608007030a079e1c1919102a208640e2408db2061ba4296808b00c21b040038259011a585c2ab8403013a0d3419581810eb9027653c8a750b1629ea046c6c100c214b412c99030dd2022c00386d5013a061426484c3023e079c2c28a7b069a122c24384210aae17640468057006615e49e9829f05a60e921a6c1cf0657125421b89531415079e36886d50d464db432c81e70916121c210808d00ae576c0e8803283cf1b540e7936d05de1a8c6f3832b03ce01d419798f730da0ff40e8877d04175224105432f86aa12541f2432ba7e200f42a4856527665c6cc368403069a1ed42be832f065602b21a6c3e30c4a10dc909409d8d820184296825901160bbc2f899030dd2001c0c0838303fe0d3429388d50b0a2a1422d848727ba29ec54a91031fee02748b64a958a4e102c21b8dd712ed29ee5048a7914f628d42f2873e950b1b4436a86e90a5a1a8c3608a851b3e0f5c9ee84030cde0f54a834a8583fe0bbc2f893ef0eba25dc1598a73a2ce3fbc8e995c723a925de387863f01f243a246ad3f127fe21f66fd8d3090f7169c2d0823731e5152e6ee92ef0a964a420e7d1d11c1e4782045c1cf0115155e30b848b090e1084200408b90220aecc28822d0c32022c15241cf80c2001c0e7444f81b606f43a887530e1a) (q (ReplayFast.packedGroup 6 0x279c13686f307a62ac497890231f2e5d64982426d8272050413691311e925d6489b46f3889e4f2c2a846f1800e184a367c39f05751ab618e84c7007e5cb429693f1023e130c2648041000e109404686571df602642f8921b1ebe47848819207027619c621f8e368be317c436788c50ce1195e00380410dd2184e1c181868b33155c197459383de0efc429415381b2054a0e4c15301ba03547af406180c2072430f89dd23c100160258049000a1ab22bec3d3051a1c322bbc039007600dc79b41c9a366479c8eb908105c207222adc02b30ad12be8f792071ebe2b2c8d844498ee647447aa91d5105e3fba215d3ff02a611248e34425b0da24249e943f582b636e474e8eb1159639a21a6c1e7243d00fe02080070cde00fcb0b86e9069a131cb858567278e169c2e085c904621b9c14e864d056e0d8c1d9c17706b50ade1c1818702860e0c15b83f5076e0ecc70843f587060fd41da83b125150ade1c192d9056e604cabc929a869b00fc337834d0ace22b4bc7434d8082060c12f86e9007e585c9d2866f0a821a8c26083e927020cc49d6815502ba05641a983510cb21b341a684930b4e60442ed806f03aa249c215434d8a5a19bc2b085c7090a0d341d3c1d1074e0ad41fdc2b3076e38d21d3c061168e39dc3e041d183a22b0a1a6c52d057609fc135981d01322d5c1168df706130d34293809906120ed4190970501ee44ca184c309018a570c18f91e0869b149c04c88a706423e944e08e3286631ba416bc007070507460e880d905ae187c862974122990b5e863974122a10746900861f23f901869ff85d723a2391c7aa403fa74a19bc2a080410d46001c36a86d10a5a1ba418e84c3098e047c32c970b0ace16142e38e712712061c1ab81430bba171c1c286a305ae018458b81d10342638c01f88330576160c56f82b70ee6188c410881f103a50d49ce88470eea1bcc414951d1202329a18ec6e90082001c12f8183069e0e0a184d1031b4a3f4a15bc2af055a2af45668ad1158219e44ef41e783ce2a9c2c58aa28563101c18e428d8b26165c2c68d8484b32c84110822924b9082e5188a4f1486281452685870df107fe04681ff038d081610292e7229a0c3493e4205840a44cc184911a840b0c2c188926e83ff0c2c18891b883f32a2452d8a83146e282c2c886f883cf1644557415f8c8e526206fc02d02d902862e499a0811b168446b83d323cd022e09c8141226501862a2949c8083148c003833500c2001c04580a7014a5454020817502f222b4a05852d011a037c56294d52e22085477d81a12e2a0a5ca44816d005a03d40fb80a102be0cc4b828dc282bf036406d9291077615da050c17902ea001c1fa80a103ce0694abc815f23dd079e0bc81750e9106961578ae482bf05e440d91eb122643f2050c0dd05621f3a046c17902ea02940538007011a61ac0508b0b057605440af8077024e22443be40a1a81661ac25f95150142054415b807702bf12fc0de874f0e5e057c0f382370efa5c6c0d241e78c26370a0afc215097e06f43a7872f0ea6057c58a971b0efa184c0fc80b282bf085425f81bd0e9e1cbc3a985512efe02cc11b81a50ef902ce309909d1c3242ba050d7c7102208ec11682bb210e0854c3685512912632c201816d112e113c07a8ce32e0a42e2046c179281605d4053842d000e17c4146808d036e2c2c0aa86d505766114177834d162a049c11b8741274a421ca5f91172af20ff440d91ef23d60f2c2938018811b05e4a058175014e001c04682ef069a161458a8127046e1d049d2815f222e16849fa861108a217242ee829f1b5652fa046c1792f8e204411d822d057661b4a4498cb0806225c3b640418116545405280a7085a018435186c1000e07fc29686e9158a0e9c10a845b0c2e10642428259030a132408f8041014260f40d9855b05760e8459a857d07f6252c102808d03ce44a4877915922b6136c038408d85760234abc94bf038a1fb4059911e838b0eec94740a18dd20e9c22d8ac5042a14b436096ed232202842be96ed23222b1410a86e90a5a1b0444b820b162a071421280b3225d109609c87ed0eaa103c98b420b842a14b4360808d038b079c8a140a1adda0ae414780a08167050449640a1912e0234378918f2642578498f408d811a44bc05981410ea902363f688f325b50106045800700c207fc37483a70c2e09640c2811f09921c042ee84190a5a1214a6a845b158a0854052842d0d461b04105808d008260f40d9855b07422cd41fd894b040a5a94aed8585039e1094a5f80a12af2094c8ed81c521f910968e691c721f2071620581c4808301840ff852d0116001c21686e9074e185c12c81852dda464444b80410b3247ba12cc181070622b48c893bb2dd9082e11d82bb27e246449da8383030a010644b804121f907fe0459515014e0184003990303fe14b43748259095e0614212820b056e01dc10a88cd07c64a42212c811047608b415d986d2322632c201889719c61092257c6c1000e06041c18629097e46440a88e75037a01c43a7872f1b125c94bc590ee84b3665c90d91e122da136c51c832d153d07fec81808b00c2001c24881ff0dd212bc32b81130302082c05382b700ee085412c42b780de3dd415b812727f50966360875d0fda09641dd83bd223d1fb606d804b02725dfcbbb475d8d821d741dd83bd251d) (ReplayFast.packedGroup 6 0x5c6cb0b81cb065e4f0c30b8557057a05b406294f483971a8c03a80f303e2096404781cb2d4e1b3414e816d1992031a0e7c15308564fc40e781ef0096440a01fc52d02a6379422986e92c2e06ccba6823f007e09b410281e71496295452284f926b909b604581c4847f06cc0a98de508564fc40f79997040a486caf0916c83df08fc025826c83a3001cb8d86e9283e053eb0b93b30b821724373864d029e0a7415b83b33249053e119980705750026003820d000a097cb0b93392e36010429688ad0dce5c4430c8403057637940e88153001212fc1fd814f03dd0a9643d94d684bf001402086a3000e1b4418e84c90986047c12f8e44839f054c21581cf04db379c210823f0c3e04ec7b28e512419097e36886a30a82196412f818706ae5cea12fc6a30da2150432c8e4d2e7509660f895d51c8108362638041000a574c003820d04b2585c9c084c50a5a0e9a12cc041098e060c0c583db02b6131426080050d46001c3688e4d2bd6043cb9d420d87b6056c351976b0466038cb8d81f10576542412786192bd61b4415241c9800e0cd20a9c15303910016291800483a70a3415881c7a69e10149a0419b876a0eec985408d8d46032404c808d1992586a046c0c900b2026432c810f00a2068c0478481170a0b4c23f8cde80e3013c21740678a4e415409d907280c3471c8e590f920e20c2cae1403f8116054c2fd820d151e02349484005800e0cd4002400983924fc443e85d6800b0104003803f0a5a0014b0b85a1001201c40cd800503a60104296807108a6002401f96170b421ba4003806102a6019c0bb8155115a164cb88832e80cf010422996170b42001c0d981c700ce079c04e81ff9f664d7421f934080cf1684045815300ce1b520e2c61f077e0712030c5a108560abc03041d3808214b40388009007e0014b0b85a1000e0cc40cdc4a103a6071c0cd8ddd1bb1071e2d083d28337054c0cd8ddb038b18ac6d78f968337054c207861f092e2d4473f408d8116054c26c849680c3168400380610392023421593f102ee15f412c861f1bce10847b288c50ce101c6004803f000a585c2d0852d0082131c2629381074d006e1ed815b2e66541a004c6e90082001c00d8071038a001c020803f0a5a1ba4002801b08a600244f396170b421a8c15d83830bf2186412f86e7023e193432481d3038e37646e781ff00a2601415c87b9051208540ea89270806111c0cd80d3037a132c3a8419b8706066a0ffd6170b4206dc37c41c7ac2e168437480070706074c15d861908a617e435186e70c9219344f381c700a2601415c87b9051208540ea89270806111c22741d3827205047a4910d226244e4565912e838f114cb0b81b70b3101c60c380710705002600d800900e2071615d80c5a91255240bb88ac80e3464415d4009803600fc002852d00821ba40038071023e195c0bb8008817f47f48f083ad23dd0026b0b85a127e2114c35182bb0bf21864373864d0c9212bc2d080c5057609ac04685f1118a014415c87b9051207544938403001202fa062d1df23b6479c8d48acb1ead02fe2d0808d038e012c4f384bb0e121c2c03587b50ed21f1c05f81ff11f22dbc8de40bfa3f647fc7be91f88013168424e8499001207fc629401b807e0014b0b85a10a5a0104263938104be060c00d80c502aa05641a9835102ba0aec1358619114a071404c80bf0612384a038c04100e1006e02084c70306097c0029617270200fc2d0852d018a05540ac835306a2057415d8619114a071400d834c838b0ae413f81d5124e1212062c041098e01c6198825e803703141894009a3f647fc87f8f59099e1ec2002c6e90a5a00fc02086a3000e1b4418e84c90986131c08f8453000a01c40a9800902ee17e400d85a90b42445c1fc82150a864f4c73d803103a60ff423e8551065609b40de87532efe07141df82af077a0ab470a41c5838a4a7200dc177023e1a8c00d839f06ae057432c892311220fd200dc08b023e1a8c003842500360f4e11383d309364a5a045c6f10115006e003854b02a6006c35683bf0419006e315840b003618947cb46ad82a6376c312c0070c3e1dcc2fd86b51b66006c7b440098dd2047c0038187001216842a18e70892f4a3c00d8f7a8013054c24b8dd3011606f43a7938f093600241d08e4d0a86079c78b4009884a0024356449b844e393a004c20d051a002224bc1530da21a8c3788383073e39341a5854302b63c0ca7b8d41297a006c21b96cb1b9636cc6da4067841a102c24b849b0892019c31246f18272050488f861f22711b56356862b003639847bd46ad877e13660a985fb151d11267338f8080e30014020852d063a131c229811f0986132436886d50dd200fc35180070d5a1964378817706ae17e4250911707f239ec01881d307fa4f0c23e829f089252fc03895790e8647c426c91f28943072421593f1094212be257921e89434ffc2508de70842187c02588c51c3639447b246f1807e14b400286ad063a130c2648041000e39c40c346ad8a8616849b6457da2d63d6c90591011c06482212cd99722da486c7af8e0322050016020852d063a131c4f3811f09861324374803f000e5cb436784250d5a1bc40bb8efb0132155c20186f3011637646e781bd0e9e0014034825907a65d0c7d940058e9e1d449c78005099715f4265870c8df3225c0f393228de7)))) (q (q (ReplayFast.packedGroup 6 0x1fc4bad449ba9e6001423384990806119c2168007098e4fec0f392d7066a0acc22444998b4e08dcbc24481801e145429284810a2256bc0c28005298e001c0af86292ace08644a84497941e28e452f8a990ffe2a6a240c525030511fe09b813f227511f620c952a88f3086496942ef85de4b5a23ac4c708a5115606c890284db19241364449a6124b5c9b293592692459409d80dd11550ebe09c814122750cbe8b2912d0c3e457a177d26b0ad64b120ffc4c70302114a0a8c15105dd0076966928725fe457c82380cf0276153a007c00f0a4a14542888521030a061c00380050d42007419a81ff009a089e0748e6e83ff00143508007030e061426394f303fe13240e7986d0fc258d4b299403044e0fd44d6852a803b131c002801d278e53a44d68dad013a4afc21b92d2803b00142638335003a5844910401d935a0ebc00e83f483ff001423381ff278e53a44d695fa83ff11243bd833b046a5c2c19781fe889326b405f95fb075f5f1cb85832e84b7096c3c641ffa64a4ccc1d792cc80e70a3c9cc404d935a01ca007c00f009a001409081ff2e5a65841a5442b94f2162c53a41ff809a0484264800f000a07fc23386cf039d07fe026800f024206042888515098e148400282a7069652d41bf81e703f2082c215849503fd10ae5048a7930c629621a5c34b05750fee0f39368801f14542888521000a003ca5a83fb0b52445c2d08075046215cca8283fd040e00ac2e480a9018219b41bf829f04321dcc224400f809a0604007434baace0e0a007c0050a42013428a83fb098613242638d9b0d46003c21586db0cb20d2c1c1444994f228d450e98ed14b110ae23384219b7e02721fdc04d0a421454292800514c653cc263812103020cd415883f5011636fcb6a42b19f1a3eec30f8fb484ff1124854404d809a148400285250a2214541fd866b296a081c09983d7222e1704a81827f000e060ca0f877b01d2578c16887f1210e08540e9806700e2079c210844f05625de2210c42b0e6a37f213fc27f27320a3c01586e10c9665f21fdc04d0a4a001c0c195910c510136002804d0cd652d42928521000a144428a83d70266540c88b81832b5e079c1fd90e701ee4592026c52108421a2c36d85250a2214540998005000e0132224d0e70c3e4372210c5250a2214540038005030656bc4a882190b8a0e0a1fdc5a107ea05440f3970521cd013620181832b5e254402694e904dd01360388a6307ea0a440a8826f06760854210804d07f510ee9af92d30c3e4da2217d371029510ae881907b23c2381c8df4421a2be4374148863e87f7187c87343f98c7e45921fad3d923b10bce179950887b310642fb8454865704ec19543d5811202a21d9d3a50766522a1e9c13103610eceb8d83d4874f54141f59502869b14ccbb743318b86174c228419b883635140cd432b861a153a038c04b00e1041e22781072ef10c7601e803708910c4e25e855a844f126c113922f04464a5a184c14111550b7e9c088ac857b08ecc0240c5ad8e122205fc0c5017d0ae625b84bd2a2a65f215bc43926250ac60669044840b2494102429d8b22162c6874067897e019a136d83f1159097e34a862d0d2d072e0e58c0a84b322f4521838b14ad018603087f3047f1f04ba0823e841b627c56d40058a620012102c66f335e00ca0f7d73d2e7205b20d2d5930349074630c829e838b071430f92f72602408c6d88f96839f130c08f8424839765a42c88c22838b4a548bc900f2b8e4a4a002c007066a00120cdc033124a0f62002c5230009041e2068409267503160cd92e707624b72002c0052eaa00140988133000a041c00380c507421ba40afc383030903160af80c481bf5a2423c83bf076e4b9a062c005018a22b437397110266383430c993b0305031608b8005098a04cc06283eb1c1a060cac886aa818b03140028007026200b40fb40c5818a001400386e90262047c083818502660e841c140c5818a0014b0b80df0b4219bc2b385c10dce04c408f88ac81bf037c0afc11f0262001208ec59117f900fe106803f21720b8492540df818a22b437386190b9e17442e0815f2e16585c00280070a5a1ba42288d150576073c0a1813502aa04741c180df038a52fcabc81ca81bf07bc06f41cfadf2061208ec007026a05541c1811d0397072c10240c58dd203120e2ce0523ad031600280c52c2e131c0e281d10b424e940e782d702aa060cac881b4847f39e423a41d1838a00140629617098e07440aa8183036a66d48c882bb08762b12106c03f05be0b7484441d1800a131c0e84205a5ba066c8f741d1800e07420f7c14f1a5e0dac6d1411d83de047440c924483df0dd40a740df829e037c0f7884d108a204c9e0989312aa5f445f341efa95e5c3c61341d18706073e706818483970aec0e591f525c20efc95341cb8c3e4724b8e929a838b04cc00241538bc25a14020414f99ba610c6c340df96ca16445b440c587b6056c26289da809b04f472b40418cca66ea01fd24121620b8c96e4009809e01340249006800b001c00289950a460022014c02901bd00260028041000e083412f961726725c6c00484c90986047c29686e9029e07446f2803f02ee073c19580072e3637940e7808b02a60714003971b1bca073c045815308a61ba47178773092e604c0628155037a25cc3a891412539031622986e9000e) (q (ReplayFast.packedGroup 6 0x1840e583c50f5a1eac3b887f5270634fc6598787164d02460158005000e05cc1a54061a0a25df47dd402b801e05cc003852f00120014a8986c100c252d410385a10b82171c09986df115a0cd49c083ed090a00ac0e180c1023501860078173000e045c2978009000a544c35181c50b0a169c2b685a1046204cc0f593bf0c2e155c326864b115a04449c08555090a024404985d900c107ae0048005001e544c20181cd1cd60a820e2c1730a5e0024002800f2a2607149df86170aae1904326864b115a014409981112702025c24285c72e66249c0f58560838b001c002800f038a0736a3f83828197035406541c5801255d4002800f2a26100c2978007026610ec15882a102a236dc21e861f0c3a33e45f9873f19ed046e15882a101aa0a4413f8a6301f20c1c0a881c5044a3722080c00702350026712800f000a00249df86412a2622b49c081010a32171c35c974b07420b5a080c005001e0024a89974b0306031e29781970aad0026003800f000a002445686df0dc617041d082070705026607284ac8013001c002800f039a383426281c12a26100cb01833500ce08fca5a86b907da170401886e50576084c0fb80c70aee02642d08de500120294bbc81bd051a1d348288fbb26b24dac6ad8100847f07340aa8382841700140078534839b07040c141c787423644372864d2ab10546148915f1f6a43749a89363185a411a081c6a302150406234975081e736dc2ba40df8bc25e84cdd40c78342031a04cc45505ed023629795fe81171034204933e811336fc3a58a08803704f40a090b4803311a4820400f801e00640ba801b0032131c431401b801e00640ba8511001e006408080050036068c063850d170a05dc3f0401b8a1a00642638521000a006c2a385430a82172c32496c7222e1b84679828b01123bc4679401b8032131c290800500361b6434586db0806022c28a93c729d2653429280df1b7e28244e68dbb14d9022e00d868b08061b6c32680190992131c290800f033e00140a885150a4a022c2b28098811704849e7809929b217241ad802903e25d8411a80f28037006426184c9098e003c00286a30cb2145400d808d0ca9006e007801909861a8c26481770a2a001435084c70116159408185f90dba006a081c0190992131c2b285210a4a14540028467080602666df8098811b0d5c081408b801e006426484c3098e14840cf86a30cb21494046800505ea5c6c0e6881503e21544c3683f5063a085411a84030116071a102c2610872494a0aec43d086e3d6a0a8c00f02ee0062059d15f250e0c3497f40899b7e39f474a8d0e803719641ab8cae8033003c00d801903461444ad74019800a003c0ae85250036067c044842d09321a2c0bc80a7000e144429083a70766049c58a91172cca1e5410a83fd079639bc0a88067210e15446d68205314600640594205a3ee25bc8ec4089801e006c0449851000a003c292801b011202a40bc984b0099057610293fb000a14842928515001e006c0cf815d01d21fc4c368108840b1484292800f003602240cf9851000a05760a883f504fe5d04197411b866a0132084c1e720a248b48b290e7019a5d0200dc00f000a006c084815d0932119c24c96210346114c08d84c12e060d5ca81855927a5057600781092c42006c216819f000a1494288961b1dba01d4064800706760ac403383f5069a09fa084c01b001e001428a810909321494233818b069e148408dc4990d1618442a186a308a6046c88b85112a09046e22985f50ab2638465741098a42001400d842d0a2a042429284530a225414c7b809981320a440f393651f76414427b935882134fec00d40f387ea0ac46f280370975006e007801b0a1a144428a855b07fa00a40849961222e03cc028808f124a19accbe40f3801e067c290850d0a221454292801b0ab60424cb0800507fa63dc2ad83fd0cda00a40fb857707da03cc1538dbf07ca07e2079c09901e607bc10a83f500e209fc09e81c6821314940c582d7003714942888521001e067c002815d031605641bf834f06a20d4c1bd84670806018400d961b1dba0324b6c83f5013b09bc11f40618b4e445c99c806f04620754102401b8a4a1484288800508ce100c28a850d001e067c04e8dbf309a006c26297450b4e4f1c88b849304de5174084401b8a4a119c28a809d041636fc9f980990d4657ac36c83350036176c033826f0aba06f403085770e9a1d3c15d84bb1ab61cbc135865114220c8408d420b9ece489c21e9220839f03340698f3283374b4c086c43f1f19042695b912d24d604248544103821a001c58b40a5a3b23ff4250910b0a9e4712007c4ff000a003c28885150a4a148424094f308ea1b6c36e80a509320e9c7ba8453014256bc11381510302029c09387c3162a085414f821909360f8c94c40a5898e114c35183310992130c32c8007014e02940c08103000a53cc0cd8f7530da073c03b82f10fe2559c10a83f5043214aa0cdd3fb15e6114cad780050806079c12d82a70fe20b0c03782150472066c169820b09424d2401e84ba84b74b5c996926104b64d620e3c44f2ef2041c0e344bb80e20a441d7858f2ef112868f4910b061a471224dd3d51ffa47a4885832b238911d628a84810a421444007849b2b5e11d224dc4a1093512be82891a3245a64648b244a1898e114c050983b01d2) (ReplayFast.packedGroup 6 0x5ec004404583ce022c96b402b8012024c2638005001e544c015849927f6114c2978121014900ae0048093000a003ca898121008a00ac04494b5014b0cd40524089800a003ca898009008a048404984030112124404c84ad2db20074ba680c3030d02960f380a48187544c1c1947f01160d54b0992d4811300140078535008b002404984c7000a003ca89852f02fa011499c8088808b024c004816f000a14bca7984c7001e544c201843b0562298c02280f303a6030c03e9349087e5cd438c871f0f6e1e941ee84fb079a136c9aa40f3800a002429782b10876003c04984c9024253cc263951308061594b8d83351bca030c9a4843f0891030e6df842a805715b401540938012001400784c70126170437283a102420cd406185f708a614bc065c3830099030e002800902420cd40e0801d0382003c0049755041602640d8409da6d252d4c898b4a812700240908335013a05bc002809300990276bf98093801200140079603098e05f408f817707a6082c07280990186107c22b401980324d2a045c0930556022a038c175036100760bb804c80130074099801d000a003c0388009013a112c45686e3022e040c339819d298e14bc1d0815e813b0024002800f2a2601c407580f3133101c6002800f0a6a007401fc1c102650076004807101d2032c002800f2a26007401f8101277d0076004807101d20074002800f2a260274079c61701775644079403f801201c400e8005001e00fc29a8087888a113415d94cb050e5e6a038c01d01960024002800f2a2602ec03893bf010e0406080844b1159040616f96ea810f002400e8071000a021c0bc8100810f003c0028009003a02ec08d808703e9046e0078005003a185c00480bb2a2603ce86880a8811b09ac0f384ae80e300140078009003a032ca898403007e12641058491089601c2045c08d143d01c621695af01e605e4a34808b112e51fc10c8071215103cea8996a301260abc1504093941a284c5058607141d00fe002800f0012007405d84ad007d01c619b92c50fd644b201fc20b003b0024065800f000a1a8c00e803f057651fca658619050e09b4cb5403f8392007406580090a5e05c4002800f2a2612640799513277e0b7c3bf401d803a60e40048005001e05fc00e803f277e1934cd88334807f001400480cb001e544c00e94e90a5e09fc20195af02360a4400382a10676187c06e821507f100762978005001e007401f9513034a5d2a01fc005001e032c004801d2a26100c03980e702fe05c4be382fd0a5e1a843f8822705220424168821500e2054401f8a3680e301c46c580930c7e03e4879415181a212748168cf906ea2fca084cdb728824dba00ec009001e001400e852f2a2656442ab401d8196002407381710a5e56bc002800f2a26100c35180f31b362c5400e861903a21724bd640f38012032cad78005001e544c201827f0236298c07c82a10212187c1129308803b0a84079801c821300e4038829108fe046c084849d0e1d032e002800f2c06072415d80050382032c026408ba65a40b48fb90c122964cac98e808b019a3742065c00902f207040658005001e580c00481b103665b7c1d093bf0c82518c16b411b8522411c9a8915f26c64b340678dd0821336dcc1480b381a2037480d401d81660072065c0092b2200140078009038202ec1ea81b0817703ac29a4009801202ec099408d9446289c3038a208013001400780092a26126405d808d0a6a129c9fd84ab0306534c084408d81760014007951300121264297808d0dca114c9c094d127f6032c08d8007057651fc15381511b6e07e2065c009000a003ca8984990a5e02ec229808d2702534436f864132da10b421d8007019655d4bc9947f07060622065c27f0562032c14881511b6e127c3eb87d50e624e3cbc597871fcd02ee0e080050012062c0c18155298e0b5a030c2af0ecd00ae2568534801301840158009000a003ca8980bb277e5d2c30b8641278e046c0c58183069e0c4c200848f0b8e1ae43258641115a001ccbe86d70ac106962ab811b851e0aea039c07329964e6205dc06100560276002800f01235ea429a406180560024030802b00120014007809d0121029698494c325ad0276ba580070316060c1a780a507050246048802b0012001400784ad00ea032407280070316060c19d80a5039a0272052d4b50cd659541bf864b062665f204ec18303160e0ca89834f0422019c04e80a481230014007802b0a69018609a8182808b0354022402b8a5e001400795130056062404880612e963bec2ab40618012001c0488005001e544c0158189026a1a84297840303125e4ca8993c702a236dc15d947f00c255e46f183671969018699480611f410246004802b031204d400380050d4214bc007951301224efcba586170a2e155c4568051031e0a5c19a9381012e51fc24282150b465ccc07a8549088e046c99c874b017606ecabc81a48377452c7d090c1295a0794926411b856209fc14880930223035406b92cc812718fc6e4913a812300140079513080600ac29780090d42001c0c481352f26024499c94e91b5a1d2c6db820d16520dd4a564091856210ec030c1511b6e10f4536402b8a5e06ec0048005001e544c1b2800700560a9c9e38091296a081c1bf96550b8204cc15d8675115a1b941479381070a155c1fd81511b6e))) (q (ReplayFast.packedGroup 6 0xbec0fb44cd8a0e140c4c344cbaaf25654acb44c98c362612262c06f338102960528b5884330864c5744c3992a0e1c676430b861628c41948a3c897f12fc33e8683157112fe529867714ad128e20383f72a22128a16bc2d71a4d12f618b8a51156a093453244bb8cee59b434844af8af25bfa0dfc1bf062d006600c846108ca40e21f1c38b07c512a62c58591176512865e883291829126e18f832d18e112661c3831f2bf10e5e123869f310d085e1cb82170999125e66685711899124e34d860d04865162168c4b105a11206196880488ff11fc28285031a5511fe69985071aad0aae42d877105550cde258833688f30e44a5d447595922eb45b18baf119e2eaa21dc43b17a60ca460f43bd8d020ef222bc39d304111561c8838f16e9113e32e86651829112e6ae8ba128e231aa224c5ef272d111e582890e88770cb421d43bd8d060ef2221c65d187a19946d44441aafa4e0a21dcc1f063e31ea155c5e50556090c1334431848e092c567442b963609345754421964e0934576441f919e350a1fdc80731410fe6b30862701361044cb843f5abfe114c9c094d0829f053c6c641b7836e38340da43e58cba1a321f1c39111150ef633b8c70876719dc3408cc086ab129c29a40438c620e2c0218849282a0d521d8c3050f350e9e680824d18a9082630a82090b050d6e4878caa85b71fd433085df0b220b6c4364357a6fa6502182c2c706090d5631e85bc837317d40dc4351863e5efa1a7c31f323906e61f5866f300105ae27f838502d606e44b3432b871e0caa1a6d4af0d5e17bc259434b8b161c721a0c66533590cde20b87e6865f0c7c163838d2e4d0cae33297bc86430e2cb609484863b1c0c42789b485ef0bdc6f94319819e0caa189c5cb2d8e123a17bc2f725be0efc952430b865a0c7c52942fd89da13d2150c2a106d60dd451942f7877a0eec94a42f5901e4aa41d892b685e7032ca6f958285e350b4ac142ed8962105c42e42df956a29441ca8a6480ff020403f882285af329c691824d18bd09fe13f8ab685a317fc18c84ea856319940e642a1b30629a214ec5ef337d0a5e42b8291a73a211c1a0428f81f626c2146c6632d310a2e20b87e732cd0a1e1c78c4484ff29a41268a5484db31f40ed8cd084c30c5c67481db1921096e0ad843f086e3712129c79b0f0a1e74a2181dd0aa659f4176423f8cee0e2c1649677270508c63059790844f36a467781db192d085e35f97968427014402b848684230e24266420da8361ac4422948726fa20ea105c31f13a907e6a59855283eb3a544e541eb84660bca0f3c4632041079606b8dae83a7036c44f41cd8bfe1e620e5c0d72c8d071e28a81c6839301bc19c41c58bce094a0ddcb2b0add069606889c8833b178c218419b8a0a11020bfc4050ba905b610b95ba82d31444c35412d826e04b20afc51b11dd05762f1844282a317cc349414d819a06f208fc6692a5d046e32f958a821b25542c38cd882074adc896830b253102561378094820315e434240f3a2aa458c2b5911c8197020c4e740c781b65c12061d89b292613ca05dc66f2c6d029658681db15f5021e14e8086813b607c04e85050a0634b204ecd350a0e3562049d41d288a1dba048d98b0b3e4e02046c7dd02ba2cfa045c08b01b60364964408ba3aa037490e4089a6424bec1dd921c80e7209c3114071a446487421e8f628057036c066904280531a04361946f09a900764f596f2801f10dc21e8f5b1f260ed47d1400980120014007802b2e96145c0398089005200740c0817502420cd4038889726524cac97191932bc2136c1948a9e80e351fc15d804c805304841c29513296a1a840bb837f03ce16840389368803b0024015801d098e339200ec005001e00ac00485170112047c045802905760072014d74b2a2651fc2d1855b02da00a4200801f02d1007603980090242001419a801d01170024090800f000a0cd40448073098e544c0c3808d0b0a4f1c1c1947f322a08640458a7a811b01cc0048187024200141a580730012061c090800f000a00ac04484c72eaa544c29a81cd08b6023423b8091043210ac0cd92be811b11e410c814d0117043495f4089801e0014b0182bb000a003c015974b074201cc00484c7277e1904a89808929d221ec09080ca81130014007802b00e6002430b97552a26048419a808b094e12a404494b50d4202ec0bb809d036211dc0488b4b055e476489692d51f1a461496283af00fa389a044c02b000a003c004974b02420cd41d080732eaa02240464091a45a4b5c9b5916523464d6406c86fc811b048404681a10c2502360908335003a06c2045c073041502260c0804c810f5bc4689407380560024263800f000a4efc320974b2a2614bc063817b02423704229842080e3079c24b91a309b64daa015c071000a003c0158089010e003c00280730a690226002800f00560244039c08900e30024002800f2a2600ac9e380710242024403994c727f6544c0458177057651fc0f388972659022e1a5818680e7580c15d40718012131c002800f2a2600ac201852f038201cc2298dbf021229b2022c6bb0d7a19044dc402b800a003ca898009005601c4a7995af011605d4ba680a509324fec04984912a26023402240a5800a00ac007808b133214d2049c08b041501c60158009001e0014b0196df2eaa01c4045c02b0113) (q (ReplayFast.packedGroup 6 0x1644157968302d220f42dc9692832f198419684ba82d35a0c3c8883c823f1794313811f087a5dca00ac0150a260b6ca638a2d002a144c0b494d52786552c24582fc802b071416d835503825bb400a4169838a0b6c30b851102d21b941aa81972dd9071616d84a706da114c1ed94c729aa4f0c0e28bc317722ec45d48bcb15a6001cca081f916d50db625385112cd60fd20e2c4a708a60f6cc2e85dd2c3a0b6c15d81c529aa4f0c17e836d09fe0d544af81c1031e288c51482af25a6136c8c2436d86da10041bb837c880314645e2437d86fa2e1c5d68bb5174a2d9ca5794e7108a050c2db437d8bfe001cb5499ad16c10db69d1884d108a510c9be855317762ed45f48ba285fb53549e18ad515922b3c2598ac71606140c28b866305f90b6e20c82db06fa2f0ca6a8bb90dd62f1c200865f0b220f6cc47836d16f10df60e294d5278660dc37483db03322e1c2548b8c85b7106416d86e915a50b6e0e294d527861baca05983707b62b3c56a84a906fa11d4563850305b512a65c08b7f0a0612a216dcac70d0212c434e994110b62164a2184a906fa2af425982db15a112a65c1887f1711122e5118a2906ee17bc5128a2f1442198c29344198d52071425384190dd6144466984010d521bac9c0868b09160024514448b8a22185c9dd8005170d10060b485110c2e071425380a108a65bb40028b8707420554c92436da88620f445c4015a9aa129c20c877f0916257c2e685d1002a60ea180c4a906022ef42c88bbe838b53540e294c70dd2129c1ec809b31020dbc200836d16da041c5b344019792041c18b436d822e0cb45dd8d7706d90dbe55e8ad5022e2b420e2c401038a2b3c1b78ad2838b10040e28513094e146c0e08acf000a14d2293c5ff0d02140cb4c451b88022afc2008ad30802535425986632fa62b52200c1c50a2653542538401038214d40028bc3176a3afc5bb44a9976e12a45da4401894e071428981c116850dc6c788400838b07145168a01094e0f64a63809b0dd228bc0838a28838b28a40e28371145d14660038b6c86e317fc14e8a00838b535425381692dda114c1ed81c514520dc4515865d069a2134a2196431449071656784b315a216440e2836f86de145e0038abc89db0f8c27644f787fa4c7224cca910a062a720cdd79d09325e740cd850314fd13d633997e489df0554c6044ed96f60e1c5c6428787160a1a26ac38f149513161bd952289572c046228d4b199910ae2158afc8947023c40644a192aa0cc4533449b83b6321224cc19b1501005600a8d28821700540854257802a095a247c0151d5d123600a970c821f00540874489802a57ba21cc0150bb50ffe1ae831687f736741f98d6a84db09b46bf423f847e2ad21aecd7d18f2093466542ff87f60bfa198c65d32b6212c2c5835c85ff19e417f43139a1a125469c43099026620a17fc5fd32890bf61ba99ac85f7349424a8d5285a332cc24a8ca4854b299c1ca8a5284b728342838a0a847f29f424a8a8c842f126c25042058a060b42101c367093107d6306821680870dac021415b85fa4c9a0a8c36b2735045e1b3823e820f0da44dd40c58cc20542043c43d040901662fa896c803319a41524015802a056c04380590031021e00a815b07b614bc19840598a6214bc26a8516803300542988f1e802b005402a8057098a0064296811700b210b47328efd06125af40fa4059803200542e5806d00ae174c0288521091e12b200cc01502b60f6c198805300b2131402b8055008e00f400c80c5010e10dc77e8e5d1c5604e408340c580a2015c244815b07b60cc42628f171bda10dc739896a8033005402880570912014c27b8f1b169e00644c140158406563429682032b1a190c2e193b702b60f6c32985410a8a0cc429180c5002a021c12d818132f900562a185410b42056c1ed8f030662172c2e98e631e2e005417d96c709090bee2a1854507fe056c21b85430a82168424640c5ab1a148c0ad83db0662150c2a086430b42170c9db86530a8a3c4478d8f1d010e10e46e395911bd6031423282ff26a60beccbe42ff8a82150c69d8d3f0b1634f2101c4a30a5a39946cd84ed0946056c1ed85c30a86151417f870107fe0bfc255815b07b6080c216852d0a42174c32984ef0a82150c08b962912b2085418496bd123e3c9474a8e491cfa13d217fc52d0a42174c329815b0a821514321997d0a2e10fc6e6899905fe0c4a28bc087327d0c2600a815b1e1e0c2476844ed894614b478f44a38a8615142008d9b0946056c1ed833109da398c72e8437010f150c2a080871a220c0468c44ed9b36128c0ad83db0662194c2a085450c8613b4cbe801502b6145c12d84372c523c547838e430dfa5d5471545178ba6172c242865309de056c1ed8f03066215042a1848d1e2e3c540438cff19ea1404683448d82b615042a1848d010e3c3479083cd2e6e63441ee44f589b635c2276c0151b36128c0ad852309aa056c1ed8f03066215042a18f271e32021c246c15b0a82150c21b84ed1a2234643eb83010f6e123478644a38a86151472f801509ea13dc29a84011e36174c2e58f09090a3c442308f1d0946002437544a382b60f342a083170946162469e44f78a463c7a27ac5410a8661c4755972b077e3b1a276c4370949136610a977889ab10dc78c41f582b60f6c2a085431cfa07d217dc5410a8e) (ReplayFast.packedGroup 6 0x81420a841718a5022e34085ff015a5a0c60d8c0517f22c14a52407180520fbc0098007038a148c29683b300e2545400c808b014a216c42c88130fea1cac2c293fb016e2fb45f0830f17cd02de1d997d927063132052d94106b5022ea0583652a2a120c3bf983d07b2029416d809b055501c600983b300520fbc2ff82af0bca001c0e286e90a62148c296808b2786121c00c9591014a216c42c877110261de43fa862700e22fb42298bdf17ca2f9c20a94fb1be20d9408f4071afb24e0c6528ccd082a12742818205292e5c2403840a5b24e65045c080bd14bd022e1d985ff000e029404580b70d8602ec2838018817732cc4678cac816f0abc2f2885b10b2204c3fa862727060b42052cbe317c2111c5ef408b87665f6462683ef0bfe0abc2f2832d0cc264b49c19675301620f441a858512aa204c9be94190c4e650cb8d84612f562df2014c013000e071437485230a5a19ac0149515096e5d34a668cbd311605841eb808b17c60294660408b8116029465982d10a0e4d32052c5ff065a198412c84ba81172f845ef8507092a4d32014c5ff055e179400380190d0201cc040808b17ca0dfc434940b183600a45fb408b8bfe01cc1b9832d0cc25f6425d838509564ec40aa8a4a8103307cbec8c7a80e71a04a52850309624ea200cc00700323054bec8c70803317fc15785e5000e19dc00c8be306fe21a4a058c1117ea00a632f85912f9a05a41d696748033233cbec8c6d10d2310a009c007038a1ba429885230a5a0314009838b0bfe00641b485e5055e091c083819d102e5984ad680370ed6207404083c1078a099439586270442034c0a0809f0e321c7c68d973f0fb6012cc63845d082e00a44cf40198bfe0e2c00c8b3915c62cbc45b88b5116252941b382c90d02140c258885910be0d240fa87790f5e285c0a1836f0786134c268812303624ed405b80bd01162bdc210807704160fc426c401983b6045c56b4013867a071437480a5038a14b429186e9018a0064003801300e6523c08d80bb107a05146158c190cf65a0a0a2c8cf190902ee039811b291e091c15783690ee2605c04d83d908323212039c247055e0da43ce879b0ee21fd4c0b809b07b201cc20c8c2b270a3582039cc3d2812364a009c247055e17941b481c50a5a148c37480c50032001c29894d500e602ec6b68d7f1a4a12c420a811b0f3a1e7c3b888130e060994c0b801303ae026c21e98f509d2131cb06411ba91e325205dc247055e0da405d82c9065a198412f883d106e20fc3b88813273a1e0c3d7981700260d1c17583c901ae37a205dc1db17b901ce15785e50b0a50640eb8797192a527c5ee4019800e19ac0fb83690bca0abc12380bb0c9612e426083fd023617ccc00801931ea536410481d70b0a23ac03982648237001c0fb8247055e17941b4869f04a6051424d85f708a214e408d85910822303c30097f88177001c0fb8247055e0da434f80bb03fe094e6bf8c3d1aa6364c20b8601086507fe12382af0bca0da40038145281607fc44183db0936046cc69964a828b1a7c20c8d751a86345c6158d610a02105c300849505921984258867b1e261c4a05dc2470bca1a7c0038df101760bec0a28c21183230046078415092a3384280860104a50bee6bf8d53013a105c17d40bb83fe02ea17dcd530c02179469282fb19c2094e7899410828b0b2412382af0bca0da41968661293e075c9d294190b0a097c41e8837107e1dc4409939d0f061ebcc0b8013068e0bac1e480d306260514b8241f7867a0292062c007038a1ba4291866b2a2a12dc9c4974d299a651c65e988b0822050c1b282b903ee286c2f282af152e2a34300823f08022ae431382c9065a19ec062882083ef0e2c2ff95a9068a096c1c589e30bfe0c841648ad6838b19aca5a94c70cda1aec35c836506fe171c2ee81c5096e4e249e198972de6191427f852102ee65f401881f704a60c041fa837c860329841808bf119da233c5864301b2f202b458482d129d5094e5328ab5062e045c1c58bfb15c2642460441c58cd61ae42e086bb06fe0d9433694c7296a0db40e280090a2a660418b96550dca544c19a864b0cea0e141298beb19962c1c65f8cd51896198434e84b12cd1094e18b8253182630745708c2517ae12c429c865f2789094e21885a1062e0b24196866113ea2d049848253060232041c98d82838b071418b84751b1e309408b8cd488eb0c5c32f8475199632fc67484a98a0654cc6254475862e197c29c869f03b611d461c935b1afa35a4164832d11a612c433d878888eb0c5c08b8bd6838b12a40e2847508320e2cbe644198832046e34f82c9119e07e408d8b3288eb02b423a8b5909865f6a23ac2c90cce0e2cbed8b39165e1a04258991a838b11d422988cf161a2c040e28afc89530df466b8cdb1976331c5f3867709171104ca0437d8966145c1be81db022e32121becd93033a344a1b6c36d06fa122c2598a610a2e12a4553451797f2067461544a9822e2aaa245c3f51466299c4678a0688eb33b40568b092fb23132229cbdf17ca2fc44e98be2883330045738c190cf605a21fac40107ea2ae453c819d142d100651a8a03033a29021fac117119e286a1bec31714ca2ad408b8a3a86db002418b8aa514a2002451d800914ca5b4c17ec009142907e659b8009167907164e98afe823712c433d811a82d3))))) (q (q (q (ReplayFast.packedGroup 6 0x137405081030257564480d410381b634dcb84868901f604e4a3a874f0f6a1d343a28d5b1d723ad4b8c80830c72560c96284d10292183c125845b2a0a0ff43f187df05964afc1e58823105610dc205854d07bd02868ec8139259a51d43a987d90e9a356c06d8535085a028422d849f2b0607fc80d40a1a5a647640a1800309ba137c96680db2e1214d4050901b020656ba050d2cd01b634dcb84868901f604e4a3a874d0e8a356c27f8ebb1d723ad4b8c80830c72560c96284d10292183c125950508f61f8cc1d80a10872177441141038a6a048c0d692b702060c44935822f0671000e8ec813925a6004496694750e9a1d148c280db2e1205147c687530a6a012c09180cb0006041480d81ff1df2085409585130a16144454f824d154104aead781ad0672040a008d18501f64764969852125aa136c0088f8d121601f42174011a5a6461429092d509b6048c75d80112d46129c0958a9d0012066a095c1b303625b7c14a8299091100468ec918525a6148496a84db1332116c00886fd05e64b1423b901a802303ec09c80cd203609a496284cf1c4e00440954211822201f4105c43d2b62027a104c039006e42a40ba8f8c83ff101c20592c52e064afa0fcc42d047607e495f843f2b223e320fcc4c7085a08ec11e9299028208dc91c90a9227a1cbc3a795911f1a034c0de417fa09640d40bf904683ef1f147f241f5800e0c5a0e2c1fd0552090c13e41bb81d259fa00ec161003905a630c86e0828b10f4b6a411fa2b64bec1869284823b40341868fe682371a6422440c586f21ada05fc0cd01b611ba05dd755030502de2fe834a814b1a2cb3d408780e60abc0528b0f121e215c4238086814b0abc9e1808716260d5c4224087810e001c58e95f315b5021e04380a5016e02ec4348c5d2f9a316205dc0730d0202dc043941d10b6204c0528869017612c400380bf2fb222644b48b12817701cc34080b7010e507442c885b102602ec00380be81770b1c05d40bf95b62fe408e872a81771a6c43697d9096502de052808700e61a044ba89691a0e140c363885909621a6c43483171a2214e405b8bfb1182316a05bc27702aa29da052c0a5016e021c03986810176046caf885c7018a02fc363411b810e01cc3408d070a061b1c062c857273a2c64a478c5a817f13fc279815714ed02ee0528007016f02dc5fe824d179d02de0438073022e1a0458d86cb31ae1afc67b885f0d8e13fc28194cd1a1102960528bdf010e3294651832d0c0a327c6f88c4106ca1fa457e40a5800e328a043c38f07160e44620837f148a0d7c5b8407380e63414043808d1a0601cc6828cff0bfe34042bd885b102602945fa87d31622616c67d40a5811a340c6808cff00e634142bd88590fea1e1433b8661065a5434302858519f6506443481d711a6326a039c07314dd027632e8677323d023653780731a0a02341d38c9a811b31540398d0503821a0c1c7808b17ea0dd4332831f1622210cc8b8b8f0c1613bc678408b82aa0704ce240898c025e8a043c38f18a902069ce884713520842039cd010102340c0398c9b1622240442587f531ca2fd419683a10cba33fcc5085152c2e33f2040c0870102326a043c3a130320dfccd9408199fe3154c318b1080e7340c62a865d0f162c42038d61509d900a633293a306f255b200cc72911c9004e2f786ae801f003c18b81c50dd2004c1308c9113da35a41bf886912d21c146c78d7d0b9214e434e84b111b630e4cd38ab48027004c0078317038a1ba429885230a5a00641bf8381066a00a41ff8071022e19842548cbe80e32fac0ed8bd6805312dcba694cd3116546468e82df14a20ca49744019862e502c3828df1328e171c2ee801906ba31e46b9838f0652197c25d95330c1a12641af8bac80330c5c33b80290032198432f8c2502422574494984b05ed00a624c847f0a0652446af8cff08f24e4c5d240198cee54cc5288c8118b614e420a849316ee0d7ca488c4b18ca0e2c1b499088027003c18b81c50dd2148c5968b55002637c4ca384b3166e197c281953315e9004e1bf8381160e045c570400f838a1ba429885230a5a001c009800f00320dfc434940b0e0a651c259853900522b9c5ac81f91666164434e84b112222bea014c5c90b8e170443484b306fe17fc014895f090a56441f7818702aa01c459c8073165d01c6be6838f140900a61bf8335005265e4be6825b070a6062014c09d1c62022200ccad9161a2c2419686610bfe12ec1c78ae8801f004c00381c50dd214c4291852d0032003c5f88ced198a0dcc1968661119e19ec3488cdb107a20dc41a88130f0600a465b93c319a21a7425880710b0a514c2da81bb0e2101c65f8941903ae566c6284029855e1794670989d2cae32a2007c2af000e0dfc434940b0e0a651c2e48071001e00a46708495103a14dc040808b03360554c0c81871d3e021a045d2c90ef60222043c335306210d404440818826125430083ef07fa0b94236802f033602ac0aa83d2801f171c2e0895f090a5644cc58187011a1dcc77d877b283e02fc7c8800f010e0ada038cc011a2e233c6924029981e107c6a940198026001c0e286e90a62148c296802907de01c41bf886928161c14ca385c10b8e0064242808110b25ffcca0890f18c50206340837f0ef21fd404583732fb24e0c04e808123e64c84a4b80db2e12) (ReplayFast.packedGroup 6 0x50c2e38411001635446918ceb062e12542f18601015a0b246499813070e54c410197b90f3a1e6c5e387c910261e143c782bf31060acc2c2810f029e367433799910d0e16340ae81d72ab6587c173410f8d1659ec55b400b8a1a5454ba693c3096e1a940058bef19ce32d46538c4f0cfa04442c285910b1633644aa866f0d16043c212400b8a1a4e242e7974d028654549e181072866604c096868b2c2e0e141a1879d0f36204c3c7812f023a319c62f8c8f0c0212540058af8825f30dc6068bff17b6178cc41867d2a6904b60968c37181a2ffc5ed8c310bc654c42c583090f3904b6cd2812d18ce317c6478c890b160442096c38713bd04761649617070a0ec41a141118bc65434b399882820f1b1415040c1923a0dac47a40ad8182030c61d80ad040d030e0618107183d030e0618c3d00120c5a061c0c317da2f640888b6909c613e451e8bfd307a302c305829d15c504460618bed185e2b8a061cbd924fe307c51e81c102aa02b406099111876047457185ef022230f41b28683071e04b4c60839d181666d4305944f2a16030c5fe412d81822b8c5b482a902570aec001411da8d602b406099111876245451e835f0382061c19a804d01d206ec08e865b0cc6309c2b085670476566208ec0ad0182644461d8111187a2f641af8b690c1a0e64341991715c504460608a3d020705540e340c181820c5a061c6630372309a060c0050dd603042af8bec8183030c61d810301822ff2081c0c318761ba461e8103062d030e0838c1f022230f40618bfd09f2138c5ec4111800a0c5a083c6c51479040e0ce8ae281871b0437580c195c602b43748317187a03040cc8bec818317fc2f282af048e205c1b48107103a0fe205ac2250452188a059ca3314ce25545038a61065a53b2050c415040900b601681c9204902466ea8114805b01540298fe7023a024405080b3005a3f42059c12101420154029811d11e10286011806f05b202840f89004814302440298fe705c20b747e8902d02fa06040bb8ffd039e34dc7f5409180a63f9c02b903f099e413c29080910e66014c7f380a12f163f42050d04700a63f9c02b903f00aa403410d813b060e131c81a817f0f6a07943108f3302f63ff2048c057207e411c02a8053023a21847f384cf209e403410d813b113614947fe40318582000a016d5730259009e06d9740802f20e405a4011861a04e4ac34003802202448ec8003225a04f4baa90a88023000c89680111c1a4612008c09123b2000c89692d30062148496a84db014202c480d8017034e4adc0138011037a1d343a287f7020a0e2c2844027802e02448ec80a1016200b480d4011a3b2129c0084017800644b4018809123b2148496a80a10162406c00b821501ca4b4c26d8143004e030c253847710ea21dc53892c503f24b5c20480112ef102c606682f10299028696980310a424b5426d809123b2000c896845b0142009c80d8083029a1d343a2812f01ea052a013c0e50182009c09740a188b60284016c003225a0244018852125aa4b4c26d8d65034e4adc0728053026200b40138165101a66041b080950e4e247c17797ab18ee52046a440a188b600c429092d5000644b480d84691aca4b12018c09123b24b4c001912d259a14d406d814528ea3e343a6874f0ea6356c3da87d90142116c05881ab03524adc80d8dbb1f360ff4a82826b04f600c41e592bf24d610dc0a3840b07be12bc252859525ad02c622d812f2b5e00bc1fe8dba814302448ec92d3259a51d43a68d5b028a3e3406d85352b06406c0ff8755085a5642048c52525aa14bc9668003225a4b4cba9918509b6024485480f90266064480d80b301061194a2480b08123000c89681c129e5004606980cd0121000e00180a121524b4c008918501f614bc966852525aa136c108817b1f19028696981370022461407d81150e6e1e9439687450a5e4b3429292d509b607a410880cb085a02460958f8c802300440b790a880234b4c29792cd0122406c09b80f70021024629792cd02e25e4c7c6845b02de0444854813701ee0244962840725a610f424f98dd02290246070816f215203dc09b852f02e23e3410480a1257e012c0818111259a246408a821501221ccc77c840f25ad040e7c692cd085a4b4c08a87330e6e05cc38d87a52552460c0e540a182de42a407b81370a5e4b3405081711f1a2e6496940a188b65e4c80d92d300230044047d5cb2f0d00460b88f8c8007004429080028023476409c804b25a64b5429a80110142406c0728103257e00f404790a902ea05dc00b8f8d042a034c485843f2ef21d3c2068405271e4b5c962954f034335e43a5408f811e04e407b97052bb2034c3968f8d0e7205e438b84cf05ea4b140d085808207028480d81a3098e040c854872d0e722d120d1c4cf258a0f44bbd4103898e5e2c85440a182724b4c066814d0e9a1d3c6ad938f01423e3403d97512e6a116c23492bf2a0a4b12050c0cd0141000e8ec813925a64b3429a94750e9e4e3c3978003230a040c80d97871f1a05d40bc90a9255203dc22c96f705b20b8c94c89952471040e09c92d328ea1d4c3ec874f0fde036c0d181ff020656bc7c6843d094a002428f84d709f5040e0ff813925a651d43a987d901b6116c24f843d1f1a02860ba97412151000e8ec813925a64b3429a84ff028605140018f8d09be)) (q (ReplayFast.packedGroup 6 0x2102060c031121e216c42b8813281e0304b4e8878818300c4305802b092216c420b89bd0c4e0abc451404d808a01340d680c1024e22220abc6c10751049e02281ad0062166c0a1815110dd030602293c3009b00c43408143005601b403781ef038260941c2804d094e030428184b10d8e215ca0784eb082a25ec0a88944818300c44a789c3137a221c093404d899a03041c58151138601344cb40c1929e0bb44a4404d866e59e2023c94d02a226ca022c5210055005e0158521002d010e9e189a0802f00ac2978031002e010c1c7886a8087005c01886c1008621e40b083a900ae014c99a914f265e133c4394043802e050c439803109ca17fc440401782aa0a140ab8143304a0e1400b800f0d7e21440188043138626f41b589b4808760b40214017b04a0e1400b951d1145005e022803100a2014c016922726ce45840668505027206f43a68d5b002e0a8a021c043136500c601880458a5a00aa018c06d00aa01bc0238f75008a00c402682c101820dec0c389e913c224d446e88af03fa0ddc1549264830f01b403782c103390306018804d1eea01bc03682c1033a278449a890d11ba1a1c1c6831f058e18240e288ae809b0e7c0cc4031808a00c41c1806d00de0b0c02689e9036222ea026c007126a256c457948f0d7e21444808316806300c4022804d000e27a2018c04d00626604003888080633dd402a803113c224d446e895b03fa0dac93d40319eea00c40d188c8810f0304043836712c50136022806f06660134444806f06660134022808700de0ccc435805500a6452c084d27b061a4b8a026c06d00de0704cc082c10099021e1ba80c0808b01b403782c3010e015c02a80510a225d2c7a5814f008a0744a6d4087805601b4a6384ac808f06ec4f6402b8056061c023806d00ae0154028806f035606fc16181bb00062244157808709922274a2788a30d8a21c436280070bfe178402b8051021213fc433887306ea0d020dfc04700da007c012806f058602a40dd8003055e021c45d94b507da36fa0d5c02b030e011c036806f03560b0c00182af298e22ea0d5c02b030e011c0d581bb80da01bc16188bf03630abc00141ab8056061c02381ab00da015c028806f0586000c44882af08fa22720d5c06d00ae0144037810909fe0b0c0018891000e01b402a805100de0b0c001829b03020e141ba82b0808f011c4f4806d00ae0154011805100de00b433694b5121a0b0c45781f113a2000c0ee82a924ae496c46e84630992263a023c1ab131e011c10941ab80a227b402b810909fe0c5c9338857108e24044574187805600240c385151101061e0d581870042007c0118025001221020d5c05700a204220d1c8d900de169c470833929810676448800283331674476848e830f14441094127800e241208fd3fb13ad03ceaf9800711fd00ae291802a808f144c440402b80563dd4023800513c1011e0288057090e00ac08f806d00de049c0c38199033a4d34207903b01a20154941821d01e6011c2988009242a219409c9778830f01b4037802b024e014402b8487023e068c2328187036206aa0d1c02b00a2015c243811f034606c62808009110206b44de41a380a2015c243802b023e01b403781270346118481e81ab9356162c4d741a380ae01540288187201215ac81b40f380ae0154028805301e6068c23484611fc1068e02b805100a6454c2328fde823f00144c7402b801e06ac0dd81a3005626dc282944f011a047c3d089af0cba19dc933885910ae1fd442386910d1a16149fd89a5077652ba08fc1c110e500ae00781ab0346105c280811f121e216442b87f5281e5a74298805100ae014c0fb80fb02861e840d8802b2e0a5c247e68885330a202a08fc00f034606ac02880530a02015403789f90cf607240df894106720ca40f3811e837f1404258841700da0144029806f09a21f7c446940f037d0726036806f038222320dfd69f036106ee0d189ff0a0a105c02880531366243c25888571112503c0e0960709d506ae00781ab13fe270cba68161100506ae00781a30356271c4d0850710f2014402981c10362050c0aa8151129d06ae00781a300da01bc0d681ab108a4df4446890f10e506aeba68161050a54540d5897f2f6627e20d5d74d035a015c02884870b3606aa0d6c05100a60704ab841ab828605840a882848347014402b84871336265c0d189870d8a5d342cd814302c205444a441a380a2015c243899b1326260c281865d2a6624aa0cec05500a215ac80584632509066602b805126aa41342319360830f015c028934f08d241120c0c895055e2432018c06d00de09ac156803082ff182c14e4165857635dc001415d86520c7c056414f801e043a0a3c67b111e20dc9c1410f8a3a043cb0183a3017a63c42968556821f0024087814719ce323c18b8b53297e59720a3c10f0012051c5c38c4b062e19741949479160d051e0048147029a0c5c0e0814f0bde2bd20a7c65d071255443838bd7028604840c1809b2d762bd20a6c3cf062d051e0048b77062e19743c58ace828b13e4a12412f86d626441e086330bd21ea2096c007185104760df812a82231a6466080ad311657cc33284971095043e1d0851d02aa07040d981b52eaa060cac883a10a3a63c430b94d12d6e05540d941078a1a13cc27885cf0c96599a005c50d020e4f0cba695152712) (q (ReplayFast.packedGroup 6 0xce3db87190f661efc01e80711dbe00cc07489811b7901c629e853b08c60fda032c7bd0e6e00ac710805b2bb1017606981751b7900ce3de87bb00563884025805b0a7614e448c821500d6034406e8ddf1d360af43f8803304663bbc7418ebd03be39b2024c02b1c4214ec205840d080a3b8c7778edf01de2c5403b8d791d063af40b68e6c805f1ef439b802b1c4200bcbc58e00805f1ecc01e802b1c42012c29f853d02f605bc6de8e3b00fa03ec376402b80ba00bcba98e3b00563b6c01e853f0a7a03e409981911bbe012404186ed0f660192017ce0d1c76394cbaa8e01026203d4017807b00563b6c02d80911dbe359422d80b11bbe069c05e8ed702c60dc4038409180b614e4048407ba9e604d40c2402b8266383471d815b01f202bc729802b1d3601ec77180dd2e0902be03d8ee300563a6c29f853d2ea6064c0ca81911c763b5c7758ddf04ea012404181a502621c8c07a80ff0dde00e4700407b80563a6c0718e53127e5d4c10a8e3b0266064c0c88ed71bbe09d40678083015e1c943ad876500f63a0c117822b1d7a39b409d805c81c700ac74d80d9026203d407f97051c0101ee29f853b040209c41398ed7034e377a01ac3bf1d7900ae01580351d7a5d5470098231c1a08541198e3b01c639b201ac23901e100ae01a8ebd1dc6016c29f853d01da3bbc11d82bd0056377c07480491b7a00dc03d81312eaa03d40468e0081db016c29f853d0452103c0768e6d0466007cc0280e91bbe36f402480372c4a01ec37680f5026103b61148e0d2eaa38ec70080e3841e04ea01ac239006a3b8c07680e301d2394c6ef8dbd027e056e2638e00827f00dc03d804900b614fc29e81d31dd6067c71d80f9011903c60788034827714fc29c82e103c5049e1168ca08233036c06c8ee31d3608b4c1140658a7a14e4239852f1dc5016e02d8e530272388409e805daeaa380202dc05b2ea6388409b816f1c01016e02d8ebd027e04ec0ae8e0080b738ec0328e01026e388407c805d00b614fc29e833505b204cc0c88ddf01061bb4396811880cb017c02e805b0a7e14f40bd8ee71b7a01f403281271c4203ec0ad412782f636f4a7980ff1c7e064476b8ddf0ef6265474d8e6d04ba38b2032c17b1b7a01f402e805b00ca14fc29e81270eae1bb407d815daeaa3882093c53f0a720b6417c812682b71bb438a973502a7131c76d414582f636f2093c1e31cd9047e2ff86011aa90446a06816b0d8503ce2fe9674816701f406b820a811b1bd4b77401d8d060d3a005c00b0dd20072005d98100160072028c5890b163352005c00b0cda52d40598051011a081c35085dd06ca298433d811f022203cc580411f8cbe2f345f08beb15b218041948591055e59d2088c11115d21204625411189621a7429c88cb0f0209e450340b38a2202ca079c43b100a332a059d513296a19b4059408db3022972028d98114cd007600e800b01860144b3d810f0c961a2c4aa80f3011a0c5c0038110811b023427c8957066232c2079c0f31981014652e800b0186014452f868b023d030e332865d03ea030a028ca6714be6724028811f14ca290c4259865000e0e141828a32823f13e42508a6481e732e40a28cbe811b332c0468caa80a3255c52d401d99d6330c00e8cb519ce002c6678501082a12542b189550d1659ec534401d829e29a2005c01d0c8a0144005401d803a014609086730a1a01440799389049e0b3c0f685c703aa0c0ca2e8338803b27ec5338a330a1a5d3400e8a42814f029c00f40f3824219cc28682b881832e1c0038b87018200245c640df89f24c0a050c0a1109503060608b8117122d745bf867b27862df4283844124cd03065bf8b8916ba19ec2458b8681431fd49c14097855e04aa040c36b010102362f0865d32de0fcc404943505fe211c41099bb07726122043c2ad0005007635482d902c20a849c599871095005e00b801c80ef005c63f406f802e056a036c017012d016600b83e680af005c12b4055802e2282029c0170f85014600b8970809b005c02c4047802e2582022c017128d010e00b89428067005c49b4031802e15a2016c017126500ae00b9598804b005c3694023802e106a010c0170065007e03b8017801e00844f48031002e00ac03689ab062e197400f8975095a5154c4d89bc803f008400f800f13d200c401584a7131e05fc45740218062003c00f838b067a001c0438023013a0084056402380620e2c01180250d7e217c2bd89f0804b001c48e80310bfe0e2c015849100da015c02a8051106227d447482410b6665fc3138585054e5eac14f89e50c36161c08f84ac80472074459893c8043178401885ff0056124402b80550cca0dd406f950b02a6519c15686810b0a269cbd588d0803f00c4360800f0dd6005c036806f0586000c00f8021000e256cc6183aa804301b403782c30006005c19d818100420574196893880430144016805500a6462c89d927301060a3c890401f912222bc15488dc802f003c0228017003e00840a180310046260c282804702aa21ca011c021028600c44d081ad02c2166c02340218056129c4d9804309f2023200fc017028600c4015804d02c2055400f84a70042270c4f480a112f5008643c803109f216dc4ba88452be6001c47e401f809a05540b0814300621b04010801f004600940cd88890182261c2db884501e6) (ReplayFast.packedGroup 6 0xc5c456805d00be19849c18837108e00ac6b38013165900ae01581551559017e0aa8a5080bb30dc32e8691106e211c9c594af17f60fac612402b8a76661441b88470f0600ac0eb805d0d3a12c446d405d80ba2acc0af8d7a80bb1984b8086af0bba664415c8d7280b34f1ca6785a68097148c8c8402d805a0dec090875e805b0b3402d867300964f4c01695468097016c02e95470b920d4c12a812102b20b34262818b309653a411a83d52a7e0164025405daa6e016e1d0839f000b1ba40028057862e29445148bc11565015664080550012321202ac00717aa320c02a832d0cee198441a869080ab17fc9be8a4d00aa0e2c623805718ea04443408c6c80af4df4ca08c6c80ab15ec64140538a2a585a025c1f309e901261bd803f859a62343278338807b286c5078503141900e62f5828c806f1a04258950f108a1acc2d585b129f500d61c184cb001900ce341992e80630ab4097402f86d65622015c66105d1009e0e084ee8047008c02b401f8d4e042a00cc139004d003600691f7005e007a006d3290a4a4cac29793250062452c00690c1026e00e4025802b0e5a1ccc39c87450fee1c6c38b96f5099e4c740e081c300da085401981711f42035c0e58ef9081e00640d0932c80674ca4995800d0062452c8c9818909b6032c082902d067a56bc22d83870a12055c987402b8062452c0069464803f00c48a5800d2e824302006c00d003e131c98c800d02f63e8403e9329006a00c48a580fb00564c9401b87150e8a00ca01bc03122965cd402f80d502524aa40159325001a00c48a5987b024e042201ac73b0e8e00c48a580fb00564c94006817b1f4201f499480338296136c294932a8057003429293290062452c015919301f6003499584db02f602cc7d0402b82de003200fc16f232500360068031229647dc09c802f2652007c7d084c70a424c64992840b1551007e8fb802f0062452c09c804b265200ac99284c72632102c21b8755003e116c1e583cd09ed007e20583dd1bf21ed410a87d5003e129407482b3000500ae290800da3ee00bc018914b027206f43a6874f0e724e3c0159709001a04a2015c033265600c48a584cf263a00ac8fb8139005e06f43a7804b006a5de410a8919098e4c6499485352e8603ac7d0402b807a00aa01ac0312296131c0909319081a4cb49ee9745021100ce018914b23ee04e401781bd0e9e4e3c3a687391a6e5b34006d193001a05d49948fa12e6a00aa018c031007e47dc09997551c1a04c4860919301ea04f40589705205a036c06c81a7264a4aa4987987b112500be06d932501a603340178fa1067e40b2018ce0d007e47dcbaa90c108b6464c07c80312eaa43048c980f9007e47dc063932480635c14017cef301b2034c06692a91f4240b4ac896df088a1134246402b898e4c62013c0fb0096036c37d4019881e01549964011805e004476d8019004e38040158e210a5e14847298eeb099e5d0476f80cd2a0a11dc6ef402f804e00c470040278022054a00cc0111db6006401c815a8033004476d801902b600bcbd340199dc600bc729801902ea380401580271c410066771802b1c4238ec07d80331bbe020c00c4033805e394c0158e211c763b8c06d80111db6016c2da85bb006a01f46de80330e8e3b9ca3a97090e9a1fdc01b8edf2e065414775845b09b61424b408104806f3b8c0178e5300b6036c0158e210096301c10a8ac4806b00ac71080fb009614fc29e86ef00671d3c0178e531dc6016ca3a402f9dc600ac710804b00b614fc29e802f1c7603ec0198dbd006e01f4376872d0092377c070801f006a572470040498056388407d8018806b14f429f802b1c4200bc71d80fb006636f401b804b00fa1bbc3b18ee301ae016c03a82150e1201742078eee806700cc0bd8e0080673b9c073802b1c4200bc71d80fb0096016c29f853d00720454046873700f21e942928eeb03d210b4054403180565714710402f805e3b9c0158e2102de380407b8ee30096016c29f853b01ae023c08a8ddf0e5a03840c78761003e09ac10a82010e1e3a0c2078b151ddd00be0b88dbc803303440088edb00563884025801908b6118ca828ede803314fc29e8c348023004429e853907c200bc77180311ca603bc00f821500323804206840500923bbc76f876300ee35e43ac8ebd027639b2018c02b1c42006470080f7002214f429c970500c60f82017c0110a7a14e42394019802214f429c80191dde10341f04019802214f429c83e10a7e14e4034840b080a3b8c76f80311d360064729804901de1d8c6bc87591cda078412e8144803300c474d80191bbe0c8c01a401980623a6c0158e210032014c58a8ebd06323a0a00cc53f0a7603ac6de802f1d0609cc00c8200805f15e42b640118f761ecc3de87691ab61cdc0088069081610342028ee31dde3b7c0178e9b0066380402e80e501d6377c6de88e52ea209ac139845b02023a0a019c739006501760158e210a7e14ec0298b151d7a1e4c741403380563884b7a845905b20c7cba28ebc805f00442068eef081600c47714011805e394c3d98739005638840328e010066036406d811900ba3a6c7718e831c7661ec0088ebc80670194700803d0f7a00ac710804b00b601ac10a80331d36089410f8ebd1cda0be419d403380563884025805b0f7a00f4035821530463b8c01998051bbd)))) (q (q (ReplayFast.packedGroup 6 0xcc5d38c71003a2cba019ca93037635b40ae956b004e113c6968b2f006631c20ddc06707422a4a0dbc39f00cd05ce544816f148e0f3c52d4169800e28da033c00502e605a403399810012063618b817994a204dc1e78a6482e700140b985150376070429a81b7094620340c681b282e705e40048173153905e6004800508ce06ec09b8a29155a2a1c548853b02f220242738a5082f3105c3078907142905de54e84f914ed05ce002850d0dc61b9432594e080f304d400285c5020601e209ac067073e0e8403cc00500f1019e0dd80050c9a070c13594e32ac26604a3f8135038a071c0bc990b02e605dc1858067204a47a44e08f98838f5e4c76e8094838b070cc85833483870aec0028003036a08620dfc05b023906ee0028c8a836b055400281c681f7105427c831d0ff9035e6208ca501ae2bf407d8ca906ee352c65140fb94b203ec4fd8c9c81f714540398005029e544c64c89550a020fcc2019356808309b402080491841010607d83751afa010442587f50cca35fcaa18c7c82570b1cc5a404b833604aa005c00b1945003e007804a823f003c08f41b1801e110a0d6c00f07f506ae00782d6834f003c11341a5801e2e2a0d1c00f04fd068600784ca821b003c086419f801e65920cec00f3025066e00794be8333003ca114195801e1f920c9c00f122d0646007891a80b7003c02d418f801e27f20c4c00f11c5061e0078d94830b003c4734183801e32220c0c00f189d05ee0078b6a82eb003c5d44171801e32d20b7c00f151505b60078c0c82d7003c52a4163801e348a0afc00f1aa105760078d6a82b7003c55b4159801e330a0abc00f17dd054e0078cce8297003c61b4147801e2de20a2c00f18cd04fe0078c96827b003c649413b801e36a209cc00f1a8d04de0078ab28267003c5ce412f801e2f2a096c00f1add04a60078cee824f003c6d04119801e359a08ac00f191d04460078d4c821f003c5e14109801e3552083c00f1a4d04160078da68203003c5ad40ff801e339a07dc00f1b0103de0078d7a81eb003c6cc40f3801e0e0a078c00f17b503be0078c3e81db003c51f40eb801e305a074c00f15c9039e0078c3081cb003c67c40e3801e347a070c00f172903760078d0a81b7003c62f40d9801e2ffa06bc00f194d03560078b1c819f003c56940cb801e2cea063c00f166102f60078b288177003c50c40b3801e2d32037c00f16a5009601299b500de0d8c213842901630b5401040af80ae0c5a054ca490a0e140c52593c3148d02960078aef15f22bd40038ad72be621149be800915f61a042ff86c315de141c2818aed27862bc204fc00502c2041a04dc007006b003c01a4093801e2aea03cc2bb00f1024607c94ab0229023e02a84b2811b001c5834089850e37d203fc385244e365c1da98392605015604782af0bca17fc02a97d92ffe1a0c1c7885b10b2215c049877110261e3c4239923081e127404683772f7a01fc4da899d0fd218cc122843d064e0c9418d8088811f0154046805f8bca0abc341838f012617fcbff885b1026648c207885f0f5e21643c787712fb20ddcbde807f133a1fa41e2863304920914193832501b60c6c384938f0eb2027c02f408d80aa5f64007812c80ff0abc2f285ff0d3616fc3f497ff0d060e3c193885b10b2542c3b888130f1e18bc319899d302e648c18d80d713b201fc68d960481131c2446f8262810f0e54be0939f104901ee34d937d2a521c42036c67900d901e610c800280eb01d42564077818201c615d808680db162c079406b83b6295a034c2af0bfe216c42f88130f5e648c39583c50782103c06d8229317d01960ee85533122098a015c60d0055018e0e093aa80bf078c131405d8716169200ad83d0029016e00286ea80b301645508a5700ae197402d81db2c7229aa02dd3c3151a08fc0448a1a80b317fc25f80570cba1784cce805904b2645c503405980ae17fc32e805909aa645c50740598bfe19742f0804306ca5a6404e84ff070a4eb202bca1700122ae400380ad2fb2294a028c05100ae01641bf800d06e6285a02cc05700122ae41528a67296a2a9cbed8a1680af2adc332800915720dd4cdd884526fa5ffc5294053b0aa20044984051800e02b2025d9951b4d00ae1c7832909750016374800500120c5c0158a51079e2aca015c3170a2a043c0e089fb00560f3c6328c7918de1404025838500a6321c1f98403242a0ed41db92f530724b0a025c9fb18f200ac18b814717ae0484025884512022bd2025c10f18ca0c5c32e8501082e0704a43969d0286060c57a809b0bde0e5cb5d8c87014a2dda016c36b0cba1a7c2d793c92e1d00ae647802b06d22d4a015c38713f635ec0878d4d0a2a0c5c6b3850100562f0c1d180531b32100c998402b8652529c9e087a72a4e2d4a002c0050dd2002418b8ce718962c1c194865d28f22404060884b00161fd465197bb0b0a4fec02889550d1659ec5324005800a0554374805b000a043c28a8531036a06cc8c88056800b001418598bd000b14c402585230056016c0da9191000900ae291802b005a016c025932700b2585c004831714a228a454e8aad14762a44330869d09620cba02cc05b009600ac374810f0366015eb6f80ba80971ba401581550012015a015c05b04a21864291961700b2012c016948906ca552433a864100b6585c374800902ee) (q (ReplayFast.packedGroup 6 0x16c04b4067b1b6010e005800700ce0e14005804306ca017c0c28189028e033c034969a80bf02740df40438016019c1c2804300be051c0bd97d9019d017e015806f085a01c4bde86650cc6017c55e4071918e230c0528b7500d265045b9406f805617fc0378b7516e21bdc5b9406faf7a5a6c332885716c62d7c42389a280cf01e41c2800b008e04bc5bd8ad5009a2db2027c2d30161013633298c4808f001c005403f8056067201cc505051500de135807080630e240184025834600ca007c02b2e1d002e005800f004a00fc01b8039009a319428981c1004e2ddc3068c6f0dee011c62d404d8072013c6484039809e002c0078039009a348427c802b062e030cc83404d807e009402780391a9e144c0e0804780b60d5201cc039008e013400780251a7a198c592803f006e05540dd802b0156302442582c7063e1e140624047807e00dc01286830016135c0078cf50bda13e40238b9b2ad63024332838f08fe5502023c00f001613e42f69471005655da01cc03f006e07040aa99c5007e00dc01386830016003c015803916ce649c30688571826211c37b94af017100e61c7800f00561a0c0058665058e00e403388590f0a1e3c0234067b2422e9201cc02b0d3212c4281942900f6216442285ac806f00e4027826100b600fc0e080370a260d54027831703b631bc00783170cba002c281945516320e2c14b955e8073013c02d800f062e197401f81c1004a002c6748cb1197e51542898355194500de02780250016135c0078d4f00de34ac015838b006e50a427c8857108e0a4401c404f807e00940078005029e040c632814d196100fe0128151009e00fc0c6404f9522003c0158ab5004a054400584d70a0600dc0bb94d5154a52bc0428844804b009450a8025009e13fc00780c3062e019c9338857108e00ac055404f804a070402d85350922003c061804f00cf0474007404f862e016c012800b082e003c282860b24ce19dc915885b10b21f443fa846b017e0f9434887cd009e08a420488a92ef100e60078b190056013409a402580b600e40128095001a019c046800f062e022c4258900811b28a40db8ab481170dec081815518720c5c005800f0d323244194833526063b3c8c584dd1181019e0128039062e05e40338ce933020302033c02500720c5c0bc800f079e0984cc08b768073019c00585050c160254007944f00721a043418c6e8073003c2f796990072199405c40678016141430586c1012a003c26b817f289e019c0458a91014e1a0402680391549019e0078cbf19461a04026803919a900f615d8d770079009613582bb055200f2005c00b001e0c5c32e80e3005603d442587f50119002e005809f067a0d64c87800f062e19740b08043004a0d941c280ab108a4df40498ab480171b1425e831701c6003c033897d074a0f3c00540e381c631e207ac00f295e1abc6b985ed009a341a071c6c514a102e65fd804d184902ae00786af069a0134a5840958056003a042d37d31de2942026d3a527f608dc026406f88fe358c6a7400f822a003c09b806f036a0412037c11900de03dc281800f026e1a240e08155009609ac013839d31865ff4088814b058a1934305898d082e0c7c1c7885b10b21f443c78c8d062a07ec09181af015611c41f783f301ea067c2c1404b80b6012a037c69b001e0cf409b81190d120d64287845730e6043c07186ff0c1a657c03782bb0336044442d82431d5a613a007c085001e0c5a042c137029e044407f81190a2a0014b019513021e117c07a403f800a00fa03ec07d010a099a049d8ad2abe0c5a028d755075d00f602d8002806705940494023807a02ea009c37b0025008655c86c51afe04ec01984b1192a030cc6c40138042016c18b801300a1008609d811d179204ec0d88c95306251e2009c13b005600341bd8361073a09ac09d811d005627dc4f9833d036202b400981550382212c42897fd336a325419a98310f0a1ebc32382c52b3604ac04a826f23160f2435b81d9022603e400d8d930c725ab405c82930042008c1e5959131f201f47cc416580ce059403c83a482cb00140db809b026d029e09b802b026e2a740bb820d15690136053804c82a305cc5438169148e2a1c0b783512be6287c42281b726fa5ffc546411d80b604745aa803d02ca0544ab580a515ce1994af9884b0fea550c5ac4151823a026c5aa411d807a00ac0338515000a040c1d19513014a047419483cf00ee2d0209ad4af0965023633e83290cba1a42031c85110be4e8201ec03d05fa286a023d55b2b8a04aa01ec6c1005628343408047007a285c32e80631416182cb4c85e11429018e023802b0d8200f450b806314125354aa597910bfe2852023c0631412011c27f9514808f02345018047140e018c504841d12f20542046c063141228344439639140d018e0158063141a1b04507803d09f200da031c5ed005612dc9d38a0b04b608c450b403f826a5082015c02b011a0dd41bb803f15ce019c1d08a0280570234015815506ea0ddc501803f811a0d9401f402b8d8202341ba83650056018c056402b8d8202341b2802b00c7018c1d5402b8cba0ddc052808d06ca0dd4501835f00562af2046c1a106ee0dac04641c38cba02b20ddc2cd06f618da0aed3a3015900ce5978c71006633040ae80c30f1500ce54981c102aa671405681bb1ada) (ReplayFast.packedGroup 6 0xc7caad815907e608143e5812508e218e41e34015802a009c00740158002012a006c195021204b428080408007003430a80070002070400e842d00b6067419a91e9260613f43f7874f0006014400d4003866a00040ce8ed5037a51d415a80cd01a6005400190251f320a24244401d80b6005c0048025000e007403a833b007e07048f480992f522664b58800300c23e6200ec001023e001c00a849502da0514084815f071e065a00ac19d004500360008009004a001c097813302f6010c0d281750066635c0674001800e00ac06199bb108a4df400080090d8a003402097ff014a00accdd884526fa5ffc42688130ee2510c30082af2f465a4467084910b0a005c9fd808f00ca2f4a006c0150056030ccdd884526fa0004006947b2ffe00741af8011805a0292006c001082e005401580c33376213408e802d00560d7c008811b00790006362800900020104015800d004266ec422937d2ffe318a010c665000e300a006c6c500120004020800d0186008200ec01d07c5008601599bb108a4df4bff845516ea6484340844a801b001c01386c5001201040158089010a030cbde400180020034014802b00121784c1e801709f21acc42293c110961e3c2898027038200bc07d8143300626fc1c28123000e008401886350c76556c628402180122fc40048bdd03b60082018c02b0962178427c86b3108a4f0434c86652d163144b2c811c805f009c6398cc5291e0472014c00d001231a40068009000200a4003811d108a4f04a47802f196d00a6af98007181d0036003800d002b016c01a400d8002070401581552ad663041af805b001a00dc56e400180520024015803900022e7cc1582bb00290006000805b00ed00061568603005617841258081071200c43bb87a9103e02d41418281078a189c31180d10282103c0de97790e9a0004390403980560f8c02f4015802a005c27c806b254500de19580a4806700f40604023866a4bfa00bc023002e01c40834023807201c400b802301ae002c019803b000a0d7c01b8c60807701c400b8c01172e0d44630403380e2005c002803318c100e6011804901ad00de01180d700e2005c1bd8c01163e013400540338046035c0388017070a0e34c6d8b97163e002c017c35f005b016c006402380e2005c69281db18c1005e00b800a80270e74bfe80130c8e19340854017802e001200ec3910079005e00b802d070a0074c6d802b0d8a00742f0806f0046212c42287f526fa01ccca08c572a863422016c007000a1b14016801d005600bc01981cc805f0074015862d0cca507447d88f700d22b6a016c01d17ee199400e802b2f7a315a00bc01701ae007401689ef049a02b2016c01701ae2f3c00e888700e5005e00e8017005e035c318838b18ba19dc0168005058a070409093f72756062cc2583d4802f035c00e824d0056005c0438b1a805f10ac06b802f006e093400bc0170066342201bc0730a06005c62b402f86ca00741c5829100c6215c35f802e803b036c039801d000a1b1406e84b1071e1a0c07280390286001436280dd03821b040b181ab008a671406c401d800a1b1406e850331de215c9ce80d5291e035c01380e1003a011c06c40338a0601ca014c03d004b016c01b402380de1aba00fc0eb07e6039a00cc11d0201005e3628004802706cc002400d80460e1415780030ef600d403c809706ca0cf403d8ed31d9e00141b081552ffa462ccda82c50c9a07ac923803b001a0e3c009801901de063c0ec80170082007c46d80f9096212d427095c531f24c1c89d80830352409200fc6611d9e3b4c1b2812b216a1e040be88cb09ba01fa00cc67d007601ec15785e500ce01bc05b884d109621443b887850fea20b43d7868f01fa0f242c282230b2e1f3403e814901221d1c095892118661c2430a857f01921fc2006c2af00061dec03d8035012e0d94011800502aa5ff40f59247058a0d8403c8037067a00341cd8bdd027e1e8c01481310e7a5bd489d400d800a01ec00c813d01e220140068054803317fc01d8035012e0554bfe864d0c8e01ec15780030ef6462c033806f2d225e8c428840f04461ebc1e48019003e44ea011c097055e000c002877b006a0e7403d92ec801b0dcc00697d9055e000c01a80970bca17fc00281552ffa191c32681eb00f604f433086772cea01b42c281830ac2159430a85c707d215fc02787f10146059a007c05b013500160058025008e001403c800f1482199401595f310961e1452b959b03ae0c7c3fa8ab900b6016419a97cf15564e9406f8a7c801f0094023802b00ae027433b838f146200942f080570142003a002c025008e008c51995f3108a4df452197ff14d6001401a40238066008a035c00701e500ce19e8033000a026c0054033804a02bc480884527824df40ed802b006602a4ac4403380d602ba012c02502d600cc05d800b055e5f6407682cd02b6016c6a5800306ca60e49fb4085988a2f4c4438c6a80f700fc038c009001500fe18598310d8a10ec0ce806f042e00fc1de85030846002a037c6650385019e480815c808b140c3309532807b01e402180450079010e03c812f019e0114021800b31b605ecbec8146808b002c033804516c22b1cbec8b72808b010c0338155336a0114015800b0bc217fc34080712d3201bc2818ac880e31994b548b630dee06e45af406f8016))) (q (ReplayFast.packedGroup 3 0x105c487800310b6255440989890f960afc2c2810d27f6005a008c001002a002428a811f000e0d7c1b2801300225ffc1c796b30322064c03480e880230d7c003801080270034362801500020abc06580c7082e000c3e580b2801b002428a8015000e000401081088013004c006800900020054084800702da000c09c805d0179003600a800300b6004c004833d0d8a00540038001001a100c9ab801f035a045c0d340138382006c3538155004a004c019402182da0514bec80bc803b0094019401b8d8a0054003800102a6055c0128009000604a44aa81710a0a1b2442f87af10b21e3c42d87d10cfe105c30081990302) (q (ReplayFast.packedGroup 1 0x1c000801101de0104094812d02aa00940018033024e0e7400c99b500a6061c0dc8017092a181a008c01300220072009c00d0d8a0054000815302b2) (ReplayFast.packedGroup 0 0x5800500020cf40074001801a002428a86c5002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38266 : (runProg 6 (evenMask 217) (s38266,get4 s38266 0) p38266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h106 h108 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z6953,(R u1 Z4 1)⟩,⟨Z940,(R (R Z4904 u15 15) u86 86),Z7459,Z940⟩,⟨(R (R Z1815 u100 100) u107 107),Z5362,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u53 Z2809 53),Z6129,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4108 u15 15) u120 120),Z7080,(R u1 Z182 1)⟩,⟨Z1153,(R Z5004 u15 15),Z7603,Z1153⟩,⟨Z2021,(R (R Z5495 u91 91) u120 120),Z2021,Z2021⟩,⟨(R u57 Z3011 57),Z6406,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4278 u107 107),Z7194,(R u65 Z418 65)⟩,⟨Z1337,(R Z5107 u86 86),(R Z7728 u110 110),Z1337⟩,⟨Z2412,(R (R Z5677 u107 107) u124 124),Z2412,Z2412⟩,⟨Z3335,Z6618,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z695 78),(R Z4518 u107 107),Z7337,(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),Z5227,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2662,Z5837,Z2662,Z2662⟩,⟨Z3563,Z6821,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z6989,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4928 u15 15) u107 107),(R Z7478 u64 64),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5396,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2880 u64 64),Z6193,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4158 u86 86),Z7112,(R Z254 u14 14)⟩,⟨Z1179,(R Z5035 u15 15),Z7646,Z1179⟩,⟨Z2053,Z5527,Z2053,Z2053⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6462,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4311,Z7228,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1396,(R Z5142 u86 86),Z7756,Z1396⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z5704 u120 120),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3382,Z6702,Z3382,Z3382⟩⟩,⟨⟨Z745,(R Z4592 u107 107),(R Z7396 u64 64),Z745⟩,⟨Z1595,(R Z5277 u107 107),Z1595,Z1595⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z5868,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨Z3596,(R Z6847 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R Z7023 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R Z4951 u15 15),Z7516,Z1023⟩,⟨Z1943,(R Z5419 u91 91),Z1943,Z1943⟩,⟨(R u121 Z2930 121),Z6266,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z329,Z4190,(R Z7136 u64 64),Z329⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5059 u86 86),Z7667,(R (R Z1233 u96 96) u120 120)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5556 u107 107) u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3211,Z6498,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z563 4),(R Z4368 u91 91),Z7250,(R u4 Z563 4)⟩,⟨Z1469,(R (R Z5179 u86 86) u120 120),Z7806,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5741,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z6747 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4642,(R Z7419 u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5307 u120 120) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2737 117),Z5998,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,Z6887,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3914 u91 91),Z7051,(R u4 Z153 4)⟩,⟨Z1093,(R Z4973 u15 15),(R Z7566 u64 64),Z1093⟩,⟨Z1982,(R Z5453 u91 91),Z1982,Z1982⟩,⟨(R u57 Z2950 57),Z6338,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4244 u124 124),(R (R Z7169 u64 64) u110 110),(R u68 Z365 68)⟩,⟨Z1302,(R (R Z5084 u86 86) u120 120),Z7695,Z1302⟩,⟨Z2308,Z5579,Z2308,Z2308⟩,⟨Z3259,Z6542,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z635 78),Z4414,(R (R Z7289 u64 64) u110 110),(R u78 Z635 78)⟩,⟨Z1498,(R Z5199 u107 107),Z7840,Z1498⟩,⟨Z2608,(R Z5806 u107 107),Z2608,Z2608⟩,⟨Z3498,(R Z6789 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z4696 u120 120),Z7438,Z887⟩,⟨(R Z1736 u42 42),Z5329,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2755 53),Z6062,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3719,Z6911,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,Z6965,(R u1 Z10 1)⟩,⟨Z956,(R (R Z4909 u15 15) u86 86),(R Z7464 u110 110),Z956⟩,⟨(R u4 Z1828 4),(R Z5369 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),Z6142,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4116 u15 15),Z7089,(R u65 Z206 65)⟩,⟨Z1158,(R (R Z5009 u15 15) u124 124),(R Z7632 u64 64),Z1158⟩,⟨Z2026,(R Z5501 u91 91),Z2026,Z2026⟩,⟨(R u57 Z3015 57),Z6422,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4291,Z7200,(R u65 Z427 65)⟩,⟨Z1346,(R (R Z5112 u86 86) u124 124),(R Z7732 u64 64),Z1346⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5684 u124 124),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3351,(R Z6638 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4530,Z7351,(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1555 32),(R Z5232 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2668,Z5856,Z2668,Z2668⟩,⟨Z3570,Z6826,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z6995,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4933 u15 15) u120 120),Z7486,(R u4 Z990 4)⟩,⟨(R u117 Z1917 117),Z5406,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2884 u64 64),Z6206,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4173 u86 86) u120 120),(R Z7117 u64 64),(R Z277 u86 86)⟩,⟨(R u32 Z1184 32),(R Z5045 u15 15),(R Z7651 u64 64),(R u32 Z1184 32)⟩,⟨(R u112 Z2065 112),Z5531,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,Z6471,Z3158,Z3158⟩⟩,⟨⟨(R Z514 u15 15),(R Z4326 u91 91),Z7232,(R Z514 u15 15)⟩,⟨(R u32 Z1401 32),(R Z5146 u86 86),(R (R Z7765 u64 64) u110 110),(R u32 Z1401 32)⟩,⟨(R u112 Z2489 112),(R Z5719 u107 107),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨Z749,(R (R Z4606 u107 107) u120 120),Z7400,Z749⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5283 u107 107),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z5872 u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3615,(R Z6855 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R Z7031 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4957 u15 15) u91 91) u107 107),Z7523,(R u53 Z1033 53)⟩,⟨Z1962,(R Z5426 u91 91),Z1962,Z1962⟩,⟨(R u121 Z2936 121),(R Z6290 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,(R Z4196 u91 91),(R Z7144 u64 64),Z334⟩,⟨(R u57 Z1242 57),(R Z5065 u86 86),Z7675,(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5561,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3235 u64 64),Z6522,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4380,Z7255,(R (R Z620 u14 14) u15 15)⟩,⟨Z1473,(R (R Z5183 u86 86) u120 120),(R Z7817 u64 64),Z1473⟩,⟨Z2560,Z5746,Z2560,Z2560⟩,⟨Z3445,Z6753,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),Z4674,Z7424,(R u65 Z840 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5311 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2741 117),Z6018,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3675,Z6895,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4062 u15 15) u91 91),Z7062,(R u4 Z157 4)⟩,⟨Z1102,(R Z4977 u15 15),Z7576,Z1102⟩,⟨Z1995,(R Z5463 u91 91),Z1995,Z1995⟩,⟨(R u121 Z2977 121),Z6354,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4248,Z7173,(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5088 u86 86) u91 91),Z7702,Z1310⟩,⟨Z2320,(R Z5583 u120 120),Z2320,Z2320⟩,⟨(R u112 Z3293 112),(R Z6554 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z640,Z4470,Z7297,Z640⟩,⟨(R u32 Z1502 32),(R Z5205 u124 124),(R (R Z7851 u64 64) u110 110),(R u32 Z1502 32)⟩,⟨Z2613,(R (R Z5813 u107 107) u120 120),Z2613,Z2613⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩,⟨⟨Z892,(R Z4716 u120 120),(R Z7443 u64 64),Z892⟩,⟨(R u106 Z1746 106),Z5335,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2759 53),Z6078,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3739,Z6926,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,Z6972,(R u1 Z14 1)⟩,⟨(R Z968 u91 91),(R (R Z4915 u15 15) u86 86),Z7468,(R Z968 u91 91)⟩,⟨Z1871,(R Z5384 u107 107),Z1871,Z1871⟩,⟨(R u117 Z2843 117),Z6162,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4124 u86 86),Z7098,(R u65 Z213 65)⟩,⟨Z1164,(R (R (R Z5025 u15 15) u107 107) u120 120),Z7637,Z1164⟩,⟨Z2030,(R (R Z5505 u91 91) u120 120),Z2030,Z2030⟩,⟨(R (R Z3075 u44 44) u64 64),Z6438,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z436,(R Z4302 u124 124),(R Z7211 u110 110),Z436⟩,⟨Z1358,(R (R Z5129 u86 86) u107 107),Z7742,Z1358⟩,⟨(R u112 Z2435 112),(R Z5694 u120 120),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R Z6658 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z736,(R Z4542 u124 124),Z7359,Z736⟩,⟨(R u32 Z1562 32),(R Z5254 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2677,(R Z5860 u124 124),Z2677,Z2677⟩,⟨Z3577,Z6830,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z7007,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4937 u15 15) u91 91),Z7502,(R u68 Z1006 68)⟩,⟨Z1928,Z5410,Z1928,Z1928⟩,⟨(R u57 Z2917 57),Z6234,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4177 u86 86) u124 124),Z7122,(R Z303 u15 15)⟩,⟨Z1198,(R (R (R Z5051 u15 15) u120 120) u124 124),(R Z7656 u110 110),Z1198⟩,⟨(R u57 Z2095 57),(R Z5538 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3181 u64 64),Z6486,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4346 u91 91),Z7240,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1418,(R (R Z5163 u86 86) u107 107),Z7779,Z1418⟩,⟨(R u112 (R u108 Z2499 108) 112),Z5727,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3415,Z6725,Z3415,Z3415⟩⟩,⟨⟨Z753,(R Z4614 u107 107),Z7405,Z753⟩,⟨(R u32 Z1609 32),Z5290,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2724 53),Z5966,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,(R Z6868 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R Z7036 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4962 u15 15) u91 91) u120 120),Z7540,(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R Z5430 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2941 121),Z6306,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4220 u107 107),Z7155,(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5070 u86 86) u124 124),(R Z7683 u110 110),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z5565,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3244,(R Z6530 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z626 78),Z4398,Z7263,(R u78 Z626 78)⟩,⟨Z1479,(R (R (R Z5187 u86 86) u120 120) u124 124),(R Z7822 u64 64),Z1479⟩,⟨Z2582,(R Z5750 u124 124),Z2582,Z2582⟩,⟨Z3471,(R Z6763 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R Z4680 u120 120),Z7428,(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5318 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),Z6034,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,(R Z6900 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4080 u15 15),Z7070,(R u68 Z164 68)⟩,⟨Z1134,(R Z4994 u15 15),Z7586,Z1134⟩,⟨Z2003,(R (R (R Z5478 u91 91) u107 107) u124 124),Z2003,Z2003⟩,⟨(R u121 Z2981 121),Z6366,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4256 u91 91),Z7186,(R u68 Z379 68)⟩,⟨Z1317,(R (R Z5094 u86 86) u91 91),Z7710,Z1317⟩,⟨(R Z2344 u110 110),(R Z5654 u107 107),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3321,Z6562,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),Z4490,Z7305,(R u78 Z680 78)⟩,⟨Z1509,(R Z5210 u91 91),Z1509,Z1509⟩,⟨Z2639,Z5823,Z2639,Z2639⟩,⟨Z3531,Z6804,Z3531,Z3531⟩⟩,⟨⟨(R Z911 u86 86),(R Z4724 u124 124),(R Z7449 u110 110),(R Z911 u86 86)⟩,⟨Z1770,Z5339,Z1770,Z1770⟩,⟨(R u53 Z2763 53),(R Z6100 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3745,Z6935,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z6980,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z4919 u15 15) u86 86),(R Z7473 u64 64),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z5389 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),Z6178,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,(R Z4144 u86 86),Z7108,Z225⟩,⟨Z1175,(R Z5030 u15 15),(R Z7642 u64 64),Z1175⟩,⟨Z2040,Z5521,Z2040,Z2040⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6450,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4306,Z7220,(R (R Z465 u14 14) u42 42)⟩,⟨Z1366,(R (R Z5134 u86 86) u120 120),(R Z7747 u64 64),Z1366⟩,⟨Z2442,(R Z5698 u120 120),Z2442,Z2442⟩,⟨Z3375,(R Z6670 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z741,Z4550,Z7375,Z741⟩,⟨Z1571,Z5263,Z1571,Z1571⟩,⟨Z2684,(R Z5864 u120 120),Z2684,Z2684⟩,⟨Z3591,(R Z6838 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R Z7018 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4944 u15 15),(R Z7511 u64 64),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5414 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2922 57),Z6250,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z321,(R Z4182 u86 86),Z7131,Z321⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5055 u15 15) u124 124),Z7661,(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5551 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3205 u110 110),(R Z6491 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4360 u91 91) u124 124),Z7246,(R u4 Z551 4)⟩,⟨(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R Z5169 u86 86) u124 124),(R Z7795 u64 64),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5731,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z6736,Z3422,Z3422⟩⟩,⟨⟨Z757,Z4626,Z7412,Z757⟩,⟨(R u32 Z1617 32),Z5301,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2729 53),Z5982,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3637,(R Z6882 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3883,Z7041,(R u4 Z144 4)⟩,⟨(R Z1070 u86 86),(R Z4967 u15 15),Z7555,(R Z1070 u86 86)⟩,⟨(R Z1976 u110 110),(R Z5448 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2945 121),Z6318,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4236,Z7160,(R u4 Z351 4)⟩,⟨Z1288,(R Z5074 u86 86),Z7688,Z1288⟩,⟨Z2296,Z5575,Z2296,Z2296⟩,⟨Z3254,Z6534,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z631 78),(R Z4406 u120 120),(R Z7279 u110 110),(R u78 Z631 78)⟩,⟨Z1487,(R (R Z5191 u86 86) u124 124),(R Z7832 u64 64),Z1487⟩,⟨Z2600,(R (R Z5793 u107 107) u124 124),Z2600,Z2600⟩,⟨Z3489,Z6784,Z3489,Z3489⟩⟩,⟨⟨Z869,Z4690,(R Z7433 u64 64),Z869⟩,⟨Z1706,(R (R Z5324 u91 91) u124 124),Z1706,Z1706⟩,⟨(R u117 Z2751 117),Z6050,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3692,Z6905,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z175,(R Z4092 u15 15),Z7074,Z175⟩,⟨Z1143,(R (R Z4999 u15 15) u124 124),Z7595,Z1143⟩,⟨Z2012,(R (R Z5484 u91 91) u120 120),Z2012,Z2012⟩,⟨(R u57 Z3001 57),(R Z6386 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4266,Z7190,(R u1 Z392 1)⟩,⟨Z1328,(R (R Z5100 u86 86) u91 91),(R Z7719 u110 110),Z1328⟩,⟨Z2356,Z5661,Z2356,Z2356⟩,⟨Z3326,(R Z6597 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z686 78),Z4506,Z7332,(R u78 Z686 78)⟩,⟨Z1518,(R Z5220 u91 91),Z1518,Z1518⟩,⟨Z2649,(R (R Z5832 u120 120) u124 124),Z2649,Z2649⟩,⟨Z3539,(R Z6817 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R Z916 u86 86),(R Z4728 u124 124),Z7453,(R Z916 u86 86)⟩,⟨Z1789,Z5357,Z1789,Z1789⟩,⟨(R (R Z2805 u86 86) u120 120),Z6114,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3753,Z6943,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z6957,(R u1 Z5 1)⟩,⟨Z941,(R (R Z4905 u15 15) u86 86),(R Z7460 u64 64),Z941⟩,⟨(R (R Z1816 u100 100) u107 107),Z5365,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u53 Z2810 53),Z6130,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4110 u15 15) u124 124),(R Z7081 u64 64),(R u1 Z186 1)⟩,⟨Z1154,(R Z5006 u15 15),Z7615,Z1154⟩,⟨Z2022,(R (R Z5496 u91 91) u124 124),Z2022,Z2022⟩,⟨(R u57 Z3012 57),Z6409,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4282,Z7196,(R u65 Z421 65)⟩,⟨Z1338,(R Z5109 u86 86),(R (R Z7729 u64 64) u110 110),Z1338⟩,⟨Z2413,(R Z5678 u107 107),Z2413,Z2413⟩,⟨Z3337,Z6622,Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4520 u107 107),Z7340,(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5229,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2665,(R Z5853 u120 120),Z2665,Z2665⟩,⟨Z3564,Z6822,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z6990,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4929 u15 15),(R Z7483 u110 110),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z5403,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2881 u64 64),Z6194,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4160 u86 86),(R Z7114 u110 110),(R u78 Z256 78)⟩,⟨Z1180,(R Z5042 u15 15),(R Z7648 u110 110),Z1180⟩,⟨(R Z2055 u48 48),(R Z5528 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6466,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4312,Z7229,Z493⟩,⟨Z1398,(R Z5143 u86 86),Z7757,Z1398⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z5705 u124 124),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3384,(R Z6705 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z746,(R Z4598 u107 107),(R Z7397 u64 64),Z746⟩,⟨Z1599,(R Z5279 u107 107),Z1599,Z1599⟩,⟨(R (R Z2715 u100 100) u120 120),(R (R Z5869 u120 120) u124 124),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3609,Z6848,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,Z7024,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4952 u15 15) u91 91),(R Z7518 u110 110),(R u53 Z1027 53)⟩,⟨Z1947,(R (R Z5422 u91 91) u107 107),Z1947,Z1947⟩,⟨(R u121 Z2932 121),Z6270,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R Z4193 u91 91),Z7138,Z330⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5061 u86 86),Z7670,(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5557 u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3232 u64 64),Z6506,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4374,Z7251,Z599⟩,⟨Z1470,(R (R Z5180 u86 86) u124 124),(R Z7807 u64 64),Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5742,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z6749,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4644,Z7421,(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5308 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2738 117),Z6002,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3951,(R Z7052 u64 64),(R u4 Z154 4)⟩,⟨Z1097,(R Z4974 u15 15),Z7567,Z1097⟩,⟨Z1984,(R Z5456 u91 91),Z1984,Z1984⟩,⟨(R u57 Z2951 57),Z6342,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4245,Z7170,(R u68 Z366 68)⟩,⟨Z1305,(R (R Z5085 u86 86) u124 124),(R Z7696 u64 64),Z1305⟩,⟨Z2316,Z5580,Z2316,Z2316⟩,⟨Z3260,Z6545,Z3260,Z3260⟩⟩,⟨⟨Z637,Z4416,Z7290,Z637⟩,⟨Z1499,Z5200,(R Z7841 u64 64),Z1499⟩,⟨Z2609,(R Z5810 u107 107),Z2609,Z2609⟩,⟨Z3500,Z6790,Z3500,Z3500⟩⟩,⟨⟨Z888,Z4702,(R Z7440 u110 110),Z888⟩,⟨(R Z1738 u42 42),(R Z5331 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2756 53),Z6070,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3721,(R Z6913 u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,Z6968,(R u1 Z11 1)⟩,⟨(R Z964 u91 91),(R (R Z4910 u15 15) u86 86),Z7465,(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5370 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),Z6146,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4118 u15 15),Z7093,(R u65 Z207 65)⟩,⟨Z1160,(R Z5010 u15 15),Z7633,Z1160⟩,⟨Z2027,(R Z5502 u91 91),Z2027,Z2027⟩,⟨(R u121 Z3036 121),Z6425,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4298 u120 120),(R Z7201 u64 64),(R u65 Z428 65)⟩,⟨Z1347,(R Z5113 u86 86),Z7735,Z1347⟩,⟨(R u112 Z2429 112),Z5685,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3352,Z6642,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4536,(R Z7352 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1557 32),Z5233,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2671,(R (R Z5857 u120 120) u124 124),Z2671,Z2671⟩,⟨Z3572,Z6827,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z6999,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z4934 u15 15) u124 124),(R Z7487 u64 64),(R u68 Z999 68)⟩,⟨Z1919,Z5407,Z1919,Z1919⟩,⟨(R Z2885 u64 64),Z6210,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4174 u86 86) u120 120),Z7118,Z281⟩,⟨Z1186,(R Z5046 u15 15),Z7652,Z1186⟩,⟨(R u112 Z2071 112),Z5534,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3177,(R Z6478 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z515 u15 15),(R Z4328 u91 91),Z7236,(R Z515 u15 15)⟩,⟨(R u32 Z1406 32),(R (R Z5159 u86 86) u107 107),(R Z7767 u64 64),(R u32 Z1406 32)⟩,⟨(R u112 Z2490 112),(R (R Z5721 u107 107) u120 120),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3390,Z6714,Z3390,Z3390⟩⟩,⟨⟨Z750,(R (R Z4608 u107 107) u120 120),Z7401,Z750⟩,⟨(R (R Z1604 u91 91) u96 96),Z5286,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),Z5954,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3616,Z6857,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R (R Z7033 u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4958 u15 15) u91 91),Z7525,(R u53 Z1038 53)⟩,⟨Z1963,(R (R Z5427 u91 91) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2937 121),Z6294,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4198,Z7146,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z5067 u86 86),Z7676,(R u57 Z1248 57)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5562 u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3237,Z6526,Z3237,Z3237⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4386 u107 107),(R Z7256 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1474,(R (R Z5184 u86 86) u124 124),(R Z7819 u110 110),Z1474⟩,⟨Z2576,(R (R Z5747 u120 120) u124 124),Z2576,Z2576⟩,⟨Z3446,Z6754,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),Z4676,Z7425,(R u65 Z843 65)⟩,⟨Z1659,Z5312,Z1659,Z1659⟩,⟨(R u117 Z2742 117),Z6022,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3680,(R Z6897 u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4064 u15 15) u91 91),Z7066,(R u4 Z158 4)⟩,⟨Z1129,(R Z4978 u15 15),(R Z7577 u64 64),Z1129⟩,⟨Z1998,(R (R Z5473 u91 91) u107 107),Z1998,Z1998⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6358,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,Z7176,(R u68 Z373 68)⟩,⟨Z1311,(R (R Z5090 u86 86) u91 91),Z7703,Z1311⟩,⟨Z2321,(R Z5584 u124 124),Z2321,Z2321⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6557,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z641,Z4472,Z7299,Z641⟩,⟨(R u32 Z1504 32),Z5206,(R Z7852 u64 64),(R u32 Z1504 32)⟩,⟨Z2623,(R (R Z5814 u107 107) u124 124),Z2623,Z2623⟩,⟨Z3527,Z6795,Z3527,Z3527⟩⟩,⟨⟨Z894,(R Z4718 u120 120),Z7445,Z894⟩,⟨(R u106 Z1755 106),(R Z5336 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2760 53),(R Z6086 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,(R Z6931 u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,Z6973,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R Z4916 u15 15) u86 86),(R Z7470 u110 110),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5386 u107 107) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2844 117),(R Z6166 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4126 u86 86),Z7105,(R u65 Z214 65)⟩,⟨Z1165,(R (R (R Z5026 u15 15) u107 107) u124 124),(R Z7639 u110 110),Z1165⟩,⟨Z2031,(R (R Z5506 u91 91) u124 124),Z2031,Z2031⟩,⟨(R Z3076 u44 44),Z6442,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z440,(R Z4303 u124 124),Z7213,Z440⟩,⟨Z1363,(R Z5130 u86 86),(R Z7744 u110 110),Z1363⟩,⟨(R u112 Z2436 112),(R Z5695 u124 124),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,Z6661,Z3359,Z3359⟩⟩,⟨⟨Z737,(R Z4544 u124 124),(R Z7361 u64 64),Z737⟩,⟨Z1564,(R Z5255 u124 124),Z1564,Z1564⟩,⟨Z2678,(R Z5861 u124 124),Z2678,Z2678⟩,⟨Z3579,Z6831,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7010,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4938 u15 15),Z7504,(R u68 Z1008 68)⟩,⟨Z1931,Z5411,Z1931,Z1931⟩,⟨(R u57 Z2918 57),Z6238,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,(R (R Z4178 u86 86) u124 124),Z7126,Z304⟩,⟨(R u32 Z1200 32),(R (R Z5052 u15 15) u120 120),Z7657,(R u32 Z1200 32)⟩,⟨(R u57 Z2099 57),(R Z5539 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3182 u64 64),Z6487,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4354 u91 91) u120 120),Z7242,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z5164 u86 86) u107 107),(R Z7786 u64 64),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨(R u112 Z2500 112),(R Z5728 u120 120),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3417,(R Z6730 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z754,(R Z4616 u107 107),Z7409,Z754⟩,⟨(R u32 Z1611 32),Z5298,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),Z5970,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3632,Z6872,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,Z7037,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4963 u15 15) u91 91) u124 124),(R Z7542 u110 110),(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),(R Z5443 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2942 121),Z6309,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4222,Z7156,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5071 u86 86),(R (R Z7684 u64 64) u110 110),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),Z5572,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3245,(R Z6531 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z627 78),Z4400,Z7272,(R u78 Z627 78)⟩,⟨Z1481,(R (R Z5188 u86 86) u120 120),(R Z7827 u110 110),Z1481⟩,⟨Z2585,(R Z5751 u124 124),Z2585,Z2585⟩,⟨Z3472,Z6779,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R Z4682 u124 124),(R Z7430 u110 110),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z5319 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),Z6038,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3689,Z6902,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4088 u15 15) u107 107),Z7071,(R u68 Z166 68)⟩,⟨Z1135,(R Z4996 u15 15),(R Z7587 u64 64),Z1135⟩,⟨Z2004,(R (R Z5480 u91 91) u107 107),Z2004,Z2004⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6370,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z384,Z4258,(R Z7187 u64 64),Z384⟩,⟨Z1319,(R (R Z5096 u86 86) u91 91),Z7712,Z1319⟩,⟨(R Z2345 u110 110),Z5655,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3322,(R Z6568 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z681 78),(R Z4498 u120 120),(R Z7306 u64 64),(R u78 Z681 78)⟩,⟨(R u32 Z1511 32),(R (R Z5213 u91 91) u107 107),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2645,(R Z5824 u120 120),Z2645,Z2645⟩,⟨Z3534,(R Z6805 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z913 u86 86),(R Z4725 u124 124),Z7450,(R Z913 u86 86)⟩,⟨Z1782,Z5352,Z1782,Z1782⟩,⟨(R u117 Z2784 117),Z6102,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3746,Z6936,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z6981 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z4920 u15 15) u86 86),(R Z7475 u110 110),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5391,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),Z6182,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,(R Z4146 u86 86),Z7109,Z228⟩,⟨Z1176,(R Z5031 u15 15),Z7643,Z1176⟩,⟨Z2042,(R Z5523 u107 107),Z2042,Z2042⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6453,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4307,Z7221,(R (R Z466 u14 14) u42 42)⟩,⟨Z1367,(R (R Z5135 u86 86) u124 124),Z7748,Z1367⟩,⟨Z2443,(R Z5699 u124 124),Z2443,Z2443⟩,⟨Z3376,(R Z6690 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z742,Z4552,(R Z7382 u64 64),Z742⟩,⟨(R Z1579 u15 15),(R Z5264 u120 120),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2690,(R Z5865 u120 120),Z2690,Z2690⟩,⟨Z3593,Z6839,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,Z7019,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4948 u15 15) u120 120),Z7512,(R u68 Z1015 68)⟩,⟨Z1938,(R Z5415 u124 124),Z1938,Z1938⟩,⟨(R u57 Z2927 57),Z6253,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z323,(R Z4184 u86 86),(R Z7133 u110 110),Z323⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5056 u15 15),(R Z7663 u110 110),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5553 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3207 u110 110),(R Z6492 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4362 u91 91),(R Z7247 u64 64),(R u4 Z554 4)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5170 u86 86),Z7797,(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5738,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,Z6742,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4634 u120 120),Z7415,Z758⟩,⟨(R u32 Z1618 32),Z5302,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2732 53),Z5986,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3639,(R Z6883 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,Z7042,(R u4 Z145 4)⟩,⟨Z1087,(R Z4968 u15 15),(R Z7556 u64 64),Z1087⟩,⟨Z1977,(R (R Z5450 u91 91) u120 120),Z1977,Z1977⟩,⟨Z2946,Z6322,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),(R Z4238 u120 120),Z7161,(R u4 Z352 4)⟩,⟨Z1290,(R Z5076 u86 86),Z7689,Z1290⟩,⟨Z2299,Z5576,Z2299,Z2299⟩,⟨Z3256,Z6537,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z632 78),(R Z4408 u120 120),Z7280,(R u78 Z632 78)⟩,⟨Z1495,(R Z5192 u86 86),(R Z7837 u110 110),Z1495⟩,⟨Z2602,(R Z5794 u107 107),Z2602,Z2602⟩,⟨Z3491,Z6785,Z3491,Z3491⟩⟩,⟨⟨Z873,Z4692,Z7434,Z873⟩,⟨Z1712,(R Z5325 u91 91),Z1712,Z1712⟩,⟨(R u117 Z2752 117),Z6054,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3696,Z6906,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4100 u15 15),Z7076,(R u1 Z176 1)⟩,⟨Z1146,(R Z5000 u15 15),(R Z7596 u64 64),Z1146⟩,⟨Z2014,(R (R Z5485 u91 91) u124 124),Z2014,Z2014⟩,⟨(R u57 Z3002 57),Z6394,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4267,Z7191,(R u1 Z398 1)⟩,⟨Z1331,(R (R Z5101 u86 86) u91 91),Z7720,Z1331⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z5674 u107 107),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3327,Z6602,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z689 78),Z4508,Z7333,(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),(R Z5221 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2659,(R Z5833 u120 120),Z2659,Z2659⟩,⟨Z3540,Z6818,Z3540,Z3540⟩⟩,⟨⟨Z917,Z4730,Z7454,Z917⟩,⟨Z1803,(R Z5359 u120 120),Z1803,Z1803⟩,⟨Z2806,Z6118,Z2806,Z2806⟩,⟨Z3754,Z6944,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R Z6958 u64 64),(R u1 Z8 1)⟩,⟨Z947,(R (R (R Z4906 u15 15) u86 86) u91 91),Z7461,Z947⟩,⟨(R u4 Z1822 4),Z5367,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),Z6134,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4112 u15 15) u124 124),Z7084,(R u1 Z192 1)⟩,⟨Z1155,(R Z5007 u15 15),Z7620,Z1155⟩,⟨Z2024,(R Z5498 u91 91),Z2024,Z2024⟩,⟨(R u57 Z3013 57),Z6410,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4284,(R Z7198 u110 110),(R u65 Z422 65)⟩,⟨Z1339,(R Z5110 u86 86),Z7730,Z1339⟩,⟨Z2415,(R Z5679 u107 107),Z2415,Z2415⟩,⟨Z3339,(R Z6626 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4522,(R Z7342 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨Z2666,(R Z5854 u124 124),Z2666,Z2666⟩,⟨Z3566,Z6823,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z6991 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4931 u15 15),(R Z7484 u110 110),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5404 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2882,Z6196,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z263 78),(R Z4166 u86 86),Z7115,(R u78 Z263 78)⟩,⟨Z1181,(R (R Z5043 u15 15) u120 120),Z7649,Z1181⟩,⟨(R Z2056 u48 48),(R Z5529 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6469,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z503,(R Z4314 u91 91),Z7230,Z503⟩,⟨(R u32 Z1399 32),(R (R Z5144 u86 86) u120 120),(R Z7758 u64 64),(R u32 Z1399 32)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z5706 u124 124),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3385,(R Z6706 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z747,(R Z4600 u107 107),Z7398,Z747⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5281 u107 107) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R Z5870 u120 120) u124 124),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3613,Z6850,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3873,Z7025,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4954 u15 15) u91 91),Z7520,(R u53 Z1030 53)⟩,⟨Z1954,(R Z5423 u91 91),Z1954,Z1954⟩,⟨(R u121 Z2933 121),Z6282,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z332,(R Z4194 u91 91),Z7139,Z332⟩,⟨Z1235,(R Z5062 u86 86),(R Z7672 u64 64),Z1235⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5558 u107 107),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3233 u64 64),Z6510,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,Z4376,(R Z7253 u110 110),Z618⟩,⟨Z1471,(R Z5181 u86 86),(R (R Z7814 u64 64) u110 110),Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5743 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,Z6750,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4646,(R Z7422 u64 64),Z811⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5309 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2739 117),Z6006,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3958 u120 120),Z7053,(R u4 Z155 4)⟩,⟨Z1098,(R (R Z4975 u15 15) u120 120),Z7568,Z1098⟩,⟨Z1986,(R (R Z5460 u91 91) u120 120),Z1986,Z1986⟩,⟨(R u57 Z2953 57),(R Z6346 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4246,(R Z7171 u64 64),(R u68 Z367 68)⟩,⟨Z1308,(R Z5086 u86 86),Z7698,Z1308⟩,⟨Z2318,(R (R Z5581 u120 120) u124 124),Z2318,Z2318⟩,⟨Z3261,Z6546,Z3261,Z3261⟩⟩,⟨⟨Z638,Z4418,(R Z7292 u64 64),Z638⟩,⟨Z1500,Z5202,(R Z7842 u64 64),Z1500⟩,⟨Z2610,(R (R (R Z5811 u107 107) u120 120) u124 124),Z2610,Z2610⟩,⟨Z3501,Z6791,Z3501,Z3501⟩⟩,⟨⟨Z889,Z4704,Z7441,Z889⟩,⟨(R u106 Z1743 106),Z5332,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2757 53),Z6074,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3733,Z6914,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R Z6970 u64 64),(R u1 Z12 1)⟩,⟨Z966,(R (R (R Z4912 u15 15) u86 86) u107 107),Z7466,Z966⟩,⟨(R u4 Z1834 4),Z5371,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R Z6154 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4120 u15 15),(R Z7094 u64 64),(R u65 Z208 65)⟩,⟨Z1161,(R Z5011 u15 15),Z7634,Z1161⟩,⟨Z2028,(R (R (R Z5503 u91 91) u120 120) u124 124),Z2028,Z2028⟩,⟨(R (R Z3073 u44 44) u64 64),Z6426,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4300 u120 120),Z7204,(R u65 Z430 65)⟩,⟨Z1349,(R Z5114 u86 86),Z7739,Z1349⟩,⟨(R u112 Z2430 112),Z5686,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3353,Z6646,Z3353,Z3353⟩⟩,⟨⟨Z732,(R Z4538 u120 120),Z7354,Z732⟩,⟨(R u32 Z1558 32),Z5234,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2672,(R Z5858 u120 120),Z2672,Z2672⟩,⟨Z3574,(R Z6828 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7000 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4935 u15 15),(R Z7488 u64 64),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5408 u120 120),Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z6218 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z291,(R (R Z4175 u86 86) u120 120),Z7119,Z291⟩,⟨(R u32 Z1191 32),(R (R Z5047 u15 15) u120 120),Z7653,(R u32 Z1191 32)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5536,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3179 u64 64),Z6481,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4334 u91 91) u107 107),(R Z7237 u64 64),Z517⟩,⟨(R u32 Z1407 32),(R (R (R Z5161 u86 86) u107 107) u120 120),(R Z7768 u64 64),(R u32 Z1407 32)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R (R Z5722 u107 107) u124 124),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3412,Z6716,Z3412,Z3412⟩⟩,⟨⟨Z751,(R (R Z4610 u107 107) u124 124),Z7402,Z751⟩,⟨(R u32 Z1607 32),(R Z5288 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2722 53),Z5958,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3617,Z6861,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,Z7034,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4960 u15 15) u91 91),(R Z7530 u64 64),(R u53 Z1041 53)⟩,⟨Z1966,(R (R Z5428 u91 91) u124 124),Z1966,Z1966⟩,⟨(R u121 Z2938 121),Z6298,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4210,Z7150,(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5068 u86 86),(R Z7677 u64 64),(R u121 Z1268 121)⟩,⟨Z2202,(R Z5563 u124 124),Z2202,Z2202⟩,⟨Z3242,Z6528,Z3242,Z3242⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4388 u107 107),Z7259,(R (R Z622 u14 14) u15 15)⟩,⟨Z1475,(R Z5185 u86 86),Z7820,Z1475⟩,⟨Z2577,(R Z5748 u120 120),Z2577,Z2577⟩,⟨Z3469,Z6757,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R Z4678 u120 120),Z7426,(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5313 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2743 117),(R Z6026 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3682,Z6898,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4066 u15 15),(R Z7067 u64 64),(R u68 Z160 68)⟩,⟨Z1130,(R Z4991 u15 15),Z7579,Z1130⟩,⟨Z2000,(R (R Z5475 u91 91) u107 107),Z2000,Z2000⟩,⟨(R u121 Z2979 121),Z6361,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4252,Z7178,(R u68 Z377 68)⟩,⟨Z1313,(R (R Z5091 u86 86) u91 91),(R Z7704 u64 64),Z1313⟩,⟨Z2334,(R Z5585 u124 124),Z2334,Z2334⟩,⟨Z3317,Z6558,Z3317,Z3317⟩⟩,⟨⟨Z651,(R Z4478 u107 107),Z7301,Z651⟩,⟨Z1505,Z5207,Z1505,Z1505⟩,⟨Z2634,(R (R Z5815 u107 107) u124 124),Z2634,Z2634⟩,⟨Z3528,Z6798,Z3528,Z3528⟩⟩,⟨⟨Z899,(R Z4720 u120 120),Z7446,Z899⟩,⟨(R Z1761 u100 100),(R Z5337 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u53 Z2761 53),Z6094,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3742,Z6933,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,Z6974,(R u1 Z18 1)⟩,⟨Z970,(R (R (R Z4917 u15 15) u86 86) u120 120),Z7471,Z970⟩,⟨(R u53 Z1879 53),(R (R Z5387 u107 107) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),Z6170,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4128 u86 86),(R Z7106 u64 64),(R u65 Z218 65)⟩,⟨Z1169,(R (R Z5027 u15 15) u107 107),Z7640,Z1169⟩,⟨Z2033,(R (R Z5507 u91 91) u124 124),Z2033,Z2033⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6446 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4304 u124 124),(R Z7214 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨Z1364,(R Z5132 u86 86),Z7745,Z1364⟩,⟨(R u112 Z2437 112),Z5696,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,Z6662,Z3372,Z3372⟩⟩,⟨⟨Z738,Z4546,Z7368,Z738⟩,⟨Z1566,Z5256,Z1566,Z1566⟩,⟨Z2679,Z5862,Z2679,Z2679⟩,⟨Z3586,Z6833,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7015 u64 64),Z35⟩,⟨(R u68 Z1010 68),(R Z4940 u15 15),Z7506,(R u68 Z1010 68)⟩,⟨Z1933,(R (R Z5412 u120 120) u124 124),Z1933,Z1933⟩,⟨(R u57 Z2920 57),Z6242,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4179 u86 86) u124 124),(R Z7127 u64 64),(R Z306 u15 15)⟩,⟨(R u32 Z1202 32),(R (R Z5053 u15 15) u120 120),Z7658,(R u32 Z1202 32)⟩,⟨(R u57 Z2100 57),Z5540,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3183,(R Z6489 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4356 u91 91) u120 120),(R Z7244 u110 110),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R Z5166 u86 86),(R Z7791 u110 110),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z5729 u124 124),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3418,Z6733,Z3418,Z3418⟩⟩,⟨⟨Z755,(R Z4618 u107 107),(R Z7410 u64 64),Z755⟩,⟨(R u32 Z1612 32),(R Z5299 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2726 53),Z5974,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,(R Z6873 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,Z7038,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4964 u15 15) u91 91),Z7544,(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),(R (R Z5445 u91 91) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2943 121),Z6310,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R Z7157 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5072 u86 86),(R Z7686 u64 64),(R u121 Z1280 121)⟩,⟨(R Z2214 u44 44),(R Z5573 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3246,(R Z6532 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z628 78),Z4402,Z7275,(R u78 Z628 78)⟩,⟨Z1484,(R (R Z5189 u86 86) u120 120),Z7830,Z1484⟩,⟨Z2598,Z5752,Z2598,Z2598⟩,⟨Z3475,Z6781,Z3475,Z3475⟩⟩,⟨⟨Z859,Z4686,Z7431,Z859⟩,⟨(R u65 Z1698 65),(R Z5321 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),Z6042,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3690,Z6903,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4089 u15 15),Z7072,(R u68 Z169 68)⟩,⟨Z1137,(R Z4997 u15 15),Z7589,Z1137⟩,⟨Z2009,(R Z5482 u91 91),Z2009,Z2009⟩,⟨Z2999,Z6374,Z2999,Z2999⟩⟩,⟨⟨Z387,Z4260,Z7188,Z387⟩,⟨Z1322,(R (R (R Z5098 u86 86) u91 91) u120 120),Z7715,Z1322⟩,⟨(R Z2346 u110 110),(R Z5659 u120 120),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3323,(R Z6586 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),(R Z4500 u120 120),(R Z7319 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1513 32),(R Z5214 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2646,Z5827,Z2646,Z2646⟩,⟨Z3536,Z6812,Z3536,Z3536⟩⟩,⟨⟨Z914,(R Z4726 u124 124),Z7451,Z914⟩,⟨Z1787,(R Z5354 u107 107),Z1787,Z1787⟩,⟨(R u117 Z2785 117),Z6106,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3749,Z6938,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z6982,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4925 u15 15),Z7476,(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5393 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2875,Z6186,Z2875,Z2875⟩⟩,⟨⟨(R Z249 u14 14),(R Z4148 u86 86),Z7110,(R Z249 u14 14)⟩,⟨Z1177,(R (R Z5032 u15 15) u120 120),Z7644,Z1177⟩,⟨Z2046,Z5524,Z2046,Z2046⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6454,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4308,Z7224,(R u78 Z472 78)⟩,⟨Z1394,(R Z5136 u86 86),(R Z7753 u64 64),Z1394⟩,⟨Z2447,(R (R Z5702 u120 120) u124 124),Z2447,Z2447⟩,⟨Z3378,(R Z6694 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z743,(R Z4590 u107 107),Z7386,Z743⟩,⟨Z1593,Z5266,Z1593,Z1593⟩,⟨Z2691,(R Z5866 u124 124),Z2691,Z2691⟩,⟨Z3594,Z6842,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,Z7020,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4949 u15 15) u124 124),Z7513,(R u68 Z1016 68)⟩,⟨Z1939,(R Z5416 u124 124),Z1939,Z1939⟩,⟨(R u57 Z2928 57),Z6254,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z327,(R Z4186 u86 86),Z7134,Z327⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5057 u86 86),Z7665,(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5554 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3208 u110 110),Z6493,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4364 u91 91),Z7248,(R u4 Z557 4)⟩,⟨Z1447,(R Z5171 u86 86),Z7801,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5739 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z6745,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4636 u120 120),Z7416,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 Z1620 32),(R Z5303 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2735 53),Z5989,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,Z6884,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3885,Z7043,(R u4 Z149 4)⟩,⟨Z1088,(R (R Z4970 u15 15) u107 107),(R Z7562 u110 110),Z1088⟩,⟨Z1979,(R (R Z5451 u91 91) u124 124),Z1979,Z1979⟩,⟨(R u57 Z2947 57),Z6326,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4240 u120 120),(R Z7162 u64 64),(R u4 Z353 4)⟩,⟨Z1299,(R Z5077 u86 86),Z7691,Z1299⟩,⟨Z2302,(R Z5577 u120 120),Z2302,Z2302⟩,⟨Z3257,Z6538,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z633 78),(R Z4410 u124 124),Z7281,(R u78 Z633 78)⟩,⟨Z1496,Z5194,(R Z7838 u110 110),Z1496⟩,⟨Z2605,(R Z5795 u107 107),Z2605,Z2605⟩,⟨Z3493,Z6786,Z3493,Z3493⟩⟩,⟨⟨Z882,(R Z4694 u120 120),Z7435,Z882⟩,⟨(R Z1734 u42 42),(R Z5326 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2753,Z6058,Z2753,Z2753⟩,⟨Z3716,Z6907,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4104 u15 15),(R Z7078 u110 110),(R u1 Z180 1)⟩,⟨Z1151,(R Z5001 u15 15),Z7599,Z1151⟩,⟨Z2016,(R Z5487 u91 91),Z2016,Z2016⟩,⟨(R u57 Z3003 57),(R Z6398 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4268,Z7192,(R u1 Z405 1)⟩,⟨Z1335,(R Z5103 u86 86),Z7721,Z1335⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z5675 u107 107),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3331,Z6606,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z690 78),Z4510,Z7334,(R u78 Z690 78)⟩,⟨Z1533,Z5224,Z1533,Z1533⟩,⟨Z2660,(R Z5834 u120 120),Z2660,Z2660⟩,⟨Z3543,Z6819,Z3543,Z3543⟩⟩,⟨⟨Z935,Z4731,Z7455,Z935⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5360 u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u53 Z2807 53),Z6122,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3756,(R Z6945 u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,Z6964,(R u1 Z9 1)⟩,⟨Z950,(R (R Z4907 u15 15) u86 86),Z7462,Z950⟩,⟨(R u4 Z1825 4),Z5368,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2818 53),Z6138,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4114 u15 15),Z7087,(R u65 Z202 65)⟩,⟨Z1157,(R (R Z5008 u15 15) u120 120),(R Z7622 u64 64),Z1157⟩,⟨Z2025,(R (R Z5499 u91 91) u120 120),Z2025,Z2025⟩,⟨(R u57 Z3014 57),Z6414,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,Z7199,(R u65 Z424 65)⟩,⟨Z1340,(R (R Z5111 u86 86) u120 120),(R Z7731 u64 64),Z1340⟩,⟨Z2418,(R Z5683 u120 120),Z2418,Z2418⟩,⟨Z3341,Z6630,Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4524,Z7347,(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5231 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2667,Z5855,Z2667,Z2667⟩,⟨Z3568,(R Z6825 u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z6993,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4932 u15 15),(R (R Z7485 u64 64) u110 110),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),(R Z5405 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),Z6202,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4168 u86 86),Z7116,(R u78 Z269 78)⟩,⟨Z1182,(R (R Z5044 u15 15) u124 124),Z7650,Z1182⟩,⟨(R u112 Z2058 112),Z5530,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6470,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z509,(R Z4322 u91 91),Z7231,Z509⟩,⟨(R u32 Z1400 32),(R (R Z5145 u86 86) u124 124),(R Z7763 u110 110),(R u32 Z1400 32)⟩,⟨(R u112 Z2488 112),Z5707,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3386,(R Z6710 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z748,(R Z4604 u107 107),Z7399,Z748⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5282 u107 107) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z5871 u120 120),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3614,Z6854,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7026 u64 64),Z88⟩,⟨(R u53 Z1032 53),(R (R Z4955 u15 15) u91 91),(R Z7521 u64 64),(R u53 Z1032 53)⟩,⟨Z1957,(R Z5425 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2934 121),Z6286,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z333,(R Z4195 u91 91),Z7143,Z333⟩,⟨(R u57 Z1239 57),(R (R Z5064 u86 86) u107 107),(R Z7674 u110 110),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5560,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3234 u64 64),(R Z6518 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z619,Z4378,Z7254,Z619⟩,⟨Z1472,(R Z5182 u86 86),(R Z7816 u64 64),Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5745,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,Z6752,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4648,Z7423,(R u1 Z814 1)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5310 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2740 117),(R Z6014 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z6892,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4060 u15 15),Z7056,(R u4 Z156 4)⟩,⟨Z1100,(R (R Z4976 u15 15) u124 124),Z7569,Z1100⟩,⟨Z1990,(R Z5462 u91 91),Z1990,Z1990⟩,⟨(R u57 Z2955 57),Z6350,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4247,(R Z7172 u64 64),(R u68 Z371 68)⟩,⟨Z1309,(R Z5087 u86 86),Z7699,Z1309⟩,⟨Z2319,(R Z5582 u120 120),Z2319,Z2319⟩,⟨Z3263,(R Z6553 u110 110),Z3263,Z3263⟩⟩,⟨⟨Z639,Z4420,Z7295,Z639⟩,⟨(R u32 Z1501 32),(R Z5204 u120 120),(R (R Z7850 u64 64) u110 110),(R u32 Z1501 32)⟩,⟨Z2611,(R (R Z5812 u107 107) u120 120),Z2611,Z2611⟩,⟨Z3503,(R Z6792 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z890,(R Z4714 u120 120),Z7442,Z890⟩,⟨Z1744,Z5334,Z1744,Z1744⟩,⟨(R u53 Z2758 53),Z6077,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3735,(R Z6916 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3792,Z6971,(R u1 Z13 1)⟩,⟨(R Z967 u91 91),(R (R Z4913 u15 15) u86 86),(R Z7467 u64 64),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5372,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),Z6158,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u86 86),Z7095,(R u65 Z212 65)⟩,⟨Z1163,(R (R Z5021 u15 15) u107 107),Z7635,Z1163⟩,⟨Z2029,(R (R Z5504 u91 91) u120 120),Z2029,Z2029⟩,⟨(R Z3074 u64 64),(R Z6434 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4301 u124 124),Z7205,(R u65 Z431 65)⟩,⟨Z1353,(R Z5127 u86 86),(R Z7740 u64 64),Z1353⟩,⟨(R u112 Z2431 112),Z5693,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3355,(R Z6650 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z733,(R Z4540 u120 120),Z7356,Z733⟩,⟨(R u32 Z1560 32),(R Z5249 u107 107),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2673,(R Z5859 u120 120),Z2673,Z2673⟩,⟨Z3575,Z6829,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z7003,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4936 u15 15),Z7501,(R u68 Z1004 68)⟩,⟨Z1926,(R Z5409 u124 124),Z1926,Z1926⟩,⟨(R u57 Z2916 57),Z6226,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4176 u86 86) u120 120),Z7120,(R Z302 u15 15)⟩,⟨(R u32 Z1197 32),(R (R Z5048 u15 15) u124 124),Z7654,(R u32 Z1197 32)⟩,⟨Z2083,Z5537,Z2083,Z2083⟩,⟨(R Z3180 u64 64),Z6482,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4338 u91 91),Z7238,(R (R Z540 u76 76) u91 91)⟩,⟨(R u32 Z1413 32),(R (R (R Z5162 u86 86) u107 107) u124 124),(R Z7778 u110 110),(R u32 Z1413 32)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5723 u107 107),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3413,Z6719,Z3413,Z3413⟩⟩,⟨⟨Z752,(R (R Z4612 u107 107) u124 124),Z7403,Z752⟩,⟨(R u32 Z1608 32),(R Z5289 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2723 53),Z5962,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3619,(R Z6862 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R Z7035 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4961 u15 15) u91 91),Z7533,(R u117 Z1062 117)⟩,⟨Z1969,(R Z5429 u91 91),Z1969,Z1969⟩,⟨(R u121 Z2940 121),Z6302,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4218 u107 107),Z7152,(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5069 u86 86) u120 120),(R Z7682 u110 110),(R u121 Z1270 121)⟩,⟨Z2207,Z5564,Z2207,Z2207⟩,⟨Z3243,(R Z6529 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4392,(R Z7261 u110 110),(R (R Z623 u14 14) u15 15)⟩,⟨Z1476,(R Z5186 u86 86),Z7821,Z1476⟩,⟨Z2581,(R Z5749 u120 120),Z2581,Z2581⟩,⟨Z3470,Z6762,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R Z4679 u120 120),Z7427,(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z5315 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2744 117),Z6030,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3683,Z6899,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4068 u15 15),Z7068,(R u68 Z162 68)⟩,⟨Z1132,(R (R Z4993 u15 15) u107 107),Z7582,Z1132⟩,⟨Z2001,(R (R (R Z5477 u91 91) u107 107) u120 120),Z2001,Z2001⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6362,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4254 u91 91),Z7182,(R u68 Z378 68)⟩,⟨Z1315,(R (R (R Z5093 u86 86) u91 91) u107 107),Z7706,Z1315⟩,⟨(R Z2342 u110 110),Z5586,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3319,Z6561,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z679 78),Z4482,(R Z7303 u110 110),(R u78 Z679 78)⟩,⟨Z1507,(R Z5208 u91 91),Z1507,Z1507⟩,⟨Z2635,(R Z5816 u107 107),Z2635,Z2635⟩,⟨Z3530,Z6800,Z3530,Z3530⟩⟩,⟨⟨Z905,(R Z4722 u124 124),Z7447,Z905⟩,⟨Z1765,Z5338,Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z6098 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3743,Z6934,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z6976,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4918 u15 15) u86 86) u124 124),Z7472,(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5388 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),Z6174,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4134 u86 86),Z7107,(R u65 Z219 65)⟩,⟨Z1172,(R (R Z5028 u15 15) u107 107),Z7641,Z1172⟩,⟨Z2036,(R Z5508 u91 91),Z2036,Z2036⟩,⟨(R (R Z3078 u44 44) u64 64),Z6449,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4305,Z7217,(R Z464 u42 42)⟩,⟨Z1365,(R Z5133 u86 86),Z7746,Z1365⟩,⟨Z2441,Z5697,Z2441,Z2441⟩,⟨Z3373,Z6666,Z3373,Z3373⟩⟩,⟨⟨Z739,Z4548,Z7371,Z739⟩,⟨Z1568,Z5257,Z1568,Z1568⟩,⟨Z2683,(R (R Z5863 u120 120) u124 124),Z2683,Z2683⟩,⟨Z3589,Z6837,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,Z7016,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4941 u15 15),Z7510,(R u68 Z1012 68)⟩,⟨Z1935,(R Z5413 u120 120),Z1935,Z1935⟩,⟨(R u57 Z2921 57),Z6246,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z315,(R (R Z4180 u86 86) u124 124),Z7129,Z315⟩,⟨Z1205,(R (R Z5054 u15 15) u124 124),(R Z7659 u64 64),Z1205⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5541,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3199,(R Z6490 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4358 u91 91) u124 124),Z7245,(R u4 Z548 4)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R Z5168 u86 86) u120 120),(R (R Z7793 u64 64) u110 110),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨Z2507,Z5730,Z2507,Z2507⟩,⟨Z3420,Z6734,Z3420,Z3420⟩⟩,⟨⟨Z756,(R Z4620 u107 107),Z7411,Z756⟩,⟨(R u32 Z1614 32),(R Z5300 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2728 53),Z5978,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3635,(R (R Z6880 u64 64) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,Z7040,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u15 15) u91 91),(R Z7551 u64 64),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),(R Z5446 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2944 121),Z6314,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4234,(R Z7159 u110 110),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R (R Z5073 u86 86) u91 91),(R Z7687 u64 64),(R Z1282 u91 91)⟩,⟨Z2295,(R Z5574 u124 124),Z2295,Z2295⟩,⟨Z3247,Z6533,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z629 78),Z4404,(R Z7277 u64 64),(R u78 Z629 78)⟩,⟨Z1485,(R (R Z5190 u86 86) u124 124),(R Z7831 u64 64),Z1485⟩,⟨Z2599,(R (R Z5792 u107 107) u120 120),Z2599,Z2599⟩,⟨Z3488,Z6782,Z3488,Z3488⟩⟩,⟨⟨Z864,Z4688,Z7432,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5323 u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2750 117),Z6046,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3691,Z6904,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z4091 u15 15),Z7073,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1141,(R (R Z4998 u15 15) u120 120),Z7591,Z1141⟩,⟨Z2010,(R Z5483 u91 91),Z2010,Z2010⟩,⟨(R u57 Z3000 57),Z6377,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4265,Z7189,(R u1 Z389 1)⟩,⟨Z1325,(R (R (R Z5099 u86 86) u91 91) u124 124),Z7716,Z1325⟩,⟨Z2347,(R Z5660 u124 124),Z2347,Z2347⟩,⟨Z3325,Z6594,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z684 78),(R Z4502 u124 124),Z7330,(R u78 Z684 78)⟩,⟨(R u32 Z1515 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2647,Z5831,Z2647,Z2647⟩,⟨Z3538,Z6816,Z3538,Z3538⟩⟩,⟨⟨(R Z915 u86 86),(R Z4727 u124 124),(R Z7452 u64 64),(R Z915 u86 86)⟩,⟨Z1788,Z5355,Z1788,Z1788⟩,⟨(R u117 Z2787 117),Z6110,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3750,Z6940,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,Z6986,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4926 u15 15),Z7477,(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z5394 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,Z6190,Z2878,Z2878⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4154 u86 86) u107 107),Z7111,(R Z250 u14 14)⟩,⟨Z1178,(R (R Z5033 u15 15) u124 124),Z7645,Z1178⟩,⟨(R Z2052 u48 48),Z5526,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6456,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4310,Z7227,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1395 32),(R Z5137 u86 86),(R Z7755 u110 110),(R u32 Z1395 32)⟩,⟨(R Z2453 u107 107),(R Z5703 u120 120),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3380,(R (R Z6698 u64 64) u110 110),Z3380,Z3380⟩⟩,⟨⟨Z744,(R Z4591 u107 107),(R Z7387 u64 64),Z744⟩,⟨Z1594,Z5267,Z1594,Z1594⟩,⟨Z2696,(R Z5867 u124 124),Z2696,Z2696⟩,⟨Z3595,Z6846,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3864,(R Z7021 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z4950 u15 15),Z7514,Z1018⟩,⟨Z1942,Z5417,Z1942,Z1942⟩,⟨(R u57 Z2929 57),Z6262,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z328,(R Z4188 u86 86),Z7135,Z328⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5058 u86 86) u91 91),(R Z7666 u64 64),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z5555 u107 107) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3209 u110 110),Z6494,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4366 u91 91),Z7249,(R u4 Z560 4)⟩,⟨Z1455,(R Z5178 u86 86),(R Z7802 u64 64),Z1455⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5740 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,Z6746,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z786 78),(R Z4638 u124 124),Z7417,(R u78 Z786 78)⟩,⟨(R u32 Z1623 32),(R Z5304 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2736 53),Z5994,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,Z6886,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,Z7047,(R u4 Z152 4)⟩,⟨Z1090,(R Z4971 u15 15),(R Z7565 u64 64),Z1090⟩,⟨Z1981,(R Z5452 u91 91),Z1981,Z1981⟩,⟨(R u57 Z2948 57),(R Z6334 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4242 u124 124),(R Z7168 u110 110),(R u68 Z361 68)⟩,⟨Z1300,(R Z5082 u86 86),Z7694,Z1300⟩,⟨Z2304,(R Z5578 u124 124),Z2304,Z2304⟩,⟨Z3258,Z6541,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z634 78),(R Z4412 u124 124),(R Z7282 u64 64),(R u78 Z634 78)⟩,⟨Z1497,Z5196,(R (R Z7839 u64 64) u110 110),Z1497⟩,⟨Z2607,(R (R Z5803 u107 107) u120 120),Z2607,Z2607⟩,⟨Z3495,Z6787,Z3495,Z3495⟩⟩,⟨⟨Z885,(R Z4695 u120 120),Z7436,Z885⟩,⟨Z1735,Z5328,Z1735,Z1735⟩,⟨(R u53 Z2754 53),Z6061,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3718,Z6910,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4106 u15 15) u120 120),Z7079,(R u1 Z181 1)⟩,⟨Z1152,(R (R Z5003 u15 15) u107 107),Z7602,Z1152⟩,⟨Z2018,(R Z5494 u91 91),Z2018,Z2018⟩,⟨(R u57 Z3010 57),Z6402,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4272,Z7193,(R u65 Z415 65)⟩,⟨Z1336,(R (R Z5106 u86 86) u107 107),(R Z7722 u64 64),Z1336⟩,⟨Z2401,(R (R Z5676 u107 107) u120 120),Z2401,Z2401⟩,⟨Z3333,(R Z6614 u110 110),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z692 78),Z4512,Z7335,(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),(R Z5226 u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2661,(R Z5836 u124 124),Z2661,Z2661⟩,⟨Z3548,Z6820,Z3548,Z3548⟩⟩,⟨⟨Z938,Z4732,Z7458,Z938⟩,⟨(R Z1814 u100 100),Z5361,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2808 53),Z6126,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3775,Z6947,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38266 ok38266)
