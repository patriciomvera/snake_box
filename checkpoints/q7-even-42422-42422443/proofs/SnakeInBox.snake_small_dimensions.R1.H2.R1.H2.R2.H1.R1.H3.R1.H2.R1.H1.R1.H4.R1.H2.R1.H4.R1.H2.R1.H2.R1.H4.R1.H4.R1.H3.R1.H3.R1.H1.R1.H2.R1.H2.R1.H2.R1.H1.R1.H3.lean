import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 8117414150532183326740) (lf 90117)) (node (lf 3825606697) (lf 8926298166) (lf 3825606697) (lf 3825606697)) (node (lf 97926681079912863791333380) (lf 1008901980485500974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1135043453861691492) (lf 1859683) (lf 1859683))) (node (node (lf 1646761) (lf 3490133) (lf 101165404979226) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1135033558861054054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 918833287546896436) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 1044959918857977888) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3473789) (lf 127554355527716) (lf 1543675923)) (node (lf 103916265447573) (lf 113262180548666) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858316945) (lf 138546787418166) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 1044959922079203408) (lf 1859763) (lf 1859763))) (node (node (lf 4228128783) (lf 17046683655) (lf 127556100358206) (lf 4228128783)) (node (lf 33539064504365) (lf 139654889193596) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 1035940071327170636) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050138345532) (lf 84671925010446) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3473719) (lf 8559982887014198624278) (lf 1204359)) (node (lf 3959808043) (lf 102263507681338) (lf 3959808043) (lf 3959808043)) (node (lf 127007486189767) (lf 8265060175009817395246) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 91270202834976) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 117659287601196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1144013269855141940) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 1022421580158320678) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 11677319175) (lf 7231952435987167510576) (lf 83418980840614172431630340)) (node (lf 34638307680295) (lf 13691125836) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134419) (lf 9371864826031473524794) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 6051198665889813790732) (lf 16980549813) (lf 16980549813))) (node (node (lf 123156108083344) (lf 94566926385196) (lf 118761215164496) (lf 123156108083344)) (node (lf 1564735) (lf 837764092583657516) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1135020364117344334) (lf 1810587) (lf 1810587)) (node (lf 17114718399) (lf 7969786151448175050766) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1220741) (lf 3309885) (lf 96767089967126) (lf 1220741)) (node (lf 33538393350181) (lf 1144027563506122759) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 9371954891426951331886) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022418280415428628) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3154239499) (lf 3309929) (lf 108862389141536) (lf 3154239499)) (node (lf 11879686313) (lf 11677761582) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 112156897542198) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 15235153968) (lf 8523735087) (lf 8523735087))) (node (node (lf 117657878806662) (lf 13825064965) (lf 107764488110136) (lf 117657878806662)) (node (lf 94300641405253634983526424) (lf 15435874388) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974726248130400518164) (lf 9150548933142830039098) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 7969732107153134878732) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552483) (lf 95666437914670) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819341497) (lf 9298077842039919706156) (lf 12819341497) (lf 12819341497)) (node (lf 138553499295948) (lf 136347495825492) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 107761669537806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3391821) (lf 8560181045397803286550) (lf 598041)) (node (lf 130304007577741) (lf 117656670568534) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996995) (lf 98963563135028) (lf 5167996995) (lf 5167996995)) (node (lf 1117020816129196200) (lf 1022438071759241238) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5435957261) (lf 3473779) (lf 7231952429390097743908) (lf 5435957261)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 7516880950) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 1022431477373730878) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 15435874309) (lf 118759872987196) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 138553498501216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577650839) (lf 927853680135880780) (lf 16577650839) (lf 16577650839)) (node (lf 136905641107641) (lf 114358605185036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120685952419553286) (lf 98962757812229) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1597507) (lf 1144008871808630828) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 9372062999808240975958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408159) (lf 87970862596116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 7969849205141493235732) (lf 548871)) (node (lf 11879653543) (lf 136348368306230) (lf 11879653543) (lf 11879653543)) (node (lf 918844288368394372) (lf 1135002771930923054) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 9298276032309361573990) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3473751) (lf 8560145018799807512602) (lf 1812045835)) (node (lf 97318524510351) (lf 138547525812336) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 9371873829932193398836) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 1022408385884373028) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3383707) (lf 101166210285606) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 12483067962) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 1144040757645852726) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389599349) (lf 1044959922616074328) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 810742499852582956) (lf 118760409858116) (lf 4228046863)) (node (lf 1423171021246464044) (lf 7527055302971760164908) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136903762043081) (lf 1144026463994773580) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104597409980) (lf 7969714093854136991758) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1335435) (lf 3227961) (lf 7674566193072293806102) (lf 1335435)) (node (lf 11611234443) (lf 102262098051079) (lf 11611234443) (lf 11611234443)) (node (lf 7896134315035445444742) (lf 927837188266770478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1022399588314824718) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 96767761055776) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 11543642156) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1022431475763118118) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 12080021511) (lf 104465416306736) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 13825114190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 927843785336537146) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 6051207673089068548108) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 810743599364210734) (lf 8560280160873489334360) (lf 11208532131)) (node (lf 4228341807) (lf 1008900880973873196) (lf 4228341807) (lf 4228341807)) (node (lf 1663131) (lf 1117010363385823316) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 7969822180245194080270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3178821) (lf 7010609507207108591638) (lf 188423)) (node (lf 90673421238059478307651620) (lf 8926298196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1035923579323858990) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1044959918052671508) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783705509597364358) (lf 3506539) (lf 118757993938976) (lf 783705509597364358)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 1135019264605519926) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 882806688678707256) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 688133) (lf 8560280143281303289912) (lf 3825410071)) (node (lf 12416622745) (lf 17046683732) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419557713788998) (lf 1008908578629353530) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 6789194529629104635916) (lf 2039929) (lf 2039929))) (node (node (lf 774711505958748292) (lf 1116988374160179246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819308705) (lf 94565516869676) (lf 12819308705) (lf 12819308705)) (node (lf 15101255887) (lf 1144050653250650196) (lf 15101255887) (lf 15101255887)) (node (lf 3162383) (lf 114358739402766) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3408207) (lf 114359276273686) (lf 1253511)) (node (lf 8707655931444491223180) (lf 123154228707424) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 7527109350565335220276) (lf 1679563) (lf 1679563)) (node (lf 893027) (lf 1022405086678351898) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3375481) (lf 7010609514903689986084) (lf 9731956877)) (node (lf 33538930286613) (lf 13690830902) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192783) (lf 1035945568885194806) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 15235268670) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 917511) (lf 8560172060188781084734) (lf 14563942553)) (node (lf 105016045559987) (lf 16643981412) (lf 105016045559987) (lf 105016045559987)) (node (lf 48934106603593) (lf 963882476215369804) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521802424) (lf 5903624714399380570126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8486285992611741450374) (lf 98964972896308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97322144410151951708749891) (lf 9372080991117006307372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401054597152) (lf 1144037459110953056) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 7969732111551181389844) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 107762072190996) (lf 286739)) (node (lf 12416524453) (lf 139646903238710) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 7896044228741662457902) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403029131) (lf 3211609) (lf 114359544709146) (lf 10403029131)) (node (lf 105015240155279) (lf 1144052852273938437) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849485) (lf 8265105214304626065460) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 1022425978070679588) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3506559) (lf 107763280150566) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 138550948364346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322190992) (lf 1144050653250650166) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389566565) (lf 14764761180) (lf 8389566565) (lf 8389566565))) (node (node (lf 1288063580436086798) (lf 918828887084204037) (lf 8560226107782356140102) (lf 1288063580436086798)) (node (lf 103916399665325) (lf 6862999537914772619308) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117015867454570696) (lf 963883576666538062) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 7969732108252646506510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3391803) (lf 90170020102166) (lf 1597603)) (node (lf 12550758563) (lf 112159112200268) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489704943750) (lf 1144009971320127534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1022420479036063758) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 3457381) (lf 7305757417884556427296) (lf 112711552868493)) (node (lf 62125695672337) (lf 98967723868206) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695823) (lf 963872580610506806) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1022420481317765168) (lf 7584211047) (lf 7584211047))) (node (node (lf 3691192343) (lf 442375) (lf 118759067680816) (lf 3691192343)) (node (lf 1515577) (lf 126457662455886) (lf 1515577) (lf 1515577)) (node (lf 51133264076821) (lf 1008908577555513402) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 6493974566855176880140) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013887651) (lf 837765197128482862) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 7600896322462261133356) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725987057749) (lf 1135030259721961556) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178761) (lf 8117414147233648443406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3293509) (lf 7674701301061115166742) (lf 1237127)) (node (lf 97318390292645) (lf 8926396500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 9372062977818008420398) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 1022405086409916438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837190347636870) (lf 3441009) (lf 7674593222366639472676) (lf 927837190347636870)) (node (lf 3691405331) (lf 112162266251316) (lf 3691405331) (lf 3691405331)) (node (lf 13893198023) (lf 113256409186358) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712428351662) (lf 15235219512) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5972893717) (lf 14362402902) (lf 104466221613116) (lf 5972893717)) (node (lf 16711622809) (lf 14362214486) (lf 16711622809) (lf 16711622809)) (node (lf 14564384979) (lf 1135009369001066554) (lf 14564384979) (lf 14564384979)) (node (lf 13872496543863466033208) (lf 7231952416195958210572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368103) (lf 1144009971790233646) (lf 1368103) (lf 1368103)) (node (lf 12685025441) (lf 963864884968865836) (lf 12685025441) (lf 12685025441)) (node (lf 2089175) (lf 1035945568885309526) (lf 2089175) (lf 2089175)) (node (lf 3227925) (lf 5903633724897170210836) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3211601) (lf 127553416003606) (lf 1253509)) (node (lf 1433647) (lf 136348368306276) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 8264979113515059462196) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 1022407286104293408) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3473785) (lf 7674728330355460833316) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 15033172022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1144031961552699446) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 15235317828) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 16643981319) (lf 108864402407486) (lf 12550627475)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 8265105227498765598796) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 5903633721598635327502) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 102263507337270) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 8264952088618760306734) (lf 13624729795) (lf 13624729795)) (node (lf 15101272273) (lf 1135030259722092640) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 96766955749396) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 120956211920916) (lf 1204357)) (node (lf 15637881001) (lf 102263507550266) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9150422825756193669166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022407284762116108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3244381) (lf 90170691190816) (lf 11476787339)) (node (lf 105015105872015) (lf 102266124582956) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 1008905279289163828) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194605) (lf 15235055652) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 11543814188) (lf 118758396592166) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 117661435084876) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167571) (lf 7896125300132025040954) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 6051171644292049518604) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830161) (lf 963864884028997637) (lf 120959567364166) (lf 6509830161)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 9150593986187843141784) (lf 1008919572940324942) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832075838) (lf 7305658328797149446158) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 172037) (lf 3522875) (lf 91269531746326) (lf 172037)) (node (lf 26941055131685) (lf 113258624057422) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286983) (lf 9298122879135705120814) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 15234875406) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3408231) (lf 7969849211738563002400) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 113261375242286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364581849158054887438) (lf 1135009369000722486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 1022431476434206768) (lf 8523735143) (lf 8523735143))) (node (node (lf 83573018345606) (lf 12483354682) (lf 7231970454783723536440) (lf 83573018345606)) (node (lf 66524279119913) (lf 139651802185806) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632900) (lf 1144016568389894202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894341157) (lf 95666437783598) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 136347495727188) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 7969849201842958352398) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3227975) (lf 104463671476246) (lf 204817)) (node (lf 97318390243469) (lf 139646903238740) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 98961684086836) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 1022431474689376278) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473615) (lf 3539313) (lf 8560081973902582349860) (lf 3288473615)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 13893165199) (lf 1144027563506122806) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 1022431477239513148) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 15033491552) (lf 107764756545596) (lf 10268893333)) (node (lf 34638710399003) (lf 15033204832) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 9372062984415078187066) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 8560172032700990390284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628540203047) (lf 918833288956182580) (lf 56628540203047) (lf 56628540203047)) (node (lf 104466222612640) (lf 9298122878036193493036) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843297) (lf 1035945569556414550) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 82473304375316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384593) (lf 3375445) (lf 90170288537626) (lf 1384593)) (node (lf 26941189316623) (lf 139647037456484) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 7600977391653600460852) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 1022420480244023328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3375485) (lf 108862657576996) (lf 14027071633)) (node (lf 103916265447603) (lf 16643981366) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901283135817486237712) (lf 1144037459110920246) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 1044959921408114758) (lf 2023651) (lf 2023651))) (node (node (lf 2214813711) (lf 16912449543) (lf 8117540274411494113342) (lf 2214813711)) (node (lf 855787295844155546) (lf 16912449648) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426865689) (lf 1008918473428697164) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727329235005) (lf 8117243010447808053262) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7046766631) (lf 117656670355510) (lf 7046766631) (lf 7046766631)) (node (lf 55531042021443) (lf 918829986595913774) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 1135033558256894052) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 101165002326036) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 103364025614356) (lf 548869)) (node (lf 7046832169) (lf 126452763508790) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115941660810297348) (lf 95664222945326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 1144050653250650212) (lf 827491) (lf 827491))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 8117414153830718210074) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1135033558995271782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 9371864822732938641460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 10738229280) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3506557) (lf 8560081975002093977638) (lf 1812111379)) (node (lf 101716973625493) (lf 12482936890) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573321) (lf 139646433263670) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 13959454800) (lf 1728691) (lf 1728691))) (node (node (lf 1812127759) (lf 17046757502) (lf 108864805060676) (lf 1812127759)) (node (lf 68723570860085) (lf 6641611587432091074604) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297449857048) (lf 112157703045196) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 114852565098911132447113276) (lf 6125039686479826386958) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3522871) (lf 84672461881366) (lf 1335431)) (node (lf 11745468587) (lf 1035930177802911802) (lf 11745468587) (lf 11745468587)) (node (lf 127007486173379) (lf 918829988206706734) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3440993) (lf 6789194540624220913696) (lf 1155085)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 1035926877858742324) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 1022424878693253158) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645284720644) (lf 11678048302) (lf 101166881374256) (lf 10182981059645284720644)) (node (lf 30239992635415) (lf 136353133035596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 927843783457488954) (lf 1728707) (lf 1728707)) (node (lf 138555110105268) (lf 7231790286609372577804) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1335331) (lf 1116987274514333740) (lf 8560280156475442823248) (lf 1335331)) (node (lf 34638576148527) (lf 918828887084285996) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832787611) (lf 1135020364117442638) (lf 14832787611) (lf 14832787611)) (node (lf 140204243271870) (lf 8117360104038119899150) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1351813) (lf 3350935) (lf 6936804516513626652694) (lf 1351813)) (node (lf 26941055082509) (lf 117656670355540) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1035923578652753966) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 1022420479438716948) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301985295) (lf 3359083) (lf 8560226086891635212320) (lf 5301985295)) (node (lf 11879686289) (lf 126455514972206) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 1035940071326974006) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 11812167728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 13825515598) (lf 108863999754296) (lf 1253401)) (node (lf 11511308765289750265880) (lf 917588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1761367) (lf 9298122885732774887482) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 90169349013516) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413499043) (lf 1035923580733145134) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341489) (lf 9371864818334892130348) (lf 12819341489) (lf 12819341489)) (node (lf 1843415) (lf 138546787516500) (lf 1843415) (lf 1843415)) (node (lf 3260685) (lf 8560181040999756775438) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3457357) (lf 108861718052886) (lf 598057)) (node (lf 103915460010125) (lf 1117010364258517078) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 1116991671687888948) (lf 5302214667) (lf 5302214667)) (node (lf 1117020816129196200) (lf 1044959918186889238) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288604689) (lf 3506547) (lf 7969822192339821985828) (lf 3288604689)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 136347495596086) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 972881979761164350) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 15436144742) (lf 120958896275516) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 139653010145376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076770979996205891734) (lf 927853680941187148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 118756651761676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005338443943) (lf 98964972798004) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294659) (lf 9371981911925203976236) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 1035951066443448416) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 7010501419716539875348) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 8117423157731438084116) (lf 155659)) (node (lf 12416524455) (lf 138546787041285) (lf 12416524455) (lf 12416524455)) (node (lf 109964384813188) (lf 1144009971319881774) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859779) (lf 9372063008604333998182) (lf 1859779) (lf 1859779))) (node (node (lf 2885787659) (lf 3490135) (lf 104463939911706) (lf 2885787659)) (node (lf 105015240155303) (lf 139646433361927) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082829) (lf 98962758074420) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022418281489170468) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3408255) (lf 7010609516003201613862) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 126456320278586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322191048) (lf 138546787516470) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121131109) (lf 14496325720) (lf 8121131109) (lf 8121131109))) (node (node (lf 1288047087359016974) (lf 94566925910060) (lf 120959433146436) (lf 1288047087359016974)) (node (lf 12685107381) (lf 7895990184446622285868) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043033) (lf 9298276018015710412876) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104597278908) (lf 8117288046444081840142) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7969714098252183502870) (lf 1597579)) (node (lf 11745452195) (lf 1116994971095728186) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 9371873826633658515502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1022401787338113038) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270128132100) (lf 3375461) (lf 7969822190140798730272) (lf 9887797121270128132100)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132620) (lf 918836583665713206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1022435873809694758) (lf 15906480301) (lf 15906480301))) (node (node (lf 98966046916740) (lf 12080701492) (lf 107763951239216) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 117661569302606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 9150512904345811009594) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 7969669056758351577100) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 95661135872005) (lf 120960775323736) (lf 12013838499)) (node (lf 69823216705583) (lf 1135001672419295276) (lf 69823216705583) (lf 69823216705583)) (node (lf 120960373571738) (lf 1135024762163740756) (lf 120960373571738) (lf 120960373571738)) (node (lf 3514795) (lf 8560117990604973473806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3195205) (lf 7969840199041750106134) (lf 319495)) (node (lf 90673421184014633310388236) (lf 6711574535) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027399367) (lf 9371981913024715604014) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 9932922900) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 927820697673220230) (lf 3285391) (lf 8560280130087163756576) (lf 927820697673220230)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 1144026463994478646) (lf 16040730831) (lf 16040730831)) (node (lf 17114718415) (lf 1022431476971077688) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893719) (lf 1089620) (lf 120958627840056) (lf 5972893719)) (node (lf 16711622837) (lf 123159664394326) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419557713788950) (lf 9298167921729048674362) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 7674638245168773726220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810740302977712260) (lf 1135002771930857477) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819243169) (lf 1135001672419541036) (lf 12819243169) (lf 12819243169)) (node (lf 17114603735) (lf 1008923970986836054) (lf 17114603735) (lf 17114603735)) (node (lf 3244303) (lf 118756785979406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3440975) (lf 8117540252421261557782) (lf 1384583)) (node (lf 8707709976289488486540) (lf 126452763508836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 7600896326860307644468) (lf 13758980235) (lf 13758980235)) (node (lf 1007725) (lf 1022420479841370138) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3408249) (lf 7969840206738331500580) (lf 10805715087)) (node (lf 31339638464533) (lf 13825065014) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412305) (lf 117655261069366) (lf 53331750412305) (lf 53331750412305)) (node (lf 811059) (lf 1022425980218163268) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 1106032) (lf 107764890763326) (lf 14564139161)) (node (lf 105016045559963) (lf 16912449636) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 1035940071327039564) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 7010429358823966933006) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035920284480454790) (lf 1135006071070359604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13356277955) (lf 810743594062610478) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 1035951067114553440) (lf 15101305049) (lf 15101305049)) (node (lf 3277089) (lf 8117306064141126238228) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 108861583835156) (lf 548883)) (node (lf 15637749925) (lf 139646432886791) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 8264979110216524578862) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 1022399588180606988) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476770955) (lf 3227993) (lf 118757591285786) (lf 11476770955)) (node (lf 131404458762415) (lf 95669054717996) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301381) (lf 963869283015376948) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 1022431475628900388) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 3539327) (lf 7969885243834116915238) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 139650460008506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322158224) (lf 1144052852273938486) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566549) (lf 15235514460) (lf 8389566549) (lf 8389566549))) (node (node (lf 1288063580033433614) (lf 918828890909671468) (lf 114362497499206) (lf 1288063580033433614)) (node (lf 139100906021045) (lf 7527082324569524437036) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008925627905540248) (lf 963883577471844430) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 8560027918612425900046) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 6789149499130388987926) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 112159112331340) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 855762001170251790) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 774698310208405636) (lf 3506533) (lf 8117414157129253093408) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 11677384750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523106831) (lf 1008908577555300406) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 855780692867924016) (lf 8523751535) (lf 8523751535))) (node (node (lf 3691175955) (lf 1105974) (lf 120958090969136) (lf 3691175955)) (node (lf 66524279136309) (lf 13825343566) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972254741) (lf 102261292957754) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7305631306099873546252) (lf 8523800631) (lf 8523800631))) (node (node (lf 8338730055520019054755) (lf 837765197262700590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 837764094328520748) (lf 8523341879) (lf 8523341879)) (node (lf 68725987057741) (lf 1144037459110920276) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 8560136005003482988558) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3342661) (lf 7969849206241004863510) (lf 1368199)) (node (lf 103915728511147) (lf 136348368306260) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 9372080992216517935150) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 1022413882503069718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3457393) (lf 8560036937906308562980) (lf 1187857)) (node (lf 3959840803) (lf 113261777895476) (lf 3959840803) (lf 3959840803)) (node (lf 113813078204559) (lf 113257214492726) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913489) (lf 1022421581634715708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825475609) (lf 15033171973) (lf 7969876248729490063420) (lf 3825475609)) (node (lf 1116994424494424216) (lf 136353804124246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384967) (lf 1144016568390025274) (lf 14564384967) (lf 14564384967)) (node (lf 113643491687329514818043960) (lf 101164465455116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 30239724216359) (lf 1144009971924451374) (lf 30239724216359) (lf 30239724216359)) (node (lf 12416589985) (lf 8486466138791496826924) (lf 12416589985) (lf 12416589985)) (node (lf 2089167) (lf 1117010363385938006) (lf 2089167) (lf 2089167)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3244369) (lf 7969714100451206758426) (lf 1384581)) (node (lf 26941189349415) (lf 136347495727111) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663171) (lf 837768494254080052) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 1022408385615937568) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3506553) (lf 7969876235535350530084) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 819254) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62128917192777) (lf 123152013983798) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 1022431477910601798) (lf 2007267) (lf 2007267))) (node (node (lf 12550627467) (lf 16644104312) (lf 7969930293024530235454) (lf 12550627467)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 963882477154910284) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 7305586271203111387150) (lf 1040507) (lf 1040507))) (node (node (lf 2751782949) (lf 102263641554998) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 810743597954924590) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272225) (lf 1144037459111051360) (lf 15101272225) (lf 15101272225)) (node (lf 3309861) (lf 7010591491709087449108) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 127553281785876) (lf 1335429)) (node (lf 1400875) (lf 963872580610506757) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9297996778346138517550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1022408384273760268) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3277149) (lf 6789149504627947126816) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 112161729380396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 1008905280094470196) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 1022413883576811558) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 11543830572) (lf 120957419880486) (lf 1220629)) (node (lf 34638441930791) (lf 123158993305676) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 8265060181606887161914) (lf 5839151171) (lf 5839151171)) (node (lf 7852433461) (lf 6493893502061884063756) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 1008900883457245228) (lf 127556637229126) (lf 1297089471455625232)) (node (lf 16980091053) (lf 8486313016404165951532) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867454455960) (lf 1008919573745631310) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14093884496544902529086) (lf 7674593210272011567118) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3195197) (lf 7010555464011580047382) (lf 303109)) (node (lf 26941055131661) (lf 113258758275150) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 9371909855430677545006) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 1022399588717477908) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891648401540) (lf 3424615) (lf 8117423164328507850784) (lf 918828891648401540)) (node (lf 11879702701) (lf 11677630510) (lf 11879702701) (lf 11879702701)) (node (lf 12322920481182758551566) (lf 1144016568389681206) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 1022435874480783408) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 13690830853) (lf 103366441533496) (lf 963853893275631750)) (node (lf 66524279119897) (lf 14362001492) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 8265105217603160948794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 6936714439023520940044) (lf 17114800375) (lf 17114800375))) (node (node (lf 88253503491431971867082756) (lf 95666572001326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8265060173910305767468) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 138546787418196) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 8117423154432903200782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3260743) (lf 107762206408726) (lf 335889)) (node (lf 130304007577765) (lf 117654455762949) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 963869282075590708) (lf 15638143177) (lf 15638143177)) (node (lf 136355080093896) (lf 972859989528608790) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957263) (lf 3359091) (lf 96768029491236) (lf 5435957263)) (node (lf 12550824099) (lf 12080414772) (lf 12550824099) (lf 12550824099)) (node (lf 16040714383) (lf 123151745450038) (lf 16040714383) (lf 16040714383)) (node (lf 111225344864161882050265136) (lf 1022435875286089788) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805780631) (lf 819205) (lf 108864268189756) (lf 10805780631)) (node (lf 33539064487963) (lf 126458870415456) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415255) (lf 9372080998813587701818) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 107761535320076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88858040197222780681601030) (lf 98964972666932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 104466222547104) (lf 1008900882047959084) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555800657) (lf 1135024762163953750) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 84672327663636) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3391829) (lf 91269800181786) (lf 1646737)) (node (lf 34637904994319) (lf 126452763590758) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 918833285667848244) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 1022425977802244128) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3391869) (lf 114360215797796) (lf 14027202705)) (node (lf 101716973740197) (lf 16912449590) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461164236816) (lf 126450683117622) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 15235334214) (lf 2023635) (lf 2023635))) (node (node (lf 4228128795) (lf 16912539772) (lf 8560262132181328658494) (lf 4228128795)) (node (lf 846779546229620890) (lf 17046683760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769417) (lf 8486511192379956658252) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347548) (lf 82472901722126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3288670245) (lf 123154228576310) (lf 3288670245) (lf 3288670245)) (node (lf 55531042054213) (lf 927837185984872494) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 1144040757645852772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 7010609506107596963860) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 90119) (lf 3440943) (lf 7231979442191768993812) (lf 90119)) (node (lf 7046897705) (lf 8926396470) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115943860034904068) (lf 1035923578652377134) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 1144052852273938532) (lf 843875) (lf 843875))) (node (node (lf 1138699) (lf 3408215) (lf 103364428267546) (lf 1138699)) (node (lf 97318524510375) (lf 138546787516421) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 8265069185507607035956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 15235022880) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3539325) (lf 96768163708966) (lf 1812127763)) (node (lf 134702591025317) (lf 117660227125306) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573265) (lf 1117019159478976566) (lf 123709085573265) (lf 123709085573265)) (node (lf 1108019663920054450) (lf 15235416144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228079639) (lf 783720902088310828) (lf 8117504248913009967172) (lf 4228079639)) (node (lf 68723570860077) (lf 783720896786710572) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509769) (lf 1144026463994675276) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104127525053) (lf 6493974567954688507918) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597575) (lf 3178809) (lf 6789122477532624715798) (lf 1597575)) (node (lf 11611234467) (lf 102262098051077) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 8486421103894734667822) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 1044959917515800588) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 7674638256163890004000) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 11543543852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 9371981916323250487348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 1022425978204897318) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 12080021509) (lf 8560136023695180660784) (lf 810731505810817156)) (node (lf 34638307581975) (lf 138552156323916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 8265069188806141919290) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 2617548835) (lf 1135001673023848492) (lf 120960238452816) (lf 2617548835)) (node (lf 4228341815) (lf 94563637575724) (lf 4228341815) (lf 4228341815)) (node (lf 1728715) (lf 117654455763028) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8560081961807954444302) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3547567) (lf 7969822184643240591382) (lf 1613957)) (node (lf 33538393350157) (lf 123154228576340) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 95665028628526) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 1022425976996937748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 114359947362336) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 11677859886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448519) (lf 112157702848566) (lf 14027448519) (lf 14027448519)) (node (lf 17114718439) (lf 1022420481854636088) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 13825064967) (lf 114361557975096) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 16643981396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 9371909862027747311674) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 8560036924712169029644) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413531813) (lf 95666438012974) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341473) (lf 1008900880974118956) (lf 12819341473) (lf 12819341473)) (node (lf 1843407) (lf 139646433362004) (lf 1843407) (lf 1843407)) (node (lf 3293453) (lf 108861181181966) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 7969930271034297679894) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 1135024762768031830) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1135006070465806388) (lf 13893214411) (lf 13893214411)) (node (lf 136355079848104) (lf 10067140630) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 5436088337) (lf 3539315) (lf 8117396144929766834212) (lf 5436088337)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 138546787287094) (lf 44535523155985) (lf 44535523155985)) (node (lf 974947) (lf 1044959920871243838) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 917509) (lf 127555966140476) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 15435874404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 9150512914241415659596) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 120955675049996) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005338427555) (lf 98962757812231) (lf 127005338427555) (lf 127005338427555)) (node (lf 5033730115) (lf 1144008871808729132) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401323098144) (lf 123152819322976) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522847) (lf 7231862348601457147924) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 104463537258516) (lf 286731)) (node (lf 15637749927) (lf 138547391594550) (lf 15637749927) (lf 15637749927)) (node (lf 112163408068740) (lf 7527109347266800336942) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859747) (lf 9372081023002843512934) (lf 1859747) (lf 1859747))) (node (node (lf 5033271307) (lf 3539287) (lf 107762474844186) (lf 5033271307)) (node (lf 97318524477583) (lf 1135043454465704056) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 98963563380788) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 1022420480512458788) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3441023) (lf 103365233573926) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 12483166266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265082710607389065360) (lf 139646433361974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131093) (lf 15235481688) (lf 8121131093) (lf 8121131093))) (node (node (lf 1288063580436119574) (lf 837764092583575557) (lf 127556503011396) (lf 1288063580436119574)) (node (lf 12685107373) (lf 9371729710346070769708) (lf 12685107373) (lf 12685107373)) (node (lf 136904298930377) (lf 113257214541902) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104060407996) (lf 87970459942926) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1335443) (lf 3309881) (lf 8117288050842128351254) (lf 1335443)) (node (lf 12550791339) (lf 1135009369605242938) (lf 12550791339) (lf 12550791339)) (node (lf 8486466154191170060422) (lf 963865983540953134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1022405085873045518) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 8560118000500578123808) (lf 9887797121270329483268)) (node (lf 62125695688721) (lf 138550008840236) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 927843783054671926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554371571884) (lf 1044959919260631078) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 98966248267908) (lf 442373) (lf 108863462883376) (lf 98966248267908)) (node (lf 93696104730989123407757334) (lf 123159127523406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 9371873833230728282170) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 82472767504396) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476983971) (lf 95666437537838) (lf 127557845188696) (lf 11476983971)) (node (lf 8523341883) (lf 1144008871808253996) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1144031961552699476) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 101164599672846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3227973) (lf 8117414151631694954518) (lf 581639)) (node (lf 90673421238059478307651596) (lf 126452763508820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1135002771931398190) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 15234924564) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 120957017227296) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 12080037940) (lf 3959873587) (lf 3959873587)) (node (lf 14027448463) (lf 963883575726948406) (lf 14027448463) (lf 14027448463)) (node (lf 17114718383) (lf 1022435875017654328) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 688135) (lf 127555697705016) (lf 2214797333)) (node (lf 136901614280873) (lf 14362116182) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511405016791359471638) (lf 9371954898024021098554) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 8560081960708442816524) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 810742502000967812) (lf 1135002772535476270) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685090993) (lf 1144008871808499756) (lf 12685090993) (lf 12685090993)) (node (lf 17114603727) (lf 1008923971792142422) (lf 17114603727) (lf 17114603727)) (node (lf 3178773) (lf 120955809267726) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3457359) (lf 118757322850326) (lf 1646727)) (node (lf 8707709974640019669132) (lf 8926396516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 837768492375031860) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 1022431474957811738) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3424633) (lf 103365099356196) (lf 11879456911)) (node (lf 33538661720085) (lf 688182) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434513) (lf 1117010363385823286) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 1022431477776384068) (lf 679987) (lf 679987))) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969885257028256448574) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 17046683748) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106603545) (lf 112157702914124) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531562716496056) (lf 8559955861018387841038) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1035923583082487942) (lf 1144013269854748677) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13624713411) (lf 6862999539014284247086) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 9298194964217533874272) (lf 15101305041) (lf 15101305041)) (node (lf 3178789) (lf 90169885884436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 114359142055956) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 918836587491065914) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 837765194913890350) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598382910851810972958756) (lf 1022401787203895308) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13624254603) (lf 3277145) (lf 120956614574106) (lf 13624254603)) (node (lf 131403519221903) (lf 98967589650476) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 963869283820683316) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 1022435873675477028) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 9060139013) (lf 108862791794726) (lf 12013756563)) (node (lf 34638441930803) (lf 113263388508236) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229187940496) (lf 7600977394952135344186) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566517) (lf 15571116136) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 918828887084204039) (lf 8560262136579375169606) (lf 1318945)) (node (lf 139100906021037) (lf 810742496564248620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117015867454570648) (lf 9298122896727891165262) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529086) (lf 90169483231246) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3473723) (lf 6936723451720333836310) (lf 1089541)) (node (lf 6862972516324592599178) (lf 1035940073407561804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528773) (lf 963865984480493614) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 936826794463068174) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918813498284261508) (lf 3539301) (lf 103364830920736) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 102266258800686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 43435743043599) (lf 102261292744758) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1022424879364341808) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838921751) (lf 12482723845) (lf 127555160834096) (lf 5838921751)) (node (lf 66524279136297) (lf 136353267253326) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995510293) (lf 102262098264122) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 7674566187574735667212) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 918829990421299246) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7896044227642150830124) (lf 8523341871) (lf 8523341871)) (node (lf 68725718556749) (lf 126450683117652) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227913) (lf 103363622961166) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3162439) (lf 8117423158830949711894) (lf 1630343)) (node (lf 97318390292621) (lf 136347495596039) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 837768490630168628) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 1022418280549646358) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 3482023) (lf 91270471270436) (lf 1140973581)) (node (lf 12550840499) (lf 12080283700) (lf 12550840499) (lf 12550840499)) (node (lf 13893197967) (lf 1117005965339246646) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 1022424880169648188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 15033475168) (lf 8117450201319434911804) (lf 5972959257)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 1135009369001164858) (lf 16577667287) (lf 16577667287)) (node (lf 13872496542763149099064) (lf 103363488743436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 56628003282983) (lf 98964972421172) (lf 56628003282983) (lf 56628003282983)) (node (lf 855787295642878112) (lf 963864885774172204) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114521807) (lf 1135024762163855446) (lf 17114521807) (lf 17114521807)) (node (lf 3293461) (lf 7010438369321756573716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3260753) (lf 8117288053041151606810) (lf 1646725)) (node (lf 26941189349391) (lf 138547391594596) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663115) (lf 9297996781644673400884) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 1022413883174158368) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3187075) (lf 8117450188125295378468) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 15435874358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62128917192721) (lf 1035951066443415606) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 1022435875957178438) (lf 2007251) (lf 2007251))) (node (node (lf 102264984453258) (lf 16912449541) (lf 8117504245614475083838) (lf 102264984453258)) (node (lf 855787295844221098) (lf 139653412798566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287332377) (lf 8486466156383682871372) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 7674521152677973508110) (lf 1007675) (lf 1007675))) (node (node (lf 3288670247) (lf 113258623778870) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 9371756733043346669614) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 9372063005305799114848) (lf 15101206689) (lf 15101206689)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 6493947550754970746902) (lf 1597573)) (node (lf 3154485291) (lf 963872583764852794) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9371783754641110941742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 1022420478901846028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3318163) (lf 7305658338692754096160) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 113261241024556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 9371954894725486215220) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 1022418281623388198) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 11677319173) (lf 127554489745446) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 13691027532) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761491) (lf 918836585276473402) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 6936615359831718608908) (lf 16980582645) (lf 16980582645))) (node (node (lf 15100813465) (lf 94564711235589) (lf 8117540284307098763344) (lf 15100813465)) (node (lf 139100905971885) (lf 810742498443296812) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810643) (lf 9298167932724164952142) (lf 1810643) (lf 1810643)) (node (lf 17114783983) (lf 8560036925811680657422) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 565253) (lf 3244349) (lf 7969786155846221561878) (lf 565253)) (node (lf 24741897609229) (lf 1117005966212005966) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 1008901981559586862) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1022407285298987028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3457383) (lf 104464342564896) (lf 1171471)) (node (lf 11879702697) (lf 117659421818926) (lf 11879702697) (lf 11879702697)) (node (lf 12322920481182758518798) (lf 927853678659469366) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449927727) (lf 1044959919931719728) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 8117423177522647384120) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 15033172052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974708232082422267924) (lf 963872581550260282) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 7305649320498383061004) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274378863047984037892) (lf 963865986695086126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 8486421102795223040044) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353229) (lf 126451354222676) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 8560145012202737745934) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3342663) (lf 7969885235038023893014) (lf 598033)) (node (lf 103915728511117) (lf 117654455762951) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1008905279020384308) (lf 1663051) (lf 1663051)) (node (lf 136355080093864) (lf 1022435872735952918) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 2214731789) (lf 3391859) (lf 6936804524210208047140) (lf 2214731789)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 8781587041621250719886) (lf 6711574582) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 1044959920737026108) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 1089636) (lf 114361826410556) (lf 12416393367)) (node (lf 33539064422427) (lf 15033303136) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430134423) (lf 927853679062138956) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238745) (lf 8117459182130410602508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811084653856798556166) (lf 963869282075574277) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104465954111648) (lf 9371954890327439704108) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800609) (lf 1144031961552912470) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 6789122476433113088020) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3424597) (lf 7010555466210603302938) (lf 1384601)) (node (lf 34637770711055) (lf 1117019160351539302) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 8265060178308352278580) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1022431475360464928) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 118758262374436) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 17046683702) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 7517012022) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 1022435876628267088) (lf 2023603) (lf 2023603))) (node (node (lf 2214780943) (lf 17046683653) (lf 118760007204926) (lf 2214780943)) (node (lf 855786745484361882) (lf 138555109113976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103971162662587912732344344) (lf 1008918474234003532) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 7969687072256372719630) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825541157) (lf 123154362794038) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 95663149203502) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 138546787516516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 7231970434992514236436) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 7674701299961603538964) (lf 155655)) (node (lf 11342766245) (lf 9060614198) (lf 11342766245) (lf 11342766245)) (node (lf 112713432342723) (lf 1116988373153005614) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 1144040757645934694) (lf 811075) (lf 811075))) (node (node (lf 1006739467) (lf 3424599) (lf 7969849208440028119066) (lf 1006739467)) (node (lf 105015240155307) (lf 138547391594608) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114897932) (lf 927840486801653812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 10738425888) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3359103) (lf 6936804525309719674918) (lf 10134659219)) (node (lf 134702591025301) (lf 123157785346106) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 1135033558256894006) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 1022438076188426328) (lf 2007157) (lf 2007157))) (node (node (lf 4228079631) (lf 810742494416699397) (lf 114362363281476) (lf 4228079631)) (node (lf 68723570810925) (lf 6862972516317008347180) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904298930391) (lf 1135019264605814860) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104597410012) (lf 7674566188674247294990) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1204363) (lf 3211577) (lf 7305631311597431685142) (lf 1204363)) (node (lf 12550774955) (lf 102263507779642) (lf 12550774955) (lf 12550774955)) (node (lf 127008023109831) (lf 927837187461464110) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 15234859020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 8560081971703559094304) (lf 9887797105876965343236)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 1144013269855240244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 936839988602601510) (lf 16980484301) (lf 16980484301))) (node (node (lf 83572884127876) (lf 12080685108) (lf 103365904662576) (lf 83572884127876)) (node (lf 65424633159703) (lf 139651667968076) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 927843784531230778) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 81373255860236) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422855203) (lf 810743593928343557) (lf 127557308317776) (lf 3422855203)) (node (lf 69823216705591) (lf 963864884029079596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 1035945568885194836) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 96766553096206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3490115) (lf 101165136543766) (lf 122887)) (node (lf 33538124849165) (lf 6711574533) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 1144009971320258606) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1022431474555158548) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198713999) (lf 3457387) (lf 8560262115688654241824) (lf 113811198713999)) (node (lf 1466419) (lf 136351119769646) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 1117004865827602486) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 1022421581366280248) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 13825531982) (lf 118759604551736) (lf 2214797335)) (node (lf 12416622761) (lf 16912449620) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 1008908577824047162) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371723990) (lf 91268860657676) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6641602578041397330052) (lf 1116988374025961518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819308721) (lf 94564711563308) (lf 12819308721) (lf 12819308721)) (node (lf 2089185) (lf 1135043453861691476) (lf 2089185) (lf 2089185)) (node (lf 3326221) (lf 8117504219226196017166) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3359055) (lf 8117504223624242528278) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1144031961552699399) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1144013269854765108) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 15234940950) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3252619) (lf 101166076067876) (lf 5436219409)) (node (lf 33538930286629) (lf 12482723894) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 139646433132598) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 12751495230) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 1089648) (lf 7969876249829001691198) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 917604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 9371873843126332932172) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933496) (lf 127552744914956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 783718705347707014) (lf 1035926879268028468) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5570601027) (lf 9372062976718496792620) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401323032608) (lf 1135030259721994336) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211553) (lf 7674584206371291693076) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 7674728321559367811092) (lf 548875)) (node (lf 11879653541) (lf 139646432886789) (lf 11879653541) (lf 11879653541)) (node (lf 112163609419908) (lf 837765193840148526) (lf 112163609419908) (lf 112163609419908)) (node (lf 57731139018789) (lf 1144052852273938544) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9597722763) (lf 3178841) (lf 108861986488346) (lf 9597722763)) (node (lf 131403519221927) (lf 1144050653720461432) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 1116991671688134708) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986468854513834) (lf 1022424878559035428) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10403111059) (lf 3473791) (lf 104464745218086) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 136351925076026) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 941365585509941392) (lf 1135043453861691446) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131061) (lf 1044959922884509788) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288063580436119566) (lf 837764097616855084) (lf 7969930297422576746566) (lf 1288063580436119566)) (node (lf 16980091067) (lf 810742494550982700) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930329) (lf 1135020364117213262) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139544861982818492) (lf 6936714440123032567822) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1597587) (lf 3359035) (lf 87970996813846) (lf 1597587)) (node (lf 11745452171) (lf 1144016568860000314) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489772093574) (lf 1135002771931168814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 1022413881966198798) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835723) (lf 3424613) (lf 101165807632416) (lf 112711552835723)) (node (lf 62125695672361) (lf 139649520484396) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898083468) (lf 102260219002934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 15235072038) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1089590) (lf 114361021104176) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 13825245262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076869) (lf 963872580610719802) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 84671790792716) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013854883) (lf 95661135872007) (lf 127558113624156) (lf 12013854883)) (node (lf 4228309039) (lf 7527109346167288709164) (lf 4228309039) (lf 4228309039)) (node (lf 53332555767885) (lf 123152819290196) (lf 53332555767885) (lf 53332555767885)) (node (lf 3383707) (lf 7969840194643703595022) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3260741) (lf 103364159832086) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 126452897726548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1144009971320356910) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 1022401787874983958) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837190414786694) (lf 3408241) (lf 127554087092256) (lf 927837190414786694)) (node (lf 3691405347) (lf 102266661453876) (lf 3691405347) (lf 3691405347)) (node (lf 131405666967695) (lf 1008919572671742006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 1044959920468590648) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 1106004) (lf 7969849227131725791292) (lf 3825410069)) (node (lf 16711622825) (lf 126458199326806) (lf 16711622825) (lf 16711622825)) (node (lf 12618104419007622332438) (lf 102262098395194) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 96766418878476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810742502202318980) (lf 1135002772669693998) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12685090977) (lf 8265105209906579554348) (lf 12685090977) (lf 12685090977)) (node (lf 1761487) (lf 9298167937122211463254) (lf 1761487) (lf 1761487)) (node (lf 3195157) (lf 127552879132686) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3490127) (lf 120956346138646) (lf 1187973)) (node (lf 8707709976289488437388) (lf 9060614244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695947) (lf 7896044232040197341236) (lf 1695947) (lf 1695947)) (node (lf 892971) (lf 15234973722) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3449251) (lf 104464611000356) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 14362001462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 1135024762163740726) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 1044959921273897028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 16644087928) (lf 8117459209618201296958) (lf 1269787)) (node (lf 103916399583387) (lf 15435956326) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 1144026463994544204) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 81373390077966) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1035923583015338118) (lf 1144013269854748679) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161584323) (lf 7527082325669036064814) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 9371981940512506298464) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 91269397528596) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 118757188632596) (lf 1138821)) (node (lf 15637815465) (lf 927843786745823290) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 837765195719196718) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678058756990325784612) (lf 1022405085738827788) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403045515) (lf 3342681) (lf 127553684439066) (lf 10403045515)) (node (lf 105015105904783) (lf 11543167020) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 1044959919126413348) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 8925921287) (lf 114360350015526) (lf 14161240211)) (node (lf 31339772796967) (lf 13690896460) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 918836584202731578) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 5903597691702104670220) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830169) (lf 94566926155820) (lf 118760544075846) (lf 6509830169)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 1117012018962432152) (lf 9371909873022863589454) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884832141374) (lf 7010510423617259749390) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 106501) (lf 3506491) (lf 7305658333195195957270) (lf 106501)) (node (lf 1417261) (lf 112159112429644) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 963865985285799982) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022431474152505358) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 7674701306558673305632) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 112161863598126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758551622) (lf 1116994970222805046) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 1022425978875985968) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 12483338298) (lf 7010609525898806263864) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 138552290541646) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327672045589) (lf 1135009369000935482) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 87970325725196) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894308389) (lf 927837189676056622) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 837764096207568940) (lf 12819325103) (lf 12819325103)) (node (lf 1567305453124878412) (lf 7517012052) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3260681) (lf 7674701296663068655630) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335879) (lf 3211591) (lf 8560145016600784257046) (lf 335879)) (node (lf 103915728511141) (lf 138546787287045) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 927840484519755828) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 1022420479572934678) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731791) (lf 3506545) (lf 6789194542823244169252) (lf 2214731791)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 1135020364117164086) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 1022425979681292348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 15033171975) (lf 8560172059089269456956) (lf 5973155865)) (node (lf 34638710399019) (lf 139652339056726) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564384919) (lf 1144016568390123578) (lf 14564384919) (lf 14564384919)) (node (lf 136905775456473) (lf 104463000387596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 56628540153895) (lf 837768495663366196) (lf 56628540153895) (lf 56628540153895)) (node (lf 104466222612656) (lf 9150548925446248644652) (lf 104466222612656) (lf 104466222612656)) (node (lf 139653010866382) (lf 1144031961552814166) (lf 139653010866382) (lf 139653010866382)) (node (lf 3326229) (lf 7969669061156398088212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253521) (lf 3342673) (lf 87971265249306) (lf 1253521)) (node (lf 34637904994343) (lf 139646903238756) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 9371783757939645825076) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 1022418281220735008) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3219847) (lf 107763145932836) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 917558) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553310987325458780586000) (lf 1135030259721961526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 1022438074980466758) (lf 2007219) (lf 2007219))) (node (node (lf 2214813719) (lf 16912523388) (lf 114361960628286) (lf 2214813719)) (node (lf 855787295844221082) (lf 16643981424) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426865737) (lf 9371909871923351961676) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 7969669057857863204878) (lf 2072701) (lf 2072701))) (node (node (lf 3825541159) (lf 8926167094) (lf 3825541159) (lf 3825541159)) (node (lf 46734412128323) (lf 837765192095285294) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961617) (lf 9372081019704308629600) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 7969822183543728963604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8117261029244364079126) (lf 1138823)) (node (lf 3959791659) (lf 1008908577555300357) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 918829987132964910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1022421578413490188) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3375457) (lf 8560036935707285307424) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 11543412780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 98963563511860) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693613) (lf 1022420480646676518) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 11678031918) (lf 6936804530807277813808) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 918836586081779770) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 78074720927756) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813457) (lf 94566926286892) (lf 8560262142076933308496) (lf 15100813457)) (node (lf 1135011022429913260) (lf 9371756731943835041836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810635) (lf 9371954909019137376334) (lf 1810635) (lf 1810635)) (node (lf 17114783935) (lf 91268994875406) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1155205) (lf 3277117) (lf 8117360108436166410262) (lf 1155205)) (node (lf 33538124898317) (lf 1135020364721520718) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973286981) (lf 9298167915131978907694) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022413882368851988) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5301739535) (lf 3539303) (lf 107762877497376) (lf 5301739535)) (node (lf 11879702673) (lf 123156980039726) (lf 11879702673) (lf 11879702673)) (node (lf 12322920480632667160590) (lf 1008918473160097846) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 11811971120) (lf 8523735119) (lf 8523735119))) (node (node (lf 117657945956486) (lf 13691314252) (lf 104465953177656) (lf 117657945956486)) (node (lf 11511308765289750364184) (lf 819284) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 102762974726246480931749908) (lf 963872582355566650) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 7674584201973245181964) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414894044227608580) (lf 1008901982968873006) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 918828889500385324) (lf 139650796044462) (lf 139650796044462)) (node (lf 139103322218701) (lf 1117019159478976596) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 104463134605326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3375437) (lf 8117459187627968741398) (lf 335897)) (node (lf 130304812916909) (lf 1035945570965700694) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 98962757828660) (lf 5302231115) (lf 5302231115)) (node (lf 128108541313192) (lf 972859991139221526) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288473613) (lf 3424627) (lf 7010591500505180471332) (lf 3288473613)) (node (lf 837768498751226002) (lf 12080513076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1712209) (lf 126450682986550) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 15235252284) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877015) (lf 1106020) (lf 8117540273311982485564) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 136354475212896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430036119) (lf 8265069198701746569292) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 108861046964236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811120682653817520134) (lf 963869285229969460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103366442483872) (lf 94565517000748) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555735073) (lf 9298276023513268551766) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293463) (lf 7969714097152671875092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646745) (lf 3473749) (lf 96767358402586) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1117019160485757030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 918833286741590068) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1022435873407041568) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3441021) (lf 8560280132286187012132) (lf 1204243)) (node (lf 103916265447589) (lf 112162668904506) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573325) (lf 136347495727158) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 1022438075651555408) (lf 1859795) (lf 1859795))) (node (node (lf 4228128791) (lf 17046741118) (lf 120959030493246) (lf 4228128791)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 103972048106303450790821912) (lf 9371954907919625748556) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675216444) (lf 8117261024846317568014) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7046766629) (lf 6711328773) (lf 7046766629) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 963865983540707374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 139646433362020) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522861) (lf 7969840197942238478356) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p38674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9617788b19162235440b47fb915e23bc3fd5323900e20d28ffd1ff0ddd20064848800a64306e4746531f83e63ab2983d30700c922ee39f85870ec921ae45d88ef10d54c768b5860f21dd4c6e1a5830ea633235445847b591ce1ed40324a7994f2019298bc8af11de23fa98ac15d01054bfe97f8580a5ef4be497b87688fb323d43ec53138b1e020a97bc16725ed237647e88dd0ddd4c46984811f261f22443e7c8f70f9d4c3640682b8a6172e7c1c18bb8a61310fc2c153078f7e1eca449c89311ce4c163f4819a903f23bc40f53038e32237e47788df0ddd4c0647388928f9323d43e452ff9126239c3f452fd917a20d297dc8710f7f23dc3df52f982d24bde07b8082a5eb0e141c18988a5e7115c3b247b780ca1edc44a4a7994f21ed2978c89314f3239c43947ef91ce1fba53bca7714f2020a977c3cd0ecd4bb60778082a5d705ac04152e9843e0e141b152e7a58a16ac34785250a4608a41128032a5cb0b7416d846aa5331b3494c52e38e821b143d152e18eea0e9c45352c38e724b0a95cd2b90f45221e4778886a5bf183c87d52dd8d6a138c33c88c5096d4b6e454886ea5b303ec0414839908a20e296bc2bb05394b5641088bd91aa22f2933c775074e499a969c775059a0e941af44878c0622ac42f8619048e121a483c907105e1e563b987950dd20d7a968d1f311f14b3e947868ea59b0e3c8f152cb91fa2282433c90910cd49b6302926ca5931cbc35c8792a58f03b406552c58d121bfc2d552c3826a0cba960c4170c3d4afe22a8082a527030c0ec8282a36b46c41bd91b505b64a4a8f1c78b0f1a1bdc8f152bd8f6e01928d8c68d046208cc8d852bb8fd220a64738828918b231447e8868905b227441652b98dfa0dd295bc6b30f25231e4638678a56b04d40618190991f1c4c64747a78f4e23ea3d7c7af11f21df2959c22d076e0de2958c22d0d1d11c623888868f331dcc3cc52af846605cc1bd52ad80f64aae03f81a0a5531afc3cc48a78e661e5a3d5c7ab114d4946032925106894a9e0878140a54b1acc90345958ace152a2c8c59100fe1652951c6c10ee61ccc1d8879488e323bc486446d88e211b401952a18ee61dec405929f8ee61cbc35c87948c471814311529d8c121b1c21387450c6d4a6e232927ea5330ef43d152978c1218340f448c38f5e230c33c52958cf223e448488c2a5270b7423a8473006511ae235846700654a46939890ca51f182c3068032a51b1cc43c9528b9202218e46a8862a51316fc353878ca50f1b64942c8fb11fa233a941d1b911994a0634c926f0db2200448488cca4ff1aac91f527d8d6649ee3b98794a4f306bc0f75277845a0a82418c2a90db9202e92d89068f53181441888350f4e1ea440188b9118e0a0c31184b50cf11eb63d6880aa4eb2014939c8ef117549c6110827ea4df0874154827ea37b46f433c526d882e188a935c8bd11aa2222934c79b24b209fa933c2cd06bd499633786770dba09d425d526384420b341b3526182be04e292fc5190a911e4e3b98792a4bb241c484885ea4b7242447c480791aa201a92cc80711aa243a09dc0d1019e009c03b813aa4af079c36481eaa4ab014c0f386c92435494e1a1806524a320ac3dbc8cb0f6d493e1f5842a851f014c313828f03d10c4e02182070352072a184c3090dee0c4a926c05304120a2c0f340b3807e0974059524b821a042c382524985aa0dd2923c0410e3e04b2922c44b098e143a853c5510aaa1c12851d2452146081485352458402080c856522f8c52113c917524383520722268c4d107e210a2920c4490896129291fc2270d1d48f636384650d1d000600780010a6a0ffa917c053245d04960848124a477080419e523982ea0dcc91bc5a90d1d48d60848163024948ce90e80b52463088c35584690d1d48be0f58031085948b622584c50a2548ae02a844f010548a686786d52189489e1e390a8a44b098c90e522382120c0c0925221a43a02d490fc6ab04cd487601f80b2a42f014c90b521b840e014c0d481eaa4330a2c90a521783d6006c041521580a608240f6485591ea2152909c73b241948462838082a41f0d9c0c987e1906223f43f0520d8d9a0eec3d1520b8752030c0c75209869e0d4404152078ee61ccc1d9879aa40b11640415203a4021e0c47c87af105e236c1af86750ddd4806334866f0dde0d7c8ffc8df11de20ca8fec107025547ee03b8592a3f3219433c87ab119147de28c85670a9147d6239842aa3e7242441751f18ee60b34399836723961e52288d1d10bc5142e285807b0a2147be35491e0a3db0de41bb86810dee1e228f5c4e10bcd47a6113838d06f1479e0ca833107a947963b983ab0d8208843cc91cb06c5470e30187190d3e470a8f1c68106e947861cd8788a3bf0b5418851dd8ace178a8edc4690b55476635384690f1e475e37a85aaa3ab0d2c18651d388a61d928e8d1b9113d473e09a818ca39b1c5435183870ef9471e3b991cca37f1dcc8e387af11f246fc41887a7121647363cb87990dc2199c3be51bf86c21b8c8df51cb9216472647e8830a38f1dcc417890706c21ba43cb51c585960d7a8e1c1b90c31470627085e2a37f0d8c337877ca37b23f446251bb87d6112420551b99212241a8dbc7ab122146d62d5870306f546ce2d78538a36316ac29185250065197622f8417096d196e32d80810cb9) (ReplayFast.packedGroup 6 0x1da29cec7a711d54e6e087939982ba04e29cbc19f24114e5610c865ea7271c2c31e874ea7230a84151822b03d5204640887b8a71f058c094538d845a0dd29c5c2df005205d29c4c1b910254e1e04b80d0a70b433c864874b215d0ade3dc8811056d4e0e31e92638d3a498a9c0d0590a8e45f28d9c3fd0ace146438b91b2a6ff04dc9bec7d90f614dee03e858b26f3197c3b653778b761e1a9bac6a70f0d4dce04b92c6a6e3025c065536f857e0af4041536d8aca1db29b5c61126d314e444088b2a6cf16cc9b2c6a10ef54d8e35385bd0f0d4d863a1920c8cbb138432e535f81de033a9aec6a70f114d6e07c81a0a6ab1eac2f151dd8b6247729a1d1c911b54ba67c6817f1ef54b7610781cea5831c743b35281842e197a937c2c30582020a934c10f0271499638685730e990ae63dc88110571498e1fe8610a4b315bc3a6523384420d9a913c2170cc5488e07680cea443446430e9196a41f0fac21652038ad61d32409c71910251ea636187a8890f1a7c243520188be4b728f8c6c324c947163b9926892131dd490748fd8ee2480a47bc04f26a923d6154928091df00fc91948ed807e4882335c66b2401239e1d7925891cb1cd496048e3874e47c232ec6bb0cb923863b9934291b71dd48e248d58eea4ba2469c6b724dd04ee028813a91970e8c93148a78ee6229a45bc163244522b61e4922686c71dd41b146118c06184208ec0390239187e302861e837b00ec0de41bb807606ea200c03d08010ffe01e83fe880700f420140a9806e02a2055c0370155029601b80a4814f00dc05340ad806e02b209bc049026d048601c8120818b011c06241dd809607720efc04b03bd076e02581da824700e40914405807a10120dfc03b037d078602581e0823f00e408f441b809a106a20ec04d083910660268418883f013420f47978ee61e5a310c6050c411fe647e87f890c323f4430487b91fa21ea454c8fd11591eee48487ba9107242445b48759212220a427c8cb109d1fc646587f08f87232c3e1485b919621d242cc8cb10b52136473884c8fb7239c3ed47d191ce1f42422c8e710b1208e42288229037211440d47ff908a1ffa3f2c8450fc90fa645483e8911722a4445488191522202432c8a910c91f8e45487e2918f235446348c191aa234a457c8ef11d92056477881490fb23bc43e485391de22ba421c84310a5225e421889690ef210c43b485d9086217244ec89d1181210644e88409023227440847f7913a1fda3f9c89d0fe5212e47b884a907723dc41d401591ea00523fac8f50fe91bbe47286ee9193238c377484791c21bba3ddc8db0ddd19e6464867887d3211c1f440658f7601923dcc7b900c91ece3d980648f631ec403252a98ee64aa21afc77506bd0d9e3ba836686c31dd41b043658eea0d923bdc7710ef51e0e3b887828f031dc43c046138c06184a30bc6030c2d185630186148c33180c30c51f580aa47d29a4c04f26914cf6305933ca4c30144930531b8e3e4c6a963c04f258d49e60299278851f08241475255840e495292bc05324ad02ce07980b2a49f015492752a780a24a9a946c6bf2519134602a84d0a487081c9215235808248d2917c20d245d0496020812483cf014c0f341e980a607a20f5c05303d507be02981ee885b0154216443180aa10c2215c055085510a602a8428885f015421741ed80a607b20e4c043039147662de91d8817300fc05c40b5807e02d20d9c60d03650fce30583f28257010409541278082049a066c04f0199034602780d08c6f182431b51fd808247f209ec051027905060288140827f014409f40cf809e033a064c04f0191032e02780ca816f00fc05b40bb807e02ea094c041025104e60288138825b010409646358c1218d2319c6090c6518c630486308c5f182431741c78086071a0e7c043039d072e02181ca839b010c0e64409808a1022206c0450819102e022840a881f011420751cd8ee247329a6c04f26994ce60219338a52f014c94b51bb808a46ea462c8c50cf14d6612282411e854d0e1da9342a6af15bc7e547a588de1a3a00ac7a500294d56064809901361a3a9a9d07b214205e47cf5351a23a1b5488b534f9f9e05e484b51b78ade41b2050c70502320282290c68b046608c4382851f8a3e14840195183a16a45742f0916081431a2c050486f82a200f48c140a18d120284947479b8ee61afc25d879b236e21ba9a6c0ef09864d228fac4c123e94d2e37986f90ec94d2604d80caa68f013c029829ea4b31b04061920724b20a0a9a2c69f037209229a1c6bd0e5e1e6a9a0c45f09c212ea888cfbf04f2443a3b7d11123191db63b686f10edd4cfe98985fea67b113422983f2a6271634989533b82be05743b4533980d6008c0e553378b1a16842ff5075a0ea40b40c18f8aa66b0d2c18447af8ee21eba417c8f9121220bc9695333a37222aa998c98b130a0e8c4c7532f8c0a1af439b9330a5970eac99748fba59623ea998c1d90c414cbe36089078ee2241a93ad27504fd204e30188ab1026184c177863906621d9a996c7110d361df63b8877c902f205c3fec8d50ff94cae194881f11fd1dfe3b8877ea38b08848e2425384a61a3a988c2a704fd496e0dc90da920f1df492d890690db235443647af8f5e20ba8c1c53326214446888861d23054c6e020804326354ca616f8704a64f1dd411083a306bd)) (q (ReplayFast.packedGroup 6 0x21c06254cf811e03a40654795a37247cc3ca54cd8eea1b944638835121e1e52372c6e50dd6532e93d94c9a3960d7aa63c20f03954a1e943877aa98b1c4c2d8877ea57f011495f54c3915e1d3aa60c70b0e4e1d3c47888e9263246e430894bf8cce49eaa5ec7bb11d11ba6374835ea9773bd4755861d1e1152e635187130ef9523e1108280a41f1124907548d915e2432a2ac1a50375514612c81c8a417102c25247e18752088490587e106c550ee1d9873328c530a61d98af685731684a1d82b90b7616f461452b582ca04b2614c393071e2bdc9598b7b16ba30a42e792b4a74f05a42c9807b03414ad6399877316a22d0c5628adf16ce1464a4394830592180c9d34c299852243c4368b3316424d04562479b8dee0dea15cc5a128760ae42ec85eb0bde16e42e285c30f35364e405878092d312cc2a7479b96f62de43b985ad0f360dfc1c5838d28aa50e43c188f9237225a41db822d06fa2bdc16387332892481c6c98d8d0ce214643dd4969a37252323cdd2b315ee4ad4614890d110e207c39983b312ca25a45998b51158a2c845a181350186117c28c854f0a961e6ca22843902aa03945bb819b28a21fa456f87b50592074c96152b595ee30a448887e307662ccc5a892b51589518616e837a85730ae4a5c8b5d15ee1ccca42890d110e2d4409a859516850ae6a5c82b90b5a0e2c1bf8b7928aa1dfc275c8f92372523a15cc5cf297216849598af709d62d74614890b0f4e243c43688070e660ecc2d68199032e2de44b2896916662b140618b430e261dec337866d0d46508447394610f3607d421b82b889d72d74a5c85a115ee173c9598c2912221eac3f1890f100e1ccc1d985ad16f225944b48b33158a030c2f285e70322110c275813116861c4ca31866f0d46239ca1081d3057152e6a1d8b7aa96f03c405d54b582b604faa59c0eb019d52c607480baa95f1b0493d543ba57250ea1c9c72107260b543c4868106f550ee2e885d30b4216b457b8b79077247a497194a715520e2c56f943511fe221ca1d54998ace52642ca54ad8e121dfaa55c519288952a639c81350a9550ee5a18b510a3250eaa53c37706f21bf434387a2a94b1a74a3654a38f861f4aa50c22d06f9527695e949c97b7326c6f281b917b5527e3938796a8070ef4a01549d912a15faa4dc10f027952662f28875113d525e34d9462a92b0b241955493843a5082694cd2909c2347aa48c72728c5521e38d9486a91f521457b51c58d824712a43d487191952366148af6a8c32ccc56286bf28c1522e0da8612884f1b1c3a284270c5d52260dc87190c25521e38b8c9ea90b0ecc4535483876a1e5aa3fc3b528fd52061c188daa8ff1b043cc547d871a4fd295cc3b9071e501495c8788a8f71ca446f54798e420e643c4547787062b7aa3ac22304d551ce11182a0a8e3088c347546f83720bbaa1cc6a128712f7e34d86a317bd51b61fe86188a430b542909248a8d70cc419654698d8a18daa33c36d0e0951960ec92c2a8c71dec4058796a8c3030c25f544d8b0e5132a2fc7450e0950d638a86a3286921ee43d8884a8bb023c019545b8d461deaa2cc73d0c6d515e35c9433121a481aa2ac7150e263232624c6c11891514e39e943ea8530edca145451a87e0d2c1c5873d0eda0f645b78639076e1ae45629437240d513e1db82bb07b5513639f943ea8971d1431b4c29a40e51243608c28a8931afc90354478e7650faa22c135288715ac2a5540f859a503aa20c56b0a7150eea1d8b51166650f45b7543f8e3e0d2c3b453e38d0e4f8aa1ec135082e153aa1dc7370e723762a1cc6a3177d50de948932ea5ab1cdc0ec932f25aa0ca2a1ac3870f0550ce302873711bd50c61d28d56a85f0c6446f423384660de2a16c6390c6150ae24f868ea85308b49f15427826a414aa12c21f070a4b4aa11c8af0ea1508606186c30501507e41e87d1023950760a092a702220dda6e0c7090e263702a0dc7bb11f1506616692c2a82f020403e859aa82b0764887534181861b0c9a05413a6ea152aa08c1350e72165628c8594a81f0b2463951d58e3e4752a06c2cd06c1502e0af813ea813082c0f6540780f201f40d052b98cf61a0495c54058de21bdc3d1868706e9500e366822d25714b3e0b9817106e64b3aa00c0770a294ffe16a830ca7fb056c09c53fb8f9e1eca9fcc3b927d54fde367868ea7eb089c1ba53f385aa1c129f8c90b0f4e1dea9f7c69b0e221dea9f6c09901a14fae11393e2a7d3024c90e53e78386099a9f2c16701054f8e1c59248a7c30fbc20453df876e4e329eec34b0ecd11c6238854a9143228444f87a723724f6e3bd86670f254f66208854890ff0ff434e87170a3214e443f8879263221d4308854927af18e49eac4110c5d4f4e2ce8704a7a3450c2a39046a79f030c7df53cd90161df29e5c6c90c5d4f261f58428a78f16cc9b384e126ab4d5448153c58efa4b441b053c38d3a159c38b85190b5e0ff429c848310c621fa9bac88b119116fe2df9374a7831b143a0844d08b618ba9dfc58d0cae1d929dec17720b14eee1dd92e2a77308340f353b7835e079a9dac71326cd4ece1ff884300c94ec6226844f0ec94ebe472874d275b220c47453aba19243042a3902ea753159c2d887130a3215243bd87a711094e9e46e890aa74b14bc3c153a386620c2a9d0c09701914e7e38e92c108b6) (q (ReplayFast.packedGroup 6 0x508c48651d387fa474aad8c73324f556ae2d88abaab4f4f343c948e58c0a2392490c7032b4d197632e870312422b2c48f89230772569e2ce85a723620df29eac77b273a1d329d4c2c90e721eea32ec65d2b562acc39c8abc8cbb56acad895b30cba1a5434b8ac92b6a2ada32ed5ab2b624ea4ad98abf12422b2c2e98ab909d21ad455e95bb0dae18e432e95b912061eac55d91dd2b6d19764908acb0e762afc55c84e90d6a561455b845f2b4e2b249b3890110da197425b93d51585569e49095a6ab771cecac288cf119a1e9c43395b9156e117c32e9367096e2b0c56484110c121c7431793b70e0956e655d95492b6f2b24adac71d26c556ce55f89211596174c55c8abd2b0a2b1c2b793af1586248456583b925c54ea64908acb2b5656c42e98abf15721b1495c8ac90d2a2af4561841727522aea9d7c6b50c0a190c9d755b19242171c56555af82ba04faad6c88311f156ae49085d11595554648088c10dad2486aa88abf0b8a2482aadc1c32ad5248655c86b31242556c3c949219576554455f82f715921a5435995851242247c48e8923121e243448589111182221c3d387e30ef61df42d6837f236a170c0b78abd0e62146455983b3026a473c0c9854b0a9e035c0aa84b30ad21b5c36e8203260b1ed498255a98c8e1d32ad2c2e70c255546aad86b30f26243c485891111821e9c3d5955115925694563871d071e1e2c3c485ad0d221a9c5608ab709e2178c36b85650c7218ec3b2873d15855696359879312161e9caa88ac925722b2c39386b30f26243445795a50c8e2b02ad2c72705ee2afcac295a50e99569e95c8acaab4b15cc55d523d8c1248f2ad1c6cb2b430ee43d1559f921a22bc3a6559d9072244c93d5591aac6184aac7c2f7159120363e080a4856b080c06f80a5101a0ad2a60c0df05660294406c7bf1019185eab1874c85ef563c17b871d158e1c845588abb15824a2455b83fd0c2e2ad42dd91e307422b1432392b915962acc19994c08c2f16ec17b872115620b2c5608abb2b1e4a2455b83fd0e3a2b1cac886032b0a1e343548a93158a06e4323959d1156185aac7c2f71582180c38e8ac70e422ac455d95852b220e6c1c7958f15262ad434f81b92b3a22ac3098647158956763ba95850f7614642e18abcab3749ec339835eab33205445788df05e214a43a855978e9e565645788d0ab271d1431742f7958a0bdc9bbc5bb0f150bde2df8ab70d2e0bdc56395912b0a0dfc9bb867f0d521e145498ac10c8e0e3c55a821f07322ac416581b92b26184c28b88ab23e60d940b785aaab271dd430182cb0372211c98c8612ab231cac3938abd0b962b2aac7c399071e2ac41658ab4ab17523493d42f78b760bda8e9c6110906219445950f3881e11548e942f78b7e1e1c3c586910d520dfc1cc8abb156e2b041fe86031526561455881b90c3222ac45a9319103643cc17b8587157a14642e38acb0e621dccac5884685cb0b943dd558d8426073a17bc76505ee43d622a840ea1e75614392873b0e7e2b2c55e8ab30ee6146416487ba85ef1d943b4833104320bdc0e790f50a6243caac5c2c91565562622a8408ab0f105c946890f10da12daac2cac10e2e2aeaac1c3990f155606359869709e21b5aabfc21f06bd55f63539478aaf7087c549554b8d661c9c323954b24f555e6133826d058602d2abbc473081155d61fa84acaae7084c32f51cf8766473a9d1c90f121a4c6445786130e9e06d49d155718dfa0c2aaaed55d121d55ae16a956aaadf11a495784ad094a03d490e556d82e255ae8ef830b02c6049aab4c8a9119d530ea61890caacf191c30995630e9d55963238610aac722a4475548ba632522aab0d1b924f508a6137826b038608a4019555f8c761842aaec8c10db1556e3998ab2aab31bec3b555518d2a5542aabc71507061df2aaad2830f25554e30e91aeaaa3552455d554f8a3a1c12aa6c3a717f9552e94186d6aa9316c4aa3c7130ef5208e99781d9117e208c19753b78cb24edc31b5545a4c2044408987578eba1d5c3825543a49654b2aa0c2eb037554fe09e953d82260444382553b811e03a490e80b5299e0324a9cc4650d9e51c2a9bc1010241516633d8685095112be32f94590cc9128e257867f094d124625184910d1d54d616d823106f554ce08e833d2a6320b43ea552f886a0f8c08f950f07fd54b60b08126aa5718740ee552982ba082c1a941db8fea076c13880c8a89716442cd807d2896198aa93c495081154963d995238f9e047aa90c7bf015208dc0e7405f80c6017c02d88930af9547e1ff88430f8d547603e8598aa3703ec28a5221a44246b2a8cc49b0a29545e07a8512aa2b53fc28a40118022076aa89c44f085d544633d8685095551c63559470aa1f210c3eb550d810201e4289550b821e4982943c695250d542621d87b4aa0f04d4a5a906caa0b19fc3468266aa071aa4a80c7210f1d53fe245849d0d1d53f60fe803b0092052495e54fb8432116c3b18664a9f3125c07a802b016953de45e8846a9eb045438254f38202047aa78c1ab039553be10381e680c3018402e806303761fcc3ea87c529db047400580a4a9d7150c2c954e98212049aa73c76306a553963f987c4a9c7528c08f54e18206047aa6fc4c50abe10a2a6ec0910169536e3fa87eca9b31fcc3ea54d787d6102aa6ac3eb0811534e3a187a2a9a3) (ReplayFast.packedGroup 6 0x23be0b0812729d204342d5477987920f2c1e283a108d2253c2d681950a3a173c2d58b2902de1afc954890f1216244498c91c90fc6063c0618abb076e2c0c57688e3281a235410d866f0ef22a7c355826b015e099cb0c80f111de06d459f86c90c262d0c31d8b40ad6300ac01785232d5f05d42d556ad89d25a9ab55c0f12d53024490e56a781863f22955c0f92556144a9d7c7350ad64ebab52c7092b4d5a8e59e85b516355a8611088e2ad3f1aac90e84a2ad3b1bec37a8764ad370e9c5765699a3724b82a79c14529e55a5e2af813c912b4af444a8580a9eb03949824095885202542164117822e53d2b4ac47f2d27021c06a80a6ad2300f421e92bcad1f1134041568d88961324214568b89b2533a987c11f261e15fab44c85d00c9584607a9610ad0f133407780caad0b0224b3956838f82029c23b8408a60f022407093072ce509be22c866484cb0994340826ead03186c0f5567f804e4872b3ec5590af9539e0b594e6a4af07ac92b862eacf718a40f552ffa5fe066ab3cc0f1016959de078921caceb0fac2248408ace7038423e80a6ace30224053566f886e1062b36c21901051f7e41687deacd71f9c0cd5669811e03a405a5667812223b2b32c1092c6154260269508acc71c7c16a90a6acc300640108082acbf005c00f8082a48f491c093565da496049a6d4c7bf1b5154c6a988122acb71204053565980ee01ec2cd565791ba22e431156558016029ab29c129248f491c9255651809a0f8c9d942fb85f6072a04ac6c70c61024e04980950d1d593e22a840aab8f081cae3552580725492b26c03902a2110ca92564b96122b6c1c18b6aac930f8c30e841aac8f03a490e44cf807e03c404144c38986133c347564587fe212c42b55038e121df21cec39d2a0553961f7840c85130a2414a868e815702aca729454ac87040c175811cac8301f403f86290cc558fe22a8664ac7b17bc0d0563b8f7220b419e41df809610ec30e87b90fee077ab1cc031039558de08181510a62157608f930f0af9044e2ae8113027958d626a9348ac6710bc218807b00560332b18c165024d58be26c8428a3f701ec8fd485989b24dc2001c859257a000c20c562d81320a24066562b889213649e4520581f64812b14c28d03d200a4066560f807a10fc95e4307860e57728f0c6a90de64782731c5471cc522a630988a911710cfe0a9833ea63f025c9474e8baba62d62720d6131d163b141768e409e03035c71b4db58c8636d2777c2e9029e0472776ceed1dde10f47804e97ac1e4c7c74b562785da5152b12c0e9011e0322b11c043007e09b2b0cc68b0e021834379826b04ce54a4b0c5621a57a1d2c4158344ac3f0224052561d8c1a531ab0dc0e701b238dab0cc30d0395585e0ac9615820e049ab09d6131c860b9c71e561385d20bac7465611893602d2b07c1ff03f23a22b06c03d00763a3a776c44508823bb2711c0dd01ca388aa76c7b50f661f046d4c7cf29d936966d28da8ac17007c03380b4ac130c0cae656078de61e2275ec08f01993a6e74d8ebd03ea3ab274dc20303f23a6aaf5c44d2bd5391672285471c755816081886eabc3578478a554b8d26552aaf0c6092bc136fe0b0812c9b7336e431d8dbeabf3042409555e1abc257e4b01c6430c8e2d92ae6c60d2b995806aff8de30c8e37aaaffc63d0c8637926d3c027016936963048da70c7a3692afec6f90dfe18243058563098a10aaafdcf151e1a1d2c76855f98c122dbc31e8b66abef182430681eaabeb1834af9c21303954dae34e83fd26d557c677885331e1957be26694ceabdb182c20555eb8c12182c2a9842cabd3249c4958082abcf247c4918082abcb3c3478285e11d09578e18f8e50aa530104a944ecf9d2e39241758eceabc31824aefcb6916ee18ec5b855dd82c604b2aedc60916862d0431d8b3eabb318ec58455d788a203d424b8514abab1824036806b0cbd574e5ad863b16b9546607a95189023204415955d186260a72979c6f90de6116497953b18df21bcc9d855cf8fea1ec2ae6c2110395570e38c860f05dd54a60848091251d48ee304807f00fa197a917c459241f03ec2894a5d8d661c9c93d430580920c147bd47b78f6e15f252ac7b9105a48ea525c67b0d020a824f2c2eb0c5b04a47b7462b835e0b7a182c04d1f8a157c1824559909e2252182c30500fe04fa182c62d1f9601347e2804b1f3e48bc7e781410ab201347e2802f005a041c2168f6f0c5627942058fc10a662954525874b0c1e3eb41828f9493cb012c7cf95291f5a1d2c52a853308163f02315c04d1f8a012c7cf862b0de21c7c8dd95c31f823e54299860f149518b60268fc500963e7c9178fcf0ab2057c226813d0b2e041c38f91bb0ec23dbc7e08fad06263e54175860f13c915660258f9f009a3f1471c8a5d02be1564226813d005e54f4316842c94bb2974026855f1f8929760258f9f009a3f1452e862d1c7229cea9e814094bb3f2c0258f9f009a3f149078fc12b9a486c9178f951f9e183c5258a5d0ad629caae6d22f2b9a05743b655cd827a48bc016876d2b97082c0f555c9820e056409e55c78352071aae2c0f32439570e0e58313042618c2ae0c2db04620dd2adfc637277218baadec6ab04d956ee0b98232aacb1c2cab255a18e765682adcc0f901f60f6aadbc0f301f612a2ad9c0eb2741197632e8ac4a847)))) (q (q (ReplayFast.packedGroup 6 0x512a9f8c69527e15bde34a96f6a61f05449875651886a5942055c1f30155077e0fc81deac3319f4b0c4003809a000aa99c14f2a654ede37e93b6a88b1ce4a2254578ee6515a900c69724015676399959cae0f01dca74455988721562b6cc1572db15a9639396a4ab0f1afcac348238e6e208a372c6710dc952ae39c94aaa6f701fc9bd48f58d6e23d2b7dc2cd2df55be636296f8ab631accad856db82965b6ab68c2172da1590e0a796428ef3126c3bc564988825922b58c4732d61589e0f99626ac5303b4b145541829a047aa95c1f92a55535e0fe9540a89f1154a6b53bf8e7a4efa9c9c38d289d181e394939287d3181c1f45705899a4d7aa93c4592a4d131e22784c6ae071164913570188a2549a17dc21105f558fe109963ea9cf0864a73567b841a59eaa2ac1f328a95596349956491cb1aec47254df8896537aa68c0d529a151461079450a8731a54a1c56ff8d2a2f7a465c775119522de02088b6956b197455a5647811e591ab7ec16129d158b6076962c860b011c1824ebd81d23af2af6c4532bd94f2622493c8a3eb112c8fa525583524952927c449249d490e0219242ab3b0e9cace9266adf7087c1d3835eadf31d04adf53f1a7e256c2b5dc2d92d755bde9e695b08abb05442ae56f5907224143bf56f3a3e60d7ab78c5bd0f195bbe333866f29955bb622d859aa5d7085497556eb8d9218cab74c20f038d5b9e22c96e5842e19922acc14b07c6151c20185590afd5b8e46e881d06510c1e0b18306acfb176cb3e56e18886039c3d856df81ea02eab6ec44b098a10ba183c3072cb95b6e2a38105026d5b663a58342adaf1d1431a56d58092052c3da56d383f2183c0d281bcada3096c16247bd8966036c3e087bd108a1f2420c96cf801e0312b66c0ef099a4dc2b65c1570f69002601e884d0f6a00241ff56c981e65aa2b63c0ed27415b163df9692ad8703d424d94dcad8319ec3438266a40b085c902409f813e027434756bf81f6085c16256bd81f21452263c625098e10aab5dc2d700655ae601881c8a9df06a4a77567d887a14bc23d967d07fd5ade07688f68907117c24156b58dea1bec3b442a3889610aa14dc2a30d0e0a6ab59c6b7050114de30286b11185062e29b818b16795a7e4898798a39f242c8e4940ca01316ac28e85d69ed70ed40618f6a9cbf4e1c7b747e18fc2473a3f2c2d5071647523f0c7e51226481a3bcc49d01224b1404944a7ad3e12920c5c5371cbe1de495694070b5a25645b096a3031640245af87e10342133c25380eb01f2557cb58951109ba56842eb47e18b5a5a8cb5985ab02de4ab4a03819502ce5ad4b5b873b0fc25ac43b4837f077250123f0c76d2426174c55f8b2d0fc22c1c1dc92e30cbd5ade03b96b30b5605bc47792ad2d6a484c2e98abf019e2cb4061840b1f823dbc2998fcaad6b2d2c0ca8b632d3a2bc2b59c9590dea1bec29184a702ce1da2253d2ad280e068426780f9094d402629b818b1696397c3bc856b2a0e2bc20c5c53716c25a8c2d68e5f11de1de495694070a3a17442d58b6302de173c59686bf20122d7c393879312221f8cb59818b0ac61d145ad8b5f16ba198c32191ad0a62406a0c5c959255a501c0ca812f02b606340c581a1099e0e841da80bd01f203dc2558a4b157d5ace28e85cf0b564ab4955955f01e2024490e86ab29ae1292b31c385160d40262e792ab0e7e14742d590092d62598c2b1815b034201ec07884a78816129ab31d66300f603c4aaf5663834201fcaaf8091243a1aac8dd84a4aabf535c25350098e7e14742d581732012158c8dd84a509461aacb3b50098a3a16ac0b893fc9cbf2d8423496a28ef305a40d0807b0b3603c407c93a70b5a2d84b5187130956129c33e86910d560fd45ac840b15465ac4b318ad9239a06e448093190c3114de72f87790b6216b42d78b2508d2173c47785370bb614c495590148a6f1de42d88e5f0a6e173c8045007a00e063a804cb37170206545bc84e9111a1ccc57d4ee382b649a272fc7790b6214dc5c08b550e62397c2ca8887121a4adc5bc4e5f8ef216c45aa813515f5396e349955e911b4adc8e885e88a6f16b43bc85b10b5e2c9423488ef032a17449d3888d0a6d222e07593708a6f16c45aa85670a322bec39c81350b2a22144458ee3162252d48298fd71cb6397c1d7853715922374a1482c915c53b8e3ba83a5059a3b8c8048537119122362e88b5507420eec57d8ac90e7204d42ca888d0fca064406190658ba62cda3bcc5ad168e16cc58b84690ef217449d39065078a0f241dc8b0315da174459d81352a0e15bc5a2873b288e1da456a86f5070616ac953904ea0cb2bb42e88b3b026a253c4a585d316522d0c95584e920ca16ac292892102822c0c1d29050a0cb2bb49538b3b026a4e9c5948b43255613a483296b30ade2d12b59cb2924262aec9c396a6ad3b52148e790078fc624423bccb490ef22d0c2d685b3162e11a4359869515da52141d9890f122223043d587e3200e5a7459d500791de25340ca851d0b9e16ac59492ab02de13a40c6818f0bd21b5c36e9007026604c405f844704065492b4ecaed290a24443f183b3032a150c09a91cf02de16ac292814120b11de65a485ad0b662c5c2349407032a0e843bc93a716761cc43cb8b43121e244434a86b311821f8c5769507239e176c2b7816f0dae2d142d586392d39) (q (ReplayFast.packedGroup 6 0x52fe3b888dd11be242c47f94beb09b190c30f584b8e4e4adabecc70d0a325f62c24c6090cb63c52c23c693055252243fdc7fb268959e60489678b08b0b2c17a584383725224c20c8b105e960fe1d6957eb07b0b2c39394cb87561b0411094cab077027c0ba583985521b62171c6470d261c9c38682e2af770aa4aae42e3921e2434c1b9319115e184c171874e9bc7372cbdd8de2b06f191c30187270ee61c34487890d263222bcbdf88deb06b47cc455583392164724abf58318d86117c461582f8d0e09aaa5fd4bf0ef50cee386857906761d42c16c90b0f4e4732c15c6bf0f25188e35c8622a5970e1410f86a3259560a61d594ae94ab080452a58278e5615ac28c8887115e15249eb9202b04b0e14a5c48db8706236ac11c693118d58a61049628b0430ea4b87581f81d6032ac0ec20905895bfeb7f877a9937326c63e581b8b6a4d92c0cc90d114d605e8b091650e9644ea64dcc9b09c63212c0acb1b07fa2d62c09c21f105d235696888d4b02321f447f9364b01f5a8c5b0580d80860104188580b94ba4cccbcf546d8d3a5dcca365809a03246ac299918ab00f22bcbd457f98ee65fe2bf4c77523925fa2115d2c5045616aac02d1b914b9600eaee9016b0034324836817721255ffe359869527995ff632395650a5e1d32bfdd56111f1566e419959aaff31b9437788df1072566e486959a8dcb19d437256f58d665a9246dd6f511b55fde8b091590a66400abfac08701aa02a2bf9c6cd25615fc60b98171251d5fbe3669230afdb3f2c0be906cafd7566447f57e98dd62372bf3c56b229d08ae291852504561a3aa13c56b284d5f967dd905502fa42eabf1c451081d5f863bd93ef0d4235e2beac56b2fa95f7e21295beaaeb028caba5799adda116cbcc57dd877a4e32bedc6c50c5d5f6639594bd24055f5e229840ea3f347e424153698b5e15cc386979f0c8e4da498c86e711e21d329b4c70d07fa4da4bcf5657882e595abc7c5192f1d5f5620b8548a8871464a2157d38b6a2c9abe8c74d0a5e1842a3dc60528f55f3e3e8887291fb0b3438988fcaf9b5aec38257cb8e261dc428c97948dd719d4375835e91fb146447e57c98c720cc43b544018c1e10024b4c1350e7225a40c955598dea5562be3c4450f69418631d9060af8b0ff42414be197c218ec5f157c38e7a18babe0c14f0a7523f639c88fcaf7f1d342939564af7b014c02a8636aefb1ac4bbe57bb8c86480abdbc72d2f6d5ee62e18b50af6f0b24acc57b583b2234a97dd2fb09ed5ece0d481e8af631ac432187290c415ebe98c979eaf5b16d457455cf8b6a2bfa167c32b065a0b3c02595cf03b95eae081811c8a7f00e401e853eaf53190c394874eaf4f1ad436c57958c0a5e52994d24b025508be0178031265108ae117822b00655e962718482af471ca430f48c98a72220446452038e1a480abb1c70d2ec5510628c9440af431ad4ba947a58d9e1e92bcfc3fd2ac95e760138126a4071cac901579b80fe5e6603e8664af2f1a4c32386d6aea7138c36b575184465d4cba8925504cd5e5639a88deaf27201c460827f0db20744a1657918d8a1d04318578f8ad614eabc6d323284156663869598af17114c2045789919a2004a475787808600fc1325785805600bc0ba54438e56510abbac3fd2ee940fe29487ba9f473e8c0be903e816f03cc05b57838d4a231a0b1c16329d15e0611382d507220deabbfc1d927595df632186d8aef708b41bc4e098c8e3822a50c3bd29415b8e302873703b25b8abbcc8c10db9559e3499566aeef024c05a57758d26191cab29569aad21b62bb9c7bb11555dc607980baaedf19ec34284a487db0fb4206576d88a6102abb5c6b70db15da639e8630a09b3ec4859817d20995d9e221976580ca21dc27b57638e5615ac3a8576182ca04a2212c055084a00cabafc20b03d15d7607a96a8aeb718ec706575989be128a441c88311995d5e14e829b0d9e4dc2baac6431bf55d4e135966905355d46135966928e55d3e381836d0b555d3614e92c705495d2e01580caa75b1ca435886430c424eb43a7424d8d3209329d7c70d275d5d2645e86228173024405c574791862332a45c6470e161a4caae8a5d054e243ca458266ae8b088416681d9065209fcba1c80710415d0687782471ead55c63789570a7cf08949f3570baaba5c2cb93573fa632230430982410db15cf61169248ae773eb4ad78f7aae734e1c068809906f55cde0bc8fb4ae6b56bc09f815906195cce34d87110c255cc635584acae5f11a493f5211845a0b540f281c3036514262849210ae5b1a4c32393191182559423d86d6905f20bc3be572b870a2a7ab94c22704cd5c9e3239725a986297293ac1d924ea5c32b91c2190cc95576359869314ba191caae57218e761e8ab79c8f90ce65bcab8fc44f08515c763be880b29095c6e38c86472e11401e36080c3200e49eab8cc6ab2b7a531c13557178f1a1e2c33d86f10f45565eacb86d8ae2b1a7c38c86472e12558ca4457138c8e5c4a454c6930c7622a4b86571387625c24a468a5c8fff0e1c10e82a9239a4d143ff8904a79b4f3493d57118d2a1c543938a5d0c8e243c486890b263222bc3d386130e9e0b9c3be570faaae4b44a40570d8c764cbaabfc2cb070255fab85c2a706620f5a6dac6471b695c26199872d0e9d595e3029656aa2b03d4a8a544b88b6) (ReplayFast.packedGroup 6 0x5c2417882ef06560ca40fc81bd0faa53ca0dec1a5037962362b785e2b0670dfc6d1d6fb1072244c97047f78e5a1c246f141dd8c8623920dec7f70fe6077430381bc8dd70dfc372839b07321bac3878b95043e56743598c8c97b313c4aa546eb8dca1bac1cd837f074e0b34396959b115e2054372833305de0e9c5ec8bc72e362f225ecd833037236da375c39915a91b961bf86eb0dca0e5c6d185cf17b1622694f8b6e97b31bac1bf870d311a2f626d1c70d311a1cb41d3988914ba49ec35f8da28dcb1bac386837f0dca6234571588992164724b7d8aac8dd71bac43f872d0e1a15cc1bf83a7059a566c457874d0c725fe428c86e507360e64c44989112164724b7d85cf172d624652e929f192a109c5b758898dca0e9c396988912164724b7d8a94b11f13a42f1588994ba49ec35f8c86afe7087cc4446eb86fe1c34c4686eb2fe562363968de28dd70dfc1cd85c50b861c341d3872d059a1dd4c4696fb24ce1bac339927b121a237c28c8aa0b11b20e4489988d28922caac46c833110e52aabf9c5c317b1325e35f927a97b31c341bf83a70e5a5fcc52e86e5192e242c1cb83a7059a4724bf496fb0a322f626f1c2cd074e5bbc3be8de326e9622ebdf85c3059a0e9cc3b98372ade2d3264bd56f192d6226359959cb10f59a414f58858e8a1b24318588380f201dc1a957f3874e0b343b9872d0e1a376c28c94ab110a221cbf95881aade2f62c3fc25104b61a3ab70c6d90dae5b843a6587b87be49341ec54f78c0a53dc99748c98c060ff446456a18d825a82ab7c3b32add524e1549492b0ef55bc5a858758b9e2ccac39cd1d0b6a3542bdfc87f15e15bc635396f0a92b0ccca4a56898e1a180cc3d5593826a41aa9e6c8af0e1a180cb445375adde4f326f1c8f90ce647cc93348f58c86076447a4c3d82360c2243fcc3d10fe564c61e872d0e1a2c1c5b18b590eea0b3430185d11696378c28c9374ad135efc46f559387722d8a61ecc3d30ea0e3cac9545f8c12517aac9c72d10fe0e843868b5d30e62d6452e82c705921a4c323968915b145ee3649592987b21fcc3a83b7187a2d826cdd3870b423f3261ec72d10fe0e8461e890d110e378c396887f0742366c5ac890b0f4e2434457890f26324fbcbfe8b5c987b56c48bd8c3c9b3749ec2e78d9ab0cf0edc32e585b8a32237ac0cc2cd06cd5ff638697fc9ae300846b857fb82220502bf3d7e706bd5fce486985b11b950961c294252fcf4b443c154bfa97e19a433897fb0ef55f8638683fd0c2d5e3e354878cabff243478588deaadf52ac4439818a94f1a543b8870d0ef6506c48088ff263222bcbdf54278d665bda949c6472e7d37ae40a82ee90ff21fc5784dcd8e1a5e3a43fcdeb2bfe4ae45b08deb10fe0e34aff85d10ba6529c6e69427100a19745518b2d16b608741d786c32525529eaff85d11bd621fc1bf822d25321bf437c837d0b525fcc348870d0efa23fca13c8871bc5373697195fe9b971a543bd4d7180d204a243fcdeb2bfe4ae45b08deb2bfe4ae46e5947d058e1c0437e91e90ba216a4a539427283a16849f595c10e1a55bcb9797e1120223fc98c88bd115e21fc6b8987690ff21fcc138dccaadf1b14ab754a78ee2603c93f86c530cd509ea3e85d32b761c049f582270d9a0aecba69473062654ec1324de3a9562d2a6e5cdeb2bfe529c6f595ff2572509cc3f8de31b961d242c88deb0cba2a8c5a58ad9070e0ebcbf3587f8ba257faa13cdeb280657fa6e5cdeb24921a1c16a8377285257fc95c94d31bc637ac16a837724921a1caff92b91b961704a6992a7301e50a4ae0870d28721dec47f94272adf07bcc3f54278e82609c5a54de3a84e30fa6e5cdeb05aa0ddcaff92490d0e534c34094292b8216842e9956f27925be45a58b5b165a4ebc5ae4d719ae2378a43fc8af0e5a609c43f971b1b95509e6f595ff25720ebca13587fa2fe41bc192911ab0fb01dc162556d85aa55b2c3cc4070949506e301941b27dd5c2e16e817106ed57feaff970b16c5366e35986bf1b355c2e56c82c92e155e7e0b381a0ae170eccc3954278e92164495394271b9d57fe5b18deb071650a4396870d0cba0ec45ae970b16b121fe6488c9918fa15ac43f517b876252ba6f5cdeb15e135c63a4865b0b221cb438698770c8e5e7c6b88d7b0ad65ec48bd831b0ea551e635494789bd72d646f58b0730f21d243238b6325c6196c1d291809be71aa4ba84debb0f22c1c3a48df325c6174432d8deb0b223734aff856b074a45eac3dd7732f3d60cec198a5ca8bf1474a2f5879b0ea2bc2bdbc3ad14b95a2639093a28dcb0ccc1d382cd0e4e1dd4acd86e52f6d59beb44966eb0ef37946be93831bd55d4615d9750b0a70e9c16685ab02de614c3cb5875960e0e9c166987396ba2d64c1bd83714b961c610f959cb0df0764419881f065145ae1fe916ab0db08d4c35c02d02e94f5e22f86d727ae12dac33d8670c0a2d6ac34c90111fe22f44579868ae935d244445869af520c6cbd8586796962d745ad86432fb14bf632188cb25fa4cba9c8c29b041a4e42c32c3872799618ea6796cd0955618622c850cb0bf1acc9f8585d844260c2c2dc67124f55efe38686472f7d61662958616b0af087c1c2982525a20d7a30bc6470c2e5592bc1c45f2f056156301977324c54e0e3869382b0a7472c1b3585183b25ec2c27c333227d))) (q (ReplayFast.packedGroup 6 0x8b49fb57d9ae664c5c9f7572db10e09aab6cc8c110695a2608095248803110420047bd886e1ef2ac1c2052db1325e3988c96a94b1c5ca5246238e5e188aabdc7133035498e38b9262a9131a7ca4442fb83560bea9d1c70b2745185e1a38616a64b1a7ca4481b92649558e31e8dfe89071a7424154bd859a61bc9934f0b8b6a23f26c4c2212f1a5202649c2212af523ae3a097da90ff0884bc693268c2f084c184453f96aa16d458c43378c2e1c343968749059a1dd429f887f0b2215cc7858d890a7e21fc2b987490c2e1644785833719261c3439682cd0eea2b5c1998751228e23ac46e852d300551161c08be8992706f419b8c93288a52f42d894a6a97b06f419b8c93288a16b46eb8b250b5e529e2e397bea88b16b4be98dd71701324e19b8c930b625efc29fc5c70c2e06f429f8b5699270cdc2d688c90c2e1c343968749059a1dd4649887f0b2215cc7858b551b13146446e88852889324e2e381bd2afa2e0229fc56b0a32185c386872d059a1dd409a94ab110a2374785940b1cc90cde649853f0a320cdc30b870d1b1221fc2b985d3294e240c3d585e316a213a459554a78ef61a545a84c938a7e146430b8b550e92185c6c4859110fe15cc8d5853f066e16f428c85730e9216445a88b1909e246842e9850a8cd30e948b9453f8e1a1cb43ba82cd0a7e506c19b86171b1221fc2b994a70c0a19a43bd88ff110e22bc9328639169a324c5b254a78e1a1dd4a0d88df11fe1dec6bbc69516cd14fe30b87490a7e362443f85910ae63c2a29fc6170e1a1cb4166877511ba22144758d8910fe15cc3a883331aee511439682cd0eea14fa6bbc2cd0e1a1dd439688dd0c2e2214a228b550eea55f46bb53d9841e0f7a6c4c5c7066d35deb968b5099271d049ec97da8a7f3254a5e8c92866f185c0de853f066d232635394a6866f1c340de872d059a1dd419b88df119223fcc4d4337866e21fc2b987490c2e164478548c9837a2e0419b887f0ae61cb43ba82cd312a5f640de8d7711922db26bbc2cd0e1a1dd439688dd066e21fc2b9870d0e5a23ac3a88333037a0b343ba9832866f185c0de83370a7f14645ab43378bb21c340de872d059a1dd4ab18d771b1223fc43e88af11be14fcc4a856b2ec6480c29c8337066a11047888f0b0bee17e47818e8301ca26049824d77aac6185c0de872d059a1dd46bb856b2b063c442f58f0aab071dd4166872d037a185cab18d770ad61c3446e97d911d62324bb18333170216ec6508dd78e42560a6bbcddd1aee5a246eb55638e1a06f439682cd0eea16e4c4b956331371decc4cc69516f5625e2dc8f11312a15ac38681bd0e5a0b343ba88dd11d65d8c19998331c1e52f47025833aafa60cac4ac617037a2d5ac1bc04d00921532bf0c2cd074a05dc1b3556391fe3c4446f46178ba2185aa12c6a32849120e1fe8482aa0314bc80853838c7a4e0cab19264a94f0e64a8051f988be47e2241c4e10905185e0de872d059a170c43f8b7b0c2e2e042d894a716d9185e2b981bd0e5a0b343ba8617306e2db230bc5730e1a185c59397e116d9185e2de84690d4e185c5b656998d2656563238bd12b2a624a30bc61717a20fd447996990949624e35a84e90dad624635886d6b1170e8c5fa48c58c060884361869d2682117c46258778d8a18c4bed81d108220a0cc2cc4bd30a74b6c40458378e1a6164a5e5327859a4c9a6c4c77b26ca1a546c448c98e1a191c4648d88b067329c65094bd8c0652f45e8579784420d7abc1c6b509d25e5ab96cb192d122d32b95c56f1b55525e27486dc8dd713c434b86dc837b0b34a4b81bd0dd60e9c5a3983716f15c2635986d697831a5c5e055ff8d7e5e0aa4bc6eb037a2daa918c6090d9248c25cac6a10d362c720dec72d074e1c240de85ad2bfe525c5b341bd8e1206f41d3872d172a1a842d99462972b1c240de83a70e5a2e5458b85b1292e2c725cac4692bfe1c240de85d9074e1cb45a18b950b622d4428e98530cde518a450c8a10bc55a663d584df0bc557fe38481bd074e1cb4c2f85b1167e56a652e890d115e552c2ed8bd0837b06f443f8b3ca3cf1c24c2f8a5d121a22bc48793190d661cb4aae97272a9655945e8972d01ce0cdc19a960f113616da0ded699074e57fc52e890f0d6606f4396988b2b521c24c2f91e71576088c59f948b2e5a1aac58b51e792221f8c486881f121e201c1d38791059a0d541388221077e170c2e28b3b165204d406194210656064415391e6ad3357fc375988b074e2d1c384972b284d57fec458b42ab531bac5a354f38eea1b0411088c6a5c31c843c54c798e1e5c225e8c70b2b512f1e27484f11ac11fde2788c788dd706f4b7886eb074e1fdc5a18b3d167e2f6458b47f7837a5bc437597bf0ae62f1c390878b0b5a1fdc5ca83a7059a2f44c1b8b4d0b9e2cba5e8c3a71666173cc3b4bc7af7e15cc386872d178e0ccc3a8969911d12f1e1d382cd15be60dc56d4b95af7e15cc386872d0e920b343ba85430a321644aff92e08fef0e9c95489110f56178c27484e116411bae0de83a70e5a0b343ba85bb0f1a1e2c2e1867f0d521bd4383872125c2614c4868675043e22bc46f87f717921bac5e347f78a322f54c1b8bd08dd75c6c5ca46e595520e0456f41bdb06606f41bf87f70dd62ab41cb8ae2837b0dfc1d382cd0e5a566c457881f102a532c37283330e1e) (q (ReplayFast.packedGroup 6 0x479c39093d50e4e50a46179483121e0ed446093190d820e2c5e59781044e4f543938c270e3e1c843838dc31b761a4c36c97270c260a9c19881b504ca0c24949d7072ccd2f2e9ea87270e4250a46179483121e23043608c270e3e2f2c34f8dc31b7660e28f3cc2727aa4a4c9f583a117fa2d0c576894d23cd4a4e54f942927aa309c34d87270e0e197436087932d4a243c9498b4297fb60acc4d8bfd285256a41da865cab534f5439395a9184d2ff6c15989b17fa63963908b4697fb4f543938c270e0e1a6ca3183b5076650a45fe589bb0564f543938c270e0e6394c4d869b28c60ed4c71d4290cb9626ec71989ab1cf1c9cc25948d17a16396c7185b13135638e39093d50ae61c9c6139485121a22bc5e8890b0f4e636c5bc582ba7aa309c390982b290a06f448587a731c6636c58858e3a7aa60acc70c1bd160560ae613982b12161e9cc7098e327de2c0c9ea8727184e0eb4ad4d5a91685638ec70872119c96386c15890b0f4e309cc6d989b8e422beac15d3d50e4e4b243c987973056199c35783ad27aa1bc4c708caf313623fcaa458e18e4232e2c4dcb0b115e609c93286393135637e1d686e8b1bb202c3cc58db8d365522c6cc5b90949378e1c28de2b1af0eac3cc58d58bde16aac69c45d0b5561cec398b44b1a32b1c9518af88dd31e643cb86730dd1633e2d785398a3214e2c61c90f28fd14e62b38538b0b31fc44155749ae92153a8ffc773059a47fc93353d58e3e4f545a257df8b824692b85c3b330bd5bfe2b38ddea7ab630cc2c8c272dfe1a4c38f93d52a922d7a9ead3d52dfe1acc38f88f923721e4c399873119da4f54b7f86b311f246e43c987330f320e84964871f0dee1bc41d698cf07164abca14970b06ea57046828a090d0e5f7ac67c71f196d61669ea96ff3186616438f85c316a562ee34985b507fa62ecabd5859b0b21c7c946890b0f4e55ec5918c2730b24a3448587a727de634420b98d30e3e1bd42d689110fc6243c40391db02de63545559231158e0ed406198cf03256356c128b0f285219741da9492b1a71c7c5b858d1b0b24a3448688870e6214642a7871f319f04d457c58598b8a6162c66c6b30f31632e10e98bf85525aca9ead8bf30b2174c9ea58c58a32159ca09482f843e0e1441758bfb17e1c7c9ea98c3184e1a6cb7f85c70ba22d7c5a991dd89d2552447d91dca8271dd416681350e72504a484c1351211630e390871f16f962fe38f8b44b1774a2cbd258738b6a2c8ac2cc71f16695bfe38f8b76a9a718ec93153d58e3e2dfa950c5b524c64c5c3c1529f8c7662426bbc2c507b9309e613871f16d133f63998de2988b1adc061949309d26162613cb3f317e309c393929f2f7e311434a954911f246e495b4c459aee33f46224d77984e1c9cc5f929f2f7e1b046bb83b5184d4a7e61385c33175309e61397bf0b8e2db26c8c6952a91309e6138b09066e2bca613c573317e16c46138b6d0d8a1c1c37883b927d65bfc47f890316ce609c3d585e309d2174ca698d9091ab2354c124db98bde46d2621c04d0096188a2a0c039007a1502613caf31b72309c360872718860e8493d890f117a2d94c288b669b7363145b64c43b18a2db4613827118860e2cae081ef16ca4a845794c4396ca62fc3838db918865efc2d8857327aa353a621d8c51b72354c6218c27196a62fc13887210e0e1bd494f85ad30e617148ed8d27270e4f3a950c3b128294a7e8bf92a10b721a8468e4db9a53e63146dc529f984e62fc38383ab253e243444398cb2f7e16c42b998c2996b0ec465a4c43b18a36e462197bf317e0e8461387270d8235de93d890b0f4e35dcaa44c4387426314c668d5316161c9c94f890d110e310ac66c33719f663146dc83a1253e243444398cb8e52170c5a685c50a3215ac2a48417165d6316c6294a6b19317942f1815301ca58eac62c573317e16c43838b6531874f545b358c187160dda69ed39d2af5309e6138d3d188e300c19b8c152fab0ee41c594049a7b34f461398c30de24ebe36687a29a7b309ca1483bb1b71310e2e18d3d0b8a14642b58549082e349a61ac5b923b5309e61398c12f7e30d462194291611310ec5f8c4312161e9cc12957b0de62d9458e8aa50b8654e45a68b67275e2cba621d29f16c930d66139429075a0ecc65a4c27b1825efc62187272592243444385c30b8a30d461385192fa9630656098c53181631e40594c4b18b1c1cc5f85b10ae64f5467ed42919f9630ea148db8b18333ec19b942916154f5639486950c864f5267ecd4f066e33f2ad6c6952f6256b43bd58bf8e422daac5ec90f121a4c6445797fcb1772d34ab78af2a9871c9ca61984a9b73340c19b8d5298571ad435b8c2a9b6b36d46dc4dbb9b86371c3238dba9c03190c31d8e00a787138422f93c2b1730b8cc2557fd8e4e5ff2c5bd84b316b13c428858b383023f32c58c44d085962be39f876ab15b0adc10082030e9d59b622c966cb1571cc495b58a989d21a542f188fb0ef5629e3d393eeb14b1c9c3c958a385921c6c46e58a1901655eac4fc4592729626ec4d8cacb13b48f4142c209035a0a140f3589b884e32c225fc86d097d097612e96c8b12f168c3825895827e04e439f953cb10f1c743c3586fa2623fc4299912ab0670584092581b85ba0df2c01c7d302413d1631e81d91e895f6ea1a8387037237ae6f588fea7ef) (ReplayFast.packedGroup 6 0x49b628c87312ff120be351882ea4b31cdca5e521fa396325a8a9c60330454196301869b252a4cb23d7c7af06c93ffe30486609beb4aec0cd4907a52623e2370c9070dc21b8ca6446e1a4f61b844834de1874e56c26eec6950ef90fc631b863107e25c7a6cbc6952e1d309e1118c269a8b08641a94d2d800e53bc0f3820b061533c610981c884630b6c118837c99b3001cab54ccda09e05f47da4cb18d7649b261dc12b2bf25182613c6cd25ad2e9e04880328e430e6cbc7471fadde4dd4b79877c8af32ff46fa85671bc11506003804300820c3a1fcc00706160c1c1884319a5a25e5a003c54107f2001c2e393d50e3e5efc61387210e0e0b8418c90648a83309c9ea871f07f215041708707063215e4bdf4a799ffe14d48a947b99f1206248154541a7aa1c7c00394a7184e4f5438f83f90ad61cac390969916f10c6628c872b0ad61dc434d98db0b62506c48088ff12064c6443e8887115e1eac1fd8541306e152c90197630c9e0c64c6443f994f20fe229dc2270722487a1fcc71f27aa0fe429d8c3b19d514ee65887b90e3e4f5461387070c8e15e4bdf853b0b620e5cad48bb5066e2e9a658c72127aa1c7c1fc8a40995b3eb4823817d215d1ee63dc871f000e4f543788a79186e33ac94c8c3b866e34fa53cc5d1000d299e19b8af69483290467747b98f721c7c00393d50e421bc49068c09066e5f5460d4a41866e350a3dccc2727aa1c7c3238693148215e4bdf87b931b5290600385c727aa309c323871f000e5efcc6d88ff115e499439687f38ba6174466643fb87f61934308471f8e3e2d0a3dcd28531251c7e38f98e527aa15e4613869b000e1c1c2e88b3d0c8e624c46888af05a22cea3aad3192e651c7e00385d316511b9e968932c8af3171c0034463818604d4b9d43f9afaa001a168c72b24b108e635a8cb0800f1c7c0038b48834f1dd4c2e40078e421c7c0038b80802b065c0cc963a800f5ee438f93d5184e1a6c00395492f7e170c5ab97532405001e9ea80070e5a4dac9ea80070e5a5ee447f88af2406005411c85cf034d08e635a871f19b1069e38f8cf0802b4f5448088c12f72309c34d801531265efc003872d11fe22bc901871f0b8633c200ad3d5000e1cb437397b911fe22bc901887d1202230498c871f184e0b8438381a70472284c34d86d90dae039cb9981fb0c220fec01d942f0f6a21cc27b8573002a1d5211cc5792f821d520d3c71f27aa16c4bdf85c30b8a365a00ac69b0db21b5c073973303f6118c3084007984e1a6cbdc870712024c6430883f907f65ccc01d93d511fe22bc90188c111f250bc3b8871f0c060b84be8874d0e9e49945fe85790a4e32b4a0d81a71a5a30ec94386d701ce001c00a84f7047221cc53387b4802b1d342bc8bfd24061dc400a85c314cd001e34d86d7195a001c1688463ad2220aca8242398b92290200ac6d701ce00ecb7087b9002a1fcc23181bb0472230a520c4f7148229e261dcd2d11fe22bc61d98809a5b4f5447f88af0e0e5ee43a68bfd24061c7c6ee4c3ba7aa0cdc38397b90e9a2ff4901871f0d6e34b42e48d45285230ea696c6b5185650a46965881af721c1c9ea88ff115e1d345fe92030e3e4dac35a8cd90b9233c29b5c71f1a1937762e18ddc987b498c98c88f10ae616bc93286e726d514ee5fe97bf0d3655242d8890111fe4c6443e88af2e6649943aa81b50dce0cc461e853ab07311a4c6c542fa85e498ac15c1e7068e61eabdcd3d5184e191cbdc4d459a8a0cdc67857b98e3e2deaba9c8e910ea5c76a21813515f9599e9ce9502ab53191c35b82a9250d5416656833ca85f4c5cabd5293a3724a8a66dcd31037a336a6edc3ad076632ba658c6472ea5092612780df049132b632781fd2e6530be32394c2980b16bc5924bfd8ae65efa5fdd31924c51c7e5fd8c2f27aa2ff438f97bf184e1c846568cb128523012658c721184e4f5438f8bfd2f7e30bc5fd8cad0e4e612c3cb83b528523132656cd5531ce15ac2e18d42980b2fec9ea8bfd0e3e5efc613872119620e2c4878bfb27aa2ff438f97bf184e1c8438386c111824c6465686930c8e530c36c82a90c260cc41538c05036a0c241329781044e4a4a658c90d115e313432392030b8630e2656caf72ade170c6ed4c059756170cc404bfba7aa1c7c613870717f61a6c393863d2592243c486890b263222bc3d397d127dd2fee61393d50e4e2fec3cb87070e3e1a6ca3198bd17fa5efcbdc93d50e4e1e5c48688af110e1c7c61387070d36518cc5e87730c061464a219763285e2bda5fdc71f27aa1c9c6178bfd2f7e301448687930d7e1b041d985c517f5301638f93d5184e301448587a727de62f46144c058e3e4f543938c2f17fa5efc37887930d5e1afc3608c05304e0ecc5fd85c9196250a45ff4bfb995a50a45fd4c05961650a41d98c04a3cf054c0cd92bb067930be9ea8721185e33960de8afa985f0eb49ea81bd0e3e1c1c3938c270d36518c3cb98bd15ed2f2e1c28aa88e3f4f5438f81bd15d91c7e61793d51796309c38f8bb319ca0dfc69a869b30961acc323890f12164c6446087a72aca5ccc36b86d927de0fd423d81b509be0a9c2d68d172a0a1aac2524ce5984e1a6c3838ce49b770e145814c2f8e3e30bc5814ce5ae3a32ba617d3d51796309c3938385265a23e48dc83ad0f2d2f2e39093d50e3e34dc0de8ce48e3f))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec75a8e071a1a0d2c0ec95cd1d12099c40b4dfb97d22f84bad83310d161c0430482a7078e0dd47038d0d1aae354e39b86bd07465d125f4cbe11aa62fa41a58eb497d31c04bad868b078e0dd415386f30cfa1e24198961d17d237fc6278d57194e0aec1c182ef17c9354e5f086f30cfa5d6c3c48e950d16183475a8e0f189e0d3c1a58ef50396329c6ab82670706205c7464be18de619f4bad87891d2a1a0c345860d1c160d3c1a581cb1db6354c6258ef51bf60a7413383a131ea2f826fdc6f30cfa1e246fd82bb3115354e705834b1db618341a781cb0de619f4bad87891bf61a2c38086092ac60f1c1ba989f07065e3c6a9589faeb63b7ac45d30b1dbd558e345867d04ce2f84ab183871d615d6e0eb8f151d2a4cdc1e083cd18965cb6757990d1dd1383e6fd8e0eac1b0764751556385522f82625c6091896313c31d8c46a9eb1a0c345867d05765cb299bc6830d160f341e0829c9deb1a0c345870127be0edc1e6829c9dd718ec76e4ea19d4239ea75ace0b0c122ddcab18e069d4339cc30e8e809c0b381478a4e958c121834ae54e9196922e042d88b629c7f151c44a4e3d9dd6183c7484e0d9d2a14cc71e4e059d5e187477d4dfb8c125d6a64ec3012bb92f7678a8ef10c1e3a62545ce3f1d75075e304821903ae63fc3b1939508b22f741e7834b2baa63ac91d92bf025a17fc2ec87490b423c3477883219c9a581473741d783ae63fc1a595f50c124e5422c8bdd0d1619f4379878904ce0c84c8048179bfe205c65343218d161c041ba837b07924cda0ebd5d531d6086491d92bf31fe0d2cafa960d0c124e549d8845908662f742ec87630e9218340f583310d161c0433e86f3078e0f4c1e683750f122a2c0eb8eab1d523a947448ea11ce63a7c026815501ca63cc15d81f317c60c8462983a31ab52f8ec458c7686430e0c6a981b7260907ce6898c67070632ea0ebc6f30cfa1e24380868b06ea182402581d71a0634246898c6719761a4c38882cb07063a3476b81f31d69075e379867d0f1218245f18dfb1c0a32840eb86950e2a0c825f1c6f30cfa1e245f187190e2232a25f1c6930bfe16b4379867d0f122f8c0eb832097c71c0434583750c1238346528b0b05925f6c1c18be31da60aec1d18c4a8643012c379867d0f121c0434583750bb207645f483211de63bd473d815529e92fa66298ca91ab60aec5f4432183b21c04345837506424c2c15d8c1d07062fd2190c04b1da60c8475a4a8b8de619f43c486091c0e2a2c6ff8d0d194e503c7078d570e320e0c34d8e9f1dae075c75a4bddb2121a0cc81868b0c12183410c81eb053a627c67c8de931fe18e419887010cfa1bcc1a583cd057632743c4837517ba0b2438c8df726164c92c4fd8ff0ec61824c4f83c9320d627e304989eb20763fc304860d043207acc84834b2bea642cc4fd89f3205643613b8ec0b2171c043048def1bd2310467c8c9d03b23a8474483a303723534a3e8bdcb21363fc31c83310d1619f4379834b078e0f04afa878904ce64246f48cf9193a37dc5ee82c90e320e1c9925909b1fe0f243b18609320f627caf259058c124e52c81d8ff069657d43b1868b0e0219f437995e5079e0f4c3c4837504ce640676f98f31d3163fe304865ab1fb2abc5898385170160d6a4498352afd63eeb2f921c987b1c5c61e4e8f9d26386423e8e8eb1e74c2cc798ca8a6174c2c1c3838518ed3b5670e8ed508fa3b62af8d5f11c99599eb33874e9c9f09e40c84e2b9c9e38ac0be8e68b1eb63ec6ad98f331e963ee8e6838711f23a348f981b92afe354ac7cc6f90de61da2751ce890c1e3a8a6b7c5b10b6635bac7bc74b24a54c861c39320aeb75d6c7024be9b1e62fa4c7ac3811d1963ce70281b917d13b6e3048edab1e31adc3588c4a9db7328431d8ca49d6b3b6476d87710bb217fc73c85ad01ca05543c1889511fe1514bca4e3f9c7e14cc75a58ef9d323b041218e26b1db3c1474285df1e2563ae304807b00f2197abaac4f117b9382e3048e0a97c318245f04e0baeaa191c31d8e0aaeab1824baa8e02b1d31b5476058e58c1a095cc6cc20f0391205e0dc8be485df0b2c38c821f03724d1440b82eeaa83002caa058c98c7a6122c60c6090cb61be437983df317b1da4c52c45b25014c7e087931eb137116c32f5881acb2619622b8512b0bb61745af5847843a611a290c007301a1482c2ed7bf1b654bb622b92ec8c474b249488622b0b7426479b8243215160debdf8b5eb04743348d585e123495fe63b090a6afab0e1caf457d18bbe17748d057cd97fa1d42be0c06900da164aac3c45f2b0d5ee635f98a4af1f18ec58557538d8a1d04bde534fa69e433aba1c4b31ef15cee0178428ade7082c0f353838e524e0a51dc38f27bd28e651d8a3900655b8615d8268aab74a3c00387050a46556c0195245851223da803c3b5200d130622592450a1e1304347568f80aa5a3ab67c3b3076a301ab48c2d5318156a61c7935d0dee0dd2ab5c6a90f1d120e2d78482a2bf4b0cba1828292130b34484515582ba526a800d155200214cc8af5505a602160aa64c0650f6a21743e596cf083552f61c2821f0756529e36086e0a8c3085416254198d4661929eac3a5283108ce06493a104654dd6a5a83dca6d7112c21652d78e721c6cc2d52bb8e6249ea94ac6e30ef932c639a8cb0a527001c34484752f99) (ReplayFast.packedGroup 6 0x37ec72382ed0239511602d80d3064a076a71cc0d7288a38e2a2ec4c905455116b6694449c7b383c1fa8e3d0c3a3a8aa22c08f0d121bfcb0885aa8547182430582a2a81b0a440644e7388b239ca9b5c3e308314c860718ec0a6171efc3e79541014d4a86a519670a52f10dc95e4fff88764af2091c1230f9e59aa654c0ed19513c0674a8ec69deb040ca924ef1b1f23ffa775cb3b1682105c5944dfb80a237ea772c71930853b7622184f725e215f276dc04d08724c1272ec155028e3972763c04d00963a9274ec0e51e01398e7848e631df1283e74e8a0f1d8d3b5e57781bd16093b4e306940703953a7e23b840c9c1f3bc4af68ef11c1e3a7a6ffcdff16bd3b160fa824504f2530275ac93912e606f44994e419c8224aa758c7c301493a7e9a595e09d1b0514b444e738c124a02735c4392d95398678385471cc1395e78a98e91e0939560ad949a974f01440878ba69c8717c4718c0f91c5305a40d04e1d81e20682707c60b2c9d382e03f81269c0f013ca2e4e03893617026a0cb0b1a82105c6954dff8c1258026fdc107251d344e33e8d129ab75e7490e4d59804e54b2689c6f30f0d3436304860b26d5342607581a09a0715f45fe858099cf501cafb4ba78c1a182c01f8ba699970824146929699530a449d04ca18192009c09c4c53868261640dd4be98e021bccc72830d2c3927be04795c48167023c05948179ab205dc0bc8e288c7f18e43b34601809e014c15241d783ae3b4431f86010636182430689ef102d284e36c92851bb927be30083a103ae2fa478a86830d1618244f7829d17ea196a507c3251ca918fe650860107421824306863f03de5cb4605463f83ae18041d086f90d061a2c379829d13de1d9c62946018c02340c0eb86f90de632a431f87670c72356c50791e107320e3c5d68c67306a32ea507c6011a26180468187110d3632a431f8d5b06fe1be437981d70ece1da422d86390e9218245078a130cfa182c686865f03e237ec6848dff19f2339cb2792a13072332a6ffcec11da23a1478280e302a613cc9294d098c1234243588d030d3618e426f9551265937ee3008ca90c7e356c1e28ee89ab71be437981d70ece1da422d8d030d161c0433e86090f12344c32f821304ce0c2c5d6932118cd18fe30486010c7d32a63008ca183ae2fd4629c6090c7f342468198c91a211806300863f07863ba25fac6f90c121bccc5e876697c31824306820903d51e0e7398e768c7f1a2c3418be119522f84629860117c21e0c65083b71bf6356c345868317c24d1c31f860103ae1c04379839f061e2fd45898b6d155e1c44a1285ad258937ee30087831bf532865f48ca11bf70e5c5724ca183ae1be430686f319e232826adc63f1701356672881831c5932a614f89ef17d23c523c1cbe119521e0c1db8b1299532f84629cbe918a52fd6020860d0c16025c08480328f070b84345868317c24d1c31f860106fe19f4306860b06aa2fd41cf8be9195257d44f796e1053e00fc04794cf006648ec0968b810e2a3564a068839120a3a44c4c87829ab31bfc380816f1c0e0462654c1d70df21bcc650c7673091314e341868b053a27bc7724bf597c20d5431f860103ae2fd45f4984897eb0b841cf86f90d061a2c33e86f30ece57d44f796e1053e1714a674be983ae1be437986390ece3ad25f3c21f2fcd2f865f48aca8c7f18041cc863f03ae3b4231fc601071e2b9419991e10c7e18e45578b13306a2db24f7c6090c1a27b610681ea8c7f075c37c86f30ece35647018be71d6a60d2300cbe91bf618047698dff0c7e1c04345837b03ae3b144f683330df2182430686f327be07bc62887691d3e542c70549ed83ae27b438093df17e927b63808ec50c121bcc185830d24362f8231fc1d70e021bcc6ad8e570c7e585c186463f98a6356c72b8e0f1d6218fc07180d901be39e47188e1d296a173ca67463f83ae3b146298d5b1cae383c75882011952328434d871118ee18fc4079813056518fe0eb8ec51c1e3ac410096171c86053c4f789ed10521f4431f87b5068a3b742198749066e3ffc090807d01fe04e2707cca103ae0f2cc608eeb194d18fe4f68ca10c7e1ed26adcc5303ae3b1438086090c1a1bcc024831f02923a7c0f581ef0532486490d81f1041a38c4758830b1dba03644f68ca11db618fc15b4c5383ae182430682e118a63a7c0f581ef0532486c03e8e311c82585472b8183024a39aa629c1d71d8a0b84306831f1cae314c09c807d02b2072cb094c5385c2075c76286090c1a182c08396132bea072c76e80810c3a3b5c21585cf085918063008be90e0237fc56593df18972b94623cb8107062c4a4e9d30b1ab65114654460197d2075c38086f30616274c380860116264f7c56546018c02311c379867d0f122e02623c385155d180630486f303ae1c04185921b036a1a0c37f868b0c0219f48f081c5188e09acb0c837b15960a7ca7a808f01d2032c5898b8116da2d2438885cf186a2d5cc628b62988f478430482a70576311c6298c4f18961a6cc788e0e93a7182490d86830d161834035804f13a60724744c2bb053d39ceaf18e729c1f55a4b994be1ac2e2f82705c31f1cad381e2e7813e9bff19f4b034dfb8c122dd25f4c2710c122fa40ec8b7497d31824306881697c3395c18f8e9e902f07bc75741d783ae3c54bad8e950d1619f43048be117d2)) (q (ReplayFast.packedGroup 6 0x190c5354a458e120bb4175966694870e6499a4a3d8c064c0a511c38d1b49280e34a8780877b0ef4909897e93f31a548ee442d873635a21dec3bd085a29624fac1531fed10b61de842d1432171c522807100ea166c4fb83a513ea4d8452149f580e2006409c89f714a615bc09a83bb20a510b621689f50b8e2d7a4fac937066e24ba216c071003a01d42ec859b085a174c4fc85430852288c19b89f5147a4eec5014a3d8ae628f2511c075003a150c2148573142e0eec9718a23147b105c8cb49f993f24d8450e49f9866e17444fc442d941201c40378019003a01cc03a83bb241a4b8c3a1921714fa10b409e8a630ace174c51e841722264174192916c9c1b105c92f4e07944e0cdc5024e03848e26226fdc7290c8649921dec3bd12fd0e561ca8d689ba71a6c351899e877b01cc36683bd045a006c6e982a525c607aa6e9c06f002e2a3e2e980ca94b3284452c8a8f066e28ba5f3c6a317cd1feea4483810ff537460dc90f69a7b34f49014dbf87fa470a6d2c2bb2f0d35a611186a92c453436b4984b325f510661f1806510ba53ac20c4cff81da6072673c0ef089613242874be9a9ae5364b2142b78daa111415b4be1a56a001cb2e45fbb06e2cf2151cb0d17c22c4c1518b0f000e2b3c3838be91616190c2fd4be999ce2c145f48b01084e18e45f08b1305462c3c0038acf0e0e17ee2fd94c285472c3438e8b1105462c1c5f08b1316122c0cc6d88f923724a945734ce785462c1c67385671605339e5f08b13161a62ac48587a719ce2c3cc738b0899cf0a8c583871d1622332e58198db16112fa61518b070e0e332c6738b0f0e3a2c445818be9161933ee12a93e899cf332c5f08b13000e2b3c38387272f72243445785fb0ea1332e1518b0717c22c4c35f8ccb161e1c745888b031612636c47c91b90f26337e3998ae699970a8c5fe8b0297c32c0c2e98b0105462f845878bfd161a2c1c58485d12d321cac5824be98b6262a25f0cb0d05462c1c38e8b111606174c34a8b0123ba2a2e2e88b04941f52ac58149ef8e6e53da151c2a30f07171c58942a3800e2b3c3b98b031612180c2e28b010b862c143988519251a0a8c48547798c8e1acc34d8727256e243cb5294c3263256922fdc33315cd0a8ec518ae681671a748e940599cce0a8c05985f500b202cc2fd96df01a6487434187788bf70a8c0698e2913de47843c180b30546016437c87010c1a1bcc6b48d0d0bf6062c7838ef71cc2283ca288e7306161dac7878dbf19f63692507c2a30bf61e0c069867d0d16099c38086f30fda0c3476945fb816627bc3c182a300b2098c6b48d0d0de61be434488ef19ce4ab4a038ef1078a1da42fd49efa3c202cc70180588f070a8c05985f501a65e7a059c0590166034c70783f50d121bfc33e84a529ba16aa059c2a300b2034c34486ff016652dca6e91e131aa1702059ce0f07ea19f4c1c82a301a602cc0d045fb9996337c6e88a0e816717ec5f0805901660a8c06986830d1601f43c189ef07960a94162478380d21c0401f86ff015e1e0c94745fb8166016437f87010bf601743c1c5a1023102ce02c82a301661e0c08480d30d12058437f98d503411e0e0b087010c1a1bcc02e81290bf651441e8830a81670a8c02c80b300ba0f4c2fdd61b1c5e036c75c40b3ac120a8c02c80d30d16009c1e783d311d9017601f860d0c16381a02cce2701be01642fd805d1ad234340598eb71ca6037c75d854700b639d406987ed01be383c1fa8a8b167502ce02e85fb1ad2343402d86091ce602cc5f083d31ca239fc7508e7b0a8e2d3a059c05d1ce617ec6b48d0d00b6034c5f0878301661be4379876b17d239da059cbe10df239cc379876b1ad2343405995fb0c1233fc6828ced1c7a398a5f4c6091cfe3a04750874b1a0902ce0598be88f072f843c18dd31cce0c7c7574dd397c20f2c5074dd19c1e0fd418f8ea51d5a3a8c2a3874b1ba535a637c86ff1bf6158a67dce0f1c1a14cc5fe8e491c8a183c6e94cdf9d9a0c7c7554ccb9c1e1bcc37c876b0c12337c7068cfb2976332c7844cdf8e021bcc187860919ba337c62c8e3d1d9d33ee707853317fa3914676405d80ba389a665c60f19f517ee02c80d31c520a8e02d8e8480b3389c02c85f100bb038478240599c4e038437c86ff00b2158c2e482a31e090166713805b1c2235a402e85fb00b217d472845fb8bea39fa02ece0f07ea1a2433e84ad0bf63a1202cc5d901be035402d805900ba383c30485f51c5a39d473d8e7319960f8c2a38ea1083a35d46e8885507fa223c2be4d699c22389c070805b1c1e0fd4344867d095239f472c8ef31dfa151c2f78efd1c1e3bfc240852f1ad1384671380d501c218243058d0d0862136471b4dfb889657f23f6c1610341076e0b0963c816705842fa81a080b7037406b805b1c4638440598e132d9a05dc70a40b381ba016c9908e231ce6389406b8e111996386ca2e8e210c3a076c027931f0165076e7078609008629ac3078e188167037402d932101ae38447118e1502f6387c148970480b74c8407280d31c723a74059804f011e332c76c8ea900b6076c736940d02f63b820edc60d28a23a4ca948e472c4e08dcb64405b81ca38e4306932128a23a4c74e8ccb1d520694027803f011e4a3c07f80b300b2016c06987ed0fe21f4c6fd8e5903b6511418f8ee1078e3b2a6fdced9007e) (q (ReplayFast.packedGroup 6 0x27ac4b386950d6600fc02292a30762243cc2f88c10b5a5d6436e47ff93d627dc01a842d12321ffc4d4838713711ffe4f589f7085a24643ff89eb13ee10b451689188fff259c4ed94b911f246e495189d50ffe28024edc9db0ffe29224dcc035144626e44ed87151429288e01a807100de01cc03a87132bce28564b38ddd11f246e4951892e93ef00fc0218227071a56f24f5c9f7076a27aa4fbc9670d6600d44da89b90e2616d44fb93f1135927de01a83b3135927ae49e894b12ce1acc38985b527e224ba32ac3ab0ca9279e2d984f12349275e48b89ac934b00d448f489d8e62569a428c2272c45195611094a68a530104021837f266a4bd2216c0410086001c1c591de88030e5c1c5898e87cb0b2451e43bda56e0e564058dca806b0e5401a894b007e01141de85ad0b6a16c429a853112aa24f425185f123110ef64a58967077a0e54389970b125d09261fe85b50a5100d64a583950e260ef401a8249122e24ba124c0351232259c1ca8da506fe252c38983bd1bba23e48dc8de1125d00d601a8a15126d00d601a8966847b01c4037807300ea57a201ac42d077a0e5435986a312961c4c12487490ee6010401f8035008a3c9c8088e4b048e090c11e90031bba3fc448083cd07a222f446088c71ff23f8439183e508f207f40a980dd0c1e11042008851109622743d98c430ca9266e8f991b931bd10b602080431fd90e564bb895d085a092438e838f0f121a9c1db91e314460d544a5893d07fa26944cd8394934b50a41c782490e3a1e24353893d00e201bc03980752bd2252c1fe8043008a3742216c42d126d265e48788c12e1110b6497842d12cd264e00393dc885b265c216894b0492275c4d2899f0e3a1e243c586a713260ff44cdc5bb132601bc0228075133614544efc4f1230d275e4eb83bd1bc20ef41d3807100de01cc03a890b239255fcaf449d7849201040219334932f0ef4359842d06fe265c1cc98711349265e1bf83bd0d6610b44cb9871133d265e1bf83bd132e275c4ef8a531349277ebf983bc93af1accc388992932f0dfc1de86b313ae22ac4cb98711311275e1de83a70e6655824cbc94b07fa470c48c442d885a25da48bc7331bc51c8e35986d88c0f1a4c36c4529a86a4c5c8e143fb8082010c521433b80923a3218ac71126cd09261de89d712de1c244cb89eb049227dc0de8a192852276c8e6838703720ccc1648dea849327ac4eb89970d460ef44b787090e4e09c401a8315122e14a44f88385304a240447f93190ffa22bc1fd8249140a1acc32397fd17a21d3c943815714a909261fd88af043e1c9c3b982cb03724d1419d93cd049262b2294c31513d6265c4eb896f285227548e68901263252243238a04862b265c4eb807100de01cc03a83152faa50a44b783bd037a24da18ac3bd12de06f418a9429126d0c564eb896f077a1c9c4f586030ee64cb447f8529062a240498c93cd132e29444f4431592de0cc44f589d7077a1dcc39389970c06294438482c7062a1504a1389e88a5325bc4f589d7077a4cb447f88af0ee61c9c4cb860314a206f438487770c0e1d44bb1852911be0b1c53a85410e46279ca2f89de94eb01c403983532852001c585945f143914a602080450a52149c8084a51a39a0e1c19982c92fd527ae53a89eb11f246e41de896f14a22a344f588ff115e0ef44eb896f0e121c9c7038751066624ba703c9d7132e0e1c039807114ea0d4c4f588ff077a25bc38487270ee60114497881506660b24acc82f10a663b22528d84b14a12a364ea89e90766297253ac96f285229d252ac2b114a929d65248a01066e28824f5c9d7132e1a8c4b78709239a1df41c289ea945b01c4037807300ea5f524f5c9e3285228824cbc96f077a27ac4cb8a23143206f44fb49eb93d62856511891893d725bc1de8a1506fe36944f54a1593ae25bc384803f008628b44c782230576289c1348ddd0d56240450a97af144128b61de89d712de1c243938773037a262c6d28a05072e37744ea890111fe0b2c50093192799276635986952b4d275e4bb89d913ae10b4529899293d738444c749d993b22a3451689eb141a2a1cb8a8a74985f1ccc8ff4a31a3725ee24ecc9d7007e01144ec8a330d4e11a42de84ac93b30ef44b78e251c5a28c438580410086387c94489d9061230bc7034e1f877a01c402180750b362ff4c738e071c3e43f2703d4291c0d28c6518957d13b530be1988c2e9c5b252c7128e2f03720b844b7807100e60d4c7164e2fa51224f2716c0710082010c03a859b17fa3fa487582e921c538964b783bd071e388e49b81bd125d387e0dc89db077a2ff4c7389e894a71a9c2de803f008a11a425649d792ee25744b7842d14a60ff403880410086011403989d713160cdc4c79429071e0d4c4c483331fea4384176913893af24bc52983fd077a00fc022807300ea0cdc4eb94290732289c33286b30c8e38924ebca53066e0ff41de8071007e0114039807506a6388c4eb838f0cca27a470f86b31c4b5dd47ac824522ad388e0218045066606e48704e21807e010c02290e11ea2090c8904395944e0e544d04a53877a294c4fb81bd143250a44ed83bd037a28645248a23132e5c545284a2d945a0ef270fc9e30c8e27a270dc04926fd28b650681bd285228b270cc1b92fb138568e08e13a3a25ee2708c1bd131535a6ae191c294c7) (ReplayFast.packedGroup 6 0x3347e7401784e6263c11e88c5006a0104021827500324b8c22e801d002e27344da89c30d2a01144e3872920362914880401788ba006c0398035131e006497181e9019a005a22ec98f00324b8c03980750cbd03368c0827d223900764c7801925c609d4139891f003a011453e863b14e1011600c8045131d007651a863b1465005e00c801700de00d44f580cd1f7a006c0398035131e006497181e9002e01bc4f580cd047a01040218f9d1f263db413b82ed05d63e947d983cd1f55006611e845d0592263c038801902720ee41d08275002e01bc01a89eb019a231403a85290a2600744e689b7137e26c438a869509d20e0c83493c503063f2200ec01d0ba2263a00ec07513d6263c22e8071003204e41dc83a104ea00d400d801d08525be43d4452988ba263c038801902720ee41d0827513d614a42e587a913d601d400e842b006a01cc4db89c3137a105c09a89c10cbe41823d4c9eb00ea0074215823d059223143d48b0b149a2a0452f87752902146439c8833147a29aa3d4c01700de00d44f580cd118a1ea451f8a650186105c09a8f728f53076439b86b7047a0b244f587710e2a278c50b8a19143a1464b2b445d931e0ee413a823d118a00d450689ad13d227c213ac27508ba281213ac27514da263c31c893d12ce2ddc1398a37008b27ac037803f008a01d4b90867b0d0a516425685ed0a25117601a89c5131e09d431c893d14f6076439b88c5150e29b434d87710036005c00c89eb003a28e411e83a10772289c11087a9290109d64c789eb04ea14a453d807300ea197c00e842b0036005c00c8a39006a271403780cd0b96298420b80c31f8509d6536801b002e00644f5801d147200d44e286c300de01d42898045007e09cc51b84a30b5a23145438771006a271411e97d9037226844fb86ab144e12a41c1822108ba4192139c9eb128600d413989c509c61ad446289cd0d42117c037807513d611dc287898f047a006c0218073145a09d4480886d118212dc36b84110c7225dc47581e9138618748684a2d808a461a13ac6a10e2a1df43bd848104e925de01a860f138109ce4c7827312ee13842e38a6892ef01bc03a89eb08ee143c00b8035019a5a9a139c273097323144bb427389c61a5c037807513d611dc287823d0082010c02287710e2a09cc3be877b04ea120487882ed201d09d6020803f00863c941768f3e84e7138c34b86c308be01bc03a89eb08ee143c4c78017006a033400d8073120223e443688c10dba1b5c31c8275097238d4208983111d609cc0f48f9a84eb138c34b8035003601cc13a82793062079c7534a238d1a12a2510c7151b9527ae2e9898e93d31a54c1049e38d2a276e1d1970e93ab1cdcba24529806a006c00e80750a5126a69ce8c7892bb55fc0dc91f31025249e1fd803513a218e431e979113852316493842d131e55f42e988c5126d249e11e892700e2010c03982e112ba26a44ea90ed05d60d4c89d49d592ba0b844f549a992ba0b844938071008201cc4ed900292bb0b844ae49898aa6164a4aec98f2572006439d89270e3a1e243c5867d00360b7c9e94955a24e3d3c12390da924f0e64493493d806a006c03981e72f21247e4b38a62918b1dd44c48035123e25744aa8943118a24f24cfc71928dd249e1bf839b133e263c39d871d257200d448f895d124e24dc48c82cb0d3e06e440991f3134b4c9c497499f87362624038804300ea166c4ae896f12aa252c49389190ae606e487e4985806a088410f8984931f0fec4bf498987f6171c4bf49678c8e18f453d4851806a006c00e80750b9a14a636287410b9610a4adf43fb8a520fec4d1885112dd0fee48c89a507f6259c4c4852912ba087434f81b9144628b24c4c9e9055226224b3c3fb124e01bc01a8073058a14a4020804312ce436c7f882eb05da448c89383c1071e4cc4894496792ba01bc01a8073058a010c92d485187f614a44d2803500e201bc01f804300e61d24428835312ce0b144c7838f135229b44cf89e305520ccc88f90d7048e3d224d4c9a50e1626a44ea82a92e2626224eac07300e21d241a9803f008627a44d081b9066643741228f38935301bc01a8073058a2694951890d115e01c43a4835307621c9caae89e913420ccc4ea496790a206f44d283b10a521aa41cd97872c460a9c11389672aba2882428c5291c460e3c4d486a910a126a67118529134a1b041fd872700e601d43a48665071e26a40378035058a2814500803f00861c2c349864721b2565c7a6912505ce380a4d4ca050a520a9c4d489a50552262a1fdc529134a1b040208043073251e4216830906620fec393898f140a28044c5870b0d26191c1549596931f26941d881bd144e263cbdd8a2087f714a41fd896e9487001c8ef4a2d808643b41c789a50d82257449b8a2d07560b2c3ca89d70e3a1c944094a2d934a24dcc1e896e944700fc0219358942b09147a149eb80e201cc4edc9eb06a6276a4f5c04100860b9c1748fec93b7010402190e705da3fe2294c52912ed275e16594ca93ab1c2c0218e2121ae183c3a749b987fa46224d4c39b2f0d268e38e91ee8fff0e0c32a45299372259c3ff852913464b2c15489a913e1268e29487ff137200d44eb89b08a5300d448f87ff125e26e44b386b3007e010c1d889a92dee0a9c1bf8265131e06f429489a293731c4c3888a489353)))) (q (q (ReplayFast.packedGroup 6 0x5c2844c27802e5aea602c01725d52fa600b92049243005c4904229802e08a228fc0170a3d2f8600b936e951b005c9cb4a89802e4b3a050c01701412a1e00b926e9503005c99f4a7d802e4c4a53dc01725ed29de00b92f894eb005c8d84a73802e4b9a538c017236911b600b846c88d7005c2354a6f802e4a3a536c017245500ce00b80328107005c0414241848a090478c4419886a1062535cf55048643b2534c1ed281208343b64a658c061c6416488dc94c71bfc37d86f514e52986c6e8ddc94bf005c22b92d889f34ba40c48181205d03160a5854709663b72054c08701aa1f043e588730152031415484f892130e9448449b5821226d24d6c04d135929661d7946490a305a44284a5581ba4c2a529c04d1cd5148616a852094a31a74be242398d2608e2526d7bf19b5292638a97da93e31c444f84a458d3e3b923fdc21f0ff50bbe1c082ee947f056c0d04a3982b658f21f8c68507e128de3869440946b16c46024a338e1256b2517c3a324b126fe38589be801305140044a2d82063bba264c0ef099128ae21a936a80e30b540384a2781da503250ec28d19fd28661dd8c26942f1acc6154a11800e4ffa506c00727e50c2e003830a8623001c188430d800e0c32504c0072be528163a098769403001c9d149fb8d265cfa4fbc09f247127c63b8941a93d71ac493a49d5800e5cd24e8c5432a0d27363b995fe938f1c6499249c5800e55b246dc71511b5270e385956693831c9cb9249bf8e4e5c9a4dec03d2ca126de34b97a48037005c22d821725f10026080811c800b11f400487c1014e0014007801a936b0584092942902e926c60038312935b039494b41cd839a2c2456781b921de073c10889a5841e0f5a0e6d1512b8207348779741048244a4b6491ec93430e1c572498b8f4e472416595570cde0d7a483c90726c9259e436888889cb005cbf892c4804b25ac4ac84e500aa013c237894b004a01b4905898313164b2448887ab127e13c44b385af129d263e6c8894e9317139402a804f08de1374363896293131c743c74985a0de3f340be90cc92ff05e47bc4977b0964cccab2494b8cf619fc26e44e589ca260a4a1c5af07fa4612272c94700aa13944c28943129612cc860494b809e3e324a1c959128e13942748943129626144bb85df02fe4aa448587a715124fbc537497792ee177c4bf498580d2019c0d0497f80aa013c0288f710966409a4bbc055009e0144ba1905e9287250c49f496f8302062481444e592de01a4033805103421394834496f809e3f224a1c959128e00940368477081213844a184772c163d8424091869287013c4a14967809e01448338fc702fa179a4a5c02500da11a4353920a92873f1c02a91a509664662272c17d218902fe22f84e5017e12ea49ecd91101662aa49bc1a517d124be26d84d50d1d0c3e003830e924f155ca05491f82ba04e409f85612a79246691184db2d6d231600b920890d7005cb3640ad81ba02b2428d2ad0b311ea634986951a01100e1f1843508051b9e21e803d01ca054c3d94661806e03543d844c98992032a31fc0dd01ca3d822a0d6df016a09840494529809a15d42b3966e89731e148c1445d80f601e4331442d8c3e21ac25b4401802e1bec3b296b504324f921fdc7090e2a323a13ad16f1f7612cc8ba427382ca2f8211ec6930e5615bcaca41e98e5615bc5e840cd8d6a230443684e327ad01d615d947305364954b604073802e4b949584071800e0e44185406f89e2138c69240458e3a18e431d876500871cf45854041802e03ec90292eb0ecd00fe00b8051262900d600383c706120c3410781ab03910076a5b977107b5006e01e847d087a4eca00bc3fb008a007400b80cd145d005e00b801d058e1504003980d079a0f0403980350036079c038806f008a00fc021807525c6198449782cd136228ac2008b0b0c7a07647a290d30486440a00ec4b900de1c4434d803503d209cc11e89ad044200741d497e6803b0fec11e8a1103d2010425c837f070a00744c5423d87f625fc0f484b904ea0e1411e4275847a01041bf8919003b005c003980d0dfa00fc021801d078e1e8c33d868704d909ce0f48071008a12e41fd8a59129616c413a85c713f508f60f4806f09724cb447c91f3047a23fc4578041066201cc01a801b03ce1c44993872d124e1d3a11ec071006a271c9938a088083011449b801700860104184839706fe12e4037898504e608f213ac071066e25ba139c01700860104184837f00e600d400d81e700e212e4037871107f601d41d489d1135a271c4e286652f224cb4c3489c2847b1b9c1af407187f625fc00b834b26361bf4003803500e2006c0398075288e1d9c32f96f910a226220f4c045126d01be0228937002e0fec01a807100de010400d804300e601d411e81e914ee0e5c00e81e714020c2415383a306620d2cb918a6d2f221adc4ea8a6a83d324640f4823d0972005c1c2827326360b1c13a86b7055210b446791c9134910b600b931b0dfa0d2c003863f0db109d625c823d140a0e8cc2b8a4884e712e41c2823d006a006c03981e704e6233c13a8a05264e20e4482877d0e1229c213ac3fb00e201bc03980750d6e0aa436c863914ee29c4bc8891e84e712e48e487a7264e1df43848a08847b00d44e041e99ba612e2066c2cd142101162168016803b005c1cb97868033) (q (ReplayFast.packedGroup 6 0x4eca612d17d06e20f2484981772191308e38e838f0f121a443c585ad13462efc0eb86b312221eac48788c10ed24b042b286390db20a9c1ef81950bc930366348831181a2c84486881f121e201c98c82e11346308c5858cc303ae0e3c39981cd1b020edca448c250c720aa410e92c12d6622b4198817d0655308e4188b21121e201c98c82e11346187c57f838f19825ed40e683b7184531a66068b2115fe1cfc39286fd10622434443881f121e4c641c793df18d2187c65f8cc098d335ec6ba8cc31c0e35aa606c831121a207c48793190e3a1cf46068d1f1b06075c1c794890f12331431c867b258218c419881d10651303634c873d1062243c17089a30e3a303468e81d7071e1acc3c481cd0cf60edc61182a9043a5e4a606c73d1062243440f890f100e4c648dc82e113461c740dc8cbd29120dfc31c8789258219ec198834f0c62073c0e888d3181a0ca46558bf9076e43ba194c733065130360eb8d2124263032418cc691062174c5934d198c7660d265fcd7314b2308a65ec69f271131a6c668b2090633ae44188d5f18d2512465f4c699afa075c6bf8d1b2426087cabf8c21106a0aa4403942090633ae4170871d18d20b2c1c0957f23e620c46b18699197a359c39d93891ac132f66b186b330e232f2418ceb905c231a47648b21164e13a435a9213156e1a64abf8835118220c2634cebb1d92075c68f8d2124261cec60685d11a3231a46558c45843a1ad462280c30822105c8af8b0b03a251a2764c6bf319a49ec3998cc49d77358c68a98cd03ad2f0e5e1921317113ae64d18a9a923b18e448e4d69859660d4abf8639106a20cc3b69319102a0cc46b44eb7805e00c416f4eaf810201f42c94c6999560b246344ead98da0b246574eab852e4d343474bad874a2bf25c6cbad07462e32754c3ab074e2e12753c73128c53a9638a838319f93a8e38d926c9d4343a489b82eb1ff53a761c78dd29d270eb48df4e8d85ae072273dd4b520b139de2278429005600bc06881411ef539d61009304991f11cc64748fb8bce23ec3c04e73a39e378230fc63b291115163959273115e51ec30f85450e9939b60e4834727b139ae38697cc8e9f1c2c42988af0c261d3c0da833106152f965f297551785398e199872d0ea1398673081e69ba7374c1eb4e598e7a4c644039489285a3964730c20b041a1d9a72cc1d103ce234c1d095c08ea718e420896d68b470edc8f141d7871e168c0eb92b90f161e34390871d0d222d245578b6d16f62dfc57e81b90c8e0ccc396875317fa15ac724c5c316ad168e95c85a31691320e1db97508b47168c95c8b6c8b4716f495c8b2707fa16ec5b181d70e3616b42d18aaf238622cc4328881090614e459c85cf16ad168e95c8b7b13464da45bf41d7a5722dec95c81d716c62b941c9c5bb1bad075e72c8c832572075c2d78b6d15ca0ff438b94291bae0e4c724865d0b462bf40da88a9141a52945ba88b30e8a220429c8b569cb34ae45a44c83a5720e3c7298c8325c216841c94e53871e5bc2724c38f138a0e4a723d779121d391635386a91eaa5b7c8ae4e3d8b5e62da71cc07f280108661098219061d38de34b84f131210e561ca98aa98931ae43598c4897db0c048fe43ef88aa0fbc2054be397c60e9c1d88bec9c6b085410882649c5f0c2c16b81e6892f04047774409892e1022716c03701be4af2712c0492db610e49be485981d62162711c0e12ce1388630284172401262e1c1898a9c3f2c241c28b6a9c2359cc23e951e8a430e2c29042b784060ada703c1350b29380e1eb820f061537ae39e833106a20d3c19481d10c6e18c4152829d01da29b25dbcc73176e52246a74de3857e23146e9c71d25821da400d83d89ba30e6456f4db995562b84abf8b0e9b4b0e3c9444d9382ae58ea50dc11b06620c32103c2072f65277622c85148ea71c2cac8875293330aa4bb54987807600dc4c38f3b1332286c1c089dc9523119c1f94a8d806e00ec01e80391fd63c842508fe4950b0ee49f195a094b71a546c998aa92cb1c544b24a578d363692523d10121f2187486a49ff8e761da24f0cf2d1ec6151c7af49cb812205d24c3c03700763cf47a085471e512586228850e88db0b74236495b91ca4a449464471826a11c490342f392c2256c4ba82f30b8e25f243dd24b2ec11856153928685e70bcc2e2894085e725b430a8961130e27fca24890d148e1cbc389887b0d721cbc01d8039102a49cc30f86390eda0cc41a582f313c1261e20b85c314b521ee01e80390aca161c52d851924be21ec29e454f910e14642a797ca923b0cc43b6454f8646153a470c6b9240d18564b0896d11c2256c48e8a8524262a4439786930c2a22ac8dc86b924f60ecc505491d939600ec52b8a8514161c5c45448e1930e1a6c6dc88ab237225842e3891d11c225f2179c2c905e526761a8834f151a14242ff498d8ec60f7a4c3c9610d3636e4455921312fa46e49644965807600e41c1984492b725b44d1871d0b76375cc43878b0d220dfc1c7895b007600e44c3899d131a1c6416598411ba1256e01c8965126a24944ad863b0596291230ac03b007a18ec30a4dd1807600f438c86189b7300ec01e8da58e221862692d62705da1fc43e9800899ff0ba4a994017802e4bb266dc0172ab5323e00b92929887005cb474c2b802e36e2115c0170455109600b84248a13) (ReplayFast.packedGroup 6 0x7638e878b0b760072177c3b3173d00760d583a10e3a4d744d1801d0f1219ecb90862f0ede12e437287cb05de14dc31d860f106218041ab92de8c1f0e0457283a71599180638e83a126ba268c3c4867b2e4220c41ab91872fae1d9439e8aa68a6f268c88091a71ece091c418835797ca13c41d38ba885df26544d1871d0f1219ec1d097210ede18bc25c89a5057e0af430086e506ae1dd415381ab26ba007434884df1c72546c22b84510d721db439e833105de44047b3918d0dbe091c4668831154e11e429b42ef8f960d6431d82ef1eb643dc1238aa685df183c17747cb954a0e0456d42efa1fa41e40928fed0a660bba369c2470c1e2a9225cc76f132a06ac1d0871d26ba268c00e90ed1eaa459401d81ff0972546c2858b8d08ae112c2288433096209c43b6916122b645641e9804d216a03740aa950900ca1f2c42e94d12c923ed4146910c89731dbc8b283a10e3a4d744d1801d1eaa06ac876862f132a1e2433d972122ba291c8ac97d70eca12e439e8bdb17ee18ec3698aa51bd261c46794a4788fa183c6c283a7198112e638e87890f161db41e984b88edf18bc1aa89950e3a1e2433d83a12e424d744d182170ede546c32f873d2f7a378c53d8dd329f626948c18ba28edf0e843b78759255a0f623b7c3a1132a115422c845b00da18e4317871d0f1219f43c58dd307a62e1c5238703312e0d640d583a10e3a4d744d1801d0ede3cbc8469091048e11f44184a478c72116c22c8455132a01b41d08dd307a62e1c198871d0f1219f403f96531346085c31781ab26ba00743828a47005200b453b4b878c5e0d544ca82a707421c749ae89a3003a460c8ae8f5522b211f45c44a7793461c743c4867b07425c844ca82a70c5e4d741aa869106b205d453b42ef86aa2d241d382ee94ef42347ed90930a662f0a523c65706aa0b7c0f580ff022204543b78a7706b2291c7974a7788aa116422d8749230645648b0886f2005291e1ac824720f63f6c69290228edf43b41ac90788c5f26541d0871d0f121a0433f8b870c0218bcae083750dfa1c0c16e8de3148e113c22a83f30edd291eae08765267a1dbeadd80328d73277452f87648c5f26541d08b87057e0af438e87890c0206ac9ae89a3003a29dc1a888c50c5e277452f84510eca1cf458586b92202576458646b98ede3d6c35c8f668edf2a64123915922ca1ae63078b088c5f06ac1d0871d26ba268c00e862f1ec243ec8ae8247153118be4ca83a1170e0afc38e87890c0229dc46283d306a20af415381ab26ba268c33d97210cfa1e2c0378bbb0d721d6cbeb8c430c5e252c2d08b0b051a1dbc5239895176e183c6a38d1d09e2353a5dbd0cf212e05dc83846b993461c743c4867b07425c844ca82a714ee2e1c15f8601118a2eec3b28b130e4a1cf45858b090d720e844ca82a70e3a1e2433d97210d22268c3c9890f176e18ec5de4bbb8e3a1e2434886390cae2c4c58586b90e5e1e4c4878bb7a632230436c8bb694ef26541d08b87057a1c743c4860107b2374c39e8a770eda4ab49404a77a55a29da5c3c9a30e3a4d741d08995171a06ac3c4867b2e421a045c383750dfa2eec035834f1d392eee4d1871d26ba1e2433d83a12e4206ac4ca8b8d170e075c6068bbb156a0ec45794c0d93461c749ae87890cf60e84b9081ab132a2e345c381d7152e2f8e1d88ab49777268c4ca82c5074257040f380ed03ae06ac5dd81b91f2a435413e865c970f2e8c5f18b13170e30340dc90fb161a13c457f4c0d996a30525f1cbe318a9285603d8a14971b56e4a8d8a1581020b124cac71d0f1616841d0871d0f121a041bc899480df01bc6948d4880df01bc68d84e91a2926565c683a10e3a1e2433d9721134626545dc83b31741265638e878907420f5c1a883db03564d744d1801d0cf65c843c585ef034203ac525899521b628548764b8d8e3a1e2c2dd8b8c97f341fc84886d5212d2e361d083d707b61c743c48b8d149603acbcf4b8d87421c744d187890cf65c844d2912707421c749ae89a3003a06ac3c4867b2e422e3453589a586aa26925d7c2411f1e090c78e49a5975e2f8c56641ab8742268c0d581cf069e26920d5c9a307420d2c1eb83d9041e072401681ab2a5a0c325fbccf5074e37ba5e1c2ef16920e9c69a86b3074e1ccc6988d17256e13c472342ef995e33745d282ef18b12ef657b83b3074a075c6ab46018d0219ec3004bbb87660ed45f54baf87022e325c3cb8707622e825c6cea917192e8e5d18d4d19f20e8c6204ba39746304c1d88cb297470eac1d38c0097131c749ae852718fa346c3fd8d78932b26545c2c3af07520ed465d499593220e945f58b850372300a4c8cc1d07662fda021c6990372204c30f80428a4f268c4188baf0a4e0ecc0eb483193462e8c1d383a317850f9e418890b07ce268c8e4957f15350f9e418890f07ce0b1c164852719564c6438e838f27be1e246628bf90cf6330472c861f1985149e4d18ba287cf20c448788bd121a268c6068bbb177e2ebc0eb838f0ee62e8c55287330e3228f41f386fd0e7a4f7c5de970d17110f9e28b81d713462e8c399871d071e1e24348867d0cf62efc55286b3121a207c48788c1117a4c643828c2306620cac19481d107ce18c45de863b2e1a46041db8b8887cf2a944c88bbf132a18e4a7d86110db21b5c1f381f501ce13cc61285270296))) (q (ReplayFast.packedGroup 6 0x2c0c5a182cb0cf22d241d685272afd19e690985d515762ca41d497972646524a29cd7f315d90bd607580ed07b908d61d5954c836306c411a82f1804e0b7a0e6d7f319b9069e00e83992b6a0bc456882f1003a0e6456f8539003a0e640d395b505e21cfc38e90f305ea19e42ea838f06fe2b940e68ace8cf30ff42ec850b13be2b7a17ac2f1003a0e6456d42f18a721764ada81a70e7e1c74879876f0f4a0bd427885cf0a160bc40dc83fd21e10bc629c85d92b6a1c740d387190ede1cfc17a85cf0a1613c42d782f10d3243cc10f8775165e117c35a8f03230e19e429987ab311d0bd639f87a50ede069c29c95b5163a06e42e785d90a162c5427490fa85e31dbc38c82cb0a7256d40d3801d06fe0bc427884e9163a2c5452286390c76109c58f42f18e7e1e943b78719059614e42ec95b5034e00741bf82f1163a06e452286390c764b0458f8c9d084e142c7f342f18e320b2c38d81a7003a0dfc17881b930825292178c2f125b6007429c837f0ede1c640d382f516da2066bf98af285eb484c2ea8ac126822cba178c76f0e320b2c38d8539034e1cfc00e837f106e206446b957f05ea0bc40dc8331258218e4ac08b6d24260ea456047a5803a0e644d181cf2b1a0d3c960476f8a7256d40d38b2116ce06e4a5288b310ca120cc3a47198a7256d40d3801d071e0dfc57f8b0d16121cfc38e81b907fa529470788b3116a214caa78865103623441638483133e2c0419885d525822c4c31c95808a7300741c785390b862c1a29cc5c3003a0e6456c81a72b6a00741cc837f13462c6c165873f0e3a2d6487981b907fa0d5c19892c10b9e5634285862f21e1149e8e598cc890f014c1068082839b5fcc56641a7834e1cfc00e838f13461c7454c8a970eea0b2c24385bf1176161c54d86390ed20f0464e85cb155e0e9c39981cc890f00744d18aa3071e2a6454b8aa9154a069c39f871d26c643cc24385af07fa13c429385d1155d149e707837f0d66462cace91870f0a086c64987a50a1512e616489ee890f149c1f341cd954a43cc301871707fa498c8029167207e22aa0d3c01d0732268c54a401d934612e400e8a951346007455286030e3a1e2c2dd876f09721e2433e85ad26ba1c640d38a9f07fa121c55081cd0a3214e454b93a910f1121e39f954f21e64ca4808915905d20bb48a082fb21ed073638e878b0b7600743b789a3154a1dcc3ba81d7176a2ee49e185d31761069e4d1801d0e3a1e2c2dd8aa2803b1c743c585bb003a1e243488995039a069c2438b07306a22c439e95d2890f26540d381b9003a1c743c585bb26ba0f9c0e687890d22121c523957f116220d439d9319294a2d22523c01d132a07340d3871d0f1616ec9ae83e7090e06e438c8a4707fa529458988b30ba22204c678b04948f00744ca81cd034e1c743c585bb26ba0f9c24384b91a6a34e4909873b0ba2303c2e98ead195e34bc6228d22890f06e438e87890d22092c5868b03294a22ac45991b910ca62ac2418b050b9e2c02125c1b92afe22c441a88390e4a4c6448994a524fa2d0a0d3c71d09724d7456881cd132a180c38e878b0b7612e43c486910b5a4d741258ad5159e2b6438b83fd0eea087c27889a5090e46e45238ae524262ac42e981a715a5291e27886b3315647e456b85cf15a526968ac97e322b920c628c8c2e849712e456f41cd932a1c743c585bb097200743c481d704960a9c4d28a47039a2b7c0dc8af70e6619745a186c110625292523c3b714ee0f5a0e6c24b05520d5425c801d1346619c0e649a584960d5438e878b0b7612e400e935d13460f9c64082a917de0edc0e6424b8e3a1e2c2dd84b9003a4d7412587f987ce2b4223cc73d2581092e0eb8773132a180c38e84b9003a1e2434889a5148e1c640dc824b15ee2d0c1648733294a22ac45987bb10ca1464241987516a1092e38e89a30f1212e44ca8691003a075c4d28a4703721dcc1aa86030d6613c40e686dd076e2344467865d10a61fe410e91c3237a11e41254a47959a291c56f49a583ae265438e878b0b7612e400e8ad903722cf45ae8af1294a1acc3998830932b1c743c585bb16b226540eb871d0f16007425c878926ba1a442dd89a514f62d9c35983e709e21b7446691b9319929ee63f8c99193e317c523c4f10d661ccc36e928324f9269638e87890f1616ec4ca82a7148e29dc4d28b6694ef1a0433d83b725664d1c1ed8a4b1116031c95688c4934b0d544d24a47854e26541aa83d7076e2d9c4d2c2a9156926565b3871d0f1616ec25c801d26ba1e244ca86b3134a2b6c1f38b090d220e0410f94cd22ba391423c97e322b1269638e878b0b7612e49ae89a518fe13c464c49a58e3a1e2c2dd801d26ba0f9c2788b58932b12e456d89951582484c5b6499596120aa410e801d2afe20d45b688070ba65acc0618b2e92bb13c428898cc91630b2c1c0895c9063558445547cb843e60623b7c4b9003a1c749ae850593460f9c5c945038a0a140c04146df870235a235cc4f109c22cca317cb5d1636138c59646019bea0d1229bc7170c2512e61a5871d0f1219f43c589a3035614dc18684b928a61db467882130cbe00b470545378dfa0b5c67892c0897306acb18827302ca00b439f81c91cda02042fc859283570d2cab8830904e650fa00ec71d0f1219f40d5801d069655c418482730ed10d5e4cf88b12385) (q (ReplayFast.packedGroup 6 0x8be1658775045d141639882df0a3211e416587750e3a16fc38d850515e62ba430181b928d914160e686b3003a0dfcc384479839a00741cc838f06fe268c57286b3159e2a54c388acc87cf159c28898aa85ef159cc5a98aa85e3522430f863908f22c2a16fc1cd169200744d18a9f071e2c0c1bf8538839b2bdc00e838f161a00741cc81a706fe268c0e68c8d194e2e7464a821f0a32521c64f8603185d07360d38b5116f61ce44d1801d06fe01141c78399281e073428c871b074e5fa448582df11c22dba16fc7390e3614641d3866b0eea1c7439e92c10c720b7c55286030f764d8c4559263177d0b7e1d3871d11622d9a0e6c71d17923714b7d883923e6244c4708dbd0e7a32f46db4045834e00741bf89a306620f040e6804505e22bdc16f82f71ba10b7e0e689a3003a0dfc198804507820bc457b8bc91b8a5bec1d3883912260b7cc4442f78e362dec5548b51043e1464617860316cd0bc690992e315ee2dbc5178ac4808b073400e83c10662069c1bf89a305e20bdc02283e724264b8c54b8aa7145e2a4a1f3ca9715420b2c38d8aaf074e49b2022c2f705e2073402285ad003a0f0419881a707320e3c1bf89a30e3a2e3c5cb83e7173e0e9c2dd9363173214142b3895c87cf484c97188b286af146439c943c85ef073434c82f1003a069c1cc838f06fe268c17b835707ce1c64166821f0eea1c6cbf98b5716ea1464a19883325a50f9e34c871d0e7a0f9c56b8b57169a0e9c45843e78cf2146439c83e70c0619c4c388b6c8cf31c5c38d8ada87cf0b3410f8775185e1eec5728cbd16d90d5e3ba871d15fa2bbc56685190e621c6c16583570e7a2bcc117c603045d0d5e56682cb0e362bf45778519043e1dd457a979510660eb41af42f7839a087c1788775003a0f341e08331034e0e641bf871d24265c8497186cb11760bdc5778af51c424d8c57442f78eea0b341ab8ac305ee2afc55e95850c0a1cd42b38519082e2374442925e86af0b343ba82a9074628bc9938eb315ba2d3c96b883285e3073400e83c106620dfc1788b4915da484c9718abb145e2d02178c1cd003a0dfc4d18539153d0b7e1a7801d0732268c02281cf0e7a07341e0837f0e3a16ec9b186a507cd073600e838f1606073400e838f16110a7648698aa839b268c00e837f071e0e6419881cd0e3a092e9b18afe839b0ff45678a9915ce0b241ab4045803a0f0419881a707320e3c1bf89a30e3a1e1c33d86910d4e5c8402285170df6073453b824b053a2c4c5678b0515322b9c58487730e3606e416487310c061eec409429d8cf22a5c5798acd07fa0b2c1ab422f8f764e220e6c01d0732268c38e87870d4e0114a7286fb078219ecb908691034e0e3c1bf81af039a2db45798b0915b62d341668ea2839b45ac0e68afe835f2b5454f8b0311622cfa022c01d0e3a1e1c1c783990cfa01143ad867f035d073656888b1153506be38280c70ff25aba063c02905e102e60d781ea808b00741e0871d0f0e19ecb9086a70cfa0f3c1e68351069e0cc40d38399071e268c0e68639045e1d6438282c71d6e1b7c05c804510ca2a8a022c71d0f0e1a9c00e83c1008902e60d3834f06a200741e083cd079e1c743c381cd0cfa1d64382838f07323adc36f86a7045e19ecb90868105be02e4522829d035e27b205cc9a3003a0e3c1cc81a7069e0d441e083cd079e1c743c3867b2e4207343ac867d0e0a3adc36f86a70cfe195cbde88c5018e4edc21485ab2c5e131405c80fc818f292c06385d685bf1c743c3867d0e0a1a0433f867b17460a740d782df0ff3045c2d546df8eb219ec2ff8459272a5ef4435850301de10a452593b6839b00741e0871d0f0e19ecb9086a7071e291c0e68a77039a1c743b2873d003a0f0438e87870cf65c841988399071e0dfc4d1824b0dbe20c456746df8cf22bdc57a8a9715e62b3431d82cb138d19e61d382cd16da2abc3fc8ae4849700741c78ddb1691073638e87650e7a00741e087870cf65c8419881a707320e3c1bf89a3039a092c56a8a9f16061b7c59f424b8cf22b6c56f8add07fa092a33cc67910632a645738b0905921fe61fe83568cf31c6c3fc86df0cf22aa23fccaa516da2bcc5b28b4d043e181441846798dbe0ff4553824b8c7645a20e6c71d0f0e1a9c00e8399071e268c5688b2115fe2c7c58e8d1915350116022917f0b5e1fe2022c5d9003a0f0438e87870cf65c841a783991346073c3538331071e0dfc5a483e714f607345d98ead1a6634d402289c6839b092c33c81cc94f73234636867919150f9e00e839907ce31ea53bcae9164e0e9c57f4a45803a0f0438e87870cf65c843538c9d148a29dc2d7980894ef2ba459383b1156d291e00e871d0f0e1a9c1c796b10819291600e838f169208d611a8b0293df04bc83a817702fa3dfa4efc0810a29141600e83990a092656399872f0e6233a245dcb31157228bc57548b58bc24242459cb8317362e3c5178b9090cb0dfc38c89c716b108be3ac822e906f2ad45868a99308e2c223fcc01d07321fe240dc4430b051e5607680828edf42bc8a385e122891c661bf8acd1ba22b3c57297f3152908be1fa95891c1e08ba352cb3d08ee43cc12581cd2d3619e6359931d0cf107360e68aa484972f246468ce11b6e1a941d3824a8cf3560446691b90f2a378410f8ba4834f069c00e8399071e0dfc4d18ad5153e) (ReplayFast.packedGroup 6 0x8145ce49f589ba27d2640c2d7062131fe90687a30cf6246260ec0e5183931b621e8e109707053c0a6814520492cc65c18b308f2b013c3ca4c6983063da25c4d0af217e2e2483b90c5029e2e4a605c3a518150d0618f834098bf317c8d3843b2325317e22284372335316662c80dd01ca3d2a62ccf3101c24292606cc0d1f0a03547984c4198823e1a622d0771f1a060c8174c4192de42da617cfc902fa41a2612c153028e3f4a611c04f01d2020a60ec0d71f9130568bf85df22ed048e0a68122981b037406b8f1a97f71b1c2eb4bf78bbe44ba509c6950e12284a5f7c42507e52f9618f963a97b74244862817720d12ec60a68bb09793053ca988344978710dc8ca4bbf80aa11240414bbd86aa0e225ddcbbb0bbe17848d44bbba34617748cf4bb9808e3dca5dbc0d901be3c5a5dac101026d2ece838817d1f9d2ec60a8814520552ea60a381551fad2e960268ffe97470a64a774b9f886658ea5cec4472c411b9e3e786e69737157c0a04b99868e380a5c9c43d260d2e4621e83e31c212e3633e868909510bf600382fd0e0902de12c80b697130134025909c970f44240fa9122970707e4102909a9663427c0fb90ac958706a49264ab985d20bb486f4ab785d20e22553d50f08052a2e0af8c4294f70814be34a77851a29ae10481e68fbf1f7c19e44718e6211c2525c04515bd291e5bb84f109d23592236c3b727be4fdcae0846c948b191cc1a486f90de14cc00580131c2128f60fa8201206512062408a3d1eca11ec7ad4a3d88fa11fc8c54481a30e3d8424091a4945f3e9c259912c938f07f410090da934710f4002495592aa4d64535495d837a2dea470c337165122ee598932f157122ce5bb833716851fee00e8af88a230b5458682d511662c1c3fd8b0f0a222c44abe8aff16124da458148b385aa1e0c16a8b0d0ff62c3c2888b110f4a1bdc2df8aff1612602c58147fb85aa144400e8b108a230b543fd8b0715ce144458987330ee21e9416c82c716061c4c2e18141160a1e5c09a8519121a399446f47fb85aa2b9c2888b13290a242c3d38cca8a230b5454582d50ba62c042a187fb15ce1e9416b86fd058e1e849068ab5097e2c2cb7c84110a2112fe0ec8417097d1fee3fd8ab505aa2b9c3d282d711661b1458581ef282922ce37e87a2916307647cb486591a2624a41bc4510a2920c61a583d890434a3457548198b622bb2409c73115dd1e963d28813075a2eb2409c7a50ff20e843fdc6fd275d1fe61d483a515651e9616a86fd15ce0ebc1d98ab5241a2c4a38ec939070a25ea38dc0f328c11c661c2821f0d464a541af46df88d649fa352c16701f221aa039c70100e519c6359859c8cd71a8ca5e459d843e0e14ace4539a86e4a8a288c0c3026a12fc0e897911cee18da25fc0c30d864b0c8af88210cee12fa287c14b0a8e160200bc04f002d04860a4810105d20482282c00d0149000623d843d01c213dc4398871109a1efc000965a89bb05440aa81571fb911e6344868309b90bc601c94ec85cb5ae4ac442df81d658bc26c974a853b03ec22c850e845f06a4147805308aa490cc3f846b2aed07362a38101261d06c60b48592835f53bc1068e2e834f384cc47404595ee0ccc5bb404380fa61f200ec71d003a0e3c0d3804324261cec022876925824e7c11789a3073207341d081af053a324c31c85650e760dfc38e865f0d8a06c43c386910d4e0b9416582df06be2a6c5528bfb10690b9633c8adb15ae2b34301851928250b7eabf88b110662d3457988870a3252a214ec07d0b8e164a0d7c1af0086011439d939f25821c743b49213034e00741cc838f13460a740d841af8e3a268c00e838f073208bc1d080430e761e1c34881ae83631cec38e87850bd6164c91d859d0b3e1c140d8868e853b0114021873b003a0734960863924260dfc3628abb15da4c9c41a88bd265e2d02117c04500861cec9cf871d0ed2484c0d389a32e4219ecc4385eb23f6164c03e81691aed073600e838f07322b3c02280430e764b0431c801d24260e3c1bf89a3106d010e23c81cd008a069c00e838f06fe268c172804305e2010c23c89a3003a0e3c0d38045039a0b7c17282cb0eea1c6c1bf85190a0a08bc39e829c8a0b1cc455298ab147a2432117c0430e620b7c28c89a3003a0e3c0d38045039a11e4172871b06fe1c7434c822f1031010e4d1801d071e069c02281cd05be11e402182e50e361c745578b5716da1a6428c850516ea1cf43b492c1273e22c42c98639074205a43fd82a707b9141630182cb0eea1cd4bb9861e85e32a84bf98aee853b1dd414e9795154e5fcc57a42e596262a6458298ab121e4c641788b08808711e416f81cd034e00741c7837f134614145898a99160a0b94585860500860b2457340438e6214643b9871d0e361eec455804316110b9600e838f0a0a2c4c0d38b050e620b7c28c87730e3a16fc57f89a3153211e438d81cd008a0e64304873d0ed24ca43d28b092fae180c0dc82f107fa3f9487082e51155141638e85bf05be11e438d81cd008a069c4d18775059614145578aa1153614643988511154e1cf49608aa50c726152288c7310a3218143dd88ab29a62a92282c47905961dd438e85bf05be1c6c0d38505164e2d5c5b683fd0a32180c8e188ab0f761ce457e450588f21c742df82df034e14145a68b190372529445591f3307d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369e0788da6976b05145da4e1d82c238725d4c14d17510b9610982e4881311442044a058d862812020c4570081367e1d7915e90a7214c9e646bb82ca491a216c6bb085934360708d0c856f039c15b47798e1e1de2629c1fd18a535fe6cf84e31afd32f665e8d691e4d031e2c480c70b9e142ca8b8f22818f173c0634f3b9f9a43340bc90949d470dac1ee4d5b9ab64ad2063c5890a163c3ca8b8f1d0a3a11a48ed8ea3018d3ce6850903902fa3e7a751d74f06d65fe475140c78e7e14748ed855708d20074b588f39214e045c0ba8f3b0696031a79dc51d23b61cfcb58801d0ba205bc234837f0ece3cec1cf82c7130a14441b08e909e771aacb2784ac9e73001c1cf976d2e610d861d683609e6b2c0c58385b116213cc61da83ad1321384670891769e531d842934d4d9ba63532759c705022e3aca6b0c5ab1ac23a32793c11728ce05d2293c58b31290d8629383609e4b15448ed4d5b872e356a791d5ed1ac93c865558a99037a2a5a78ec4571e3703e42894f198e662b3278bcb5f149a6172787c0ef30c912ae8c684ab225535365c18fe1215e431481790bd1a9a430401c820101ce0c7421b92529e130384950446788a6119cbeb493592fa24b40de89349d6b3ad44c14f07a7965bac92195709dff49f494187229def1a54b52437186e20efa77ac20f1dc9024e24e8093243932d621d8cb49de71acc4ca8ef1aaaa1b72777c6930d322a92772cd63039d3b8601481ad11d9369e6d3952c9dbb0d2c1ef4eab81b6039c7d348f79d5623da76cc0df01c244ba769d14d0daa451245dc8bb15d53b3e34a869716493ade0fe81f721a9303675b9114976f2edc6064ecd829a051c7ec4caf829a054c7fc4b9397062e4c51e9081211a08046574ecbaae601c2666cccd21692ece5d990ce980b171c60285909d9341040bf9128980b171c6024ebb9c1e4c1465784351de5301660291fb0ba6619275cc0d701ba3c7a75bc31f20c502ae17380aa9d47390c1ee4e9daf163a3674e8481162e28d458d4e2b85b600ca602ce2b0b423aec2348c05077247ec7468eb91c5530168fd97c11d1a4e9c39d8e2b0f461684751976f08a62314602825d07b93a3639d8e2b0b423aec74684a307723ada75dd2130ba638aca8591fb27424e9c75644bf875e12fa75cc091016a3adebc2976c9d6702441b681749d5b18bc754cc2f21893a8e8fd94dc9d3b18bc8d24e8d8f461684a884e77a15e40bc18f90a089571b548c3446789461a9c2558467081538ae2e38e2a9cdb1b547e74e65828a053c8234e2ba74e1644a05921323f6174c0678d7a997b476c25185232ed92e4e85f8f37215241dc65e8b9281431bcc38086ff0141205e40b8e2a976f038c5db4a6f809e54ec0478a6e9cb31aac1354e45828e054c8234e13a0e2410436a90689c231b548c04e0b864a0c7c89f4e09a0b240e418d90469c070d2c1854e0185d244fa602c3db07b203cc6024df99f9242440c190689beb138c59b4def8522488a6f4cd7717f205dc5ed89ef0daa41c26f1cdd320ee40bc0c290bc9bb73d3c7b386d51ec1374e6e9908b02fe408a6e9c17b2779374668291a69b7b36f47f844d589aa49126ded01b0daa4052691c1791f7d326e5fc8c9b1a4605ec36a91769b6f001c18087669b33469489986d5235d36168998ff10a6a44aa6bdcc451a7334e46bd4a3d999605dc51e8f2d1726416a6c1c6093136395a6c0c01d0b8135ee7c0817d204534e60bc81771ef5323654b932f152527be646907e92ff34e44f7897f20e935e632c80829aef48a48544d758252594c013921d1ac935ce81681891f15348e691908902ee415a511c681144535aeaf6942a9ad3128c015840a81fb121c14c80fc8173486c05c830e9a5f34bc69944a58cfa1a242524d658cfa1a242564d63861a3a341844a6f8e021bfc5374c27984e0c325dcc0491771358622995768b2f01b403485969a9b013402490269a7327bc80f425384be094a699c16b06a534be040951c9a532b645b08383160d34965be8b0f07062b82691c17b02fe408223cd5eb08f1348605780b1094d347e0a992509a3b00a40e54d1b8cfa1a2c1364d19af121b7268bc25504c21a3a5e3cbc71b322f1c2718d789a2b19f4345826a816b129c05a4c258cf660ba5c1cc25170518be31786b909d22c52682d6032bbd10be226842e99f31aac2554bd181fa597a385c6930e1656445e84cf599ee13a466b4cb7a08644dc192910698c732dc6878c633042301a523ca4716bd2f0634a8699178133ce7008e091bf133c60a68ef499d31c546ee4ccb807200f401b8f229967072ca788cb298b331646654cdd82fe05f47db4bb9809a2ee25c1cb831fa205247ee4c9b993605ec0bb903a993741f40bf901c8fef326c27487f698b3038c62c4ccb98b2039c06f8f34998b18ec3238d049987177c0cd4cbf8aa618da653cca703fa081487f4cbd840207d484d4a6f823229ba4b7cf7512de414265dc0e5088a4c12657c03d01ca32ba655c049195530960a68c24996b021c01b87b50cc21f0415480a4996718343824caf887a4c125e4c2e91791198633087c929a132ae026804b206d329e87281ff2291326627992bc992b3e9c83f81832081324e8548fa702fa4102646d0a902ee4102640d4ef190260aa645c4f91f7e42f40be9058800b11f4b3980050f82192c4268404973b) (ReplayFast.packedGroup 6 0x2e3a65ac20317723cac82e8cb51eed359e7c882e71f5135861d78afc9ab750fc37e91d49a9b36ec54f48a18e4e15cc45043f388a2112c1f94c23946a308a69cccf322e6177c85c45798af235bc8d54d13870a3c82684c385070e2b3a546cb11151a2df214fc29f077d33ce8bc91750bc242ea672c7092921332e340829e997b3c4c78685dd1d090f9e27885af07cd31fe2d785731c29317e40b84cd22e915e62bc8dad0ade159c6e44b939726458a5e8cbd130451c668e487a70e3131662ee8c45a09605f47d74c2f946a2d1c611c5b3162d2fe68be85dd21792f862ee8fb902fa414a5e8d7d12192176c86243f983860fe25e3c50110d52e4e8b085dd216926f65bb8adf15522dec4de8b0c971328f45bf4b31966216c42d98d6c9663361c2d78dc292bb2ddc586895d15ed2a366728b808d731ae45904a3d947a2d22523ccf71bda14e461f4a3d96260cdc57e49bd875a55fc8e5949e926f03bc28948dba0c641c430e90388f5f1a8c10f87ae902f205c0bf817d1f75205e82a81811ef11ef67bd8279207111067078441086a3be23c2c3a911b51d76393870f290a0ccca1146bb9bca0ff46be44eb90725a7a233d1992aa6446a20cc051009e322a14bcb3f153e06e456a40a18ba20282124cb49155e2b94593824916d9031e014986a814301741bf80a1018e2d745a184eb298909ee15c900a84bb1c4c67e8af6818f007402e8b7881432dec02ec05d018e18241e68bf50141031e2e782970aaa031c02e839b003a483420c40c7852e1aec2a980c700ba0e6c00e84192f3245ec13d825d1e4a5dc213dd7990aca119c6e88a4704f6639c5e346bb852e1e1402e83d10aae0e6c00e84190b42167c1448d7a8b374d241444295852a488a13dc27b1afe13a46b34527863a3fe2229c293051618da14bc5cf052d106650a80430b350a5e02e83c3079a0a5c20c82f50a4e4dcc9a485c12011106602e829707a2031c2ab8eac852f01741e183d1079a031c14b82f50832113422d84530aae4dc49639223299e009c14696310d75106602e80c7079a0f441e182972c5a0bd402792c726e6488ca678419052a0a345f081650b16057c6b485531ad6512c35dcccb1ba63a747598b311711149e3a18c7e852f155c02e83c307a2322a08cc28705261a3a063c05d08ae173c90740a9874a0ec44c8405d818e168402e40a19a0a612202ec5570152017472b8d610b9e3c7440b405d818e168406380a90c12196c00e85c1015257b422d923b31d65754041805d1ab60a5c5c6405d818e02a4af698eb1c52155c37f8701023202845c6805d102d028622d95d50df254646b080a084f713c46bf40fda22209dc13d8f9e8153031c2d080a901fa05a4b768c450aae12ce1e284ab895612cc0c281871ef512ce7c08189204512ae7df90590306422a232c0cb1af503f605480fd2f310db659c8b35160206f4575436987c610d420e40fd81fa360406340fd818e1684054875d0a4e03f42c58369002e12ca1b4c0fd052f173ca8640fd81521d742c5873f08b60a5c25580a90eba162cc4a80a908b60a5c32f873f0eba1aec3b1858b0e9227bc6bd855318463534a2f85cf0ba203f431b94590d92593c01580d081fb0da407e83be852f02a43ae852701521cfc3ae86bb052e0db45378d7a86db02441b64297818e0a5c2d08d7a852f031c39f80a90eba1aec2328c59041a084c3b1858b17b6154c14b8fe1215e41dc850909930b624da232c09706d910662329348852f16b41098a8d041a07c403c845b1ba6106424f964f005603240658297125d106665589ef170628f45c9908f211a13a420c44ab86da024425544b39a7230ba255c36d012e2f421b6c11702ea0db4aa740a9895602a465e44ab818e02a4b2c8e290b423cfa054c58b137a4d6c0638d810aae26f40548f0f1bb502a64de80c7188a02a42d08c9481533b644de855318be1cfc2558dbd1c2605140248c4508ee00e42a18cf317f2469c8cd84b301521ed415582af0f7a5fd25fcced9018e1cfc2558dbd028a00e436a8203232654243e096710b422fe2679ce6d1f9131162c58d08937b155c4de4419809a10624dec9bd0b42031a4dec9bd1aee30be6b08c44937b3cfc4de817702fa35847c049bda04605e46b08f7a895736dc95a40c78956031c72b98eb1c1e0fd42528d13258a173ca6e8e8c818f12ac70783f508ae031c4de8f0f1aca5af24decd131c1e18247608f131d0a6124101805b1bfe33cc0cb85b10b6626f42a98efa895730bc25597989e1f03c47144eb39e5e3cb40c28f569d3b40347ed81851fb135862668f0e985f155c6b084ab2cb238a46cc8d770bf6177c8348177185e2fe404b85cf019535862558cbd8b9e62023abc51d23b5119e23384a2895712ac3ab875d0a4d12ae25587570ec60f7400e858b031606840758c9ba2fe41bc0c48fcc8eaf031c6cc84ab003a1cfc0c583dd1aee14743b0834b1e521c1464d836d1e7912ae2e883c5003a031c39f85890a3a173c13984ab0eba55143ab83692d6235847598cbd1d3935868ed8d7b2a763582255c3c507820e8400e80c70e7e16241bf8d990ece36f474887071e7e0dacb58840b095614d45308b469e7f155c6f44f3d822e4e2a4d1c0e1134529863598a60806b0f0c01a4d0d886e34324fac14d13e9143e21c850e93331a644cc4f278d2a624a791c1452a6d)) (q (ReplayFast.packedGroup 6 0x27c0848c2687ab309420585fb005e0d2c4fb83d486e704644d083732d5226f416a970723aa17ea1b9c9a10b4e16a408c89df02e250a450682270bae1c941b98e91301e3364355972f247a34840da86af07ea1e4c4a1890f2632295c5ac4943928637da4efc9a1023226f64e581150212475478b49a182322354748898716c22cf45ae8af10e2626461d98a60930f2d844aacad9070e2a8a46ac11911aa089c2eb8e91301e1aac91e8b6116962cf456c8b5b15e21c4c28c82c928ad250e6f88ded148e18ec6f348d5823234a4748816f101e2c1c5b088b7916e2d72464cdb11a622f141c2880e916f1c4c1d68a60914329e429785311ff9203e6d88d311d2636ca206c40f081a0204b1c476b8a6a405a372c56716a513f627e8b448d7361fc77a460f84b23bd22bcc2052a1114062b984fd8ade2cea049c0f501265b7a237c153028e41121f8c7a5061909261248b8087db06f455943e9a35641bc2a3919886e7132cbae927f188905b61d59232823304640b6837317a10e765918b1715a262e458e4373996a16ac37a878a82db05b45e8425d96222b8c1c08aac84832c345e58b7882db04641208a7102da09741a58a8d12ba2e245c98d4d0a36202c6c8425d996a16ac37d87030dea0c34b0b965d00fe01dc28984cd1af505b608c8cb50b561bec37a84df048229c4994816d06620dcc12e85790eca2e4c31c83e919e5097662c8b0d16862de412e8b7a86e72e4cc7e8c591a4a146c393890d115e39ac6a68b4682db32d48048cb50b561bec37a8a7106e61dac31c84df099a0e742bc83ed02da0f541d08cf321063ec40bc90b282db16ac2928be9028205b21f6ce911e6a0eb44cb439d98b22c345a18b79155219ac56f87130b620b2c5f3437397260f7c1ec98fd18b2349415383a12aba592a120c119048200748ec956b0d520e7437886f50b561a3423a846f07da32d4abc831307e2196c4ef83731a0a2d0c5b389431641118665a85ab0dea1becb2e807f00ee38e428986ab099629ca120c24117a10dce31786b88483046465a85ab0bae329c2668a730d5638e4617811312fd04661b9801d02322f44b7892e104810fde1d983f3875a2b9a1b9c37317a10fa630781b286e704648aa83732d9a175c1f4850109fa23121b9c11907e65d741b9915502e2169cb6685d7194e13141fb8a0d28521d1c2368461078e1b9445b8955154226144c893aa8dcb0d242628c8107d22f1c31943f7994e5b345c9915509be06cc64583a1076e27dc34883f686e70fcc08c816f0dca0d2c5c998fd06e6183e307885c8dcb2e4cc7e84df1e422a341c28dbb161e3cd438988a087e704641f99155196a5b34653927f07d111b63fc88d487e704641f996cd22aa322a230cbf922fd0fce65a8ca72d9a4e6c1df947107d330bc4c2418d8dca2c3208ccbd1031a04641ea8cb509be11841f481d702e605c4ae080330a460fccb6685d72a361a9c23680430cba526c1da880e87d3007415384df07d23bd418489bd1dde2e243598e470a37612cc558b5288c3063408c83d509be55ac15d86f72d8e51f495382a30ff2261a0c6c119031a0edc39096f1031e0f7a1fbc65d0d821e64487890d1182221c32e86c107ee265c36e82a9154a191c55543f796ee2bdc5a194ab16a1063608c8721003a25747778b89077e5d7495383a109be5b3465385d7096213144cb818d0c723414145863287d353a4afc88c91c7106365db8bb904e205bc4ae8b891dde3c84c6686b3132e243c48589110c72341446091c90f561f8c30d8f070c664f2c36e8db92bf2490c3788203175e24d476b86510c8e2e0c0c6935d29922cfc58e851b08c20fdc1f4411982322f4246acab5076a3582307c60f159e0e1c588485d95320e9c54b4373b1fa0dcc5868aa9168623545bc437386e61ab6398873315dd046608c83d88cd730a460545798d2a1a6455644678cd62a821b9d8cd121a242c44387a718be36446a691bf160506ce5c089a1155d04662bc8cb509be0f7c15380fb245a169c65385d703660edc15e811905161ab427e84af0eda18cc2338b9310ba63f20d9c0fb196a063c16283bf06e2083c104817302e20dcc54481b3006612545484cf393a6265c62c4cb588d211bc28545798af20f62653c4cb0bad15e62bc8bd098b32b7c5bc8383161915e62bc86ab07be175c26589f701f60b0427e810f021205b4b3045799c7215e462c83de98bf2d1c5aa8e0715f531665f4876c932f265cc664c4581ea53722bcc50b08de137c1d083df09960a9c15d83bf247e19743488c450d6e1b7446691b9319a15e45c04c4596f22dec5bb8b3119c930c64ca8792981750c457b4be19a7233cc2ed85dd216d2eee21d918e973b023404588c693bf2eec86190cb0bb6431a4c8c5dd2fd9119e5b78b7708ce48842ee9384930f175c407c80f217921767778ef2901f2f8462f45e982fe06047bb441b855230c215acc0b13210ace0ab8b9c848338e4c4189df06a5063e50a951a831b261c5db82410566111c5dc904d18b2428c0c6818f2162052ca6442b3988a17a2120cbb70482111c5db8bb90566428c0c6818f029653243308f3285672ee42ee8155194e3e8c3da8065101e2174159841b048a3d72120c5e9032e35ac15a813502fa3e846b38241172d0ad681e8f2b1eee32d41228087056935ae57b86b30dba32d40be8d670482) (q (ReplayFast.packedGroup 6 0x48ec1808dc484d31a2c33e82691c1e0fd46c342ff860218243058059014262c43b182ff1c1e0fd474a8e0517ba2d92180c5eb00b363e45d38dd102c601620e6cd1b1b6e383a02cc1cd0c2a579402c868b0e020dec33e86f30f123744b048d1b1c1e0fd4344867d09522c6c1b98ed480b3579470783f50d1219f430a84a91b923744b0481cd06022fb456c8b1b16b2255c02c8dad1d1e06dc19046159ba20734af292c50df21bcc3b286392c121a2c38086090b5a2ea45b08b5916b61c445ae86b1193a0dec30a868b0cfa099c6d942ff8df21bfc379821105fe32ca6e8cba71ba137b62af813e9bcb383cc0a8b3c9bbf183410881c89ba357940e68e0f07ea57c459e41cdb1f207345d3c6f90c121bcc3b292f3272921be4af894f07fa24fa0e6c6f30df207343b443219c1e00f43d993050f7e39f473496851c2d07366d885d910de4d2c3048321174e07349ca43218e92176470783211e1936b672e8dac9b93383c21e843f1df921be7078f0d087e1d247078f0d1e0a39344378e26846b383c1fa95f11d8208d47744dc78df21bcc341876907823a54b90933708da3ba20e6d3b108661d2470783f51e1a57c477d8e4d039a399a6e2c0a10b25370e1a592b49b77084cc4d4db79ce239e470b86d31d0136ce1b98ede9b630d2caee4ba98cfa1bcc8f08ba906021e226d6ce7f029639426c0c0211b0136ae22396d49b0f2f74c778aa49b0301a409342439eae43bc12191289aff52d42554d7da2ee17848be4d79899a142a6bbcbdb088660026b9ce09063a32da6b7c14902a640ba5c3c02d024d24864908b869adb09e488443f987f206040bd8f80817752dc05d977131060f726b5cfd902fa3dba6b3c0f70589072e0e582649ac3301c5ff856f180133e60c58f1292a7254c67c8e1a8f731ee48494d4da21e382c82c4d39a2c645842ed915c9a6301fc04083528f0f475c3c34d2189963c6a68ed6591c51106e01481c6846b08d420d4bc3888a110c5e14465825a47f4095802700ee119268ac05d180910ae920842a9a1709943c78d1d019132f665e81e68ea31c9cac5875099e733cc8d04cfb83f22e9267cd13f196f0c94884431b863632dc824831f221533d675c88d51e6d33ce36a91ac92a705244a942818d820a02676c0fd2252441413e8fa6996b382c8874bb181e62ec218dccb7063a0c6c81a4bb199625dda5d4c12d025601dcb3f49f587c610d4b22841c91932ea446449bd8d1226f24a9c31d1c3523265d8895302963f4222ec8c90c52117226ec9f509ba42ac0a781531fbd162e22184f725e232d22c4c58b0b12020a32bc6571af12ae655c8fe305ce3fca65ec1a91dc132ee31286d0996b110c2c04cb181e633ec248469f82d6164a127c1b90d3e093a653ccf51a15320639a8e0c90cb49cc33688648a4b57e4095852523b5317e88b96dd222930be3878e62979b1c9c38483bc8837371420d8bcc9817497494645458c861512520c73114812fe63848dca97cf0a9c31c97a680e71b240394bcb8d925f0a150c6c905411c2e323870a94831c9c3998cec8cb3377c5208daa88431b1c21086572f85078e0f186592ed11d36384874c978f0e5c5438edc978b0574a9f4bb994fa1d92418c39710612ede134839e8a9b628494643238a32105c39a890111fe22f444397cb11ca32c4191863926da1532441c0b119f1163e0039453277e3b742c78a868a8b61444418998862f5ea418b8544975f220c36b4b938d8e5da25c6d8a716b12e0e37e87689523191ca444a898e2e02ca53cc73d0d92033634b80cc885b105c216491d923a5b8a539c6431425295e39c82cd11bd05b68e5816c8eb71d6c1ee4a0390722414501466195e25a845834047808e1982523c007061a280637e876693bf1b548cd49dd9c2244a24dec67f0d0a11a4bbb49a1ade661ea4aac0871d89254e5d48bb11fbd250e01c93fb145924860fb82012209235675c80d51f1923262279641090d22de70783f5171922d649085aa914322842b996fe85fb345417e826491435cac6e348178422071a407c07f00ee144a3dcc8b520ed1e3e11195d08e07084c7724119823242e408c9073030e3e222f4c5e90f711bee14883be89931324015968c8ce303ec4ee45238ebe1d64382411d82a204721fcd0771f1a061c85e41198232421c0bc8fb8823305ec0c08f7c813f027c96284e50a460fe40b78e0f07ea1bcc33e878f1aca54a44de8d290232203a1fcc6f30cfa1e3cc0783f88a4732f404f41199142400204fc119013e128e00e85fa88c3191c500409f813e04641fccb6116c62bc45ae83ef96b21c44b8543d5902e35ccbf241d3a1ea1db204fc09f023229c4338809f14e20464748980f1e2e476c38186fb0a4a148c0e9834b07f24754aac803307de118405784a283a734a45b08b07116e2cf204fc3d5254e027c0b7811916c223245b18b4b15e20ecc09a81d3209250a44aa48c987aa027c953811902de2d841d083b703a72d8c5a5895712a62a8c5ae8af10cba1acc39898ab0d4604d4154821d0fc2243c8e28eff1182074c36e8cbb02aa41b2338cb6116c62a8c5838b5d0ce22bc21eac09f02de04645b08e9111921c4c5518b07122e2bc21b9cb612cc62a8a04fc373023216a404f85d7301e33e4265972e813f23541b981190b52603c3558cf9095a11441ea8a87241e0d2426597853076) (ReplayFast.packedGroup 6 0x2ddc5908b79168634f45a843f996fe2e045ab8b271a7a2d221f9c6c124f64a8c40942498b4217642e385c30b8a09243a486390b5a0fe42318d5b18b2312c2728441319a481c1f944638b4216b415c92b30cba285c231834b1421118e220947f17022ce45ab8b2716922b9457e877108021c4c271851905921ce447f8f0311bd110648587a708f210066e58a210e262b521fcd00322c24214b02915886472eb4589424986fe168431c85ad07f209241c5945304a70e5c19183f704a50c8e5c094390645094e272879908de242c23187a728721e02124c0170b420fe41bf859f0c7216b420083dd054e09241cf825f04a60aec48c86af0da21cf43b4870705460d3422084ad250e2e02124c21709520dfc2d086390b5a0e3415c837d045a197450a8a170492197a200c37f0b5a0e84200844189ca11043cc873d09361c1c3b444e58d661afc59944ad958a2de43c28ade84931cf43b48707093651fc12443f987820fe46f144a98dee2e0a191cb8116722d5c5ba8afd16920c8c3c044a584c25dc2200cb81164e10045a4449b92161e9c3bf847988c62c92220c44112161e9c23784632af64d9438a8ad488c72d1c2318b7888df2c5458c895b163d118e34b890f121623043d386d72af637d2220c99524f5100638986a1285e2db47538b4c87f3005c3af891e869b0e841fc43418ae638f2190d7fb13a90c462fa8d208147028c46a416b829205aa180c15508dd078e36481e285ff1b246f54005887a0012135c4370a5109a616a8cda84cf150c23142358e72153a10cc14b1c49083639a9748839b1bd420040c581b603120b5c1f7068103ce1c68c8280b329345af40418202157201fcdef1bc5005e00b95e131fe005e01f801700820084a96870100b2475499c8e4080b301040348021002e0f3c1a595cd125604a413440418082005c72198f9002e010407c805908ae231202cc01702ce010407c886b2695010602c80f30df21bcc020876681e7005c1e987631c1e0fd472b8b67069657345ee40598de61be402c876880b708046c9405980b200fc33e898900b633e400b405b802e0f4c70783f500b2129437c86f30eca005c01f867d0d061a2434586090b8e4b142e288ef09ca59e444583c904d64e4411a405980b21be43798765002e641403d979e80b317bc00b403f8df21bcc02c803f0ecd01666e38041b1d6005c0b481a10be6005a01fc3cf002f099c5fa80591b86083433e86f300b205ac1338e0f07ea1be434487010c1a005c1889451007e12b417f804100b663b46f2405b84ce086402c403f84ce18341068701002e0c44a2886092b9619f43798059042a1d8c0b58e0f07ea1be4344805b2b6e12a40208c43007d016e10686f30cfa1e2418085c0807f18247028962802f083433e805904ce08540b58e0f07ea1a24b0e8017007e56dc252845704d257a201fc2672c3a083402c8763007e5dc4220403f84ce016401f84570be2546a01fc05904ce0854106961d1a3603cc3b18e9505763a5c742834d00b605ac6218f011c1e00f42ec858d1d7600fc190401784ce085402c816b06620a9c1068e0f07ea1be434186890d161c0433e86090de60734adb849b0a6a115c74a8041002e0f1c1ba82a508f114d613382151c1e0fd4344867d2b6e1a0c34588b7058a3a541e396470549126e02c87630cfa0834133961d0de61e2470783f50e020f1ca3e8edf17ba592a23cc9391266579c6a989628883383c76f8f151c4e1b4c74c41cd841a19f437980590f1207342fb85c0839b1104133961d041a19f437980590f121d8c74a83c71d2e11e40e685c100b601643b18e0f07ea3bb401e86090c1617642c398b11e023aec29a8147281638ea23cc6830d1652c4152871a8883099c02c844108ae17dca8d444180b2099c15d87631d2a0834b0e8d1b06020d361a6962508f10d3678a8f0504d21fdc35d42699dbe39341768e9884cf08341ef834b00b205ac30a8e0f07ea09a42528d6501ea083433e86f90d1657341338d7500b209a430a8e0f07ea12946b28457069a1a7ca8b434d80b21d8c74a8e9b0c12182c2ec858731623c042208e850a6a3932134c20d07be0834345867d0c2a0d3424d826b00b21d8c13446bb9c1e0fd43048c9f19463184b068bf2869b01641a686e70e02083418586f90c121bcc6dd8766869b1b9c30a88b700b21824306816b0ec60d3472b95cb0d76377c0588b6f18863812373c20d07be573402c87631cae1aee70783f517ba2d9a30ac6f300b21be435d84570c2a1d9c373850b0d3f173c34f46e780b217c435d42699bbe09a235dc6151cae1b9a30ac20d131a0162106c20d0df21bcc977860900b262941064321829a051c71d42198b1a086217fc86f1c1d0866707860925023c4c78a82191c99083602c82ff08ae083405086f90de60c8434f876685ff19f419082ff1c1e0fd4252820d310e395c7898b310d7636ba190c321041b0bfc02c820d2cca4b1229ace0f007a016c0a69304841b01642f8820c843314d4aed420d85fe19f4c4380590c12182c05098b11c1e0fd43458701094a1b9c72b8d830ec663ac106821304323b1c1ee861506d653745db46e79c1e2d0c5b383fd164102862c380a08643016405086091d5e626a17fc2ff0df21bcc19087668d771aec70746159c1e3a147828e991c9a39bc76881fd0dce590a190c05908b6)))) (q (q (ReplayFast.packedGroup 6 0x92c166801d074623d45bb8aab23de51e43838ae11a0a2da499792d5115222e4173934291eb0e8c0ec82210d7a0b3419b8b4325fa5ec432188bf10461eb446bc183050519a6125801d0cd20fb41d188d7066e23d45a148d78746087c5bb82a913d62da2334c24b241a0eec9b086f111ae007452685c726c6174c5908b231636142c3178c050ade19a2526d3631631235e9b0824b043e4ae400e892f0496235c5a1877526c2171c5268477003a30142788e210ba62cd4285856f234129365ae8b4b1c42174c59648d7a41a1bc49b087752572007419b892f16ee4d8c5918e210ba62cd2125d2b9003a0a8c5858ae70b8e17ec12592b9161a0a8c8f78a990d32007458786430d6213c436b854511a2235c1f688af0f564d8463c8b05159e62342d68dd692af2dc457a8337168119765338b4287db20c45658ab507da197454983851499197656283ed10622b2c55a865d15620e0c564801d158e2aecc5c8ac08cbb2b144188acb156a561432e8957158e00745648dcb11f246e452a465d8cba2afc1f6837f000e16b4ab595ab15910fb64188acb156a0fb44188acb156a561400e8ac919fa2aca52acde115652936564801d07d920c62e88830946f06846bd49d1826a41b44e885d3254e04ec864909302f23f2a418cabd1566197455f8ab52b0a2aecc628603158119762e38ac5156a2b2c55981bd158e28dc55e81350cba0efc1d6958f2b0a29841c2838320b22a4c55894b5106128deac78ab5146e2ac41c195850ff22acc2e88acb284e2b1251bd44d12ae2b1a1f6c3ed158d285ea778e2e941b0f4c64546a38d461df24fbca4116ae1cac5bf4495a39a4c5c548425d8bee0972244c49509121a3a4eac20b2ead26de1ec8ca907bd24761d983af189d17ae2f5824884a7094c15acb85056902ce31c80b289730b2448e84b8932b1cb4a4a498d8fee1da204dc09b0d1d1a0e3418afe849316ec1244989955636fc5b448e195d62384580495795762ad419b8ab2925f2d4c5778b3b066e2c12344c29d0d111cd6c0288cc885b1cd4216454d96a62c8c5a2854d1669247e013939891fb2cac5948aeb11fa2c02304cb5716922bf459c860916e90be639f80070ed20be43bf42498bda09221bac3c7079a0dd248ccea307bd242652a8890802f005c65848f7802e2ec246ac0171789148e00b8522916f005c68b4093802e024a35cc0170d7121ee00b946690df005cbbb486b802e23da26ac01709a9219e00b953e9027005c43d480b802e48da36fc0170dbd08be00b822e8357005c0d547f7802e247a3c4c0171231150600b85408f0b005c4974781802e61fa139c01704e5130600b84c08eff005caa74763802e4a6a3acc0172fdd1ca600b95388e37005cb97470d802e2832261c01709850a2600b8288822f005c08b4705802e491a380c0172a791bfe00b953a8df3005caa146f3802e5452376c01728e1124600b84908dcf005ca7f46d3802e27da347c0170d1d1aee00b87048d5f1a54b8442498b720922350cb4908f311e45a2460d81860884484460986ae49ac472449b875e5052200c0e72ecd0c3e40598cc860f076479c42498b8e0922172c45f136e138c42f8867097509262e185ad04920b941878a4107ea171427283070f250b962d6824908020c3c2e282e4860f243c48588630f4e0c1c24d8b25166e26dc5bc449b972a551a183cb17168626dc59442e587ea13941728b2515f62cdc5bc860d240d0b961728b5116422c346148b4315ee3c2c1bf8c59060e356a187cb490b8a2ce45c08713164e0fd424d830f136d10062e184010c121a82237c77b08de3702304c5c50d5e2d545be8b47166e14642b586bf0c111abe2e28a410b5a139415c8793101611ba350c40104920fd45a48b271c922dfc3868b810b5a604451b4689878e1db2200c2490b860fd42d685c505721a241728b2516aa2cdc60589b685cb0c1c17284010d3f23e48dc868bb1564a945774689857216b45a48b81164e2ce44db8863120255ea341cae9037a2c8a33ec3a717c5197e393873315f118560a0813f004e01dc065460da4ba26da187d28b1b950b961a5876d287e0d2c6ad86fd072e0b94187460b87162842183d0f5060d0836376820c8c1311c457d45f79a122a641c18a948b372c141c18ad68a9f4a9c64543178e12372c47f88af0ee21ac4321831714650fe639483f88a6b18ec6804529a532197228dd223095b005c076859a8937171c5bd4479b1c22bb2232c79107ee50a423643f98d626132183cdb10ed909262d682490b8e0c1c5bb8b7b16422de46e086a10ef623e48dc83f8860f09242e383070b5a2e0423788ff110e2d245bf85c32e3a2d5a183c2490b5a11942d685c33096242c3d3846f060d11965be846f11f246e42e1851a87f31714bdc8b32860f2d1c5aa956f15f5094e3c88f30849309242d685c70b86171412982b916f62c845bc8b43161a2d4438986a1075a3a9a129c5a10eda56bc129803f807e35ea129d5af1bd1092612486390b5a171c2e183f88493092418396170b8618e42e385c50952119400387690e7a16842d68d7b08f2094c6f186fb07bd094e1bf825288f316841c58377076e5ce2183c0170eb20c1a232c5a108c909262e1824888834a14bd04249849218e42d685c707f30fe42208a410d6617143c9890b08f21e9c237cdcb08c71c4c3848b448883) (q (ReplayFast.packedGroup 6 0x362462e41e997a2460c2d68383250e1adc5f540c197d6030c62b40ab806a0eec15383a115ee02ac00e8c0904421adc2e98cd70186508440487ad25b623642e38ca7097619b436d8639140a14d468340ab8b8e17ec57b8035078e0f0c1dd83cb054e0e840f4866f0d22199c33686970d2602ac2ea80c11812335c65380c32842614c25d40c18f1a16f466040ab813a2bdc60283a107960eec1e183c7006a07a434c86970d2230246878cef19922eac2b79161228e1e843c484691f961a3c3c088b701820a1487e8f63015644620f4c2a703d2174c57b8cd118061b0c06184e91a3107a657b82a7042e302468782210d6e191c36c88d1119a22bc40081e9284233bc2ea8cd6842f2bdc10b8c070d6e0a9c13686d90dba1bac31c8cc509d2331cbc88cd50d4e6272136cc0704420a9c46688012842174c66a421795ee191c10b89ab135e17445ff8d61180a1cac8b091ad2192451c38596e502a6066417381fd173d085e32382a70d6e1b6446888cd115e200415381e9044250843f94035877200d4573406f8b0e301201ac03500de0f1c1dd83b907960e842e385d1003a1cec1538217180a1da43b687070c7209b431c82a71a6e303c59e86b7250e16b45e885d3245d09b61368c111a8634ec35b830084db1ce409a851904da352c6388d470ee21a54164860307ca299442388ff103a221498c832b0a6e184417393a50a9509b6a088889110a23043d38d911836354435b8606842f00746aa8d491a7e31cc3b887391a6a353ca08851914ca221201ac06f003a1cec18383c707860ee41e58007288e1d9c22d8639042e00d41618bc70b1229f40b28c05061235546a48d3f1a6a06d4a088d4f0eaa222201ac06f0776010c1368034860316c4943426d8e761c12112c6c5197d0256b0b8d7a80df17441dc84a507960eec1e3806f2432025450a85c7244e010c585813f0b3239dc180826d044a32a4b12970509b21e545ed98011aee18fc65581f10bc2287c982422596160c5c07d822484db488c9078316812b171c1e583b907760f1c252806f24321e843cf826d05862c2c2e880951952488c06484d9004e050432d8e7711b604d40bb8c1103b241ea04acb0b062e249c09f92a7028201fc0179227012a124491043179e7239dc75481d91832304c60b8c110bbe0c5a248d353269e18740ec91430e963062136c2c316165c0cb8282252c2e249c26e8491245a172c2ea880f04da04e22e5c927244204fc9538e39101e4d4c9a78469096207e430e81d9088e22dc7e280471ebd12462e5826d0281089658582250b9617342f896dd09222c2c60c8d411a5607640618f98892332b45d9874b244108969168cad1e722ecc30e8c0c80df0f2c1dc83bb07860f1c36287410c4201bc475979130f600b45cd80c71af501be1dd806f142a5b92037c21707960ee41dd87410d8a188416182250d5609bcbcd8a6d2df2252c01681390b8e01bc7544225900a0892136c2a30e0108961e583bb07865b9c16187410d8a0ee4b7c8637044a53bc13696e5278221bc24885ff17a22c1a402c44f2dc9200e1048a16894b0274401401791ee005c252480387722c4239bc135236d188691180ed0192136401495be860f0eec1dc83cb00a2013c02997530c422c2c4d9830713e518861e383c307760f2c1d08a0f12665d4c153862110061cdc4e483371375200e53f8337149d1cde11082cd0e6e076435e8989100a200c40f91c9065e48cc029804f14991886166975300a6013c00e86211506273c39b81d90d7a08844c488051006207c8e4832f24662936bf081831f05188641883830e761d24166804f0442293439b8d5303b21af44c488051006207c93991c9065e188491981490c7208141a28767104e001c3e78d712f5605dc6344a4daea6258a507c05107960f0c0278ccc90cf4cec433499f871a5ca24cdc387133d26261ec83df07424c424bbc7010281255e25d886d318522c660294468ff71cfc3bf47bb8c06379a3c3c0c3075e22c233cc7090e4e5ffa32ec72708c229722b5c3ad0a030e0c4cd898b11f2242c8e3409ba7da026c068424ba91a49920eec1dd0726092c576801d168a0e4c56a8333167e075c1d989bf1685092e6d281d7003a092c57c8ae915e60ff44bb8af6849719e40eb87731b4a007404e89f704962d4c5708b2316d2146416486030f7622ac4c485bb0e41092e0eb8da504962c645a683fd12ee2d42125c56b0a32075c2e284e508e107760ee801d013a0a8c5878ae723de2a645848393159e5c544ae41dd803a02741aa895d003a02741aa8b890d6624bc00e809d06aa2e242dd83930e420d5479083ad2576242c8e48db92afe06f4566409d8b8e1fec258824b0ba207743a0920d07da1b1495c801d0bf6164404e892f0a022c8c57c8b45268204d439c89670b29140628585010cba18bc8d0409d8d4e11a42de868f0f0e1c8404e986c8ff7171c3fd88f58ba62cca3fdc5d103ba1d04906801d180a174c5958b3515d62cb42b789d084974ae412586698ba62c02125d2b9054647bc54c81dd0ba22c145738b0d003a2c3c3a0920d07da4b8c1d09493100a221c50741dd83ba092c00e895683bb19a457b85d10cd207742e98aea83bb1fec334801d15de077445e88f10b8e17ec6fd8aec8ff71fec334c24b003a19a447a83ed241a1bc48f78aab13d70cdc54f48f58cd2) (ReplayFast.packedGroup 6 0x11fc27b97cf023d000637f888b09a6000489584490bea17bcaaf9674836f5bf47f885ef226600f629885f3226100061fa96fd000261bc2fc8d8480035bf47f88101028a17d4897812f0bb2124401e86ff1e9e0004062c5ef226500f609785f5225e5bf47f88145020212440ff843d007a01242ec8eab09ee5d94439887103e21f444268f23080a0ffc17081b7001e436ca908f4f0b420312248c4b111163e9c2f7913308170c1c7a780c582860312183d4e32d2907fe23b847d2cf23d3a0b4c08b21510236046808b21525bf40978c950b923564c0f414d898a4f22056cf21155d0236b0b9040811706540b489ef1926124482096cd225e102c04b830700923b240a68ec31d7e12ec8998bf7260a12bc0cd81ff1e9e1f9c3f5847f0f7e216c05680a709ee13ec34c808d01165e9c35a9746897705a40ca85a113dd07fe0ff81f921b62e8c88244af82d2065437f8c92892300dc20dc6ff1e9d102e2218437087a44c4896912b07cb13642a993c882d3249c898816920fe0f942ee85a122650f9649391310816150c2af912d2c2e3fc401c841b087201340a6819507ca1edc44a853109222ff220dc0e501ba035c8978f4f2bde3e9a1f2c927081615841f2841b2246248410289c7226a26c409c87692f351246124913288370f949cc4169924e102c2af912d0ac2150c1f2817902f63e9c8949399095e05a40bc8fa7226210e4026811b083644cc24881990bc212ec6784491a26210e420d91330206046c0a6855d092212eec378429225d12be89181f1124208144e381a903d60a6489a86272b7d124607280391db510a626685ed08a224da20dc5dd2c6d102e0a083e5924e44c40a6802f004e03fc083810f20fe05e40bd8fa722520c1c20584cd09b244bc89685e1009a106cad7813f1fe244c403f807701920a6449083e52c99106e89884430962041c7f880ff005e150c2e4855d2f7e61bc74f858a8817043c83f81791f4e041c7f880ff004e00bc4939131019601ec03b80ef225e1784221813f0a8615741f2c40b30dd0c1e06980e501961334897414d828e05348208169ac2e3fc20a1c1430bea44ba0a1c07f00fa17640ad904102d244c40b08ff102ce050c0788fa707ca44b464a85ef2cf244cc23b830687cb44c47f883e50a6261bc89984a129a90f962218eab0072448c820830507ca436c2148f2302420b84893922504c6106a214c44322461f4c3eb92bd112e2484102881b226a1d2422e43e5820253f41759802818b3e9cb7e8ff12cf211dc07890411d5644cc0d085d90be644c42988443018a44b418bc14502020cec08f81f10fa61f5c5368bbf109e225c89a912b080a193c9844309832a3aa42f097ec860f14c406243018d6e190c5d79850842f067c0ce808283d301446bd40ab8a6215f201fc6cf0d92493a01acf9f063e3dea00bc5c703d2174c1e383c307760f2c3d085d1002e0c040a0813f0eda00bc016807f00fa10a44d084ae802f174400b81e90ba600740558035078e0eec1e583a1007e1db49178217060e373a10bc73b0ba617443b48707042e1db491782cd0eea0a9c39c8307167a30fc3dd8519044250843d686ee860f0f945e842179b1e36746ca8da10c06631201fc5d1002e07a42e9801d015600d41dd82a70742301401f816f189a232c10b88331b1e36746ca826d910e504210bc2212f1a232a01fc5d3079600fa00bc1e9002e511c10b859f0b8e0f1c1e183bb0ba21e84184401783d2085c2cf85ad0772171c2e980ab006a0f1c1e183bb054e0e842e8826d0f42005c18b9617060205043b6802f060e1ae4b27922f0bee288cade4317842e0f2c2d08490860f20c443f88fc84db07a400e82170b8e170210bc30703d2171c39d85d3015600d41dd82a7074209b423485a90b4a323c10b83170b6216cc63d8d5d0976307a18bcb3d0b6a31f46af84bb1841085e2e883cb077207a42e3873b0ba6085c00e803501560b341dd83a112fe219c18087070d1220c45ca8bd1044234a4bf3426d87960f0c0f482170f4217441dc85c7015600d41e383bb04da13741808c05209a0c5c184c73b000e1d9c22d859302ca0c243c0804289bb17442e994470eda5ad491785ab17a205bc953904d07062fc4642860d192109b61e583c303d2085c1dc85c7015600d41e383bb04da17442e984dd007e14d653185aa89bb174c00e84dd288e1db49178bd11a5113762e885a7254e0e0c39d85d3180a1374003831689bb32b43a48767022e1aec22d922f0b263aa40a184dd1e7239dc0fb8c1d0bbe180226ec8030c5512ee1c1887e83d302741dd80ab03d2171c2e885fb0772164432c88a113a1129609a899486031744a0542178776174c91141e98b8e0c040f482170bf50f962d0803e84db174413641e9806a02ac1e383c307760ee41e581e907061ddc692833715a907a62e883e5092205bc4db81e88923174c01f43e58ba2050409f802700ee032413643178eee3162180c0ab116600d2136d0b52e6e07a684292a7199903063809260815702ac3bb8035078e0f0c1dd83b907960e843cf85c70ba2174c9118af70d2a30140f48af1042e318c060838313d235848b040c198b603049ab42178776174c91185d1078e0f0c1e588030642174460285d30b8e35ec2d0898517a216c491797911b6a2eca0f4c2a7288e1da43b687070c7248bc0f48c01199e))) (q (ReplayFast.packedGroup 6 0x7c462424ba0da40bc2f0906883d31d3c468408b982a42f2037d5512a0501b6139830c80d71acc7784069a07244542a3911880cf1a4c94f40538292022a028c643003100463ec87f5002204da027c5db0bd10096c258727049500861d692a8803f007c4bd809d003a00841c78eb48047244ca414021803e25ec011801d12e602744c1802107424a244a7895f127e602c4b5402380d2019c0d0801f12f600744b9809d130600841d0806f0b4200944b584df2a96257a010c01f12f6008404e801d1d69008602780511916007c4bd806900ce06842f792cc803f07a4010801f0b8a251a00fc1e9003e0edc1f6804f00450086029898312d61acc1d0879912161e9c4c78958803f01a40338021003e013c0288175146e008400f8175009e01446bd81e90742014c4c1896b0d6624e43cc890b131624ac035806d0be60f2475a945326f107a6029898300d2019c0278051083206540d084ab02de170c4a8969d126501be02781e880a725ac03789732ea6258c358877700a6013c26e892307762864366829b054a246c153822d0e3a29ca26ec06f12e65d4c4b1864300d601b433180531266076488e406faea6258c033805300da01bc4ac921312660fb40ec84dd1272568436589470a2613a488b44ddaea6258c90983ed12660764037806900ce014c1d189e3221e24ac00b94470342345476e406f89ba24e4037873b00d2019c035806d242650fc49983ed13c657a226ec5cd128e1cec02785290047030c01144d38a46351225dc6b5292d045608a8e2b02e912be393959f14b91246a6285fa891f18ec5444449843e0e14501835e885f2ff4372441b8ace4672205c6c12575101635f80c312ad0ce621795130ec90c9e5c7838518c90c662f785ea80e70edc039938c862f20d448786e885f3054c0718e74852f310466e896e84c7112ca8b41ff8402081436c41c79afa42f20dbd0bd1a46422a0b5c0990f0905a605082f8828f4ff4a5a87430e010306060855b2815050e18c877c825f484c2fd412987160b5470141118c721594c5740fd82b6028eb0b813905b20c3202acaa7023d008e0118fad00aa3ed41e780fd1f190156034802100aa04a449581111edd0156034806d00d6019c02a98fb046e008c7d680531f3e01447bd802105c224cc1928fbf079236047b780090faa35ec4208bbd1395015602a8f8d00d2008405181291ede24ac07e8fb502230bb40b440fd80463eb40288f7b078205fc7df40a380aa008c7d6805101460f0464540a380463eb41a582e100a23dec02a8f8d028e3c7c05180531f3e3ed44998973064a0c9c7df83c7000207d4122891b04ca06d4181895f1ede270c6d4930c80ab008c7d6805307a60f24000829b01fa248a011c0231b023dbc0288f7b025e014c01a8bb502923e7c0fb87de804701a4010802300d60b840888f95038e01541318fb505d218b202ac06b05c2008c0888f95038e04bc0298051006a3e7c0fb8f7b029201547e28f1f006e050c7b78bb505d21f747da82570002037c5d295f31f9d04461708110825f01a4010812f05c218b409782e105d605a699c8f9482870b846b8412f80a23dec02a8fc50a8e3f2c2a180531f3e04bc0a1882b02d61d242cb414380aa3f147e4843700a6014401a89151ef6151c7e58f9f03ee052418289ad257a3e342f989fd09ea281a097c0511ef601547e285471f96150c034806d0be2164a088c06900422792045c1f7063e386a007c4cd2e0a0eec8044001811642a400790410002044464a907f030a44a41e49123029203ac02492ad078a1fb471486ff011a449c7f891311e9e44bc76c82e900720acc2219135128624844e3829903524ee2088c08b21525bf47f885a122660004a03818b003a375c3908d1d039e44c486d8531052d041e050940a820b189426b9512818b06a4b3d408d899a24da007c00102b6003c9ad912e801f056c00081a1001e0f148948ee320fe03ac0c38fa6801f3b8c83f800f1fe2056c0ca8001224e03144569123029e28b43e68855027252d401685430abe155c8969131009a10e4a0381a1255a034c075808d1286107cb408920818b0f5c8938ee320fe056c09c811106ee1fdc8948359054502362588a2f2d2e157cb9d403d84ca30943c7400f820e54b2000c1690b860002002c7e906725412000c001296a4102000c1690bde17d489780011d563b6420d40018bb217d400091330be644c401e8ff1000a003c895912f0886058483f80c5225a02340828b19025e3d3c01b80891a1a029c7d387c10f8e013c07593012daa21dc28781f109f6194c95f9134825f123c477410588ee11fc6d38f4e818b17642fa8001226617cc898803d1fe20014007912b20fe0234062400fa25e110c0a5812f0a5e59f42be800f07c63254448912d2d161efc7a78ed92cb500168978443029641fc2a18547225a04147a78ed9011211fc05387c710ee031427b84fb225612c42978c6d000a0f84b8f9134820b151c896812f2d16325201ed133007a000483f9133028a04142fa912f0bb2047c3e987c30be644c4221855d0a86151c89680c5225611ec7118f4f01e25a2c7558143062d0316b1581831f4d000600096fd1fe100062f791330bea44bc0008fa7036e04bc0a28101081500060db85f5225e176437f95b31116025c7a784b1136a3b647f88145020200048968437018a) (q (ReplayFast.packedGroup 6 0x1a541c88b590e224fbc11c811716b63a2c94f8e5b0db2184c23d82a7036a14ec58d4117af02001c2fd80610e7a1b2490881170b265a8a11cc06116c62d743598af10e660e8493d890b0f4e4fbc48788bd0bf60fb4b86806d96b61cf42d682d5000e17ec1a587e500da1be43bf809e81e70ee42fd873b15e20e3490995a123d25704a0283ed0d961b147308b2d270e1e1c5ad40cd87da4a8c48688870e661e441d7873d000e150c09a80cd077e25dc82c40cd8e7a1c3428b854b0aca514a05fc135240e24443f183b3032602f4486881f28521b3c583859d27aa238c55181d104363a22059c41b090602fc5c080b316fa03cc5a38c7f00c22becab785c316a902fe07980bf019a5ee4487890b11821e9c11c957b167d033605f841b01660bac23b98730a9a170c06640bf89062d24241841b05d611dcbe980bf019b142cbef40bf8b86120c4c0897d01e60bac5ab8319017d02ce20d80b3047603345a38949129a0b94220d2a515d90b962a191b90c7e170c59e40cd85ca0334079823b0836117c175847708822dac0308b73146a123a220c5b50e2662ec5b2872f0779033611d80b30e7e106c07982eb08be1ad420283ed0d920334480890f2af6481c57d42e58b8602ca11dc483083603cc5c08b4931762db2059c483083603cc35a82eb097e2e045a485b501660fb406182e507fa2db2059cb490e2616d45ab845f016612dc4348861047502ce22f8411082e2dd45e580b316d908ee5288b6c817f16d43b8845f0d6a1a5cabd84411e22469448088c70bea17c4431886d118247c486691ab090a02fc36e81550ad2080c11d8810897f03cc20d845f05d612fc20283ed0d1603cc22f86b505d613ea25fc4bf16a913ee487890b10da23043d384b70d5e55ec208863917963baa25fc45f251a561c202890f16e629e41f6420d897e04d420b820c8907106c23b848306321702220c697088255ea241c41b05d611dc2418b470b8e142c0308a352349120e2e382eb08ee142c24189e71679120e2da91a4883702740c0c01d0eee03cc35a841b16fe07740308b450b5e2da424183fd10be218c17291b9114a1e640c091ea8837106c0eec5c303b9106e3bb806101e6106c59f8c7f16d9106e9b49783169228c446640f388362cdc2cd87490a560db42958b390e4e13ec175869701e62a742c783ed28522b4c5759715165d163e15486dd119a46e4a4140f38a562ce420d8b3705d611dc35480f3165e11b4aa5452b8836027459b44fb88362cdc359858e89c74fbc597441b8eee0bac23b84e30a8613ec2e38c050a162cb42d985c108362ca227dc4e3167213ecc5544e3928a250459585c30ba22cb459c863f2372521457542eb88ee18bc27182eb0b8e2ce2175c4e30a560bac47c91b9254a2baa295c4e3166e14ac2cdc01d166914ae271852b166d163e04e8b388a57138c23b862f0b7614ac6eb8ad28a57138c23b8b290c5e171c59c98b9165d13ee48587a705d755ec594406189462d82006c04903fa0bac178800900c21f4c0068eb088cf3cb478f817d1e6d0fce27a824909f504a65a8892f07e62d5434a812916ae3014582846707da511c56b89db15dd119e9098b5682532d44094834116962b5c582852b07da0eac2338b550b1e0dfc00e928916a62c6459d980b1699163e4eb801d1481119e094852b07da2c1434a859b0ca904a629583ed160a195c094846716a914ae3598b050a56195c0948b5515421674577452b95ae14ac5a98b05003a2d547528aee8a573b5c1db94290a562a841c685f68a5750a456b852b16aa1a7c8e6452b868207745a543f3813a1962134d2af04d104a63c8839702522d4c4fb8aef1dae50a416a83ed0cfa2d341f9869308c104a65a68aef003a2d541a58397000e1c442959429025228441f681b511520d045a78b4b0e7a1be42c7452b803a2d5438886030d5a2bbc34a83970ee62c146f083a7059a2cec487890d30be4c6446f852b0c3206d40d543418d122c64333801d16a60d0459d46898cce1a2c48688af0bb22bbc00e8b53085e55f46178ad68ccf2d5434a868b12161e9caa48b3a8cb32d5c32bced7003a2d4a31fc5b3179a13c434b86b3113e233447c85e30bce1b7436b93b5088e05540718203293918b600e8ae08c5700745c441e98c8e07a4ac044ebb07e0eb42754627826a2b9a312c7090ade4f1a306c16f032a05e46e9817b1f7e502c26681c68bd302bc114416d82da17a227ed6d9097510be2fd842f09f90e761ce860c8c430eb4c664611937e2cfa1fcc0ef10d5075639783ab295e243c46088bd0d2a1ffc3848643037a0fe4bd8977d095e27040ea82ad0872364a306cb25013a2c9a303c70f0e4e5062300c443088e46422fcc3b7285217de15d80750dfe00f22f4c6c131ad1066166835e822b1064376401f803e0452039c01f00e5085e00f82168a43007c29045cb803e1a922d2c01f0cad162600f85888b3f007c5dc458f803e163a2ccc01f1169027e00f809e8b2f007c6134593803e1b7a281c01f0a05162e00f899c839b007c0e6455b803e297a00dc01f003509a600f82688aa7007c6474537803e30aa115c01f0455142600f8508899f007c2674523803e2fa2114c01f0451147e00f851e8a1f007c54344fb803e2a0227ac01f14f9137600f8a7488d7007c5384419803e11aa019c01f0065020e00f8082854b) (ReplayFast.packedGroup 6 0x1c37b86f10226082c9cc8ded09a600b492b405780ae3ed400283c922a2061c771908480af001407586ff147228fcb0b8f5522c617d42f9900322ba458423f81510a62015c11d85c91caa421202fd1592fee2e4202bc005123e607a002c05f2b5e017c95390b5000a1764493918322c217748b1908502f23ed404f83de800b017cad780f322b6017c85a81a52276054c03691610296055426c962b0992533cae491592fee45747aa800500ae268a0aac0f322b601b48b0814b216a017c0d283052b920012036c0f322b6542c842844d00be42d40bc926100da3ed2079c92700be57248b08439216a013402f81a52b5e0012039c07322c503a689d81fd045d00168b09003000a14c48b197fb061a01ca002d0b500720554982913b216a05540cd80050245017e85a81a50a86155c2af916122b6055402684392c2e400c01c81b122760a747aa80e905f203cc89391630436074c02f87b683a7074cbfb422f845e43b210dd00322c210e423b821b2fee124c24f848d22ba34347da82890f11086e0aa89090af903a68b08439009a42d40aa85d9230617748b180e9013e0d6c7da847709265a4c8ac97f70f82213410d40e9a16a45842ee9163230644ec8018155000203a41008e2d08525b343e997f729c242121add13b200600e48b0867101f64594c0b8205293a20dcbfb429d8362585c2ab91610abe456c85a81a5053a460c2ee95ef22c63ed4b61817921090a768019161087242d40aa854301e6458c14e97f70942074e0e982490bf50a762ae810304c3168484241b18aae42d40d89183273642140bc93991f6a009cb4341b18a86155c2af915b22c210e4b0b87f7000e06c4039c24900e506c680190b522c2458c2ee85310aba03fc9cc41a581ca037406b915d1eaa57bc7da414b88860b94a6f915c81d33ed485a913b02f23334842810f24c2458485a8001006e080407192691736456c52981b10f8217648c1969308ee38e2032c14b0a8e45648b2843b006e0124074912704c2100c2ac8849108621541b48a2b0c36187432284b1221a06940324261809245948ac8547029603a48938565087600dc1308855111e15fcc0b864f0f6203741e990b484c303a4893843b006e0da4515861b0c3a18f432084b1221a52740d2d62901aa3ed2074c43b006e037c10187b30f6252744258855080618f41b440b7a96208dc04780e9016e095413090ed09863af414e8271051a45944b08ce7221a45648ad81a52da6536ca95422fa27607dc1008205221a449c8b2822f005e593a195c04d060a58ac8ad430b811a3ed2175c2d906150b9621c843f22b60fac8ac423b9e12538211cc34727b20c2a10dc3e3086a0ffa0d8c04d08720be20d6c4570bfa06c2097d4f90811045e1f584c72a4e59ec31481ad23ea1a3a079c8930155033614696c6817f051401c8049087238fa04fcd792e0a133424c84ac80db00bcb174061a7320f7a02cc0590ba2008202ccb5d0042301403994470bf500860398b5d00c22d8c359802107da027c5788059169602fc2eb405996c62bc4399809f00da2c1c5ae86b30946238c33a82cd1bc22434030877104360e9c739837300e60dfc5ac871111be145c48587a727de16b401083ed0576016400387fb0b9e1cfc16c80b30aa62c6c80489cb1cb1027e5788b5916ba2d8c0368b071bc2242c3d3890d121e1ccc166816f0d6601843b886030e224cb49f788df06ba16b428b98d322a500865ae8b630d6601cc0368b0700c21a541388655075600845a592bb121a207c04f835b15e2016452c80cd16b5027e5b1806d0cc100860368b0716c60084b508af0804301b45838b6300c22d740b785cf01662cb458d80210eae242c2d68b8c80e701b4583806116ba1a542518d29013e0fb4039865516c501ce0368b07013e0fb456c82cb00c21c542518d2916ba1a540398142813f04bc0308ad90e2a01b42518d29160e2d8c67e8af080e701b4583812f0ff101b65ae806115e217ec0398aa300da027c56c8715286a5c2c4808b63100e1cec29485d3075e524c596409f8bf6027c0368af116ba0fbc030409f950a2d8a036c5fb00da1cfc5ae807315e2128c0308b3d0e2614742e8870d16c6261c4c8406d96962d742fd8af100c21dc459e87130a3201b45b18c0524262a14ad083ed15b21b141d784b916b501b60398aa30bf62bc45ae80610f2262ac1d9890f1216201c3d391cd15b20e2ca1483ed2f6a01b2039caf116ba01840798b630d661ccc08b93eb15b21c54164838d28fa47a437b86fd02de08e42d680730476173c5a58c31283a0ecc53081350fc224340ca881f013e0cac40982e91fa908ee11c8073022e2d7407993eb28fa0b741c695c101662c6c2c985f70da108e60308b5d01e62d8c08b93eb15b21c54b858af080e7045c03080f316c64fac56c838d23d22bc416487150e66089c3b885ad04721aac91e8073165a0fb433e92a3121a2cf42929387018638cc7b5852d11bd08e6b518060822f2bc40798b630e662d743598061074249ec48587a7022e2b6451096a3047203cc08b82270d5648f45ac8b6316ba1acc5788733074249ec48580610ee22b6453283b707da2cb406187a719d20dfc51085ad167a14942968e5f08d508e60798b63076e0fb45788b5b1d1614e208bc0f316c62d743598af10e660e8493d890b0f4e243c460931900c2))))) (q (q (q (ReplayFast.packedGroup 6 0x14069800f1f6a036c06a80d922ba3d5489385f5007e4ab4188403f8126150412a86e6801f1bfc0028f5501c2457426685f5255a24da002c057009a003c69c803f1f6a0014827818304c1003e01f8005199a01548ad844b00ca01342ec80f90a1a11dc044803f1f6a0014827800f200604040a2811f03061f4c84287c32d263d54b5596c30e42062c8b1405580ca00fc02685d900ae4584002904f001e400c0808145009210e4044952500e603e402f915900ae4584002904f0a8e10e4007900302020514987952f00aa11dc327986122c9022626f805722c2003c80197f70a6214cc8b184931349019601f8fb500ae4584002904f001e400c0c1908500ca14c40864065807e001402b9161209e13148ad85470962003c8018089199a03e408081450092549402f915900ca28aa044c05722c210e4262915a80cb548c42b405f88a203ca01fc04d0bb2015c8b0803f0866110c046915c807f013402b803f22b601948ae91831a721684075805722c200148278547001e400c0a280390092421402f84b114de3d5405f80890102115404c9165019200a406287b110aa079c05b841e818b052c0744089817e013402b9161001e400c002904f01e604040a2803900920224a9280c507c209aa02fc0eb00ae4584002904f0a8e003c801981f2966533c01580851eaa017c04c80c501e707c407481670105031601c96d52d0502661388005209e003c8018101028a00e4024845522ca0adc89383d305220a34074895322a1019602b9161000a413c2ec800f099a533c0468f5508a21164bfb8064807f013402b8005209e00fc85a91832d9a03ca01fc04d09b21764075968b10b2607cb1a8f552966421404c803f0896023201fc04d00ae457469c80bf007e1a3c24f9674817f015c002904f001e400c0a291592fee11f411d4073800a3332026c05722c201cc8ad800f2006013407f853122c6001482780c5216a05dc8428ccd02fe4544654800102aa02fc1248bfc818b015c8b0800f2006013407f85310206458a039c05722c2003c801804d01fe14c48b18005209e0404062811d05c201cc081c5ef00b101ce007805701fe4584801853100e5031602b9161001e013407f97f7200614c48b19675092645742218005209e051401c80490f9a1f4c3eb87d9257a225c5da8d030b02031412440ff80ae4584002904f001e400c08081450aba047c221843f088e10e417287cd22ba45648b2915b2a4e1f642638bb5022e4434192831f22a244ec1fc85cb1999013602b9161000a413c00790030202051402485430a8e456c07f811f0fa60134b26960f02264572026c005209e003c8018101028a03fc08f87d7112e015c8b0854722b6150c03185830e92013485a81032276605c0fb845d2219040e0f8810322ca052e10183d3224d040e0b38005209e003c8018101028a172c227915d05be133c7da8f5503060c1c0a540c5866a44ec1e980c481ff015c8b08005209e151c8ad800f23765fda026c19500ae4584002904f0a8e456c666817702fe13648429151009a4e1a062c00103ea080c0fd910d22ca031487640578206053485a80570bb20014827800f2006051401c8049199a05dc0bf908522a232a40008155260a053485a8005209e05dc84280ff22ba333421b843d22b60f948ac415583ea07ec8868ba321d905362f98103800a413c0a690b502ee4214081915d00b2177c086414d800a413c7148d1d01d600747da818b0306052e1309162821b16848b1410388ae040c8428005209e060c18541039c6203fe0028102801f03fc0a580ff021a457407c8005209e05bc0c181851f6a45442fa81db2c6a003a086c0ff000a413c0a69085021a03ac0aa410d821a03fc0b0c1610be606820aac1831f69043608681db01fd0436086916108863d54070916308fe137c69c814d210a59c43e3887709ee12c40aa9084809b37bc14c804d0001055607f8005209e54b40138183303e3ed2086c14d01fe38746d3952d021a30d20a6d6fd01fd052eb7e9084822705348ac40ff800a413c85a80f301fe458485a81130b42458c2ee8058822703fc124800501fe17fc081d6cd199903fe85a8005209e5994079c1772109015e072805722b902de30e910c80af038c06e80d700ae449c7aa8fb509fe02da02bc0e301ba035c8938f551f6a59a475e848b093a0a22026c1f5221900164938187000a056c089804d00ae3d5406a80e101be3ed48ae9127269a17d404f85aa80af0134002815b01e6055437f85f51f6a036c8ae404da2c203fc7aa9617000a03cc8b190030a62061c84290030206015c89d81570296456c02684392a4a08040fe91270c1e43b20a5c187210a040c00280f100ae44ec0ab815b2d16052c182952503e20814536916481ff015c89d916102ae061c842800502b606c48ad855f02965a5cae4802f01fe400ca6f915d03a608ec23e9159065603a4a9241d3806e44ec8b081572fee0cacb1580e92cea3ed43d984772d8906c60c39085011200dc02b913b22c2055c02684390362294c95e87c10fa6029c23b81d32c2e400cbfb96432f5643b4170840c83a7015c89d916102ae10e401b804d03624af43e98187210a5384b0b90028363061c842808900ae44ec002815b04020814b0b80e9224e459402f852322b9061e771800482ab01649ad8d3881e703c451c406d8fee) (ReplayFast.packedGroup 6 0x2b4c56f8ad713f22b5206ccb2501662de206ac6372e3e18c202ac39f00a9031e6b68000818b040467f40bf8dee280204fc5ed013d02de3ba8a568157054405540a9878e283204cc39b1be5007e26d801e81271d0c11240518872180201ac3d7001a0f6200fc0ed09a9006e01a8fac801f003c3bb80a9070e0e0c5d0400f975632e41c08c64801b0f2c04992e307a2003400f80f707a64ab4a038af5001e5704a0180ff07da07ac1198af915ee489c028400f8126007c1e583d301ee06840ad87ed07a2003c006809d0036017c1f880c48127003400f83d101ee024c00e96f10bf64ab47148af915e62bb4574840f0ae626e2049c09301320f441e595c1016e003c006801f07a602fc15d91e914d660cc23680c5a27e0314174900c817f024c05f809907a2003c00680c7001a2b32063c387152d02fe0068afa812702dc1e8800f001a007c1e983cb017e024c170800f1006094c062c0f7227e4164887814903ee0cf441387cf092e1fb480640bf87a2003c006805e81530c9c62a409987a20f2ca1493eb05aa2e646b34093857601965738afb070a2a5a02fcae7159a0e0c57d400d803e03dc3f6800c804735cc6a6401b84120f4c1e592e3013a485405c82bb04b9003601183d107a60f2c054801b0c16570402f800f227e399482c8d4d050a29ac146809906f20aec7df90ef2d563d5cba080d50019017e77180c48037017c15d80a9003e0f4407b83cb255a38a4049806500361d2491392e3001e45f45fe808f1605019600e96e48037017c15d83d100ca006c02a40658126007c956805f05760f2c91392e3017e0192049c0f7003e38a402f82bb057a02a41e883d307961db406d8092817f023c58740939dea358c06c405f8152008c00f83d101ee0f4c1e58093003a0684a038e2902b603cc003979b01b6017c5708e010635024e05483d3079644fc1e8800507da02a4011801f07a20f4c1e580c7017e0ba46388c7505d2024c63b92e3242a5054585409385d206543999485121624443d387e301d2443c049831f03b252d40c88b0b253a030c63540e9854e0744a778a6b238a43bc01681a30cde08749fe954929ae4164a6c8120818f008c174814f07da02a407b83cb018e03a407e94ef14d643bc01681a303fa4ff482c84970fa61f543f8882d29ae0d1411b81bd13a503f6174814f221e024c0fb81d91dc652d49fe908b004e28b406487d51f7e20b41a281bd194a4a740618c8881d34b8c90a80930ba252d2063c0a907a20f4c1e580bf900603f4049401b87a20f4c523801b1ab502a61e880f707a60f2c05f80c7015203a49fe8027019244247d6827d07d903a61e583d307a202fc06380a901d103fea02873b01fe27fa074ccb7208d02a653592152b824b8c05482b4818f0f4400280bf07a20f4c07480fd018d03a615d80bf00460f4c07482ed21ce0264b749109005a0c949fe904681ff006c3b340e987a60f4407480c7a08e0c94884828d03123eb205fc02307a20f4c1e5831d017e0aec03282e901d2031c30595c12566500cb7496ab05de40c41238f2c818f0f4c1e880bf0046019417480e9063a007c06393612426483437e830d15c20e946388c7318de30148db40c780ca008c17480c707a60f441f840e99dc652d407e92b326c2031e1d983a518ed02fe1d783ec8047008c05bc01f01ee28fa04cd4ef0576571a011c3cb0046403202fc01d06260362011cfd907a6149a00fc3cb01ee0f4402f80b704660c6429b8ee31936017c1f683cb07a60f4405b95c114d614dc771809907960f440ce8023016e0c6496685f5000a2bec5768acd070e16d454b8ae90a1e007c355846930f102de02f80b70b8e02fc03285f30632008c02f83d107a60a9c0638c5901d21db431c80ff03e61ea41f68afb159a1ffc57340ff9896592c39986931dfd03a601183190be6067409683cb171240348be917f0a6211e2063c78d0f1619fc37a98d4817f3b8c06385c7017e017c53580e8817f17142e185c7018e017c0b7819d004604b41e883d30796065407f94c7017d03fe62d8c6717d6315c3989006803f4fd48f495bb003d03e61da83af1a2103ce8f78d6681d3017c1e983cb04a63532049c09320b1038619b8afe81b744fc8be874b2301036605f8ae0818b0ddc16e93fc817f2ae4750405584ba0012011c3d307a203f402f819d01ee0fb405f816f29d201541868a11058e14443d292330b8e170c41c8b8913ee008a05fc3d1000e17cc02f80f707a60f2c1539691017e03143b4876d2ae25b443c484aa818b02dc1f681951712197ca4186c10956243c48880bd2966201c3f185c9291e06443138128817f017c1e585cd244612aa05bc3ed0ff20ebc57340999c120ebc65a4093863e443a047ca8d1a2663f2039c0b30d05017e15d819d00e60af41e983d100bd01ce03985bb00ca0f4403982bb25120f2cb8b91e3031a171400e877703020e72039c065011e006c15d83d107a60f2c12e95c127be4acca0196e909525aac039408f85760af41e880f707a60f2c032825d2b824f7c95994032dd21bdc37e96ab0b3e01ce0d98073011e2a5c54a8aab0766613a047c3872e8202261d98acc80e72ab457d83b32e8101961e8800480bf358c093802d31b20baa02bc1e30b4a13d43b640559ab6291c30b84f4809b1cfc0508768807f023c6b44005800a003c0d290b4801f)) (q (ReplayFast.packedGroup 6 0x2f8402783d48267451c8a585311ff104b65a1812781662c5a07bc0f730121dac8c441138d661cd436b410d81662c8a085d88522f6079421240d584f20cba017c13f028201f4017802d03ce0352070c0330a3e2fba06fcae901c22c8a04ec1c9170e3b9203ac64715e501ce4c5881d132901be34a806e80c31b9c62240258e7a18d2005c00b101900869fe8060803b0074010957d0011008600e809d004a0fb436080730e4e00846d28793121a0ed4457807506662bb457b82e315e501d63938e6b00e9026602e85908043007401283ed00e6027439396f126c60dfc4eb82a2803b0084590801d00e6191c58e401d80e602740108b21004a0fb4393801d15360aa434c83b51dfd00760108b210d520e6c0128021013a1e44039801d02262ba4113867d29162c72012c021013a00740128683004a01cc0858009013a008439383b7163a2ba404c833315362c840dc89c2804b009411683b72b51009604e801d08f202743c8801d12ba04341cd8f2106fe1a9c039810b0012037c02c8bfd0b7a11a4c258025121a242c32188af239230bc5738af50596087c364836502de08aa086c09d0f2200744ae801d013a11e4039810b00124d7415198b90219042ea14957d013a008400e868281bf0e4c2dd802101be042c57f838f0b45042e72982a30b7d037e39080730012008404e83ad01be1a9c5908b1d148a2a6a06fc09d00e600241d682cb037a0d5439387910ee600743c6837f2b3611e44ae885315e5008604e80730042037c02c81270259037e06f802116ce2d0c1fe869d0c06001c00486f7013a1dcc2e285bb09ca2ccc390845f1552470c45588c3043e08741518a3b07d9008606f800700e602743c8818102161714010412d825a2cca06fc133013a1e4406f818100e647bc5548b3316ce2c3410f8603139a243cbdc413381be0e3c9bb8073013a1e440c08b3300b204b663f8b42821b06f457940df813a01cc00e810d07320e4c39385fb024e1a5c06f8b3f17b21e940f441278e4e2d9c5a19383187a2dbc31c842716a246cc43c8881237221d44798af7293e510c18e8e6a821b027400e81dd0bf601cc004810b16862ff43ae8af68217002406f8b3f0c8e560446888af2e362bb206fc3e726d2173c5a6409d813a075c315407380e6394c00e957d15c21a9cb7893630b7a11a41bf839b0dea476c0b782a315562da410f82cb06ca20d498c87fd238655d4127407383ba00745af809d16462d140398b7f0b5e173c5a982f716ed02ee2e7812880e700745bb8b3501661ad45918073003a55f4570809d16fe5bc41cd84eb155501ce00e8b7701662c8c7298b0e80ab01cc02a895c815b0d241a3808280e701cc4ae40758c222d0a02ac0b3164d00f600683cf033e0f2401e846d031a01d41e483cf001a059cbbd822d030e052c0938352807b0f3c00283c9033e003401e95c100ea0024085900d05da43bc40b821100aa053203ad5c12e7a0b541f682331a5a33b201ec3cf000a003400083c9033e059c01e834b00ea02b41228f572cee5aacb238027273212aa03ac167001a0f3c0cf83c9007a0d1c10b843306960b8400280010bb20cc411b80551eae09944ae80df0606403403a8da9112202ec8be812d021a4164934908b2c3e528cbd5410d826a04cc2be8581066e0432096cafd15f226fc57940bb8b0a116c0d689dc80eb05440a2917d20b21614a0540558dfe01d41f68cbd19d900f602a803d0dfe01d41f68ced041632f201ec03d04ca309471a83ed29de342c676405580120154096801d2512084405d8b8904863c82096c005025a073c80682ed21dd06361fb8322830f5dec1169756830b0a6c67683ec82bb0d340db406d82ba01b20c1c8ff121a4f6a0adc00d0001055633d8cca829f17d49ad414dab82072a0a5c07913a9049e00683c92b82079c0f5822d25660a8444580eb0842020a090c9551f5904761998afb15fa5c4457941178a7e2cea085d235271e042c1bb409582ca0034a74809482271a0c593410da83e0e22081ca1102030ba400440f781ee602207fc481162d03f61b58d7a81ef14c4a8040f3afa62e02071c2490bfd036e587838516f902269648af4801300242e28adf01b62b9402c80090b9e2b5c044856f31ce2b6a044cae10112007457140898eee2b7c04485c50011022602c8ad501e62b8a004c00915c602240ee805881130024571862d15a6036c57297b9121e230456f978315b5002606d8ae515be2b4c0598ad101ee170c56b928d12161e9c486888710fa243c46088070e6216e423486950eee1afc492892915aa149438985192b4e372c0448acf2d62097435580e324620fb41d580fd082603fc2a58101028a00243e981030e4649c436e84ed19f5040e15582ad2579040680b853d0be20fd4c1c40ffa51a243c29885471c963f64a79813b096a3dba07ec5190a9214c4297901323764042071c0db15ca2b4c946890d110e2b742158417190214c4809408981b62b942e18ad70d7e1a543988ad50e26569c1bf928d0b722434443846b02de022456e83571599022606d8ae50112176434a89251252186c5668519251a24443f1890d110e207c48788c10e621afc238813512d21f842b68569032601acb8482f901c6030c10182ce81ef2b7c02c8ad501e7036c57287130b623c641de40db813a2b8c2e985d101b603a62e3805881b7) (q (ReplayFast.packedGroup 6 0x3c9c334415785c21c3c136815b02ad0756170815b8666017a0abc6432985039e104864302ae039c10d815b07da50a400494c3066608aa0adc5390455055e10486430e921c3c004879104560a7429c98e281cf06f4115406f86aa1a543598727037a24b44988af50c8609fc0378eff14260dfc02f87a50e9e2bca037c709115e5ea419887270c861d340ab86b324e65e8c21c97b103ee1a540ea81bd02b62044073811300de0e841bf803484ff2434bdb415b855e0ac438487270d661a6493988af2f461d34bd484391b260e1cb5240f58dd24b448e340f3a446533c13240db81e62d2206ac0db15c20fb41218af90e2a035423b80b301ea2d7c2d9890716fe04c60f795a281eb090c1f685c716fe0ec4c39985e81ab036c57081f915f20b241f6838d16460ebc07a8b5f0b8e170c2dc815b16a627dc235890d122204d40b7881f0fc603540c940f583f20e34153822716463964b1286ab133e53bc06d8ae104861c5407a85b1168903d657c82432e162dfc1dc818481b72be40fc80db07da4fac1d093f916fe56c448587a701ea2d7c1218b6931b62d1207ad3f916fe0ab49f583a12f0205bc17083552b6224344858911103e1e9c3f187330bb2090c5b4932d071220ec3f380f52d3a401c5a985c9166903d60cd813102a6064c13c832c815b03d46228507015908761d781351c9e4b0a0fccaab01b70c0c06d41e9878e00020add8d116fd03e6183830c81b708dc0f4837f01b6056c00080f9006906860fb81a081f3518407698831916001c3fb40db82b6036c1df81e900020f1c185837f01b603e434c8b7f07da2be4121896d12e21acc32f92a31dfe08741c3890f15c2201c4608803317e09fc36e8e77017a035c0fc84451a3e32b2185c37f2c2e28445708387048507a611b81e902b60c2c0008043061b05749348c8a86170004183c0432d8e03b46508de281f35b3c07c8c5083d300141e1800081b707a41aa83ed043a0aa42e38b5f0d32174c57c80db166a0e8c27e841883d30fb418385c70ba62d7c0f48b53166a090c4fc8b4483d32c3c2ea87430a422b845af8b35043a0aa434c84bb0186233c46687a710024734c5f83af03d10c1e00b800106070aa41f642ef96662dbc5a8820d07d906c60d894b30491073e9cd981b273101465e181cf00a2467a15ed0cd316645fa15bc54f02b907be2e38146831335fc0ae41478e7617ec39d8147056e0af457c8a9703de1d043928189071608ac57a8acd239a23fc457874d0c862bda0c4c3b90dfa4f7c0c442bd828e0bbc39d856f0ace338a0c4c743283a1bf41bb917d20da05fc0c490c92b663f2a15bc6fd060107be3a1873b0b2106e61ed95b319d9051e0a383b903a61e740a386fd06020ee415e82ef0e821d0c95385d302e607bc1c5836f001204d483790590b620ebc54f83ed2e9a486c81881b9167d07be9ef95c1006a5ce40f780a90309051e1dc85a105de1bf437894a107da04d42e983af056e41640a3815c85ef4734a628a9e857b1e7c177873b0de20c0c12182f7026a0af2181c73b04861bf42e9879f05de1cec3a1856f05ee0c0cad7830727be5ce409a84f910a241b2183c74305de15bc39d879f05ee0c0cad7838b1a5e1cda181c743228e30140fa42f786620ccc01a838b00110bbe3a186fd05de0bdc2e38bcf06030ee4a3e42b7856e4e1c1be42ef85de1d0439d87430e4a1bf41dc947d05ee2a5c5eb8bd317aa1c2434a864305f22e2cbee942906fe2e5c4d4877c85f3190c34a98510602076445e8a3311e2176c3a642f78e761d0c5a987410e862d3c3a18aef05de0bdc3a183ed0a8a2d4217bc7090e861bf4bee942906fe1a8c577800916a223fc199980685df1d0c11242ed87da07ac589825329010b9657e8b490a3207ac38980b70c062db2171c1eb0c760b8c36786ed164e38dc942831485c718ec3588afd06960e5c0f5871107da22a499781d9036a22e445f80711c0647243d68b1304a60b1c11088cb11ae208a16fc05916f607ac3888b391e4e233c3d3826b1b950b3e384873330be12bc4e081131dfe0cd40ab85db080108360ec86bd04190af689f87f720b105860b0819f23f5048e1a5803480c7018c1748bc90af6048a15bc22d27d909a60b2855a822f0b54134401d803a045a08ec01d0239036e00e80da81e7007407942b5803a308a150c01d31f9023e00e808e80cb0074032400f803a003a02fc01d00bd036600e80d8853b0074546425d803a09720d9c01d03650a6e00e8ece8533007462c4241803a090214bc01d1e690a3600e8d24851300745e04285803a387a136c01d188d09ae00e8e9084c3007429f4255803a25d2127c01d1415091600e8c38848700745be423b803a362a117c01d155908ae00e8afa844b00745aa421b803a2c42105c01d168d082600e8b728403007459b41fb803a2c920fac01d16f107ce00e897883e3007467b41eb803a2e020f4c01d1a1d079600e8dfc83c700741cf41dd803a17020edc01d1ba9075e00e8b6a83a71374118859906fa11cc23a82dd0065073e222844717750726a678295184903fe07b80fe836f364413688fe83634d7ca5985fe835b5b3444585fe834b2c540598b32831700740c541a1809205245f24191884600ca0c3c0b315350606a448af282cf14640a8c717016d05361df80348297322c9c38de2828b13a44cb404f852e) (ReplayFast.packedGroup 6 0x2dc28b85aa828716e4b5880e70b7211a4355834b072e0aeca3a83df015e23bc2cb413b805e01d402d8ea5001204b4166802b16ce1c440738b4324621464a2b8b6e825b016c1d382cd023204ec0a1812d30be2d0a096cb170b6601642e2812c8287180c16687310a3227c405b85b5121a3784590413b82321cc459f8b1d0a3216d4a5f41198e221c4c59f40e7869602ee1cb814c80eb039c017805b00ea0fb41d587310d8249ec485802b053a262c004839701760efc06f40e780b601d41f683ab0e621b0493d802b0176243c4038221054e50842e2836c81bf00d401e83da8137016c00489d70532026c14640bb80b21cc402d807507da0eac360927b121600bc0158543053a0efc4ae898b00120e5c1909059026a2be440c8bcc80eb00ac14e802f00b60fdc2808009072e1cc43cb890d044600ac4ae8075037a2da43888603016e1464350407595f22bcc33c948b0d5602ea039c0e7048500be06f807300ea171401740df80e6016c06f8a9f16861acc2ce8aec81bf01cc03a805b0e26037cc12891711f217148dc882081bf016c03987310e2614643ba8aa910ba2a5c93e82cd121623743018aa480e700ac55781eb00b601ccc128b4880e700ac1508aaf11f247cc57e805b043e01cc20c40758056016c09d8075023207ac5bf870901bd046603a813b00b604642318142823300ac14e80758276016408c807503ea3bbc115802b03d6016c0fa98ab121647241d3957f2fe60b34486877502920824a19851904150526c55890f100e23040a883ed121a221c40f86b30e6207cc12a874903ba0744194832f03fe05241a2882b03ce18e45e5841123ee082a0f3c723132e0ac464c41dd8d921cf431881d70c7227ea0a8c2a913325ed446984bb0c7208240e88b93040101d608c813b0056016c0a1838500ea1a8a0a1c3850d4623e48dc8cfd31562bda08cc13b0056016c0a183850e2204620a1c1d70e2e082a0a0c595041504fe2d5816f11c608aa09dc059005608bc5548aaf127a2a7a08ccb6d1b462bca06fc26b284a2bf2039c02b064500be11782010416016c11583a7192e243410f802f0a320544142402f874e487c933402b81d200bc115802f0056174c57589f915d901be2ec819503161792017c02b00b60b341d2802f0d2a01bc1f689e90012037c384814306fe171c03940df805600bc02d806f07da0e9406f80e9036e2d1206fc6950a8622c4b87800880e7037c02c406f8ba600ac01785c700b206dc9098b45005600bc1dd85c700b206dc09a805b074a150c602870900e615bc037882f0012453c03bc397153d00be09a805b074a150c0158c05005e484c1dd82430b8e01642b7905302824a9ca5a813f004e046403b8a8e805f016c01583ed0b8e01642e986b704421ce4166820109d2030c1068d9f0412074436287410c6e104410584bd12ce47da015c1f515ee00ac1f685c700b2484c02d8b770e1220bc55487591642189447a402b81d2174c599805b018612c41d482710a86077439d802b1f7e1e8457b813505de00bc7bd402b82764e1c06780d12966378c03d8079005600a43d0962f03ce2bdc31b82ee83bb07742b78b7683bb030c25885d904e2150c2c88fcb027652cc9c3980082a3180c0a8415b8b622a7a089ccfd0e26368c54f409d813a06aa03ac2e511fd016e02d821b162601d402c815b03ba17ac08982a3161a02cc6028aff13fe038c283858a8437056c094805b047a1cf458581131602105c573821b161a62ac311890d046a2c0a11ec113047a2bfc0598b0c847b01d402c805b02262c040ad81290e621afc10d81dd0bd60a8c58686953156243c4608b030e26569c1bf8469047a1d9c5f383de847b0d3c1a8834b0a12097444183f283bb01d402c87830226016c03a8059033e067458082a30f2200f411e8b0b2592243444385f303ba1db439f863912b604a211ec73d0b4a1d9a0eec1131602016c03a805905461da458185650b0e320409441d58a8604d473d405b82262c0403a805904362c34587870900b6377447c91b902b604a4946878282b701d40abc5c300b1044e0ab807580ea2c4c2e98b010436044c09482af1619044e03a85d1162501d666f80748223623c088989280eb2c0c10d87130bb20a5c1de8b0c80df174402d805911c204a44fc823d167d016e02d8b0115ce1cb43c1809b0012144434a837f0b8604a494684611611016e3a483850226171c1b689350176026c3a48b89037a01bc49880752462094c02d411393d62a5a02dc7270e121a5408989c11dfe12bc27684e700b5037e2a18135180a0c848db40bb82b61d2405d80b301be04b205dc0bb013600242e7812903aa1d2414d846f11fe22bc133837f15da11e45c48c050b9a0c840ee842f2b25099e19b80752405075605d81d5066e5eb20eacb170b66055e2e280588177026c004837f0a222bfc581957b2b9e23fc43e88af0176373450d976281370b8412e815b0706055c585809b04da1de4584409b8e1e075457f86ab04fe174458087410d8a04a49068ae701360fb41998266855f27e4581427f8b9a173c09482970e821b1451088ff304e2c0a0eac0b30b9a173c02c812926ce15bc27885b326a9056e10d822b066e082a0abc2e102b60b8430d815701ce09b412e870f275a074450c83ed03b2017a0abc6430e1e0e0c0ab85c700b20754bd488f11182)))) (q (q (ReplayFast.packedGroup 6 0x1a62e88068804700d401183dc805717440158069827e1cec3d186cb275e171c8fd80cf029100c604b8f8c805700c404585d10e761e8c36593af25c600ac04d800114d233b4a5983dd0ebe01a446a8277011901a63af88d514d201a204dc73b01d217443d186cb0b8e48bc0068023038e00d43af88d5275605fc125402b8eda1cec3b292e301d2022c3d186cb275e0d441a78a6900560004676809b010603ac07781c704ee446488b85e12141026e03d80ce80571bdc3438375005500c6074808b0ba21cec3d186cb0d0e4ebc97185c72dba58cc2189513067200c43b686f72ebe33b4006802306ea071c5e8800516160d6405d409989d210b443288e4811b4e048b8408b8e764ebc1f6407782d2048a026d5af26e9008e026813d079a0f0c00680770716008c135808a8047007c34080231bc608c41be892714ee0b742548139013201fc0464023819a5b3402c8afd0046249c2d08bd0813317ec5bf800915fa0ccc01189270edd022e0ae85a1057901de03b804d027a2c4c04582bb072e2dec0f5818d07da365c004408b96fe07ac57e8aaf0e1220ba03bc04d027a2c4c5bd81eb01261a540f18009057660841f6404d80ee016c1c6838b07860034153837f009a17ec004808b07662bdc3598eef04565a9457c408b81162ddc0fa8aa9305a527a045d8cd0d663bbc48788c10dba137c04c81c6809b0e341c583cd07860034153837f01f208b40048059009a0ecc39988a712161e9c17b81f51dde3bfc035863909be02fc04585a106f901361bf8af704561acc34a8715009a22741a0407780ee1d240de8727075a0d541e683c3001a0a9c1bf913f217a0c5ca4f88c11216472405380a10d6619e404d80e5029205748be816f0e960d8c337872281cb44fc0a982a7143a007c8878691009607dc36e86d92efa039422281e10fea093c3d840a186fe0f0c00683ad293e242c3d380a10dc607d48df877d02de1a440ae801f803e146a053c3ad062e201c11091e502f20a02050d49f12164724393837f2dde0d7c33996a503e901de03b8243075a0f341e1913f001a42f40a98077014201640fa80a705960b4c1668c5321de095c11740a786fe0eb418b88c1054e18843598361121605bc8e48de306be19bc36e84df020e071a050c00d07860f341bf83ad062e3b9c85e913f00ee0a9c10f8da3014e07c40cc80a0814f087c1d683170ffa13ac9a286b303c9028646087fd0ee60dfc19f88270f7e07d435986990dd609345ce80a680ef02841d6837f0a02044c41c86e912161e9c07a8ae1092201da07ac3ad0a020d54049800881430eb41bf8719121603d204dc2bb072e026c1f6404d8d2a0dfc050804d0eda1c1c31c8ddd250a1c8a07cc04301f104f61e1814d0e861e8c0a385d5244600340a4813d00b105360a383c3001a0adc183825f0f11051e1e19361275e051c017413d8786003433d86cb0f12322c0ae85d1021e04f42d0880f17a10526645950b02b901161748dbd0089050e4138344827f17cc9d3413b989230c2096c5c3005d0246a6e85a10122129a094c3850f5d04661a5838b00690456145924d2a6a0efa089c9051226471a088c30f1b21039e5088008817716843dc40b789c25a4a04bcfcb0bc23f22017c02f0251024e01781290126025c02f8b7a812f00bc0948093289a016c1a58097016e02ec54b821f075a08ac57b86950d661b8205dc34b005e04a4a268093012e019405bc05900b600bc094873f000e521405b890f1216244412088c10f4e1eac77786b30176087c1c2851d0aa6173c09f82010b5a044205dceef045e552454f40b7a90a242c8e496fb022608ba04bc02f0252025c05b40938e7e0d2ca2392130142264c0d782730126185cc4d40b7a89a01640fa8af7290a242c5b387a731b62d0a04bc0b9005e04a4a26805900be016c31089110f56242c3d3890f11820d2c39f80070a3a154c05b816f012d02e634a869303ad025e02f80e7057600bc094944d00b2016c31089110f56242c3d391c9121e2304436931908ca0d2c1cb873f0d66001c28e877f0aa60b1c16c83670cde19dc05b9785139605d4114811904ca0bf404b8155036a071405c861b0b9e02cc06c8b150c5e2c746c884b70e2227d430c40b78a3a173c2d585ad0222138c100405f805e04a451e8b7f289a0d2c02d8afd059a017c12980bb016e07aa02fc05b15fa0b340178129147a2dfca2681eb000e017c5ba8115155e09ac22487a50ff50456a2680590e7e2db431d82df0a3a154c171405f805e04a451e8b7f000e1fec02d8afd059a00bc0948a3d16fe51340f587a500be02de557826b0891017e16c82d70d92045459385cf016500be02f802b171200ac02f8afd005e017c0158b7b00be00ac02c81eb00eb06dc5a4402f8b8a017c0158afd0e72016c1668b7b01662c9c59c81eb005e1dd45a482e50a321c4c419814300120bb49188b750c0a2374442835680bf017c0eb805f00b608ac0fa8de1121a082c301816680bf1cc4015805b016e01d4004805f05961c540c6871e80eb02dc03a802f005604b457b8aed127a050c02c412d816e1cc40158ae915ee063493e890b0f4e55ec57641198d564f9c2f48032816f01d402d8ea5001200bc1d38731005604b409d927d121a242c8e4814300b211a42a180b702de232c1f687290bad02de49e873102322cfc1de86030b5a) (q (ReplayFast.packedGroup 6 0x40bc013800f04b23cb406e823704b60aec00f8f7b010e02943df87e7033617643e288410f820c1401b83c3000a005c00887b50866143c1df8355156e3f640b283090996483a008c20503ee41c41479038801f009c107800f005602340088043207207dc025800d205e00e479680dd006e003c6b78f7b008e1ecc98287bf0bb25a4c23b818f1af640bc75485df0b4241ba023c00f002e0efc0068011205e00e479680dd001e02346b78027008e1efc3f3819b00ca3aa42ef84f300a1019610780fb0589011e0088f7b00723cb400780272d26011c0068f7b01f63aa4b4a84ef00a30ae48374047841e0b12021c00f29de009a008c00f004e53bc046801103ee003479c800f004e083c01540118022003404680272486010c18f81771e7232a483d4043811a009c96e82e1078e0f0c77a8011001e083c0be82c5001a034c07680fb23ce35ecb3280308023003c01c800d011a35bc013820f078e00ec008802b81da0b12008c00d004e023400881f729de4282008c00d1e6e00dc67a8011218a0124013808d078600140628fe10056433c0218437087a4304a2790be808700dcb1d82e12b1900ae00690c51e6e33d401b808d078e18e42229253012a4e12008c049011a0f0c00283c7001a5afc8678205018a3f8404a90c9270a111c929400f807200340468d6f004e0f0c00283c704e20afc1db8293050e0a2c1488cf5008600ac0238e831d0e00ec79b90a11f1a2bdc0078a97006e07dc170823f067a068441288270f9200443df94d12d26104c900404799ea35bc0be8f1f00363e7c01b800f03ee0b8419e91e7034220942ec87f5002248b40f084151f8900ae67a83051ade40bc7bd8f2d207200dc0fb8047009a17642f8819b20da1fa43f58a532c1e418c82d802b07d65c02026c433245a14548318489086a416a023c0370f664c1402387bf0bb212c4b4984770a15010e0068039052233d4182828b057e09c40468d6f004e083c1e183c7008640bc7bd8f2d207241a401b81f7009a1ecc98280470f7e02da026c43308861114041906d176605943814043801a00e41488cf505160edc0468d6f004e0f0c00283c7008600ec0324043860a05f478f801b1f3e3f2401b8af7001e07dc170963b09e6479a01cc00d013600e201dcac31ced009e026808d001a009c84c83c3013e0012013c08d0786001401382e7009a002201cd6c91af5009e04683c3000a0f1c006807121aa012c013829100a23e540be8099206201fc0ac815f1fda010c87e803905d2043c95382b3220215845cd845326f6489a013c03b004d010e0428f94804f010c04c8f9501da32a40649079004e05dc09c9030813305f48189269010b05e483c407180760f0c1458a6b005a01c4a9a8ca91f2a010c09c80a080e30a2c047405181ae029c04d8f94807702341e18005078e003411b82c101320d540388051060a0214055815301ae00ec05d81011fd902eeb0b80a182fa40c201dc00500760b9c0fe8389107a20a43f787b5068a02840df945508661d2432681a30cca61ec88e40ab800a3e541738389107a1fbc0509455034661ec7cf4085800a42641738389107a1fbc0509455034661ec85040518132089c1e3807106aa0b0c15d8237011a0f0c0028017001a32a4064809b06f6045401380852b7a014404f80a7a13203747a140519d6e029c055909920f23d0c86a80370096054c3f386fd0dee066c0bb85d920621ecc6bc97fb24c204e44c6855f2f360142055c2e7071220f441f87ef0f8651540528f46814f1efc41d80a507120b9c7a140a185ce07f40dd409f85ce0022026c3c30099026615d808f802e0efa026c01703560132046c3c7011a3d4c00690af0132026c7d681792102542c047409b85225892047c3c7228e0034857808f013232a47d685a101ae452c2ee819b0fd24c0408792a72c2e2e6c2a18ff9228610e4055408d878e0034857808d0132249c3b791470bba452c04f8fad02f21684840408d878e00340468099a08e42bc656817719524202046c3c70786001400690af01ba023c0cd87e70f7e023412390e7041e08dc04bd6171dc9023e65796171c890236b0f80a52102021c6548fac8117059428740699ad63f82026c04d053a01340348005005e2e24350895d0cbe023c34a82bb07da60a448587a72a92055a034c05b009b33644e282eb078e5a42015c489098100662e392e30e764ebc2e880190056301461b8dd919d6023424d402b8e764ebc971802b14d200642e887a30d96171c026814b296633b40c482451866168464d85b1185900ae39d800d0ba21e8c3658295056d0066034802b01161cec9d792e314d2126c0158019082e1cec3d186cb15d50066034873b275e4b8c5348097005603a404585d10f461b2c33d8099003245c488a827704fa000428d8fc4803301a439d93af25c629a404b802b01d2022c2e887a30d961a1cb6e96332a260ce4676876d00321bdc00683750c76071c66883a31a4d026627480990c762bcc0ec8c5e812f01a401580e90116174439d87a30d964ebc9718a69012e159c8be911903b209f46698fcb082e58cc8cb409780d21cec9d792e314d200ac04587a30d96026c04b84171b19026e034873b275e4b8c53480e9011617443d186cb0d0e5b74b199513067233b43b686f7001a33841ba81c7074634d204bd11503b22bda046ceaf03d9) (ReplayFast.packedGroup 6 0x173c012c6b300b60164275822f0c42243c460802f0596080406c84e9004a05bc0b6806307d9009602c820109d2036431089110f56243c460886d100e1acc1d6851d23b616b410585e317fa090c03283ed04421014061866d050612f4c4981d10822187431c8025041101961178063a462014e104806703ad0146017851d00b2016c00482cb0e2a0e0c2b5869519d227a448088ff11f2230440a91f312ca01444c085cf01662ce459384e91e4e12ec101805323b616b45a498a911f615c42ba8199102204a40bd957e80a71a5402d816f031a4f12028c00900b627a41f69361005d0136001800080970fb4154822e80930dfc4ec404783022a5a021c3b729665ce407982fb001d00de4ef91928027004c01b83ec80770b1c37b8a492f92386201cc05902b608ba01bc2710ba200dc09883b906020e3497191e924f200d49539387015206e201bc5d30b8e174400c827100b200dc00082a9154208bc54e89f9153d00de1dc800d24460ada013c169004d00ce1c88116805b04d40ea9059217a4a9c2eb860d2115006600c8b42804f01dc0018edc8033010c00c81f5004e2bdc01d947715ee006419b8b7706aa024a00ccaf7004e00640fa85b10e2600cc01b802d004e17645bb8bfd03ea16c401c9417057215442aa870d1a66292c8a54039857246aa01bc0270bb200cc5bb8bfd03ea16c42c891ab057200da019c039003207d401385b10e2600cc5bd87330306221ca088b50806707d401380330076010e00c8b7a8077631ca4240338e7e1474386801903ea009c2d88713007600cc021943b16f5010e5ca81f4807707d401385b10e2606cc39983b317be518a019c019003e00ec48e80328077006438d85cf0da100ce1bf873f0a3a1c3411386ab0e3611a401385d90d8e00cca3e837b0efe4abc00181712e52309418980b1007607042c480432376098c04840438e7e00842b1403b884a282401240338e360dfc36381c90032007c39f851d0e1a089c61d846903ea009c2d885d905ba0b6cb8c80af016200cc21280e1080e575c25082a50eae0dc413d8275227a0ba46434039803207d401385b10e2600b66ab866b0e66518c34d8d4e803300b45bb85d100320ee4017402d94ce00b402d403783ea009c2ec8bfd0b621c4c39683371452289469f9411026a2214443887529321e9c45188e9032e0664a56945b0bc65d8c1688c2f14f620f41c4402d804e17645fe874903ea16c41dc8af70ba2164415c81d3254e41ac09a8b5080571f941c5834b00165bf40074027804e0fb401580e902ae00b45bd8059076e2bdc1d9813503aa41642e28615056d009e0138355005b055c017402782ae009c5a8402b82ae2d42013c0e916f60ed402c85c5063200ac138802703a64e1c9e78b32804f03a45bd83b5081601642e283190056243444385190d822bdc09a94ab08e22ddc2b2802701862cca013c9110fc6242c3d380e916f60ed402c819302de009c00583c12d6a476c590402b81d2086c5bd4027aaf607d2007c00f07bd007e1c685f8802f089c1c6837a802707bc94c4011844a04d4115400f800600d2005c31908d5000e0058027002e0f0c1e380030522289c91180290df6585c50896e904b605aa001c02700160f0c00b83c7003e000c1df80130182542c128879a800700341e18005011a002c00f8017078e000cb0b83bf02063f82001c3c3000a023400f800302360ba400b83c3078e039c1df40038016003c0019617202d003e046800b004e2b0c0fb96171fdd000e008817901ae02340a983c30016009c182801f078e003c7ed810f011e28449538b9b0a86404c21c802d03364c1497f87eb0056000c19980c3134d00b62ee85a1203100ae3f487eb1052583c1a1958320221d24b1f901a8027057c93080a30025007e013820f078e0aec1e1809700150046013800b0022083c1e183c7012d004e01696e8802302340068f8d02a60c140058027041e0f0c002823705760b0c12c8cf51e3e53bc7cf81f700223f145458fcb2c2e3dbc17482f100c636a42bb81428023023401382bb29de3e7c0fb82591e3e003467a82371f1a054c1e18005001e3dbc1748da9104e0c141788345087610d43a48fcf2c7e3f02007d6170017009c107808d078600141e3800d001e08dc15d82c304b2096c008801302fa007c0058cf508ce2ecca778205006e01246b78f3900360314034802b1f8a00e47e5844731ed00e60b28c42805700dc2bc81df0f821412005c011002605f4006800f0576009c12d8259046e02346b783c3000a005c1e3801f19ea35ec23394ef1e72006c0fb80c500d200e40238fcb1f8a07dc01b80490872151c02987b50015004e006800f05760044013825b04b208dc0468d6f041e0f0c0028017078e00ec79b801f006e33d46bd8f8d010e02943e088450fa21f6c24b8fe10056433c01c90c9008604dc0098047218210e4529841d03ee186c10390a0808f011c26b8cba808f042412d86d28087150c9d5844f020a13443c0403988b6022a015c049040a29ec6d590c504d24322008c00d205e009c00782591e5a037401b825104b60b0c15d8237011a35bc1e18005002e007c1828f7b010e02943e087c50f7e21043f3819b0bb200440d4903903ee1ed4219850f077e0d5455b8fd902ca0c2490784cb009900460068027001e096c00f8d7b04a2202c006808d1ade))) (q (ReplayFast.packedGroup 6 0x5c5e6947f290a633495b83ed07421c941169429003e4acc1be800915f22a5c02e803b15e5005e02c85b10e261a5459c84e9312662a42f386390aca2ff40ca8b7f004e1cfc3b6876500122bf419886f705922db44cd8017155d011e2e180590ba2001c48088c111f246e402085b1263205cc0b8804700ca173c1f68b390186366a032c17102e650a400f8009155e01945ba861f16d901962e180590216173c31c8f271671011ea3f948507da50a400f800900d6011c085404188822d22003c5d10d2a170c02c954900f2001c004807114420dfc03285ad056a062c2358b4900f22bb439985cf165211a435585c300b205bc0b8812b003e010423683ed167e618c9cd81450186401c03486490c963dec0cc833a800f174403c85c300b2147400382d50e1a50a457687fb28be1c941f68b4505f22d0203cc05101261a82036c02f00422aac54b8aa12ade2a7a023c639008d01aea42808880cb0e1c01c8a2080c32bf457c96f504550136b549511001a49da018c019025a013415385f512320184032804d2d9a17c42fa8319025a17641a8834b069e4e4c9cd81250a0614241f688c9016631140d282ad01863dbc7e68f1f1f9614c4018406180ca04b402682a70bea018448c8351069e140c284818680c30134b6685f505520fb409682a7123208b41db806080cb04b402682a72d9a17d4010801900262464198806505520fb41db818500da322a032caab155e1c9c95b85c3121a2a844579763153d0136b6685f5009a170c15b40459dde01ac02240638a6a35ea02ac0fd029101261fd877c808b06cc002401d8b8e036c2e185c5005e049c06c801d00161c4c3988048806f170c2e385c50bea17cc2f78019006e5bf472a9679025a03fc9e4804500420034144800100aa18e403183e901662c62031c0db024e1acc13089e10e621e4c487890d118222bcb84920308fe61cc11d4045806e5bf400c85ef0be617d42e280450eda0f4c00080559b3201946798531024d01162fa85f30bde00dcb3c96fd21ea03fa01bc19f033a003401b80790bde17cc2fa85c30b8e1714a5a8055039a00f4c6a84a90eda1a343429349090e011414f84aa806f00642f785f30bea170c2e385c500f6003403e8001296a01549e484551b32384c67980370a8e007202ad4b500aa0dfc03b8063296e4d2447780fe80ab11ac02a407d80fe0034040807b0be6170c2e385c5296a00f425496b531aa19fc3469349137a01142558051077e0f14a3a809c80f34f84abb98d48097012c000407387f61dea022c37d078a0dea020c02300062462018c5b71132226c3e887c32caa047a010c031003e021c01085c501a100860398003002601dc01880210012089c02080191cb2171405980d9021a2c9c3bc8b1c8083022c04380730006007c03b8021044e010403c807d11da0494a77821104262464001801f07da01dc0108009029e001402280848083022c04380730006007c03b80310bb2008400485c3254e023448c85f3306603c4b3c819d2c7a053c10b85a90d5602d4219845524820014022914727a20102046c00307da004c03b8021044e620c01e92351a6623b4071824929de04bc0f480f70f7a2cec09a8aec811701dc0058030810f01dc0188173001501ce00f8077006217142e1941d0026037c021c00d029501068a38ee33066411c7fc8133008100c60098031003e0fb2018c01900ee089c138846d008601640028031006a003c00192ad280e000406a8073010e38740788a3f01160c44379408b800212c40108009044e022c355923d0cc60114769408b860a59e414d8df909e21b5457481fb164e24ec167408780ee003c01a8003280e01cc00080d5255a0014113846d004200241328e5929de5af4332811d26a204846ed407380421bfcad99535039500c603b82710042620c01886ff274208cc71a95350006072a018c02131065e7c698822704e211b4021806103d20354018851509961d8a030c1cf191500c6198805900121c3c018822b03d601cca61875d0c7215bc21382248063002438783310d6e01640188afd0cbe0ef43a885ad0aca2f42018c0090e1e0cc435b805905925dfc01885651a5e539c3a8842716e900c63968331038e2f4401881e90b5a09e49958bf8808701640108013003e11b41f680190086620c6988513019e5ab41008b3902222ca2021c013003e0fb403b80590042002401a800f0006010c9568f1b00025ab406a8aeb04022ce43ae8333179a176c8a2403396a6089477b8b568043089c1c892492f02000c0b880330042006404680610b9e1d14021865b1a0a2eca030d781072250a41139249000605c400c808d0b42003c16a823902e600cc00983a10e8e022c0308c2504ca396413781c329de021c0c8863280c301840568bfa81170e44046800f06620064a1482272492000c00080d5000a5e040b8802100661c9400983a102de0b841aa8237011e290c0da83ed01720e244e186b7055a20ec5798b6d169a1f9c09a808b0fc241a47668cc2811f0e44046800f02c65e02046d78102e2089c1c89249079254b4508408ba0de339409a81da810f02cc05c810d163a19745934085818e3eb203bc39700ed020e049805080ef0e340284071800a0e3417b406784022a743038b3480cb36f400c406389660012028c019025a00bc02880630ba207aa031c009005e) (q (ReplayFast.packedGroup 5 0x542d68039239a0024a14838b064211941f682a93196000436e80bd0006003426f8149009d0046003802f0016001402c83410026004411583b300590046003802f001e00841db80030095003e005800500b2001c1a098ab121a221c398800f00220502007c007005e002c0028059068262ac48887e3121a207c39886b30026005c2d6801b026a0ecc01683b700060fb400082a900720e34235816f0fc2064c0ca827928d6003a00dc00500b2002c0038341127a2bb200bc007005e002c0028059068262ac48887e312161e9c486881f121e22f452d839514420dfc371800928520d2c3f2811907da003c0b08003032a4ab4a29876d0002087457a8ecb0c720aa46464015801662ac48587a7000e00bc0108eef179a01cca1481f88017001c017801315fa2d5c0f5800500ea0162002c5c5000e00bc009800b13ee00847778015001200141bf80170d661e4c019890d1216207c3d38049048601841d984a4802f0024003802f002600840f58b7f155e12545b64005802a001c0178013001600844fb80050366005c06f8035054e003410a804509be34cc07140178d66001c0178013001627dc3c9890f100e0054004802107420edc03383ed292601b200ac007005e002c010801328520e2c1f68321002a0004154806d155d005600180428017001c01780b3002a0fb400d801700060004154801d0b1a502c18c85f10056007c0689387007e002c03b8a9a803f0154754800f0daa539c5d9401d800e038c12481b100623cec03184690039006e00a83ed000e00bc0098749032a0674006803d0be6067ca5a94b300021db415582ad0c72169430482f314d2544c356813b0f7a243c45e88bb0186401c00d8fcb04323f1200ac007005e004c00f83b7002e17cc0cf8015005208c42fa83190196013401b4017856e18546f183190b4e4dc49b981ad05ea0f6c3ad876110f500561db822d033a003401e819f0eda12a402b837d13da5d5a003c5c300b2147400381f304aa17440f5801704861c9c2e780d9040211a427497b9121a242c48888af23921eac105926517fa39ac3298651034e01bc44683310b5a008c00785ab0742000c03b816f123208bc02d80250f96005200bc5cf0b86016400385d103d6020c1159485121a207c1d9851d0e7e1c3400482c90e6608042748017004e0fb411683b705fe45dc9558022804f13a4a42890f118221b41d986b323e2101406188e70cda12f40e887530289005e2e18059000e080427485d103d608aca42890f1182014a003c5d1000e23e48dc801700a2016c310805e802f001c48187ab11f246e447f8815120223042e885c300b201042d880470b9e) (ReplayFast.packedGroup 1 0x19000e00bc002805900161acc1a098ab121e242c40388c10f4e003c0108eef0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38674 : (runProg 6 (evenMask 217) (s38674,get4 s38674 0) p38674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h111 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7133,(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R Z4346 u91 91) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1735,(R Z5215 u91 91),Z1735,Z1735⟩,⟨Z2507,(R Z5860 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z173 68),Z3713,(R (R Z7352 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1153,Z4702,Z1153,Z1153⟩,⟨Z1942,(R Z5359 u120 120),Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6342,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R (R Z7566 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1326,(R (R Z4815 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2060,(R (R Z5497 u91 91) u114 114),Z2060,Z2060⟩,⟨(R u121 Z2943 121),Z6666,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4047 u14 14) u78 78),(R (R Z7796 u64 64) u128 128),(R u15 Z713 15)⟩,⟨Z1505,(R (R Z4903 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2267,(R Z5693 u114 114),Z2267,Z2267⟩,⟨(R Z3182 u64 64),(R (R Z6931 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,Z7186,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z4398 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1797,Z5251,Z1797,Z1797⟩,⟨Z2635,Z6002,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3759,(R (R Z7422 u64 64) u128 128),Z225⟩,⟨Z1179,(R (R Z4759 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1968,(R Z5407 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2761 53),Z6414,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,(R (R Z3983 u14 14) u78 78),Z7635,Z464⟩,⟨Z1352,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1352,Z1352⟩,⟨(R u121 Z2125 121),Z5531,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z6734,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4174 u120 120),(R (R Z7836 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1553,(R Z5088 u91 91),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5741 u114 114),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u111 Z3257 111),Z6977,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3603,(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z4551,Z1087,Z1087⟩,⟨(R u4 Z1834 4),Z5297,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6126,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z295 15),Z3799,(R (R Z7473 u64 64) u128 128),(R u15 Z295 15)⟩,⟨(R u96 Z1219 96),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2004,(R (R Z5448 u91 91) u114 114),Z2004,Z2004⟩,⟨(R u53 Z2821 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4005 u14 14) u78 78),(R (R Z7711 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1418,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1418,Z1418⟩,⟨Z2162,Z5556,Z2162,Z2162⟩,⟨(R u121 Z3036 121),Z6801,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z891,(R Z4230 u114 114),Z891,Z891⟩,⟨(R u96 Z1633 96),Z5136,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5783 u106 106) u120 120),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3375,(R (R Z7015 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3672,Z7276,(R u4 Z156 4)⟩,⟨Z1118,(R Z4606 u120 120),Z1118,Z1118⟩,⟨(R u53 Z1877 53),(R (R Z5323 u91 91) u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2716 u114 114),Z6218,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3839,Z7514,(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4796 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2032,(R (R (R Z5469 u91 91) u106 106) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z6578,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4029 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1470,(R (R Z4887 u14 14) u78 78),Z1470,Z1470⟩,⟨(R u111 Z2234 111),(R Z5657 u114 114),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3094,(R (R Z6873 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z942,(R Z4289 u114 114),Z942,Z942⟩,⟨Z1659,(R Z5182 u114 114),Z1659,Z1659⟩,⟨Z2472,Z5815,Z2472,Z2472⟩,⟨Z3462,(R (R Z7081 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,Z7140,(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4358 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1760 u106 106),(R Z5220 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5866,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3721,Z7368,(R u1 Z180 1)⟩,⟨Z1158,(R Z4716 u120 120),Z1158,Z1158⟩,⟨Z1951,Z5372,Z1951,Z1951⟩,⟨(R u117 Z2747 117),Z6350,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R (R Z7587 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1335,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1335,Z1335⟩,⟨Z2071,(R Z5502 u91 91),Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4126,(R (R Z7811 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5061,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2276,(R Z5704 u120 120),Z2276,Z2276⟩,⟨(R (R Z3206 u125 125) u128 128),Z6941,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,Z7196,(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z4407 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1813,(R Z5264 u120 120),Z1813,Z1813⟩,⟨Z2649,Z6034,Z2649,Z2649⟩⟩,⟨⟨Z251,Z3763,(R (R Z7433 u64 64) u128 128),Z251⟩,⟨Z1186,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1186,Z1186⟩,⟨Z1973,Z5417,Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z6426,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z3987 u14 14) u78 78),(R (R Z7659 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1363,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1363,Z1363⟩,⟨Z2140,(R Z5538 u120 120),Z2140,Z2140⟩,⟨(R u57 Z3001 57),Z6750,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4190,Z7844,(R u65 Z840 65)⟩,⟨(R u15 Z1567 15),(R Z5095 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5758 u106 106),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3335,Z6987,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,Z7248,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R Z4566 u106 106) u114 114),Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R Z5303 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6162,Z2678,Z2678⟩⟩,⟨⟨(R Z328 u79 79),Z3808,(R (R Z7482 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),(R (R Z4782 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,(R Z5452 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2845 117),Z6501,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7728,(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2210 u47 47),(R Z5568 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,Z6818,Z3052,Z3052⟩⟩,⟨⟨(R Z913 u114 114),Z4244,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1638 96),(R (R Z5153 u106 106) u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2432 111),(R Z5787 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3382,(R (R Z7026 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,(R (R Z7282 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1125,(R Z4658 u120 120),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5328,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2722 53),Z6234,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3858,Z7522,(R u68 Z361 68)⟩,⟨Z1300,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1300,Z1300⟩,⟨Z2038,(R Z5476 u91 91),Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4035 u14 14) u78 78) u120 120),Z7774,(R u68 Z590 68)⟩,⟨Z1474,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1474,Z1474⟩,⟨Z2244,(R Z5663 u106 106),Z2244,Z2244⟩,⟨(R Z3101 u128 128),Z6886,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z966,(R Z4298 u120 120),Z966,Z966⟩,⟨Z1680,Z5192,Z1680,Z1680⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5842 u114 114),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3471,Z7090,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R (R Z7151 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4366 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z5226,Z1765,Z1765⟩,⟨Z2581,Z5954,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z206 65),Z3726,(R (R Z7387 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1163,Z4729,Z1163,Z1163⟩,⟨Z1959,Z5383,Z1959,Z1959⟩,⟨Z2753,Z6374,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R (R Z7611 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z4824 u14 14) u78 78),Z1339,Z1339⟩,⟨(R Z2080 u120 120),(R Z5507 u91 91),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2951 57),(R (R Z6697 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4141,Z7821,(R (R u15 Z730 15) u47 47)⟩,⟨Z1531,Z5074,Z1531,Z1531⟩,⟨(R Z2289 u106 106),(R Z5719 u114 114),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,Z6954,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R (R Z7214 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4474 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1817,(R Z5276 u106 106),Z1817,Z1817⟩,⟨Z2661,Z6062,Z2661,Z2661⟩⟩,⟨⟨Z270,Z3780,Z7446,Z270⟩,⟨Z1198,(R (R Z4768 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1977,(R Z5422 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6454,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z499 15),(R (R (R Z3991 u14 14) u78 78) u91 91),(R (R Z7681 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1394,(R (R Z4854 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2149,(R Z5544 u106 106),Z2149,Z2149⟩,⟨(R u57 Z3011 57),Z6781,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4198,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,Z5104,Z1571,Z1571⟩,⟨Z2360,(R Z5772 u106 106),Z2360,Z2360⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,Z7259,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R (R Z4574 u106 106) u120 120),Z1103,Z1103⟩,⟨(R u68 Z1857 68),Z5311,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2683,Z6174,Z2683,Z2683⟩⟩,⟨⟨(R Z333 u79 79),Z3828,Z7495,(R Z333 u79 79)⟩,⟨(R u57 Z1251 57),(R (R Z4787 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2014 111),(R (R Z5458 u91 91) u114 114),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2857 u120 120),(R (R Z6530 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4016 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2216 111),(R Z5575 u114 114),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3075 u64 64),Z6831,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z917,Z4250,Z917,Z917⟩,⟨(R u96 Z1646 96),(R Z5159 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z5802 u114 114),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3415,Z7038,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R (R Z7292 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1129,(R Z4682 u114 114),Z1129,Z1129⟩,⟨(R u117 Z1913 117),Z5333,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z6294,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3862,Z7540,(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1311,Z1311⟩,⟨Z2044,(R Z5480 u91 91),Z2044,Z2044⟩,⟨(R u121 Z2930 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4039 u14 14) u78 78),(R (R Z7781 u64 64) u128 128),(R u109 Z644 109)⟩,⟨Z1485,(R (R Z4895 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2253,Z5673,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6902,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z970,(R Z4314 u91 91),Z970,Z970⟩,⟨(R u65 Z1698 65),Z5201,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2485 111),(R Z5848 u120 120),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3493,(R (R Z7117 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R (R Z7169 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4382 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5232,Z1787,Z1787⟩,⟨Z2585,Z5974,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3745,(R (R Z7410 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z4754 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1964,(R Z5397 u114 114),Z1964,Z1964⟩,⟨(R u53 Z2757 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,(R (R Z3978 u14 14) u78 78),(R (R Z7626 u64 64) u128 128),Z436⟩,⟨Z1344,(R (R Z4840 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u57 Z2086 57),Z5523,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z6717,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4153,(R (R Z7829 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u96 Z1539 96),Z5081,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2293,(R Z5732 u114 114),Z2293,Z2293⟩,⟨(R (R Z3235 u47 47) u64 64),Z6964,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,(R Z4538 u120 120),Z1077,Z1077⟩,⟨(R u4 Z1827 4),Z5283,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z6098 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3786,Z7456,(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z4773 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2000,(R Z5429 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6470,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z3996 u14 14) u78 78),Z7689,(R (R Z540 u79 79) u91 91)⟩,⟨Z1409,(R (R Z4858 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2157,(R Z5550 u106 106),Z2157,Z2157⟩,⟨(R u57 Z3015 57),Z6795,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z882,(R Z4214 u106 106),Z882,Z882⟩,⟨(R u96 Z1583 96),Z5114,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2376 109),(R (R Z5776 u106 106) u114 114),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3357,Z7004,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R (R Z7264 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1114,(R Z4586 u106 106),Z1114,Z1114⟩,⟨(R u68 Z1863 68),(R (R Z5317 u91 91) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2701,Z6210,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z340 4),Z3832,Z7510,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z4792 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2021 111),(R Z5463 u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),Z6546,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4024 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1450,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1450,Z1450⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨Z3087,Z6861,Z3087,Z3087⟩⟩,⟨⟨Z935,Z4266,Z935,Z935⟩,⟨(R (R u96 Z1655 96) u128 128),Z5163,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2454,(R Z5807 u120 120),Z2454,Z2454⟩,⟨Z3422,(R (R Z7052 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,(R (R Z7319 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1135,(R Z4692 u114 114),Z1135,Z1135⟩,⟨Z1931,Z5352,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6310,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,(R (R Z7551 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1315,(R (R (R Z4810 u14 14) u78 78) u91 91),Z1315,Z1315⟩,⟨Z2053,(R Z5493 u91 91),Z2053,Z2053⟩,⟨(R u121 Z2936 121),Z6646,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4043 u14 14) u78 78),Z7787,(R u15 Z707 15)⟩,⟨(R Z1497 u125 125),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2258,(R Z5687 u114 114),Z2258,Z2258⟩,⟨Z3177,Z6913,Z3177,Z3177⟩⟩,⟨⟨(R u4 Z980 4),(R Z4334 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1720,(R Z5210 u91 91),Z1720,Z1720⟩,⟨Z2493,(R Z5855 u114 114),Z2493,Z2493⟩,⟨Z3528,(R (R Z7127 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R (R Z7136 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4350 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1736,(R (R Z5216 u91 91) u114 114),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5861 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3716,Z7358,(R u68 Z174 68)⟩,⟨Z1155,Z4704,Z1155,Z1155⟩,⟨Z1945,Z5362,Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,Z7576,(R u1 Z392 1)⟩,⟨Z1328,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1328,Z1328⟩,⟨Z2061,(R (R Z5498 u91 91) u114 114),Z2061,Z2061⟩,⟨(R u121 Z2944 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4048 u14 14) u78 78),(R (R Z7802 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1507,Z5057,Z1507,Z1507⟩,⟨Z2268,(R (R Z5694 u114 114) u120 120),Z2268,Z2268⟩,⟨Z3183,Z6933,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R (R Z7187 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z4402,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1803,(R Z5252 u114 114),Z1803,Z1803⟩,⟨Z2639,Z6006,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3760,Z7423,Z228⟩,⟨Z1180,(R (R Z4761 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1970,(R Z5408 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2762 53),Z6418,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z3984 u14 14) u78 78),(R (R Z7642 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1355,(R (R Z4846 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5532 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z2998 u106 106) u114 114),Z6740,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z811,Z4178,Z7838,Z811⟩,⟨Z1564,(R Z5090 u91 91),Z1564,Z1564⟩,⟨(R u109 Z2328 109),(R Z5748 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6978,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,Z7238,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z4554 u106 106),Z1088,Z1088⟩,⟨(R u4 Z1836 4),(R Z5298 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6130,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z301 15),Z3801,Z7477,(R u15 Z301 15)⟩,⟨(R u96 Z1222 96),(R (R Z4779 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2007,(R Z5449 u91 91),Z2007,Z2007⟩,⟨(R u53 Z2822 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,(R (R Z4006 u14 14) u78 78),(R (R Z7717 u64 64) u128 128),Z546⟩,⟨(R Z1419 u32 32),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R (R Z6805 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z895,Z4234,Z895,Z895⟩,⟨(R u96 Z1634 96),Z5137,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z5784 u106 106) u120 120),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3376,Z7020,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R (R Z7277 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1119,Z4610,Z1119,Z1119⟩,⟨(R u53 Z1887 53),(R Z5324 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2717 u120 120),Z6226,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3840,Z7517,(R u4 Z351 4)⟩,⟨Z1290,(R (R Z4797 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2033,(R (R Z5470 u91 91) u106 106),Z2033,Z2033⟩,⟨(R u57 Z2918 57),Z6581,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4032 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1471,(R (R Z4888 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2239,(R Z5659 u120 120),Z2239,Z2239⟩,⟨Z3098,(R (R Z6877 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z950,(R Z4290 u114 114),Z950,Z950⟩,⟨(R u1 Z1663 1),Z5186,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5838 u114 114),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3465,Z7086,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7141,(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4361 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5221 u91 91),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5867,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3722,(R (R Z7369 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1160,(R Z4719 u120 120),Z1160,Z1160⟩,⟨Z1954,(R (R Z5376 u106 106) u114 114),Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6358,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,Z7588,(R u65 Z421 65)⟩,⟨Z1336,(R (R Z4821 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2077 u120 120),(R (R Z5504 u91 91) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2948 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4130 u91 91),(R (R Z7814 u64 64) u128 128),(R (R u15 Z727 15) u47 47)⟩,⟨(R u96 Z1527 96),Z5064,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2278,Z5705,Z2278,Z2278⟩,⟨(R (R Z3207 u125 125) u128 128),Z6942,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7197,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z4410,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1814,Z5267,Z1814,Z1814⟩,⟨Z2658,Z6038,Z2658,Z2658⟩⟩,⟨⟨(R Z253 u14 14),Z3775,Z7439,(R Z253 u14 14)⟩,⟨Z1189,(R (R Z4765 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1974,(R Z5419 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2789 117),Z6430,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z3988 u14 14) u78 78),(R (R Z7666 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1364,(R (R Z4850 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2141,Z5539,Z2141,Z2141⟩,⟨(R u57 Z3002 57),Z6759,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4193 u91 91),(R (R Z7845 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1568,(R Z5100 u91 91),Z1568,Z1568⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5759 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,Z7252,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R (R Z4567 u106 106) u114 114),Z1099,Z1099⟩,⟨(R u68 Z1851 68),Z5306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,(R (R Z6165 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z329 u79 79),Z3823,Z7484,(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4783 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2011 111),(R Z5453 u91 91),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2846 117),Z6510,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R Z7729 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1433 96),(R (R Z4869 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2212 u47 47),Z5570,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,Z6823,Z3072,Z3072⟩⟩,⟨⟨(R Z914 u114 114),Z4245,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1640 96),(R Z5155 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2433 111),(R Z5796 u114 114),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3385,(R (R Z7030 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,Z7283,(R u68 Z162 68)⟩,⟨Z1126,(R Z4674 u114 114),Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z5329,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2723 53),Z6254,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3859,Z7526,(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1302,Z1302⟩,⟨Z2039,(R (R Z5477 u91 91) u120 120),Z2039,Z2039⟩,⟨(R u57 Z2927 57),Z6602,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R Z7775 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1476,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1476,Z1476⟩,⟨Z2245,(R Z5667 u106 106),Z2245,Z2245⟩,⟨Z3102,Z6892,Z3102,Z3102⟩⟩,⟨⟨(R Z967 u91 91),Z4306,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5193 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2481 111),(R Z5843 u120 120),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3472,Z7091,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R (R Z7157 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z4367 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,Z5228,Z1770,Z1770⟩,⟨Z2582,Z5962,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z207 65),Z3727,(R (R Z7391 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1164,(R (R Z4751 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1961,(R Z5384 u114 114),Z1961,Z1961⟩,⟨(R u53 Z2754 53),Z6378,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,Z7613,(R u65 Z428 65)⟩,⟨Z1340,(R (R Z4825 u14 14) u78 78),Z1340,Z1340⟩,⟨(R Z2081 u120 120),(R Z5508 u91 91),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2952 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4142,(R (R Z7822 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨Z1533,Z5076,Z1533,Z1533⟩,⟨(R Z2290 u106 106),(R Z5721 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6957,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7216,(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z4490 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1818,Z5278,Z1818,Z1818⟩,⟨Z2662,Z6065,Z2662,Z2662⟩⟩,⟨⟨(R Z275 u78 78),Z3782,Z7449,(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1984,(R Z5424 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2808 53),Z6457,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z505 15),(R (R (R Z3992 u14 14) u78 78) u91 91),(R (R Z7684 u64 64) u128 128),(R u15 Z505 15)⟩,⟨Z1398,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1398,Z1398⟩,⟨Z2151,(R (R Z5545 u106 106) u114 114),Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z6786,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z859,Z4200,Z859,Z859⟩,⟨(R u15 Z1572 15),(R Z5105 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2362,(R Z5773 u106 106),Z2362,Z2362⟩,⟨Z3352,Z6999,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,Z7260,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R Z4578 u106 106),Z1104,Z1104⟩,⟨(R u68 Z1859 68),Z5312,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2684,Z6186,Z2684,Z2684⟩⟩,⟨⟨Z334,Z3829,Z7499,Z334⟩,⟨(R u57 Z1253 57),(R (R Z4788 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2016,(R (R Z5460 u91 91) u120 120),Z2016,Z2016⟩,⟨Z2865,Z6534,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4021 u14 14) u78 78),Z7743,(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),(R (R Z4873 u14 14) u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u111 Z2220 111),(R Z5576 u114 114),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3076,(R (R Z6838 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z922,Z4252,Z922,Z922⟩,⟨(R u96 Z1649 96),Z5160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5804 u114 114),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3417,Z7042,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,Z7302,(R u68 Z166 68)⟩,⟨Z1130,(R Z4683 u114 114),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5336 u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2729 53),Z6298,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3863,Z7541,(R u68 Z372 68)⟩,⟨Z1312,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1312,Z1312⟩,⟨Z2047,(R (R Z5488 u91 91) u114 114),Z2047,Z2047⟩,⟨(R u121 Z2932 121),Z6630,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4040 u14 14) u78 78),Z7782,(R u109 Z645 109)⟩,⟨Z1487,(R (R Z4896 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2254,(R Z5674 u114 114),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6910,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4316 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R Z5204 u120 120),Z1706,Z1706⟩,⟨(R u111 Z2487 111),(R Z5849 u120 120),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3495,Z7119,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R (R Z7172 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1023,Z4385,Z1023,Z1023⟩,⟨Z1788,Z5233,Z1788,Z1788⟩,⟨Z2613,Z5978,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z214 65),Z3746,Z7412,(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4756 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1965,(R Z5399 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z6402,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z440,(R (R Z3980 u14 14) u78 78),(R (R Z7629 u64 64) u128 128),Z440⟩,⟨Z1346,(R (R Z4842 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u57 Z2097 57),Z5525,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2956 57),Z6719,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4162,(R (R Z7832 u64 64) u128 128),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1541 96),Z5083,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2294 u106 106),(R Z5734 u120 120),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3237 u47 47),Z6965,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3599,Z7229,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z4540 u120 120),Z1079,Z1079⟩,⟨(R u4 Z1828 4),Z5284,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6102,Z2667,Z2667⟩⟩,⟨⟨(R Z280 u78 78),Z3787,Z7457,(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2001 u47 47),(R Z5430 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),Z6474,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4001 u14 14) u78 78),(R (R Z7696 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1410,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1410,Z1410⟩,⟨Z2159,Z5552,Z2159,Z2159⟩,⟨(R u121 Z3026 121),Z6796,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z885,(R Z4216 u106 106),Z885,Z885⟩,⟨(R u96 Z1588 96),Z5131,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2377 109),(R (R Z5777 u106 106) u114 114),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3359,Z7005,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R (R Z7271 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1115,(R Z4597 u114 114),Z1115,Z1115⟩,⟨(R u68 Z1864 68),(R Z5318 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6213,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,(R (R Z7511 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4793 u14 14) u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2023 111),(R (R Z5466 u91 91) u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2882,Z6550,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4025 u14 14) u78 78) u114 114),(R (R Z7753 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1453,(R (R Z4884 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨Z3088,(R (R Z6862 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z938,(R Z4274 u106 106),Z938,Z938⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5174 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2465,(R Z5812 u120 120),Z2465,Z2465⟩,⟨Z3425,(R (R Z7067 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3708,(R (R Z7331 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1137,(R Z4694 u120 120),Z1137,Z1137⟩,⟨Z1935,(R Z5353 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z6322,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R (R Z7556 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1316,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1316,Z1316⟩,⟨Z2056,(R (R Z5494 u91 91) u114 114),Z2056,Z2056⟩,⟨(R u121 Z2937 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4044 u14 14) u78 78),Z7789,(R u15 Z708 15)⟩,⟨(R Z1498 u125 125),(R (R (R Z4900 u14 14) u78 78) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2259,Z5688,Z2259,Z2259⟩,⟨(R Z3179 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4342 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1726,(R Z5211 u91 91),Z1726,Z1726⟩,⟨Z2495,(R Z5856 u114 114),Z2495,Z2495⟩,⟨Z3530,Z7128,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3539,Z7137,(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R Z4354 u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1738,(R Z5217 u91 91),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5862 u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z175,Z3718,(R (R Z7361 u64 64) u128 128),Z175⟩,⟨Z1156,(R Z4713 u120 120),Z1156,Z1156⟩,⟨Z1948,Z5366,Z1948,Z1948⟩,⟨(R u117 Z2744 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R (R Z7577 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1329,(R (R Z4817 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2065,(R Z5500 u91 91),Z2065,Z2065⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6670 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z717 15),Z4122,Z7804,(R u15 Z717 15)⟩,⟨Z1509,(R Z5058 u91 91),Z1509,Z1509⟩,⟨Z2273,(R Z5697 u114 114),Z2273,Z2273⟩,⟨Z3204,Z6934,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7191,(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z4405 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z5253,Z1805,Z1805⟩,⟨Z2645,Z6022,Z2645,Z2645⟩⟩,⟨⟨(R Z249 u14 14),Z3761,Z7428,(R Z249 u14 14)⟩,⟨Z1181,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1181,Z1181⟩,⟨Z1971,Z5411,Z1971,Z1971⟩,⟨(R u53 Z2763 53),Z6422,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3985 u14 14) u78 78),Z7650,(R Z487 u78 78)⟩,⟨Z1358,(R (R Z4847 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5535,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z814 1),Z4182,(R (R Z7839 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u15 Z1565 15),(R (R Z5092 u91 91) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u111 (R u109 Z2332 109) 111),(R (R Z5755 u106 106) u114 114),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,Z7243,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z4562 u106 106),Z1090,Z1090⟩,⟨(R u4 Z1837 4),(R (R Z5299 u114 114) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z6142,Z2675,Z2675⟩⟩,⟨⟨Z304,Z3803,(R (R Z7478 u64 64) u128 128),Z304⟩,⟨(R Z1231 u120 120),(R (R (R Z4780 u14 14) u78 78) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u111 Z2008 111),(R (R Z5450 u91 91) u120 120),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2843 117),Z6494,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4007 u14 14) u78 78),(R (R Z7722 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z4865 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨(R u121 Z3039 121),Z6816,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z901,(R Z4238 u120 120),Z901,Z901⟩,⟨(R u96 Z1635 96),(R Z5150 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R (R Z5785 u106 106) u120 120),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3378,(R (R Z7021 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,Z7278,(R u4 Z158 4)⟩,⟨Z1123,Z4614,Z1123,Z1123⟩,⟨(R u117 Z1900 117),(R Z5325 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2718 u114 114) u120 120),(R (R Z6229 u64 64) u128 128),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3841,Z7518,(R u4 Z352 4)⟩,⟨Z1291,(R (R Z4798 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2034,(R (R Z5471 u91 91) u106 106),Z2034,Z2034⟩,⟨(R u57 Z2920 57),Z6594,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4033 u14 14) u78 78) u120 120),(R (R Z7768 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1472,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1472,Z1472⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R Z3099 u128 128),(R (R Z6880 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z956,(R Z4291 u114 114),Z956,Z956⟩,⟨(R u1 Z1666 1),(R Z5189 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z5839 u114 114) u120 120),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3467,Z7087,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R (R Z7144 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4362 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5223,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5868,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3724,(R (R Z7376 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1161,Z4722,Z1161,Z1161⟩,⟨Z1955,(R (R Z5378 u106 106) u120 120),Z1955,Z1955⟩,⟨(R u117 Z2751 117),Z6362,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R (R Z7596 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1337,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1337,Z1337⟩,⟨Z2078,(R (R Z5505 u91 91) u120 120),Z2078,Z2078⟩,⟨(R u57 Z2949 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4133,(R (R Z7817 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R u96 Z1528 96),Z5072,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2285,(R (R Z5713 u106 106) u120 120),Z2285,Z2285⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z7198,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z4414,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1815,(R Z5268 u106 106),Z1815,Z1815⟩,⟨Z2659,Z6042,Z2659,Z2659⟩⟩,⟨⟨(R Z254 u14 14),Z3776,Z7442,(R Z254 u14 14)⟩,⟨Z1192,(R (R Z4766 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1975,(R Z5420 u91 91),Z1975,Z1975⟩,⟨(R (R Z2805 u114 114) u120 120),Z6442,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z3989 u14 14) u78 78) u91 91),(R (R Z7672 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1366,(R (R Z4852 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2143,Z5541,Z2143,Z2143⟩,⟨(R u57 Z3003 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4194 u91 91),(R (R Z7848 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),(R Z5101 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2348,(R Z5760 u106 106),Z2348,Z2348⟩,⟨Z3339,(R (R Z6991 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,Z7253,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z4570 u106 106),Z1100,Z1100⟩,⟨(R u68 Z1853 68),(R Z5308 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,(R (R Z6166 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z330,Z3826,(R (R Z7485 u64 64) u128 128),Z330⟩,⟨(R u57 Z1248 57),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2012 111),(R Z5455 u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2847 117),Z6514,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4011 u14 14) u78 78) u106 106),(R (R Z7732 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1435,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1435,Z1435⟩,⟨Z2213,Z5571,Z2213,Z2213⟩,⟨(R Z3073 u64 64),Z6827,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z915 u114 114),Z4246,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1643 96),(R Z5156 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2435 111),(R Z5798 u120 120),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3412,(R (R Z7033 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R (R Z7286 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1127,(R (R Z4678 u114 114) u120 120),Z1127,Z1127⟩,⟨(R u117 Z1909 117),(R Z5330 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z6270,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3860,(R (R Z7530 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1305,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z1305,Z1305⟩,⟨Z2040,(R Z5478 u91 91),Z2040,Z2040⟩,⟨(R u57 Z2928 57),Z6606,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z595,(R (R Z4037 u14 14) u78 78),Z7777,Z595⟩,⟨Z1479,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1479,Z1479⟩,⟨Z2246,(R (R Z5668 u106 106) u120 120),Z2246,Z2246⟩,⟨(R Z3103 u128 128),Z6899,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4309,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1692 65),Z5194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2482 111),Z5845,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3488,(R (R Z7094 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7162 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z4374,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1773,(R Z5229 u114 114),Z1773,Z1773⟩,⟨Z2583,Z5966,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z208 65),Z3729,(R (R Z7394 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z4752 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1962,(R Z5386 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z6382,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3914 u91 91),(R (R Z7617 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1342,(R (R Z4838 u14 14) u78 78),Z1342,Z1342⟩,⟨(R Z2082 u120 120),Z5521,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2953 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4143,Z7825,Z758⟩,⟨Z1535,(R Z5078 u106 106),Z1535,Z1535⟩,⟨(R Z2291 u106 106),Z5723,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3233 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7217,Z35⟩,⟨Z1070,Z4494,Z1070,Z1070⟩,⟨(R u4 Z1822 4),(R Z5279 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6077,Z2663,Z2663⟩⟩,⟨⟨(R Z276 u78 78),Z3783,(R (R Z7452 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1205,(R (R Z4770 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1990,(R (R Z5425 u91 91) u114 114),Z1990,Z1990⟩,⟨(R u53 Z2809 53),Z6462,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z3993 u14 14) u78 78),(R (R Z7687 u64 64) u128 128),(R u15 Z512 15)⟩,⟨Z1403,(R (R Z4856 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2154,(R (R Z5547 u106 106) u120 120),Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z6787,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,Z4206,Z864,Z864⟩,⟨(R u15 Z1573 15),Z5106,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2365,(R (R Z5774 u106 106) u114 114),Z2365,Z2365⟩,⟨Z3353,(R (R Z7000 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,Z7261,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z4579 u106 106),Z1105,Z1105⟩,⟨(R u68 Z1860 68),(R Z5313 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2690,Z6190,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R (R Z7500 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2018 111),(R Z5461 u91 91),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,Z6538,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4022 u14 14) u78 78),Z7744,(R u4 Z564 4)⟩,⟨Z1447,(R (R Z4874 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u111 Z2221 111),(R Z5582 u120 120),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3078 u64 64),(R (R Z6847 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z924,(R Z4254 u91 91),Z924,Z924⟩,⟨(R u96 Z1653 96),(R Z5161 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2444 111),(R Z5805 u114 114),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,Z7303,(R u68 Z167 68)⟩,⟨Z1132,(R Z4686 u114 114),Z1132,Z1132⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5338,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2732 53),Z6302,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,Z7542,(R u68 Z373 68)⟩,⟨Z1313,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1313,Z1313⟩,⟨Z2050,(R Z5489 u91 91),Z2050,Z2050⟩,⟨(R u121 Z2933 121),Z6634,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4041 u14 14) u78 78),Z7783,(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1495 u125 125),(R (R Z4897 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2255,Z5675,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6911,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4326 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,Z5207,Z1712,Z1712⟩,⟨(R u111 Z2489 111),Z5851,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7176,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),Z4386,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5234,Z1789,Z1789⟩,⟨Z2623,Z5990,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3756,Z7416,(R u65 Z218 65)⟩,⟨Z1177,(R (R Z4757 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1966,Z5402,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z6406,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3981 u14 14) u78 78),(R (R Z7632 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1347,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1347,Z1347⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5526 u114 114),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2973 121),Z6721,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4165 u114 114),Z7833,(R u96 Z803 96)⟩,⟨Z1544,(R Z5084 u120 120),Z1544,Z1544⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5736,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u111 Z3254 111),Z6969,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3601,Z7233,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z4542,Z1082,Z1082⟩,⟨(R u4 Z1831 4),(R Z5294 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6114,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3789,(R (R Z7460 u64 64) u128 128),Z281⟩,⟨(R u96 Z1213 96),(R (R Z4775 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2002 u47 47),(R Z5443 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2819 53),Z6486,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4002 u14 14) u78 78),Z7701,(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),(R (R (R Z4861 u14 14) u78 78) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2160,(R Z5553 u114 114),Z2160,Z2160⟩,⟨(R u121 Z3027 121),Z6799,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z887,Z4218,Z887,Z887⟩,⟨Z1594,Z5133,Z1594,Z1594⟩,⟨(R u109 Z2382 109),(R (R Z5779 u106 106) u120 120),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3372,Z7007,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7273,(R u4 Z154 4)⟩,⟨Z1116,(R Z4599 u114 114),Z1116,Z1116⟩,⟨Z1871,(R Z5320 u91 91),Z1871,Z1871⟩,⟨(R (R Z2714 u114 114) u120 120),Z6214,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,Z7512,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4794 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2026,(R (R (R Z5467 u91 91) u106 106) u114 114),Z2026,Z2026⟩,⟨(R Z2883 u64 64),Z6562,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4026 u14 14) u78 78) u114 114),(R (R Z7758 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1455,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1455,Z1455⟩,⟨(R u111 Z2228 111),(R Z5653 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3092,Z6865,Z3092,Z3092⟩⟩,⟨⟨Z940,Z4277,Z940,Z940⟩,⟨(R (R u96 Z1657 96) u128 128),Z5177,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2467,(R Z5813 u120 120),Z2467,Z2467⟩,⟨Z3427,Z7071,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,Z7334,(R u68 Z171 68)⟩,⟨Z1146,Z4698,Z1146,Z1146⟩,⟨Z1937,Z5356,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6326,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3875,(R (R Z7560 u64 64) u128 128),Z384⟩,⟨Z1322,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1322,Z1322⟩,⟨Z2057,(R (R (R Z5495 u91 91) u114 114) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2938 121),Z6654,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4045 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R Z1499 u125 125),(R (R Z4901 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2264,(R Z5689 u120 120),Z2264,Z2264⟩,⟨(R Z3180 u64 64),Z6927,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4344 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,(R (R Z5212 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2498,(R (R Z5858 u114 114) u120 120),Z2498,Z2498⟩,⟨Z3531,Z7129,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z7139,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R Z4356 u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1739,(R Z5219 u91 91),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5865 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3719,Z7365,(R u1 Z176 1)⟩,⟨Z1157,(R Z4714 u120 120),Z1157,Z1157⟩,⟨Z1950,(R Z5369 u120 120),Z1950,Z1950⟩,⟨(R u117 Z2745 117),(R (R Z6347 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,Z7578,(R u65 Z415 65)⟩,⟨Z1330,(R (R Z4819 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2067,(R Z5501 u91 91),Z2067,Z2067⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z719 15),Z4125,(R (R Z7807 u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1518,Z5059,Z1518,Z1518⟩,⟨Z2274,(R Z5703 u120 120),Z2274,Z2274⟩,⟨(R (R Z3205 u125 125) u128 128),Z6940,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z7195,(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z4406 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1808,(R Z5262 u114 114),Z1808,Z1808⟩,⟨Z2646,(R (R Z6026 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z250 u14 14),Z3762,Z7432,(R Z250 u14 14)⟩,⟨Z1182,(R (R Z4763 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1972,(R Z5414 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2787 117),Z6425,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z3986 u14 14) u78 78),(R (R Z7651 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1361,(R (R Z4848 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2138,(R Z5536 u114 114),Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4189,(R (R Z7842 u64 64) u128 128),(R u1 Z819 1)⟩,⟨Z1566,(R Z5093 u91 91),Z1566,Z1566⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z5756 u106 106),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3331,(R (R Z6981 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3629,(R (R Z7247 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4565 u106 106) u114 114),Z1093,Z1093⟩,⟨(R u4 Z1838 4),(R Z5302 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6146,Z2677,Z2677⟩⟩,⟨⟨Z317,Z3806,Z7481,Z317⟩,⟨Z1235,(R (R Z4781 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2009,(R Z5451 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2844 117),Z6498,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4008 u14 14) u78 78),(R (R Z7726 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2198,(R Z5566 u114 114),Z2198,Z2198⟩,⟨(R Z3050 u91 91),(R (R Z6817 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z911,Z4242,Z911,Z911⟩,⟨(R u96 Z1637 96),(R (R Z5151 u106 106) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z5786 u106 106),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3380,Z7023,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3680,Z7279,(R u68 Z160 68)⟩,⟨Z1124,Z4619,Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z5326 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,(R (R Z7521 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1299,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1299,Z1299⟩,⟨Z2036,(R (R Z5472 u91 91) u106 106),Z2036,Z2036⟩,⟨(R u57 Z2921 57),(R (R Z6597 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4034 u14 14) u78 78) u120 120),Z7771,(R u68 Z589 68)⟩,⟨Z1473,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1473,Z1473⟩,⟨Z2243,Z5662,Z2243,Z2243⟩,⟨(R Z3100 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z964 u91 91),Z4294,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u1 Z1668 1),Z5191,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5841 u114 114),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3470,Z7089,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7146,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z4365 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5225 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2576,(R Z5871 u120 120),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z202 65),Z3725,(R (R Z7382 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1162,Z4726,Z1162,Z1162⟩,⟨Z1957,(R Z5379 u106 106),Z1957,Z1957⟩,⟨(R (R u117 Z2752 117) u125 125),Z6370,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R (R Z7604 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1338,(R (R Z4823 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2079 u120 120),(R Z5506 u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2950 57),Z6694,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4134,Z7818,(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1530 96),(R Z5073 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2287,(R Z5715 u106 106),Z2287,Z2287⟩,⟨(R Z3209 u125 125),Z6949,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7201 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z4418,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1816,(R Z5275 u106 106),Z1816,Z1816⟩,⟨Z2660,Z6054,Z2660,Z2660⟩⟩,⟨⟨Z264,Z3778,(R (R Z7443 u64 64) u128 128),Z264⟩,⟨Z1195,(R (R Z4767 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1976,(R (R Z5421 u91 91) u106 106),Z1976,Z1976⟩,⟨Z2806,(R (R Z6446 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z493,(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7677 u64 64) u128 128),Z493⟩,⟨Z1367,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1367,Z1367⟩,⟨Z2147,(R Z5542 u106 106),Z2147,Z2147⟩,⟨(R u57 Z3010 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4195 u91 91),(R (R Z7851 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),Z5103,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2359,(R (R Z5770 u106 106) u120 120),Z2359,Z2359⟩,⟨Z3341,Z6996,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R (R Z7256 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R Z4572 u106 106),Z1101,Z1101⟩,⟨(R u68 Z1854 68),(R Z5309 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6170,Z2681,Z2681⟩⟩,⟨⟨(R Z332 u79 79),Z3827,(R (R Z7488 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u57 Z1250 57),(R (R Z4785 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2013,(R Z5457 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2848 117),Z6526,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7736,(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),(R (R Z4871 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2215 u47 47),(R (R Z5573 u114 114) u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z916 u114 114),Z4248,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1644 96),Z5158,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5800,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3413,(R (R Z7036 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R (R Z7289 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1128,(R (R Z4680 u114 114) u120 120),Z1128,Z1128⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5331,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2725 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3861,(R (R Z7538 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1310,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1310,Z1310⟩,⟨Z2042,(R Z5479 u91 91),Z2042,Z2042⟩,⟨(R u57 Z2929 57),Z6622,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z599,(R (R Z4038 u14 14) u78 78),Z7778,Z599⟩,⟨Z1481,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1481,Z1481⟩,⟨Z2248,(R Z5671 u106 106),Z2248,Z2248⟩,⟨(R Z3104 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4311,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1694 65),Z5196,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2484 111),Z5846,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3491,(R (R Z7106 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R (R Z7166 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4378,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,(R Z5231 u120 120),Z1782,Z1782⟩,⟨Z2584,Z5970,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z212 65),Z3732,(R (R Z7397 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1169,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1169,Z1169⟩,⟨Z1963,Z5388,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z6394,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3915 u91 91),(R (R Z7622 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1343,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1343,Z1343⟩,⟨Z2083,(R Z5522 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z6716,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4150 u106 106),(R (R Z7826 u64 64) u128 128),(R u15 Z765 15)⟩,⟨(R u96 Z1537 96),Z5079,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2292 u106 106),Z5724,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6962,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,Z7220,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z4498 u120 120),Z1076,Z1076⟩,⟨(R u4 Z1825 4),(R Z5281 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6078,Z2665,Z2665⟩⟩,⟨⟨Z277,Z3784,Z7455,Z277⟩,⟨(R Z1207 u32 32),(R (R Z4772 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z1998 u47 47),(R Z5428 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2810 53),Z6466,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z517,(R (R Z3994 u14 14) u78 78),Z7688,Z517⟩,⟨Z1404,(R (R Z4857 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2155,(R Z5549 u106 106),Z2155,Z2155⟩,⟨(R u57 Z3014 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z879,Z4210,Z879,Z879⟩,⟨(R u96 Z1581 96),(R Z5111 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R (R Z5775 u106 106) u114 114) u120 120),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3644,Z7263,(R u4 Z146 4)⟩,⟨Z1113,(R Z4581 u106 106),Z1113,Z1113⟩,⟨(R u68 Z1862 68),(R Z5316 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z6194,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z339 4),Z3831,Z7501,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R Z4790 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2020 111),(R Z5462 u91 91),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2880 u64 64),Z6542,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4023 u14 14) u78 78),Z7746,(R u4 Z566 4)⟩,⟨Z1449,(R (R Z4875 u14 14) u78 78),Z1449,Z1449⟩,⟨(R u111 Z2222 111),(R Z5583 u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3086,(R (R Z6855 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z926,Z4258,Z926,Z926⟩,⟨(R (R u96 Z1654 96) u128 128),Z5162,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z5806 u114 114),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3420,Z7048,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,(R (R Z7306 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1134,(R Z4690 u114 114),Z1134,Z1134⟩,⟨Z1924,Z5339,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6306,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R (R Z7545 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1314,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1314,Z1314⟩,⟨Z2052,(R Z5492 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2934 121),Z6638,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4042 u14 14) u78 78),(R (R Z7786 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R Z1496 u125 125),(R (R (R Z4898 u14 14) u78 78) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2256,Z5679,Z2256,Z2256⟩,⟨Z3158,Z6912,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4330 u91 91) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1717,(R Z5208 u91 91),Z1717,Z1717⟩,⟨Z2491,Z5852,Z2491,Z2491⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7184,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z4393,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,(R Z5248 u106 106),Z1790,Z1790⟩,⟨Z2634,Z5994,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3758,Z7421,(R u65 Z219 65)⟩,⟨Z1178,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z1967,(R (R Z5404 u114 114) u120 120),Z1967,Z1967⟩,⟨(R u53 Z2760 53),Z6410,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3982 u14 14) u78 78),Z7633,(R Z462 u14 14)⟩,⟨Z1349,(R (R Z4844 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u121 Z2123 121),(R Z5528 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4166 u114 114),Z7835,(R u96 Z804 96)⟩,⟨(R Z1551 u78 78),Z5087,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5737,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u111 Z3256 111),(R (R Z6970 u64 64) u128 128),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3602,Z7234,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,Z4546,Z1084,Z1084⟩,⟨(R u4 Z1833 4),Z5296,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6122,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z290 15),Z3792,(R (R Z7467 u64 64) u128 128),(R u15 Z290 15)⟩,⟨(R u96 Z1216 96),(R (R Z4777 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2003 u47 47),(R Z5447 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4004 u14 14) u78 78),(R (R Z7704 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1417 u32 32),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2161,(R Z5555 u120 120),Z2161,Z2161⟩,⟨(R u121 Z3028 121),Z6800,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z890,Z4226,Z890,Z890⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5134 u120 120),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2388,(R Z5780 u106 106),Z2388,Z2388⟩,⟨Z3373,(R (R Z7008 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3671,Z7274,(R u4 Z155 4)⟩,⟨Z1117,Z4602,Z1117,Z1117⟩,⟨(R u53 Z1874 53),(R (R Z5321 u91 91) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6215,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,Z7513,(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z4795 u14 14) u78 78) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2030,(R (R Z5468 u91 91) u106 106),Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R (R Z6566 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4028 u14 14) u78 78) u114 114),Z7759,(R u68 Z581 68)⟩,⟨Z1469,(R (R Z4886 u14 14) u78 78),Z1469,Z1469⟩,⟨(R u111 Z2233 111),Z5656,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3093,(R (R Z6868 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z941,Z4278,Z941,Z941⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5179 u114 114) u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2469,Z5814,Z2469,Z2469⟩,⟨Z3428,Z7077,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,(R (R Z7342 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1151,Z4700,Z1151,Z1151⟩,⟨Z1939,(R Z5357 u114 114),Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6330,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3876,Z7562,Z387⟩,⟨Z1325,(R (R Z4814 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2058,(R (R Z5496 u91 91) u114 114),Z2058,Z2058⟩,⟨(R u121 Z2942 121),Z6658,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4046 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),(R u15 Z711 15)⟩,⟨Z1500,(R (R Z4902 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2266,Z5692,Z2266,Z2266⟩,⟨(R Z3181 u64 64),Z6928,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4345 u91 91) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1734,(R Z5213 u91 91),Z1734,Z1734⟩,⟨(R Z2506 u128 128),(R (R Z5859 u114 114) u120 120),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3534,Z7132,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38674 ok38674)
