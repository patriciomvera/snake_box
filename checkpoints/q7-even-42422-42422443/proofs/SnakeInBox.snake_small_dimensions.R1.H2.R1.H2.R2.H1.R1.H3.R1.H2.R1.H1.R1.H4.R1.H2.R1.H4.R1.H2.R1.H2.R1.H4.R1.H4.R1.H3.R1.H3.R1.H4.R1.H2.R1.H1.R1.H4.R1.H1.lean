import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s37966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7449927759) (lf 7969732114849716273178) (lf 90117)) (node (lf 14966513807) (lf 3228009) (lf 14966513807) (lf 14966513807)) (node (lf 68723570860077) (lf 8043699249423435006004) (lf 68723570860077) (lf 68723570860077)) (node (lf 14430134467) (lf 1022420479572934678) (lf 14430134467) (lf 14430134467))) (node (node (lf 1646737) (lf 2023543) (lf 6936804524210208047140) (lf 1646737)) (node (lf 1035923583015338118) (lf 126452897726518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362575921) (lf 112162668904506) (lf 4362575921) (lf 4362575921)) (node (lf 9076798001593970114710) (lf 1044959919260631078) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 14027071633) (lf 3260685) (lf 7969930291925018607676) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 1144039658604183652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821735768159698950) (lf 9371927886321861476428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612375) (lf 1130524467245318232) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7969822190145161576596) (lf 3227961) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 119858310889516) (lf 101716973740181) (lf 101716973740181)) (node (lf 121509793849541) (lf 138553901154406) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805324288167) (lf 7305631310497920057364) (lf 135805324288167) (lf 135805324288167)))) (node (node (node (lf 1597575) (lf 16040927409) (lf 7674593220167616217120) (lf 1597575)) (node (lf 12953329817) (lf 3252619) (lf 12953329817) (lf 12953329817)) (node (lf 16980091067) (lf 119858847760436) (lf 16980091067) (lf 16980091067)) (node (lf 119311307530389) (lf 1022421579353014298) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 11476787339) (lf 2056411) (lf 8191183122324250886182) (lf 11476787339)) (node (lf 11879653541) (lf 954868683179196480) (lf 11879653541) (lf 11879653541)) (node (lf 869299194305118368) (lf 9371927876426256826426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 52232909840411) (lf 1022425979412856888) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7748434236364146507923) (lf 3211543) (lf 8117540277710028996676) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 1144052852743716988) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973286983) (lf 9298140911126400680014) (lf 5973286983) (lf 5973286983)) (node (lf 778321) (lf 6493974566855176880140) (lf 778321) (lf 778321))) (node (node (lf 14698111123) (lf 3195205) (lf 14698111123) (lf 14698111123)) (node (lf 34638441930791) (lf 1135002771930923054) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232238784583) (lf 1022424876948422668) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108608659625) (lf 8191183112428646236180) (lf 128108608659625) (lf 128108608659625)))) (node (node (node (lf 1613957) (lf 679987) (lf 7969822190140798730272) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3539327) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356211759) (lf 1135009369000722486) (lf 35738356211759) (lf 35738356211759)) (node (lf 9002984002601856041108) (lf 1022431475360464928) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7527046280383705464964) (lf 8523604031) (lf 7231970450385677025328) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1144026464598868044) (lf 12550791339) (lf 12550791339)) (node (lf 46734412161093) (lf 113262583201856) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869901) (lf 1130522266342981692) (lf 6241869901) (lf 6241869901))) (node (node (lf 14295670933) (lf 3195173) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783085) (lf 1135001672419295276) (lf 106114751783085) (lf 106114751783085)) (node (lf 15638077641) (lf 125358553464916) (lf 15638077641) (lf 15638077641)) (node (lf 811043) (lf 8191327223218675843084) (lf 811043) (lf 811043))) (node (node (lf 12684894357) (lf 3440975) (lf 12684894357) (lf 12684894357)) (node (lf 11511056563710617518104) (lf 9298086850338686091310) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 131405666967695) (lf 1022420479036063758) (lf 131405666967695) (lf 131405666967695)) (node (lf 614443) (lf 7010483406417541988374) (lf 614443) (lf 614443)))) (node (node (node (lf 335889) (lf 1728691) (lf 8560145022098342395936) (lf 335889)) (node (lf 8412526040113757855876) (lf 1135002772669693998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 14362001462) (lf 17114325179) (lf 17114325179)) (node (lf 119311441748119) (lf 1022431475628900388) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 3288473615) (lf 3260675) (lf 8191210153817619808312) (lf 3288473615)) (node (lf 97318390292621) (lf 1026938371845161046) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840344261) (lf 9298194946625347829824) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1022435875822960708) (lf 14832804045) (lf 14832804045))) (node (node (lf 2214797333) (lf 3522863) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 14698504331) (lf 9372081014206750490710) (lf 14698504331) (lf 14698504331)) (node (lf 130307497435301) (lf 7674674275065304383502) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805797007) (lf 3440987) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124558541550600218) (lf 1135006070465806388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14027448521) (lf 1022420479438716948) (lf 14027448521) (lf 14027448521)) (node (lf 7315693645) (lf 7674674279463350894614) (lf 7315693645) (lf 7315693645))))) (node (node (node (node (lf 548875) (lf 7449731119) (lf 8191183115727181119514) (lf 548875)) (node (lf 999887088542466190) (lf 3391851) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570810925) (lf 8486430114392524308532) (lf 68723570810925) (lf 68723570810925)) (node (lf 8043744303020015894674) (lf 1022431474689376278) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 7379454317793767374980) (lf 7986798679) (lf 8117396144929766834212) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 138547525812278) (lf 3825541159) (lf 3825541159)) (node (lf 4362543137) (lf 8412643141396086767674) (lf 4362543137) (lf 4362543137)) (node (lf 12691760790363645214744) (lf 1022421580829409328) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1543675923) (lf 3211535) (lf 8191327249606954909756) (lf 1543675923)) (node (lf 26941189316623) (lf 15436144742) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211393151171) (lf 9371981929517390020684) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114587355) (lf 1044959922884509788) (lf 17114587355) (lf 17114587355))) (node (node (lf 1270064574753816586) (lf 3391803) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916265447589) (lf 126455380754476) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394278) (lf 8560009907512451268628) (lf 9076870068535266394278) (lf 9076870068535266394278)))) (node (node (node (lf 1335443) (lf 15638077617) (lf 6789194540624220913696) (lf 1335443)) (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 125356405981236) (lf 12953559213) (lf 12953559213)) (node (lf 121510599237829) (lf 1022438072027676698) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 1155085) (lf 8389500989) (lf 7674701309857208188966) (lf 1155085)) (node (lf 15637815465) (lf 12885991488) (lf 15637815465) (lf 15637815465)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 104576584825608357357895706) (lf 1022439173552586808) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 10182836929063844724740) (lf 3326231) (lf 8117504250012521594950) (lf 10182836929063844724740)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7047028805) (lf 126457662455886) (lf 7047028805) (lf 7047028805)) (node (lf 761945) (lf 7674566187574735667212) (lf 761945) (lf 761945))) (node (node (lf 120409073868939) (lf 3342661) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638307581975) (lf 9297996778346138517550) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232104501263) (lf 1022438071088152588) (lf 52232104501263) (lf 52232104501263)) (node (lf 15638241449) (lf 7969840197942238478356) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 319495) (lf 2007267) (lf 7010609512704666730528) (lf 319495)) (node (lf 99517145063587) (lf 810742499986800684) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705591) (lf 963875879145439286) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232775721043) (lf 1130524463487221792) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 81605370723237347941498886) (lf 1148555360443678942) (lf 7010609525898806263864) (lf 81605370723237347941498886)) (node (lf 6862972516324592599178) (lf 13825531982) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926090784102505085681668) (lf 8486457142587358347328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725718605901) (lf 1022439173821022268) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 10256632912558071889926) (lf 3162407) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879686313) (lf 7822257251347178405932) (lf 11879686313) (lf 11879686313)) (node (lf 6107537483) (lf 139652204838996) (lf 6107537483) (lf 6107537483)) (node (lf 1859747) (lf 7305586271203111387150) (lf 1859747) (lf 1859747))) (node (node (lf 14832607393) (lf 3260753) (lf 14832607393) (lf 14832607393)) (node (lf 864792845361676440) (lf 119858445107246) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8781650092566125297862) (lf 1022435872199081998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056429) (lf 7969714098252183502870) (lf 2056429) (lf 2056429)))) (node (node (node (lf 598057) (lf 8389566549) (lf 7969930276531855818784) (lf 598057)) (node (lf 56628540203047) (lf 954862082686615559) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356260921) (lf 15301640246) (lf 35738356260921) (lf 35738356260921)) (node (lf 135804250415303) (lf 1044959919126413348) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 5435957261) (lf 3514795) (lf 7969885253729721565240) (lf 5435957261)) (node (lf 103915728511141) (lf 14362402902) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 9372081002112122585152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 1022431477910601798) (lf 1826911) (lf 1826911))) (node (node (lf 5972959257) (lf 3260721) (lf 5972959257) (lf 5972959257)) (node (lf 837768498751226002) (lf 8412643133699505373228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 44535388872717) (lf 126458467762266) (lf 44535388872717) (lf 44535388872717)) (node (lf 8707908163813707907236) (lf 8117459183229922230286) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12819112087) (lf 3318163) (lf 12819112087) (lf 12819112087)) (node (lf 105015911276715) (lf 7822257255745224917044) (lf 105015911276715) (lf 105015911276715)) (node (lf 941365585509941392) (lf 1022431474555158548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315497005) (lf 8560117995003019984918) (lf 7315497005) (lf 7315497005))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958063) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 999903581216882830) (lf 3285391) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 106115557187757) (lf 8043735278220454035508) (lf 106115557187757) (lf 106115557187757)) (node (lf 51133264076821) (lf 1044959918186889238) (lf 51133264076821) (lf 51133264076821))) (node (node (lf 2885787659) (lf 17114783959) (lf 8191201135623248773156) (lf 2885787659)) (node (lf 7046766629) (lf 12483354682) (lf 7046766629) (lf 7046766629)) (node (lf 106115691389105) (lf 116560715481146) (lf 106115691389105) (lf 106115691389105)) (node (lf 977398781112287384) (lf 1022435874480783408) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 10134659219) (lf 3326223) (lf 7969930293024530235454) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 16912449541) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7896134315035445444742) (lf 8486457150283939741774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587343) (lf 6936615359831718608908) (lf 17114587343) (lf 17114587343))) (node (node (lf 1269899) (lf 3522875) (lf 1269899) (lf 1269899)) (node (lf 103915996881045) (lf 9372080991117006307372) (lf 103915996881045) (lf 103915996881045)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1089541) (lf 130857723101360) (lf 7969786161343779700768) (lf 1089541)) (node (lf 12013838499) (lf 3506557) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 9371981916323250487348) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311307415701) (lf 1022413883174158368) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 81000834017446539126980612) (lf 1139548161054703836) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 1144019867529101376) (lf 3959791659) (lf 3959791659)) (node (lf 14161584323) (lf 9372080998813587701818) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350171) (lf 882808887701962812) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 10182981059645284720644) (lf 3277083) (lf 8117540284307098763344) (lf 10182981059645284720644)) (node (lf 26941189365801) (lf 7527082324569524437036) (lf 26941189365801) (lf 26941189365801)) (node (lf 13490512069) (lf 8043744303011894837332) (lf 13490512069) (lf 13490512069)) (node (lf 761889) (lf 7969732107153134878732) (lf 761889) (lf 761889))) (node (node (lf 14832378011) (lf 3260743) (lf 14832378011) (lf 14832378011)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858300615) (lf 1022399588314824718) (lf 114912858300615) (lf 114912858300615)) (node (lf 893003) (lf 8191210134026410508308) (lf 893003) (lf 893003)))) (node (node (node (lf 1368199) (lf 2023651) (lf 8117414157129253093408) (lf 1368199)) (node (lf 99517413531813) (lf 1144008872278605868) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405487) (lf 13690830902) (lf 106115691405487) (lf 106115691405487)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13892722831) (lf 9408965512754617893054) (lf 7969840217733447778360) (lf 13892722831)) (node (lf 26941055082509) (lf 963886877550231636) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904068) (lf 8486466149786613104704) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 68725718556749) (lf 1022425979815510078) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 14429659287) (lf 3309863) (lf 14429659287) (lf 14429659287)) (node (lf 12953460905) (lf 7527136367765052981292) (lf 12953460905) (lf 12953460905)) (node (lf 13893214411) (lf 9371927891819419615318) (lf 13893214411) (lf 13893214411)) (node (lf 57731139018789) (lf 7010483402019495477262) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14832607373) (lf 3490133) (lf 14832607373) (lf 14832607373)) (node (lf 105565532782744) (lf 126455514972206) (lf 105565532782744) (lf 105565532782744)) (node (lf 8781650092566125265038) (lf 1022399588717477908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958091) (lf 6789140491931134230550) (lf 1958091) (lf 1958091)))) (node (node (node (lf 1384583) (lf 7852433461) (lf 8117540257918819696672) (lf 1384583)) (node (lf 88859811120685952419553286) (lf 12080685108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4362592313) (lf 17046683702) (lf 4362592313) (lf 4362592313)) (node (lf 122609976533143) (lf 1022420480646676518) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 9731956877) (lf 3211529) (lf 8560226100085774745656) (lf 9731956877)) (node (lf 130304812916909) (lf 14630821978) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 8043735291414593568844) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 1044959921408114758) (lf 6376054863) (lf 6376054863))) (node (node (lf 12416393367) (lf 3473717) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286613) (lf 7896161321232462676012) (lf 33538930286613) (lf 33538930286613)) (node (lf 100344237589254090412032012) (lf 139652607492186) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 65427989127207) (lf 8191345238716696985614) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14966841505) (lf 3457381) (lf 14966841505) (lf 14966841505)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107619411) (lf 1044959918052671508) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 7969885235038023893014) (lf 1941677) (lf 1941677))))) (node (node (node (node (lf 1597573) (lf 17114718415) (lf 7969732118148251156512) (lf 1597573)) (node (lf 1297071879269580816) (lf 3424627) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12685107381) (lf 9371900851529957670964) (lf 12685107381) (lf 12685107381)) (node (lf 102762974726248130400632852) (lf 1022413882771505178) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 10403029131) (lf 1007707) (lf 8117540260117842952228) (lf 10403029131)) (node (lf 11342766245) (lf 1144016568389681159) (lf 11342766245) (lf 11342766245)) (node (lf 106115557105825) (lf 117660227125306) (lf 106115557105825) (lf 106115557105825)) (node (lf 119311240331416) (lf 846777891659677752) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 10403111059) (lf 3277077) (lf 8117540274411494113342) (lf 10403111059)) (node (lf 105015240155303) (lf 17046683653) (lf 105015240155303) (lf 105015240155303)) (node (lf 8486466157489704943750) (lf 117661569302606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376103969) (lf 8191020978444014092300) (lf 6376103969) (lf 6376103969))) (node (node (lf 12550627467) (lf 3350935) (lf 12550627467) (lf 12550627467)) (node (lf 9002857885867424759956) (lf 837765192095285294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898132620) (lf 1022418279878557708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282128667113555558440) (lf 7231952420594004721684) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 565253) (lf 974931) (lf 7010591498306157215776) (lf 565253)) (node (lf 8338730055520019054755) (lf 3408255) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 864793387331960886) (lf 1564735) (lf 1564735)) (node (lf 134704470204565) (lf 1022421579755667488) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112711552835723) (lf 9335178535360133824700) (lf 8191327237512327004198) (lf 112711552835723)) (node (lf 11611234467) (lf 1035940073541779532) (lf 11611234467) (lf 11611234467)) (node (lf 8338874188302428700867) (lf 112163071557696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224362949183415074970) (lf 936852083230507068) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 117110136283283) (lf 3277089) (lf 8191345279398627213400) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 98967589650476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027399365) (lf 9371909876321398472788) (lf 14027399365) (lf 14027399365)) (node (lf 663585) (lf 7969822179145682452492) (lf 663585) (lf 663585))) (node (node (lf 12684845197) (lf 3440973) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813337) (lf 112161863598126) (lf 31339772813337) (lf 31339772813337)) (node (lf 131405666967751) (lf 1022408384407977998) (lf 131405666967751) (lf 131405666967751)) (node (lf 909387) (lf 6051252714582900473878) (lf 909387) (lf 909387)))) (node (node (node (lf 598023) (lf 2056403) (lf 7674701306558673305632) (lf 598023)) (node (lf 6641602578041397330052) (lf 927837189810274350) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117039) (lf 1144027563506122806) (lf 140200686117039) (lf 140200686117039)) (node (lf 103367511432038939215151126) (lf 1022420480512458788) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7600842263877932630150) (lf 1024065) (lf 7305766438277950718008) (lf 7600842263877932630150)) (node (lf 90673421238059478307651596) (lf 14228185172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747289283) (lf 9371927879724791709760) (lf 117111747289283) (lf 117111747289283)) (node (lf 139103053766861) (lf 1022439173955239998) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1677910037) (lf 3457325) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 8486367059599694495788) (lf 3691421747) (lf 3691421747)) (node (lf 13893198019) (lf 126458199326806) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132933) (lf 8191075022739054264334) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 990895282853200012) (lf 3490135) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 34638576115739) (lf 9372080992216517935150) (lf 34638576115739) (lf 34638576115739)) (node (lf 5436465229) (lf 1022408384810631188) (lf 5436465229) (lf 5436465229)) (node (lf 1663147) (lf 8117315072439892623382) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1384581) (lf 16443547861) (lf 7674593222366639472676) (lf 1384581)) (node (lf 783718705347707014) (lf 105562176487478) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 35738222010417) (lf 105565599039546) (lf 35738222010417) (lf 35738222010417)) (node (lf 8191327264458147414166) (lf 1022431475763118118) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 10805715085) (lf 3326217) (lf 7969849227131725791292) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 1035953267547095140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98530627489893313900199942) (lf 117661435084876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69825364451415) (lf 1130525566220091472) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14563877013) (lf 3473719) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025198314593337364) (lf 9371900847131911159852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114897932) (lf 9371981942711529554020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563297027211302) (lf 6125039689778361270292) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12819062927) (lf 3457383) (lf 12819062927) (lf 12819062927)) (node (lf 35738222026797) (lf 8412580087702768582708) (lf 35738222026797) (lf 35738222026797)) (node (lf 14698586323) (lf 1022408384944848918) (lf 14698586323) (lf 14698586323)) (node (lf 16980484301) (lf 6789122479731647971354) (lf 16980484301) (lf 16980484301)))))) (node (node (node (node (node (lf 155655) (lf 7449927727) (lf 6936723453919357091866) (lf 155655)) (node (lf 14966841495) (lf 3309929) (lf 14966841495) (lf 14966841495)) (node (lf 35738221977645) (lf 112162266251316) (lf 35738221977645) (lf 35738221977645)) (node (lf 14430134419) (lf 1022421579084578838) (lf 14430134419) (lf 14430134419))) (node (node (lf 1384601) (lf 8523800679) (lf 7231952429390097743908) (lf 1384601)) (node (lf 1384489) (lf 442373) (lf 1384489) (lf 1384489)) (node (lf 4362575905) (lf 9298077849736501100602) (lf 4362575905) (lf 4362575905)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753))) (node (node (lf 14027202705) (lf 3293453) (lf 8117504244514963456060) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 1144039658738401380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113812943986883) (lf 125358016593996) (lf 113812943986883) (lf 113812943986883)) (node (lf 14967070935) (lf 1022439175700070488) (lf 14967070935) (lf 14967070935))) (node (node (lf 1269787) (lf 3277113) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 9298140892434703007788) (lf 103915996995749) (lf 103915996995749)) (node (lf 121509793849485) (lf 139653412798566) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608413863) (lf 7674566191972782178324) (lf 128108608413863) (lf 128108608413863)))) (node (node (node (lf 1204363) (lf 16040730801) (lf 7969741125347505913888) (lf 1204363)) (node (lf 12953329817) (lf 3449251) (lf 12953329817) (lf 12953329817)) (node (lf 106115557138605) (lf 9298140896832749518900) (lf 106115557138605) (lf 106115557138605)) (node (lf 121510330785989) (lf 1022424877887946778) (lf 121510330785989) (lf 121510330785989))) (node (node (lf 13624270987) (lf 2056379) (lf 7231970444888118886438) (lf 13624270987)) (node (lf 12416524453) (lf 981890280943468608) (lf 12416524453) (lf 12416524453)) (node (lf 869299194305052832) (lf 8486529196882861523002) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 50033349713947) (lf 1022431476971077688) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1220629) (lf 3227927) (lf 8191327254005001420868) (lf 1220629)) (node (lf 7010555477762724118670) (lf 1144052852273938439) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7047028807) (lf 9371927887421373104206) (lf 7047028807) (lf 7047028807)) (node (lf 6376005665) (lf 6789122472035066576908) (lf 6376005665) (lf 6376005665))) (node (node (lf 12550627467) (lf 3227973) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930775) (lf 1144009971319881774) (lf 34638441930775) (lf 34638441930775)) (node (lf 44535523106831) (lf 1022425976460066828) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257865) (lf 8560117993903508357140) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1105927) (lf 111830139851395718072385586) (lf 8117396142730743578656) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1089543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956087) (lf 1144016568389681206) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003002017000365523092) (lf 1130517866417356832) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1171471) (lf 69826975227999) (lf 7969930285327948841008) (lf 1171471)) (node (lf 11745452171) (lf 963883578881130574) (lf 11745452171) (lf 11745452171)) (node (lf 55530505183301) (lf 9371873836529263165504) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389369947) (lf 990895278759051324) (lf 8389369947) (lf 8389369947))) (node (node (lf 7822230218758660702340) (lf 3227941) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 7084387488397454164012) (lf 11879702701) (lf 11879702701)) (node (lf 15638143177) (lf 126458065109076) (lf 15638143177) (lf 15638143177)) (node (lf 1876195) (lf 5903624714399380570126) (lf 1876195) (lf 1876195))) (node (node (lf 14832378005) (lf 3457359) (lf 14832378005) (lf 14832378005)) (node (lf 11511056563710483300376) (lf 9371873826633658515502) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 113813078204559) (lf 1022424877082640398) (lf 113813078204559) (lf 113813078204559)) (node (lf 109412288176133264657432618) (lf 7231844335302459260950) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 598033) (lf 9224480056518695862450) (lf 7674728328156437577760) (lf 598033)) (node (lf 1368103) (lf 1144009971790233646) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1035947767908483126) (lf 17114325167) (lf 17114325167)) (node (lf 122610110881991) (lf 1022435873675477028) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 5435957263) (lf 3293443) (lf 7969876246530466807864) (lf 5435957263)) (node (lf 103915460059301) (lf 1035945571099918422) (lf 103915460059301) (lf 103915460059301)) (node (lf 125908377215173) (lf 9371981922920320254016) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353237) (lf 1022438074846249028) (lf 16980353237) (lf 16980353237))) (node (node (lf 3825410069) (lf 3178801) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 8043699245025388494892) (lf 12148170899) (lf 12148170899)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 134705543946405) (lf 8191183109130111352846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12819112091) (lf 3473755) (lf 12819112091) (lf 12819112091)) (node (lf 94905178115550791936065562) (lf 7084387492795500675124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14027448465) (lf 1022421578950361108) (lf 14027448465) (lf 14027448465)) (node (lf 7315693613) (lf 7969822184643240591382) (lf 7315693613) (lf 7315693613))))) (node (node (node (node (lf 286739) (lf 1958119) (lf 7969840201240773361690) (lf 286739)) (node (lf 999903581619568790) (lf 3457387) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 11658630518499585720364) (lf 113261777895476) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1744981) (lf 1022435872735952918) (lf 1744981) (lf 1744981))) (node (node (lf 1138699) (lf 7986798647) (lf 7231970443788607258660) (lf 1138699)) (node (lf 7046766631) (lf 139647037456438) (lf 7046766631) (lf 7046766631)) (node (lf 4362477601) (lf 113262180548666) (lf 4362477601) (lf 4362477601)) (node (lf 119311441764553) (lf 1022424879364341808) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1812111379) (lf 3244303) (lf 8560262131081817030716) (lf 1812111379)) (node (lf 34637904994319) (lf 1135033558995271782) (lf 34637904994319) (lf 34637904994319)) (node (lf 127007486173379) (lf 138552156323916) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699579599) (lf 1044959923018727518) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1270064576834265106) (lf 3440955) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103916265447573) (lf 9371981911925203976236) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510062301325) (lf 1022398488668962828) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 6789140490831622602772) (lf 8781695141208057757862) (lf 8781695141208057757862)))) (node (node (node (lf 1597587) (lf 130857723298000) (lf 6936768493214165762080) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139101174472877) (lf 9298185932829023305780) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705007239381) (lf 1022439171539320858) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 42334217707533) (lf 8389369917) (lf 7969849215037097885734) (lf 42334217707533)) (node (lf 15637881001) (lf 12886007872) (lf 15637881001) (lf 15637881001)) (node (lf 4765294659) (lf 126456320278586) (lf 4765294659) (lf 4765294659)) (node (lf 104576584816600607743361050) (lf 1044959920468590648) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 10182981044251920580612) (lf 3162395) (lf 8117540278809540624454) (lf 10182981044251920580612)) (node (lf 8781505959783715618958) (lf 9371729710346070769708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973352521) (lf 138552290541646) (lf 5973352521) (lf 5973352521)) (node (lf 6241853473) (lf 8117288045344570212364) (lf 6241853473) (lf 6241853473))) (node (node (lf 10805797013) (lf 3162439) (lf 10805797013) (lf 10805797013)) (node (lf 93694038668630720082395158) (lf 9371783754641110941742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 100949364644900102929465414) (lf 1022439170599796748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 8560136008302017871892) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 581639) (lf 2007251) (lf 7231970441589584003104) (lf 581639)) (node (lf 99517413499043) (lf 864785695381127212) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 12885426230) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232775721031) (lf 1022439171941974048) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 9961593105863934074886) (lf 1148555360443678910) (lf 7231970454783723536440) (lf 9961593105863934074886)) (node (lf 1417261) (lf 1135020364855738446) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 116561118134336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820749) (lf 1044938474623098940) (lf 6241820749) (lf 6241820749))) (node (node (lf 10256777027746147745798) (lf 3211559) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106114751766673) (lf 102266124582956) (lf 106114751766673) (lf 106114751766673)) (node (lf 5167996939) (lf 9372081013107238862932) (lf 5167996939) (lf 5167996939)) (node (lf 1876069) (lf 6125039686479826386958) (lf 1876069) (lf 1876069))) (node (node (lf 12684796045) (lf 3375445) (lf 12684796045) (lf 12684796045)) (node (lf 105565532881064) (lf 8486529190285791756334) (lf 105565532881064) (lf 105565532881064)) (node (lf 8191291231262545068174) (lf 1022438071222370318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941707) (lf 8117288050842128351254) (lf 1941707) (lf 1941707)))) (node (node (node (lf 79791760605869320014184452) (lf 8389566517) (lf 8117504229121800667168) (lf 79791760605869320014184452)) (node (lf 88858040197222780681601030) (lf 954862086109429812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356260897) (lf 15435874358) (lf 35738356260897) (lf 35738356260897)) (node (lf 119311441649815) (lf 1022413883576811558) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 3288604689) (lf 3547567) (lf 8191246182614638837816) (lf 3288604689)) (node (lf 97318390243469) (lf 1135024762902249558) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 113263388508236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087639) (lf 1022435875957178438) (lf 6376087639) (lf 6376087639))) (node (node (lf 5973155865) (lf 3309873) (lf 5973155865) (lf 5973155865)) (node (lf 1482805) (lf 113261241024556) (lf 1482805) (lf 1482805)) (node (lf 51132727140365) (lf 9298194960918998990938) (lf 51132727140365) (lf 51132727140365)) (node (lf 9003056068993060733092) (lf 8117504219226196017166) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14966595735) (lf 3514795) (lf 14966595735) (lf 14966595735)) (node (lf 9224227824150620029098) (lf 8043618184630142189620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728595) (lf 1022435872601735188) (lf 1728595) (lf 1728595)) (node (lf 1941733) (lf 7010609507207108591638) (lf 1941733) (lf 1941733))))) (node (node (node (node (lf 1138821) (lf 17114718439) (lf 6936714450018637217824) (lf 1138821)) (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 8412670159695316156468) (lf 12953559227) (lf 12953559227)) (node (lf 48933972254741) (lf 1022405086678351898) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1812062219) (lf 16577781975) (lf 8191210142822503530532) (lf 1812062219)) (node (lf 3825606697) (lf 1135009369739460666) (lf 3825606697) (lf 3825606697)) (node (lf 106115691323553) (lf 9298113878533520130106) (lf 106115691323553) (lf 106115691323553)) (node (lf 119311374647448) (lf 1022438073504071728) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 10403094675) (lf 3178773) (lf 8117504245614475083838) (lf 10403094675)) (node (lf 91277957943849737030778894) (lf 16912523388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8486430125394151096454) (lf 116562057658446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144036915530088654) (lf 7674485122781442850828) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1532059) (lf 3195197) (lf 1532059) (lf 1532059)) (node (lf 134702322458773) (lf 8412526041208705155118) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898132676) (lf 1022407284762116108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 57731273498697) (lf 7969732111551181389844) (lf 57731273498697) (lf 57731273498697)))) (node (node (node (lf 106501) (lf 130857454665904) (lf 8117360113933724549152) (lf 106501)) (node (lf 11476983971) (lf 3539325) (lf 11476983971) (lf 11476983971)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 134704738771093) (lf 1022418281220735008) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 9887797121270329483268) (lf 1139548161054703804) (lf 7969930279830390702118) (lf 9887797121270329483268)) (node (lf 3154468899) (lf 954875280248963148) (lf 3154468899) (lf 3154468899)) (node (lf 13624729795) (lf 7600977398250670227520) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675210) (lf 1022424880169648188) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 10268876947) (lf 3178785) (lf 8191327260602071187536) (lf 10268876947)) (node (lf 35737416622125) (lf 7600869300864496861228) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027399367) (lf 8412679184486756958292) (lf 14027399367) (lf 14027399367)) (node (lf 729169) (lf 8191093036038052151308) (lf 729169) (lf 729169))) (node (node (lf 10403094669) (lf 3293511) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 122609573945547) (lf 1022401787338113038) (lf 122609573945547) (lf 122609573945547)) (node (lf 892971) (lf 7969930269934786052116) (lf 892971) (lf 892971)))) (node (node (node (lf 1630343) (lf 2023635) (lf 8191201133424225517600) (lf 1630343)) (node (lf 125905692598437) (lf 1144008872412823596) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575611) (lf 1144026463994478646) (lf 12953575611) (lf 12953575611)) (node (lf 47834326425623) (lf 1022413883442593828) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 11745222795) (lf 1040509) (lf 8117414170323392626744) (lf 11745222795)) (node (lf 33538393350157) (lf 981901276059746388) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713432342723) (lf 117660629778496) (lf 112713432342723) (lf 112713432342723)) (node (lf 121510733455565) (lf 1022431477373730878) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 14429642899) (lf 3326247) (lf 14429642899) (lf 14429642899)) (node (lf 12953460881) (lf 7600923344060025405484) (lf 12953460881) (lf 12953460881)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 7674566188674247294990) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 846764701211852940) (lf 3408215) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 864792845361676440) (lf 9298194936729743179822) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8781650092016033906830) (lf 1022401787740766228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958059) (lf 6936714444521079078934) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1646727) (lf 16980549861) (lf 8191327234213792120864) (lf 1646727)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738356162593) (lf 1144052852273938486) (lf 35738356162593) (lf 35738356162593)) (node (lf 135804653068439) (lf 1022421580158320678) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 10805715087) (lf 3227913) (lf 8117540271112959230008) (lf 10805715087)) (node (lf 130304007577741) (lf 14630838362) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834058006599) (lf 116561923440716) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 1022435876628267088) (lf 8523604055) (lf 8523604055))) (node (node (lf 14563877015) (lf 3522869) (lf 14563877015) (lf 14563877015)) (node (lf 31339638464533) (lf 8043735273822407524396) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 9372081016405773746266) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111055) (lf 3506533) (lf 10403111055) (lf 10403111055)) (node (lf 9224227823600260169882) (lf 7527136372163099492404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107586627) (lf 1022401787874983958) (lf 6107586627) (lf 6107586627)) (node (lf 16980484325) (lf 7969930271034297679894) (lf 16980484325) (lf 16980484325))))) (node (node (node (node (lf 1138823) (lf 17114718383) (lf 6789149504627947126816) (lf 1138823)) (node (lf 1319065) (lf 3473779) (lf 1319065) (lf 1319065)) (node (lf 139100906021045) (lf 8043744285419708792884) (lf 139100906021045) (lf 139100906021045)) (node (lf 102762974726246480931749908) (lf 1022418280818081818) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 11476770955) (lf 1007675) (lf 8191327236412815376420) (lf 11476770955)) (node (lf 11879653543) (lf 1144016568994218042) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 9371909862027747311674) (lf 106115288670369) (lf 106115288670369)) (node (lf 1794139) (lf 1022420481854636088) (lf 1794139) (lf 1794139))) (node (node (lf 12013723795) (lf 3293461) (lf 8191327250706466537534) (lf 12013723795)) (node (lf 97318524477583) (lf 17046741118) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646665) (lf 9298122896727891165262) (lf 1646665) (lf 1646665)) (node (lf 6376071249) (lf 5903633720499123699724) (lf 6376071249) (lf 6376071249))) (node (node (lf 14698111115) (lf 3375425) (lf 14698111115) (lf 14698111115)) (node (lf 9002839869819446395028) (lf 864786790262161454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854107422429315212) (lf 846753702403866636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621353597059530792) (lf 7674674278363839266836) (lf 1621353597059530792) (lf 1621353597059530792)))) (node (node (node (lf 1155205) (lf 974899) (lf 7231952427191074488352) (lf 1155205)) (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (node (lf 35738356244535) (lf 963872580610506806) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003002018649834406084) (lf 1130507970812559392) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 11611021453) (lf 2089087) (lf 6936804530807277813808) (lf 11611021453)) (node (lf 12550774955) (lf 13691297868) (lf 12550774955) (lf 12550774955)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 9224371956382669815962) (lf 1022431477239513148) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 12147957909) (lf 3359011) (lf 8560280160873489334360) (lf 12147957909)) (node (lf 11215841098488869093392) (lf 9297969755648862617644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564270277) (lf 8486484175180238897236) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 8191183108030599725068) (lf 827491) (lf 827491))) (node (node (lf 14832328845) (lf 3457357) (lf 14832328845) (lf 14832328845)) (node (lf 35737953542169) (lf 9371864819434403758126) (lf 35737953542169) (lf 35737953542169)) (node (lf 114912858267791) (lf 1022413881966198798) (lf 114912858267791) (lf 114912858267791)) (node (lf 909355) (lf 6125039690877872898070) (lf 909355) (lf 909355)))) (node (node (node (lf 204805) (lf 2056371) (lf 7969849211738563002400) (lf 204805)) (node (lf 8412490009117514285188) (lf 11678031918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 14227767350) (lf 17114341567) (lf 17114341567)) (node (lf 103367511432038389123694614) (lf 1022421580024102948) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1187857) (lf 3162371) (lf 7674701319752812838968) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 1135023663390621780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125907840311491) (lf 125357211287616) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853197) (lf 1044959920871243838) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214797335) (lf 3408175) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 105564659515436) (lf 3959857203) (lf 3959857203)) (node (lf 14698537163) (lf 9298194958719975735382) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644037) (lf 7305658328797149446158) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 990895282450497676) (lf 3211609) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 34638576050203) (lf 981883680853508148) (lf 34638576050203) (lf 34638576050203)) (node (lf 12396576851988690042896) (lf 1022413882368851988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224444023323630321834) (lf 6936804516513626652694) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1646725) (lf 16443547829) (lf 7969741127546529169444) (lf 1646725)) (node (lf 8486285992611741450374) (lf 113258757996598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738222010401) (lf 9298023806540972556346) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11879456909) (lf 3178765) (lf 7969876248729490063420) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 1035953267681312868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217785703672605851654) (lf 9371909871923351961676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825364451407) (lf 1044959922079203408) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 12416458905) (lf 3522871) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025196665124454420) (lf 8043744281021662281772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724082885) (lf 138553766936676) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777095) (lf 6789122476433113088020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14966546575) (lf 3506535) (lf 14966546575) (lf 14966546575)) (node (lf 68723839311931) (lf 105565196386356) (lf 68723839311931) (lf 68723839311931)) (node (lf 14295916739) (lf 1022413882503069718) (lf 14295916739) (lf 14295916739)) (node (lf 16980484269) (lf 7010483408616565243930) (lf 16980484269) (lf 16980484269)))))) (node (node (node (node (node (lf 155659) (lf 8523735119) (lf 6936804518712649908250) (lf 155659)) (node (lf 14966841487) (lf 3342697) (lf 14966841487) (lf 14966841487)) (node (lf 68723839311925) (lf 9298077846437966217268) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923))) (node (node (lf 1646745) (lf 8523800663) (lf 7674674287159932289060) (lf 1646745)) (node (lf 2751782949) (lf 1089590) (lf 2751782949) (lf 2751782949)) (node (lf 35737953509409) (lf 9371864826031473524794) (lf 35737953509409) (lf 35737953509409)) (node (lf 5973401685) (lf 846773493613166640) (lf 5973401685) (lf 5973401685))) (node (node (lf 7674638256168252850316) (lf 3326221) (lf 8191291220809935880252) (lf 7674638256168252850316)) (node (lf 1433647) (lf 15435874309) (lf 1433647) (lf 1433647)) (node (lf 118211393167559) (lf 9298185946023162839116) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699612367) (lf 1044959922616074328) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 50031738707979) (lf 3309881) (lf 50031738707979) (lf 50031738707979)) (node (lf 103915996995733) (lf 9371927868729675431980) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510062301381) (lf 139654889193596) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)))) (node (node (node (lf 1335435) (lf 15906709713) (lf 8191102054232423186464) (lf 1335435)) (node (lf 12953329809) (lf 3187075) (lf 12953329809) (lf 12953329809)) (node (lf 12953559221) (lf 9371927873127721943092) (lf 12953559221) (lf 12953559221)) (node (lf 121510330785941) (lf 1022425977399590938) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 11476885643) (lf 2072701) (lf 7969840207837843128358) (lf 11476885643)) (node (lf 15637749925) (lf 1026926277083037760) (lf 15637749925) (lf 15637749925)) (node (lf 869299194036617376) (lf 125356808634426) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 104576584825608357357961290) (lf 1022435875017654328) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 46732801122323) (lf 3277079) (lf 8560262135479863541828) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 1144052852877934716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416069) (lf 125358150811726) (lf 5436416069) (lf 5436416069)) (node (lf 778273) (lf 6936696424625011425292) (lf 778273) (lf 778273))) (node (node (lf 14698111115) (lf 3260741) (lf 14698111115) (lf 14698111115)) (node (lf 65425170178103) (lf 7084387489496965791790) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232238784527) (lf 1022431474018287628) (lf 52232238784527) (lf 52232238784527)) (node (lf 15638257833) (lf 7010609506107596963860) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 122887) (lf 2023669) (lf 8191183119025716002848) (lf 122887)) (node (lf 88255274414891845003001860) (lf 810742499852582956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956079) (lf 927847081589604406) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003002018649834291348) (lf 1022435873407041568) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 9961448974183116652550) (lf 115457101795695841518534718) (lf 8117540266714912718896) (lf 9961448974183116652550)) (node (lf 12550758563) (lf 1035941173053407310) (lf 12550758563) (lf 12550758563)) (node (lf 55531042054213) (lf 7896161332227578953792) (lf 55531042054213) (lf 55531042054213)) (node (lf 51133398294605) (lf 1022438074309378108) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1237015) (lf 3260709) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 7527109346167288709164) (lf 12953460911) (lf 12953460911)) (node (lf 1663051) (lf 9298194957620464107604) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 7674512145478718750734) (lf 1892579) (lf 1892579))) (node (node (lf 12684894349) (lf 3490127) (lf 12684894349) (lf 12684894349)) (node (lf 106115288703145) (lf 116559910174766) (lf 106115288703145) (lf 106115288703145)) (node (lf 122609439662223) (lf 1022425976594284558) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958125) (lf 7305631311597431685142) (lf 1958125) (lf 1958125)))) (node (node (node (lf 335897) (lf 2007157) (lf 7674737335355692335136) (lf 335897)) (node (lf 30239724216359) (lf 1144009971924451374) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019871287689390) (lf 14630469686) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 135804653084887) (lf 1022438072698765348) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 2214731789) (lf 3326211) (lf 8117450199120411656248) (lf 2214731789)) (node (lf 95119232770189) (lf 14362001413) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377247941) (lf 138551351017536) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 1022439174357893188) (lf 16980353229) (lf 16980353229))) (node (node (lf 5972893717) (lf 3211569) (lf 5972893717) (lf 5972893717)) (node (lf 12550824099) (lf 112161729380396) (lf 12550824099) (lf 12550824099)) (node (lf 1679437) (lf 125358956118106) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 7969840194643703595022) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14966595739) (lf 3490139) (lf 14966595739) (lf 14966595739)) (node (lf 94905178124557991190806554) (lf 7527109350565335220276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14027432137) (lf 1022424877485293588) (lf 14027432137) (lf 14027432137)) (node (lf 8389501005) (lf 8117396137233185439766) (lf 8389501005) (lf 8389501005))))) (node (node (node (node (lf 548883) (lf 2089199) (lf 8117540254620284813338) (lf 548883)) (node (lf 999903581619568782) (lf 3506539) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 11658900736126696718380) (lf 9298086853637220974644) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 46734814781461) (lf 1022438071759241238) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1006739467) (lf 7986667575) (lf 7674692301558441803812) (lf 1006739467)) (node (lf 3288670245) (lf 927843786880041018) (lf 3288670245) (lf 3288670245)) (node (lf 96716463925156082222497824) (lf 9371873833230728282170) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 119311441764505) (lf 1022425978875985968) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1812127763) (lf 3260687) (lf 7969885257028256448574) (lf 1812127763)) (node (lf 34637770711055) (lf 1144040758115811430) (lf 34637770711055) (lf 34637770711055)) (node (lf 127008023044291) (lf 139651667968076) (lf 127008023044291) (lf 127008023044291)) (node (lf 14967038159) (lf 5903597691702104670220) (lf 14967038159) (lf 14967038159))) (node (node (lf 1270064576834265098) (lf 3473723) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323533) (lf 1022399588180606988) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076843046387410583718) (lf 6936714443421567451156) (lf 9076843046387410583718) (lf 9076843046387410583718)))) (node (node (node (lf 1597603) (lf 130857723297968) (lf 7010555469509138186272) (lf 1597603)) (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (node (lf 16980123837) (lf 9371972909123995729972) (lf 16980123837) (lf 16980123837)) (node (lf 121510599237781) (lf 1022407286104293408) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 9887652990688889487364) (lf 114852565098911132447113276) (lf 8117423167627042734118) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1135012668274344000) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 138550948364346) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825607806998102042) (lf 855787289937690684) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 83418980840614172431630340) (lf 3195163) (lf 8191327255104513048646) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 6862999537914772619308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047094345) (lf 139651802185806) (lf 7047094345) (lf 7047094345)) (node (lf 761937) (lf 8191075021639542636556) (lf 761937) (lf 761937))) (node (node (lf 10805797005) (lf 3211591) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 7527136368864564609070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364644900102929465358) (lf 1044959917515800588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893027) (lf 7231979442191768993812) (lf 893027) (lf 893027)))) (node (node (node (lf 1171591) (lf 2007219) (lf 7674692299359418548256) (lf 1171591)) (node (lf 125905692565667) (lf 963864887317676076) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 1135012667535654966) (lf 69823216672815) (lf 69823216672815)) (node (lf 65427317923927) (lf 1130525562998865952) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 9961593105863866925062) (lf 1148555360443547838) (lf 7305757431078695960632) (lf 9961593105863866925062)) (node (lf 24741897609229) (lf 1144027563506122759) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369941) (lf 1044959920737026108) (lf 8389369941) (lf 8389369941))) (node (node (lf 84023517546404981246148614) (lf 3227943) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 9297996777246626889772) (lf 12953460909) (lf 12953460909)) (node (lf 6107553867) (lf 119861129461846) (lf 6107553867) (lf 6107553867)) (node (lf 59930430971973) (lf 6493974567954688507918) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14832279693) (lf 3424597) (lf 14832279693) (lf 14832279693)) (node (lf 105565532881048) (lf 125356003328046) (lf 105565532881048) (lf 105565532881048)) (node (lf 8781587041621250719886) (lf 1022439170734014478) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 8191075027137100775446) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1187975) (lf 7852564565) (lf 8191291205416773091360) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 963869285364187188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356228145) (lf 1135033558256894006) (lf 35738356228145) (lf 35738356228145)) (node (lf 135804250415255) (lf 1022418281623388198) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 5436088337) (lf 3383707) (lf 7969930289725995352120) (lf 5436088337)) (node (lf 130304007577765) (lf 1144031962157006934) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 9371873843126332932172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087631) (lf 1022438074980466758) (lf 6376087631) (lf 6376087631))) (node (node (lf 10268893333) (lf 3375413) (lf 10268893333) (lf 10268893333)) (node (lf 29140480991253) (lf 9298086849239174463532) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132458639373) (lf 9371981937213971415130) (lf 51132458639373) (lf 51132458639373)) (node (lf 9003074083391570215076) (lf 8117540248023215046670) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12819112079) (lf 3375461) (lf 12819112079) (lf 12819112079)) (node (lf 9224227824150620029082) (lf 102266661453876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5839167571) (lf 1022438071625023508) (lf 5839167571) (lf 5839167571)) (node (lf 2072813) (lf 7674701301061115166742) (lf 2072813) (lf 2072813))))) (node (node (node (node (lf 1204357) (lf 16040911055) (lf 7010501426313609642016) (lf 1204357)) (node (lf 4362346521) (lf 3359091) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472891) (lf 116560312827956) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995510293) (lf 1022407285701640218) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 2885902347) (lf 1024123) (lf 7969930278730879074340) (lf 2885902347)) (node (lf 7046832169) (lf 1144016568389681157) (lf 7046832169) (lf 7046832169)) (node (lf 106115557171377) (lf 9371900854828492554298) (lf 106115557171377) (lf 106115557171377)) (node (lf 977398781112287384) (lf 1022439173015715888) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 12013707411) (lf 3195157) (lf 8191291221909447508030) (lf 12013707411)) (node (lf 97318524510375) (lf 16912449543) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486466154191170060422) (lf 8043744299713359953998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376104025) (lf 7231790286609372577804) (lf 6376104025) (lf 6376104025))) (node (node (lf 1794203) (lf 3244349) (lf 1794203) (lf 1794203)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621353597059760168) (lf 6936723450620822208532) (lf 1621353597059760168) (lf 1621353597059760168)))) (node (node (node (lf 172037) (lf 129757943038128) (lf 8191147090228696973344) (lf 172037)) (node (lf 12013854883) (lf 3359103) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 139650057355316) (lf 16980091053) (lf 16980091053)) (node (lf 134705007206597) (lf 846764697520144416) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 11610988683) (lf 1139548161054572732) (lf 8191291208715307974694) (lf 11610988683)) (node (lf 3959808043) (lf 963882479503720524) (lf 3959808043) (lf 3959808043)) (node (lf 14161600707) (lf 8043699256020504772672) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956933029675162) (lf 891816086956720188) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 12147925139) (lf 3211553) (lf 8560262142076933308496) (lf 12147925139)) (node (lf 35737416605737) (lf 7822230229749414133804) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564270279) (lf 117661971955796) (lf 14564270279) (lf 14564270279)) (node (lf 5973352481) (lf 6936804511016068513804) (lf 5973352481) (lf 5973352481))) (node (node (lf 12684845205) (lf 3342663) (lf 12684845205) (lf 12684845205)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858300559) (lf 1022405085873045518) (lf 114912858300559) (lf 114912858300559)) (node (lf 909411) (lf 8560226080294565445652) (lf 909411) (lf 909411)))) (node (node (node (lf 139271) (lf 2023603) (lf 7231979448788838760480) (lf 139271)) (node (lf 125906229469349) (lf 95666571755566) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117051) (lf 963883575726948406) (lf 140200686117051) (lf 140200686117051)) (node (lf 52232641372183) (lf 1022418281489170468) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 13892706443) (lf 8523849793) (lf 8191201146618365050936) (lf 13892706443)) (node (lf 33538124849165) (lf 1026937272333533268) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853827) (lf 119859653066816) (lf 117111478853827) (lf 117111478853827)) (node (lf 139103053766869) (lf 1022435875420307518) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 963853893275631750) (lf 3375405) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7084346957107568115856) (lf 7822284272944942678060) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698520779) (lf 125358687682646) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 7969714093854136991758) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 990879889287708812) (lf 3424599) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1531963) (lf 138550143057966) (lf 1531963) (lf 1531963)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 7305658333195195957270) (lf 1859787) (lf 1859787)))) (node (node (node (lf 1187973) (lf 16980549845) (lf 8191345248612301635616) (lf 1187973)) (node (lf 127005338443943) (lf 1144013270325116980) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592305) (lf 7527136375461634375738) (lf 4362592305) (lf 4362592305)) (node (lf 135804116066455) (lf 1022424878693253158) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11879456911) (lf 3260681) (lf 8191327247407931654200) (lf 11879456911)) (node (lf 103915460010125) (lf 1135026961925505114) (lf 103915460010125) (lf 103915460010125)) (node (lf 56630151028807) (lf 9298113888429124780108) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523604047) (lf 1022438075651555408) (lf 8523604047) (lf 8523604047))) (node (node (lf 10805780629) (lf 3408183) (lf 10805780629) (lf 10805780629)) (node (lf 33538661720085) (lf 116559775957036) (lf 33538661720085) (lf 33538661720085)) (node (lf 100344827939109294114947084) (lf 126459138850916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798918) (lf 7674521155976508391444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12819062935) (lf 3408231) (lf 12819062935) (lf 12819062935)) (node (lf 1548349) (lf 7822284277342989189172) (lf 1548349) (lf 1548349)) (node (lf 6107586579) (lf 1022405086409916438) (lf 6107586579) (lf 6107586579)) (node (lf 15906676941) (lf 8191291199919214952470) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1204359) (lf 16040714415) (lf 7010510433512864399392) (lf 1204359)) (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 117659824472116) (lf 12685107373) (lf 12685107373)) (node (lf 121510599237843) (lf 846761398985261082) (lf 121510599237843) (lf 121510599237843))) (node (node (lf 13624254603) (lf 2072827) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 12416524455) (lf 918839886025949248) (lf 12416524455) (lf 12416524455)) (node (lf 7121298999747529801888) (lf 119859250413626) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 52233044189211) (lf 1022421581366280248) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 14161207443) (lf 3326229) (lf 7969930296323065118788) (lf 14161207443)) (node (lf 105015240155279) (lf 17046683655) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899528773) (lf 9371909873022863589454) (lf 4899528773) (lf 4899528773)) (node (lf 778329) (lf 6789077436038792790028) (lf 778329) (lf 778329))) (node (node (lf 14698373275) (lf 3547567) (lf 14698373275) (lf 14698373275)) (node (lf 9002857884217955877012) (lf 1035923578652377134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898083468) (lf 1022420478901846028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621353596925313064) (lf 7969822183543728963604) (lf 1621353596925313064) (lf 1621353596925313064)))) (node (node (node (lf 1220741) (lf 811091) (lf 7305739403486046912544) (lf 1220741)) (node (lf 55528894308389) (lf 3473791) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244527) (lf 981886979388424246) (lf 35738356244527) (lf 35738356244527)) (node (lf 8117540287063797563540) (lf 1022424878290599968) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 13758505101) (lf 8523735135) (lf 8117396151526836600880) (lf 13758505101)) (node (lf 11611234443) (lf 13691314252) (lf 11611234443) (lf 11611234443)) (node (lf 55530236715075) (lf 9371864829330008408128) (lf 55530236715075) (lf 55530236715075)) (node (lf 1810525) (lf 972880880249536572) (lf 1810525) (lf 1810525))) (node (node (lf 14295441557) (lf 3424547) (lf 8560289168072744091736) (lf 14295441557)) (node (lf 11215908654132681310224) (lf 9371756731943835041836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15638012101) (lf 119860995244116) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 7969930265536739541004) (lf 843875) (lf 843875))) (node (node (lf 14832607387) (lf 3490125) (lf 14832607387) (lf 14832607387)) (node (lf 94298575369917379513745432) (lf 8486430111093989425198) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 131406606508239) (lf 1022418280012775438) (lf 131406606508239) (lf 131406606508239)) (node (lf 811083) (lf 6789122477532624715798) (lf 811083) (lf 811083)))) (node (node (node (lf 598021) (lf 1859795) (lf 8117423164328507850784) (lf 598021)) (node (lf 8412526037914533249156) (lf 11677319175) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 1144030862041055286) (lf 12819325103) (lf 12819325103)) (node (lf 122610110882003) (lf 1022424878559035428) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 1140973581) (lf 3195139) (lf 7969849224932702535736) (lf 1140973581)) (node (lf 97318390292645) (lf 1144030862645379156) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377182403) (lf 9371972915721065496640) (lf 125908377182403) (lf 125908377182403)) (node (lf 16980353243) (lf 1022425980218163268) (lf 16980353243) (lf 16980353243))) (node (node (lf 3825410071) (lf 3440943) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 9298023798844391161900) (lf 3959873587) (lf 3959873587)) (node (lf 13893197963) (lf 138552827412566) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 7010591488410552565774) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 990895282853150860) (lf 3359067) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 94905178124558541550665770) (lf 1035926877187260468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14027448525) (lf 1022418280415428628) (lf 14027448525) (lf 14027448525)) (node (lf 1941613) (lf 7231952421693516349462) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1253521) (lf 16443416757) (lf 6936768495413189017636) (lf 1253521)) (node (lf 1035920284480454790) (lf 125353251864630) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 9371810782835944980538) (lf 4362575929) (lf 4362575929)) (node (lf 9076770979996205891734) (lf 1022438072832983078) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 14026940557) (lf 3195149) (lf 8117450201319434911804) (lf 14026940557)) (node (lf 8707655931444491223180) (lf 15301910628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 98531217821732469624815622) (lf 119860458373196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69825364418639) (lf 990910671921840216) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14563942553) (lf 3178809) (lf 14563942553) (lf 14563942553)) (node (lf 103916265447603) (lf 117659287601196) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510062301387) (lf 139653278580836) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777063) (lf 6936696429023057936404) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14966841499) (lf 3539303) (lf 14966841499) (lf 14966841499)) (node (lf 33539064504365) (lf 9298023803242437673012) (lf 33539064504365) (lf 33539064504365)) (node (lf 14295916691) (lf 1022418280549646358) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 7674566195271317061658) (lf 15906480301) (lf 15906480301)))))) (node (node (node (node (node (lf 286731) (lf 8523735087) (lf 7969822186842263846938) (lf 286731)) (node (lf 855771900466610318) (lf 3359083) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 68723839311917) (lf 9371864822732938641460) (lf 68723839311917) (lf 68723839311917)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875))) (node (node (lf 1646761) (lf 8523800631) (lf 7969822192339821985828) (lf 1646761)) (node (lf 3288670247) (lf 1105974) (lf 3288670247) (lf 3288670247)) (node (lf 4362543153) (lf 8043708259921224646714) (lf 4362543153) (lf 4362543153)) (node (lf 5973385241) (lf 1022420481317765168) (lf 5973385241) (lf 5973385241))) (node (node (lf 1204243) (lf 3162383) (lf 8117540273311982485564) (lf 1204243)) (node (lf 34637904994343) (lf 15436128358) (lf 34637904994343) (lf 34637904994343)) (node (lf 127008023060679) (lf 126457528238156) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070927) (lf 1022439175968505948) (lf 14967070927) (lf 14967070927))) (node (node (lf 1270046982567772170) (lf 3359035) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 99517816152213) (lf 125355869110316) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323589) (lf 138001326563388) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394310) (lf 8117288049742616723476) (lf 9076870068535266394310) (lf 9076870068535266394310)))) (node (node (node (lf 1597579) (lf 15906513073) (lf 8560036935707285307424) (lf 1597579)) (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 8486529193584326639668) (lf 139101174472885) (lf 139101174472885)) (node (lf 117112149942421) (lf 1022431474957811738) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7453250302387237781643) (lf 8389566525) (lf 8560136018197622521894) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 1026926277217255488) (lf 12416589993) (lf 12416589993)) (node (lf 869298094524989600) (lf 9298185936127558189114) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 104576584825608357357961242) (lf 1022438074040942648) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 46732801155093) (lf 3293463) (lf 8191345268403510935620) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 7084333445201925619756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973286981) (lf 9298185947122674466894) (lf 5973286981) (lf 5973286981)) (node (lf 6241853521) (lf 7010483400919983849484) (lf 6241853521) (lf 6241853521))) (node (node (lf 14698373275) (lf 3293509) (lf 14698373275) (lf 14698373275)) (node (lf 31339772698647) (lf 102266258800686) (lf 31339772698647) (lf 31339772698647)) (node (lf 43435743043599) (lf 1022435872064864268) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638241481) (lf 7674692292762348781588) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 188423) (lf 2056437) (lf 8560118000500578123808) (lf 188423)) (node (lf 88255274414894044227608580) (lf 810742494416699399) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576148527) (lf 954868679756480566) (lf 34638576148527) (lf 34638576148527)) (node (lf 1761367) (lf 1022438072430329888) (lf 1761367) (lf 1761367))) (node (node (lf 9961593089371192508422) (lf 140204310257855) (lf 8191327243009885143088) (lf 9961593089371192508422)) (node (lf 12550758539) (lf 13825515598) (lf 12550758539) (lf 12550758539)) (node (lf 55531042086981) (lf 8412670166292385923136) (lf 55531042086981) (lf 55531042086981)) (node (lf 68725718605909) (lf 999902478013808700) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 47832446984211) (lf 3309861) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 7600896322462261133356) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302231115) (lf 138552693194836) (lf 5302231115) (lf 5302231115)) (node (lf 1859779) (lf 5903633721598635327502) (lf 1859779) (lf 1859779))) (node (node (lf 14832377997) (lf 3178833) (lf 14832377997) (lf 14832377997)) (node (lf 106115288703129) (lf 117659421818926) (lf 106115288703129) (lf 106115288703129)) (node (lf 131405532684431) (lf 1022431474152505358) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941731) (lf 7674566193072293806102) (lf 1941731) (lf 1941731)))) (node (node (node (lf 598041) (lf 8389566565) (lf 8117459193125526880288) (lf 598041)) (node (lf 56628003282983) (lf 927840488345157684) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581121) (lf 1035953265466703926) (lf 1581121) (lf 1581121)) (node (lf 122610110881943) (lf 1022439172210409508) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 3288473613) (lf 3416479) (lf 7674737348549831868472) (lf 3288473613)) (node (lf 103915460059277) (lf 14362386518) (lf 103915460059277) (lf 103915460059277)) (node (lf 7822338331541218279556) (lf 139650862661696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135028616763703500) (lf 1044959921273897028) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 3825475609) (lf 3244337) (lf 3825475609) (lf 3825475609)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 51132727140421) (lf 9371972930014716657754) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003074085041039229092) (lf 8117423154432903200782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10805764239) (lf 3539291) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559963) (lf 7600896326860307644468) (lf 105016045559963) (lf 105016045559963)) (node (lf 14027432081) (lf 1022425976996937748) (lf 14027432081) (lf 14027432081)) (node (lf 8389500973) (lf 8191183113528157863958) (lf 8389500973) (lf 8389500973))))) (node (node (node (node (lf 548899) (lf 1958095) (lf 8191327230915257237530) (lf 548899)) (node (lf 999903581619536014) (lf 3539307) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 106115557187765) (lf 9371873829932193398836) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133264076869) (lf 1022439171270885398) (lf 51133264076869) (lf 51133264076869))) (node (node (lf 1812045835) (lf 17114783975) (lf 7969840206738331500580) (lf 1812045835)) (node (lf 3825541157) (lf 12483338298) (lf 3825541157) (lf 3825541157)) (node (lf 106115691421873) (lf 8412670162993851039802) (lf 106115691421873) (lf 106115691421873)) (node (lf 119311374647496) (lf 1022431476434206768) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 5570224147) (lf 3293455) (lf 8117459209618201296958) (lf 5570224147)) (node (lf 91277957943850287122169894) (lf 1144040758250029158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127008023109831) (lf 9372081008709192351820) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587351) (lf 6493893502061884063756) (lf 17114587351) (lf 17114587351))) (node (node (lf 1269907) (lf 3506491) (lf 1269907) (lf 1269907)) (node (lf 134702591025301) (lf 139649520484396) (lf 134702591025301) (lf 134702591025301)) (node (lf 121509793800333) (lf 1022401787203895308) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)))) (node (node (node (lf 7158066364012550996100) (lf 1071986469257216176) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (node (lf 12685058221) (lf 126455917625396) (lf 12685058221) (lf 12685058221)) (node (lf 134704738771141) (lf 1022408385615937568) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 9887797105876965343236) (lf 139104127525053) (lf 8117450189224807006246) (lf 9887797105876965343236)) (node (lf 3154485291) (lf 1144019867394883648) (lf 3154485291) (lf 3154485291)) (node (lf 13624713411) (lf 139650460008506) (lf 13624713411) (lf 13624713411)) (node (lf 122610379350219) (lf 1022421581634715708) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 10182981059645083369476) (lf 3244315) (lf 8191345269503022563398) (lf 10182981059645083369476)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 7047159881) (lf 9372081009808703979598) (lf 7047159881) (lf 7047159881)) (node (lf 6241787937) (lf 7231862344203410636812) (lf 6241787937) (lf 6241787937))) (node (node (lf 12684894363) (lf 3227975) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 100949364644899552838074382) (lf 1022398488803180558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007725) (lf 7674701299961603538964) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1237127) (lf 2056439) (lf 7969840204539308245024) (lf 1237127)) (node (lf 125906229436579) (lf 11543814188) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732417495893935570990) (lf 1144019866924613686) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 52232775720983) (lf 1044959918857977888) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 11745239183) (lf 1148555359906676926) (lf 7674692312553558081592) (lf 11745239183)) (node (lf 33538393350181) (lf 1144027564110495822) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 8043744292016778559552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369933) (lf 1022424880303865918) (lf 8389369933) (lf 8389369933))) (node (node (lf 10256777044238889312262) (lf 3260711) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 6107521035) (lf 9298140915524447191126) (lf 6107521035) (lf 6107521035)) (node (lf 59930430971941) (lf 6789122473134578204686) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14832607381) (lf 3473749) (lf 14832607381) (lf 14832607381)) (node (lf 101716906541208) (lf 9371972905825460846638) (lf 101716906541208) (lf 101716906541208)) (node (lf 8781650092566125297806) (lf 1044959917650018318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958115) (lf 8560009908611962896406) (lf 1958115) (lf 1958115)))) (node (node (node (lf 1253511) (lf 7852564533) (lf 8560226086891635212320) (lf 1253511)) (node (lf 88859811120682653817520134) (lf 1035926879402246196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356228129) (lf 16912449590) (lf 35738356228129) (lf 35738356228129)) (node (lf 122609976631447) (lf 846767996055027750) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 5436219409) (lf 3178761) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 103915728511117) (lf 1035947770123173978) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172896167501956) (lf 7896161338824648720460) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523604059) (lf 1022439174492110918) (lf 8523604059) (lf 8523604059))) (node (node (lf 10805780631) (lf 3424565) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 9371873825534146887724) (lf 33538930286629) (lf 33538930286629)) (node (lf 100344827939109294114947140) (lf 138553095848026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 8191327224318187470862) (lf 1892455) (lf 1892455))) (node (node (lf 14966595727) (lf 3424613) (lf 14966595727) (lf 14966595727)) (node (lf 9224227824150619963546) (lf 9297996781644673400884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107603027) (lf 1022439171136667668) (lf 6107603027) (lf 6107603027)) (node (lf 1941709) (lf 8117423158830949711894) (lf 1941709) (lf 1941709))))) (node (node (node (node (lf 1335429) (lf 16040911023) (lf 7674584212968361459744) (lf 1335429)) (node (lf 4362346513) (lf 3391859) (lf 4362346513) (lf 4362346513)) (node (lf 103916399665325) (lf 9298113875234985246772) (lf 103916399665325) (lf 103916399665325)) (node (lf 102762974726248130400632900) (lf 1022408385213284378) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 9597722763) (lf 1040507) (lf 8560226089090658467876) (lf 9597722763)) (node (lf 7046897705) (lf 1144016568860000314) (lf 7046897705) (lf 7046897705)) (node (lf 106115557171361) (lf 8043744288718243676218) (lf 106115557171361) (lf 106115557171361)) (node (lf 119311374549144) (lf 1044959919931719728) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 14161191059) (lf 3227925) (lf 8560226103384309628990) (lf 14161191059)) (node (lf 97318524510351) (lf 16912539772) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486466157489772093574) (lf 8412679181188222074958) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 778333) (lf 7674512144379207122956) (lf 778333) (lf 778333))) (node (node (lf 12550627475) (lf 3309887) (lf 12550627475) (lf 12550627475)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 7674593213570546450452) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 303109) (lf 974947) (lf 6936804522011184791584) (lf 303109)) (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (node (lf 9298023808194401697964) (lf 9372080995515052818484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 121510330671253) (lf 1022420480244023328) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 13758472331) (lf 1139548160517701820) (lf 8117540261217354580006) (lf 13758472331)) (node (lf 11745468587) (lf 981896878013235276) (lf 11745468587) (lf 11745468587)) (node (lf 14161633475) (lf 8486421113790339317824) (lf 14161633475) (lf 14161633475)) (node (lf 9224371956933029609626) (lf 1022425979681292348) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 14295408787) (lf 3244321) (lf 8191345275000580702288) (lf 14295408787)) (node (lf 35737416605713) (lf 8043591158634331406380) (lf 35737416605713) (lf 35737416605713)) (node (lf 15638012103) (lf 9298122900026426048596) (lf 15638012103) (lf 15638012103)) (node (lf 729121) (lf 7674674273965792755724) (lf 729121) (lf 729121))) (node (node (lf 14832328853) (lf 3375437) (lf 14832328853) (lf 14832328853)) (node (lf 31339772813353) (lf 7600977388355065577518) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609573945543) (lf 1022407284896333838) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007727) (lf 8191327227616722354196) (lf 1007727) (lf 1007727)))) (node (node (node (lf 204807) (lf 2056419) (lf 7305766425083811184672) (lf 204807)) (node (lf 125906229502117) (lf 864786795026972718) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 13825065014) (lf 12953575599) (lf 12953575599)) (node (lf 103367511432038939215151174) (lf 846766896543399972) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 13892968591) (lf 1040449) (lf 8560136028093227171896) (lf 13892968591)) (node (lf 90673421238059478307651620) (lf 14228168788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907571876035) (lf 9298140903429819285568) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853205) (lf 1022438074443595838) (lf 14832853205) (lf 14832853205))) (node (node (lf 1253401) (lf 3440941) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 13758980235) (lf 9371972927815693402198) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076771388835266596) (lf 8117288046444081840142) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 990895282853200020) (lf 3473751) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638710399003) (lf 139649654702126) (lf 34638710399003) (lf 34638710399003)) (node (lf 44535523156041) (lf 1022407285298987028) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859755) (lf 7674593214670058078230) (lf 1859755) (lf 1859755)))) (node (node (node (lf 1253509) (lf 16980549813) (lf 6936723459416915230756) (lf 1253509)) (node (lf 127005338427555) (lf 1144013270459334708) (lf 127005338427555) (lf 127005338427555)) (node (lf 4362592289) (lf 8043645209526441345082) (lf 4362592289) (lf 4362592289)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 14026940559) (lf 3293449) (lf 7305766440476973973564) (lf 14026940559)) (node (lf 130303739076749) (lf 1144034161180262490) (lf 130303739076749) (lf 130303739076749)) (node (lf 56630687948871) (lf 9371900864724097204300) (lf 56630687948871) (lf 56630687948871)) (node (lf 52232909938767) (lf 1022439175163199568) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 12416393365) (lf 3424567) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 9298113870836938735660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939107644646129676) (lf 9298194966416557129828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798886) (lf 6051252713483388846100) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14966546583) (lf 3424615) (lf 14966546583) (lf 14966546583)) (node (lf 35738222026805) (lf 8043645206227906461748) (lf 35738222026805) (lf 35738222026805)) (node (lf 14430150867) (lf 1022407285433204758) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 8117540252421261557782) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1335431) (lf 16040927441) (lf 7305658338692754096160) (lf 1335431)) (node (lf 1581217) (lf 3539315) (lf 1581217) (lf 1581217)) (node (lf 139100906021037) (lf 9371909858729212428340) (lf 139100906021037) (lf 139100906021037)) (node (lf 119311307530437) (lf 1022420479841370138) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 10403045515) (lf 2089211) (lf 8117396146029278461990) (lf 10403045515)) (node (lf 15637749927) (lf 918839886160166976) (lf 15637749927) (lf 15637749927)) (node (lf 869299194305118384) (lf 9298140900131284402234) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 51133398278171) (lf 1022424879901212728) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 12013756563) (lf 3162391) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 96218744414351) (lf 17046757502) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416071) (lf 119860592590926) (lf 5436416071) (lf 5436416071)) (node (lf 6376071201) (lf 6789095450437302304780) (lf 6376071201) (lf 6376071201))) (node (node (lf 12550627475) (lf 3178821) (lf 12550627475) (lf 12550627475)) (node (lf 9002857885867424645268) (lf 11677384750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1695823) (lf 1022421578413490188) (lf 1695823) (lf 1695823)) (node (lf 15638257893) (lf 8117396136133673811988) (lf 15638257893) (lf 15638257893)))) (node (node (node (lf 1351813) (lf 811059) (lf 7674674284960909033504) (lf 1351813)) (node (lf 55528894341157) (lf 3506559) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823350956091) (lf 12482723894) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003002018649834406036) (lf 1022425977802244128) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 13758734477) (lf 8523735103) (lf 8191183127821809025072) (lf 13758734477)) (node (lf 11745452195) (lf 1135019265344110668) (lf 11745452195) (lf 11745452195)) (node (lf 55531042021443) (lf 7896134310629814681664) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241869909) (lf 1022435875286089788) (lf 6241869909) (lf 6241869909))) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132547092496) (lf 11543167020) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564335817) (lf 9298140914424935563348) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 8117540246923703418892) (lf 811075) (lf 811075))) (node (node (lf 10805747853) (lf 3408207) (lf 10805747853) (lf 10805747853)) (node (lf 11511025036863824265240) (lf 113261375242286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609573945487) (lf 846754801915494414) (lf 122609573945487) (lf 122609573945487)) (node (lf 811051) (lf 6936696430122569564182) (lf 811051) (lf 811051)))) (node (node (node (lf 204817) (lf 1859763) (lf 8191210140623480274976) (lf 204817)) (node (lf 8412526040113556504708) (lf 11678048302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 1035945568885194806) (lf 140200551866543) (lf 140200551866543)) (node (lf 119311441748167) (lf 1022425978070679588) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 2214731791) (lf 3227907) (lf 8117423177522647384120) (lf 2214731791)) (node (lf 103915728511147) (lf 981902375571374166) (lf 103915728511147) (lf 103915728511147)) (node (lf 117111747322053) (lf 126456722931776) (lf 117111747322053) (lf 117111747322053)) (node (lf 139103053717709) (lf 1022431477776384068) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5972893719) (lf 3457327) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 9371810775139363586092) (lf 12550840499) (lf 12550840499)) (node (lf 14698504387) (lf 139652339056726) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 7305739393590442262542) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805797015) (lf 3391835) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124558541550665754) (lf 12080037940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 114912858316945) (lf 846758100450377748) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389501029) (lf 7305739397988488773654) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1384593) (lf 1135041811574325428) (lf 8117360116132747804708) (lf 1384593)) (node (lf 1035923583082487942) (lf 126452763508790) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738221944865) (lf 8043699252721969889338) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076798002144061472918) (lf 1022439172344627238) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11879587985) (lf 3244301) (lf 7969885255928744820796) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 15301927012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 98531217821735768226848774) (lf 9298140910026889052236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 1022438076188426328) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14564139161) (lf 3211577) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724082829) (lf 9372081021903331885156) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805324288199) (lf 7010483405318030360596) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12819030159) (lf 3178857) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860085) (lf 9371810779537410097204) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698602707) (lf 846759199962005526) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 8117288053041151606810) (lf 8523735143) (lf 8523735143)))))))
set_option maxRecDepth 524288 in
private def p37966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232a4eac8a12391258644e88750dc622c246ad22f11951f7651189d48f931f745f688d5186a1f343e487c50fda30cc46c8bfb08aa232c42a8960940f27ac4e247dd8fba1fb461949f9820602224eec99d13211f763ee87f1167122fe4bc88bd942627e23eec89b080222f451b8a290fba1fbc3f58c031852219c36788ac917b261c20088bd184222fc90948e7913611248e748bf85621c249218bde86230ccc18848bd93ba261c158840111361f243e288bd186a22fc4678439239e2f7a45fc70f0e22307460586c30a9a48fa45ec2b1113622f450387dd117e1fbc3f58c031852152447348bd940e27744c382b10802226c3ee83dd108220fc3f78c030a921b243e188bd0d4949168bb8a28a4870d7444d87cb0f921f148a783dd030610e435d885311a1490644d843b239d48fe2f886eb0d4948f6451923ca3ab1cf48ea523b8faa217435c48d591aa476a8fdc4d9005d235621088d5172a0b04451923b07d611448fd523b8fda1084451923aa47b0fac91dc84d116548e615383d2a46717742e6516b8aa2164a8a8cb390fd2300a4efc53d0111239e39d87c291ab48cc403889722a22f7c44388c51472239c4ef88d522d51b4e2aa85f90da61ae291bc8a3228a0fc48a3836506ce47c28b5c89722a2228c46b88d317f630cc22984150d26213443a83ed182a060c0d38c210bde1a9a46ac8d517f6104c46a8bfb08a61af48ed88a3116a22dc426916a925728944955235927223d647a806aa28b228c3ec82c5058e45124c0ca211301235635e88a311aa30cc3f68421116d48ce2268bde930b27a44c248ed91da2552918c7ef105548be42a83eaa45b20444184a0b94161f0a915c80d119148a64088324a3df228c430836506ce47bc35d522791460b0422883eea44b0b043ed522381ae173a90fc7fd243d488615d841d243f02fc17f521d946e277290dc8750dc622d290cc42111461fe437288b6a2cf228c8b3521791b22fea90ac80d119d484e4698c348d271fb445946598d0a1962347c68f010a1a4a907c5fb0bfa00ba8b9c8a308c223428a8ca7314e21ba48a887d9058a0b1c9078c350dde30844519172a4230aa41aa520fa2a21f4c9075173834e450a8a8d17322a230d4907c6e9241b228c23088cea2e7483460e9151186a1ba445187d11032302c37b8c21034e11848b983f2a41b454461a88910dd2482e4518461119919fe45181a723d119e633f88530cf1481e40787daa2a3481c8a852098aba15640175207834e1bbc61047798e7a1de28a8c6e911461bd437986ef181630848a88c1ca40b1d1440a850f11261e3a8f3c55123cd480e44888c8a403117c46551ff853e0a643b351fd8e8a1d2413d51fb91ae2fea8fcc8ed140e1f0a504c7c3061e2824515895aa3ef1f0c5148a37140d27961a284a291d323a44f251f5817e0c028f9ca2b13bd47c62b091ef8abe00ba8f6c5570aa600ba8bad17513bd47ae3a38749005d47a62ff87030d7526ee50989ba8347067c0d1802ea3cf1ff48d051e58bde1b1435251e38e8621cc3f98766a3c3228c0c983f2a3bf035c160845d065147763a187f72341476e4698c3292c3104c1f548eb91d625828ecc479075925764ae8a2313ed475e15a830e879b0f343e151d589ee1de28e9c9f91426275a8dfc8c5237e0c3a8e8c7c313c6284c50551cf86ba0f728e6c2b506ba0f928e5c5ed0cad472643a86d51161471e3528575238b277451b89b6a38714ec34c51c193ba28dc514495f9426257a8dfc95f142628f28dec11102850f061e0806b130623d650888f4a37712b4289439f807e0a64116825c872b0e54426839ea373014414d831904f146de48a91b5944e24d20c6c5ff0d69062e0c68005031546ce0728218822b045c08a8862a3630d7c1f551af8cba199443151ad807a05dc04451958f0614dc8ca47858e8a1e143ed51ab80a612cc2a88510a35316cc2f451a78e861d1c27451a5a0ae148c83051a385360a6417d51a191460aec3ed519f82fe150c8ce519580a246528cec051053a02228cdc29308f20ef28ccc2b70ffa15543ed5197944e25928cac27d005a14528c9c0530a6e02228c8c745113e223c431518f837e07141ce518d92ca25065138940a31301448c4500585320144116827c9e3f3c7c80281ad1e693c7e0e281af1e3d462e18c9186a31309f400b8088a30f014414d827e935728944d55185903611644655183913a1fcc43988b2a3031504044517fa2fa22b451488ed130e28541ee87bf108545f63d687b310860f748bdca191446262a8b7c45322dd45e64de87c311d228320d2c81d0ba506860d081a5005d45de51b8986a2eb239c51c517390c21aea8a1d1430d7545c6284802ea2df228c15d841107dd45b63fd842b05fd455639d886f0fc645528b5c7cd07d545a6105831d04111d963a18764a2cf0fb41f7884d0f9a22e28b2c9231442242a8b1c32f05ad458645085550d71457e0a081d684a3088c12880888dff22842ff86ff0ab61aca8aec8a10bfe1bfc2ad86baa2b71d0c272876ca2b328e44c4ca2b1311455e1ad83dca2ab08fc3ab515385760fba8a8c55b0bfe1aea1e6ca2b14110f2e1e680830795453e1ae83e2a29b22642f786c70d4928d651b8a34a29721d445c514991d228fa8a3c6b910c20fc28a2c6b922871814303802ea2831bc42a384f70b5544fe15a82b11651) (ReplayFast.packedGroup 6 0x24ea47bca3711ed238650888e0934b28444d2494f9422253a4a2ca1112892406508890092d328444b4490d942224324d8ca111361237e51088de935f288450049a39442268a4a6ca211299248e5108922922f288448b499d944226ba4bdc99d12f525ce4ce897293b327ac4ec49d193d627424dec9eb137927be5098a0a8457288c115496f944625ba4e6ca23139926a651189ee933326644d44a03933228124dac999136927a64f48a02932f27a44cb496b93d225aa4a8c9e912a1251e4f4894691bb289c46e49a1944e26824c9ca27132524b6513892c91b7289446d4949944a2522421ca1f1085283650e8842927b286c421493b942a210a3e1ca0f0f8523e650687c2845724f411548f7927608aa035c8f900d523c647b806a91df23c403548e591de01aa008c8e500212386470801091c7238c00848df91be004246ec8dd00214b8e26387e110da15dc054830104761d5a970ca4111890f7644d83dc87cb226c1f243df91360f7a1f1c89b07c522b644a88ac918b225c46246a991321aa2356c8990d591a9644c86a48d4f226435346ab91321aaa3aac73b0ea91d5e39d8756a5a7014c96952c58fe24b12941c89f250549fe3a2927ea577177495d52b58fde4ad2910c7fd2441490e0299242a2a7228c8a952139146484a925c2b72495485644f92148d272274349522b913e48aa901c89f2405452e44e914aa437227490d51ff8e8647fa8dec03d237946ee02991baa3bf20748ef51e9914247a20c6c8a1031946c645191b0a32b0a7c8ca5185913e461213cc05104f109ee028827a84fb014413e428180a20a0228ac0530a29146602985188a27014c289451180a6144228bc0530a2d233644f88cc9197227c46548cf913e233a464c89f1191234644f88d084ff014413f425b807e096a35bc8a10d6d1ad645086b487e7228c1f946bb91421aea359c8a10d651ae645086b8916b227445a42398e9208e225cc7470971036602680d88f1f1d143c74155809e0552060c03b0181050e01e81428ecf1d0c3b3476b8e861daa3c6c7450f191e2e3a2878a8f131d143c447878e8a1e1a12cc03f04b1098601f826084bb00fc12e425f807e097a274c04109d1139e02084e689db010427644eb808213aa277c04109dd0fae45183ea87db228c1f643ef91460fba1f8c8a307e11da63a187688edb1d0c3b648b9913a22e245bc89d116d22ce44e88b29163227445852cf912a4b3a965c89525951b4e45086d2a56f00fc95b52998fe24a6291dc8a1247547f602891fca34f01048d348db91b6004296fc0a30fb54b760358129122a23c296dc5150e8e12d443152d990c6048485d52d78c02180c01752d5a5aa4134399904ea5ab1ce439b9100a1771f5c3ea80a723d540ae85d9037090e40aa85dc489091642ea8a4c1dd03ae026406049c5912e20142d688c522922712969c5b10966144a968c04d00a20c9a967c8991136327a966c7e3047e0b5a965c899112e35ca964c73b0e7a35da963c5470bb216b2962c34f25654b0e243848b2089356e44188851ab5346e37a86f31a352f4e40387ff17a54b0615d841d035a0bfa95fc6f50dde34822aec55d01aa029a95ec17f07914aee40785510b9d4ae67c18f430b463e0295bc071003e097295ac80f0bba20c2959c80f0bc620c2956c73d1006222c95652b1843e1292957c57d23514ab61348776a5570d34181498782c60f02476c8ed130d41de43387df0e7622544f6896d14521d5c1bd861511593f4e8408fd3074e41da4b8c97112b3284c4ac52a99256061a8abc2b522ad4a9e16f87daa54b202c41652a38be21be435349c39426270a950c65f10c54a7e44d82b5088e0f7294ec03d007e0d7c20c839c93e30ddc4f88a1312e14a6e15883f924814a6601d803f06860adc17e529785ae4a564f78a2312ad4a4e3e98830a5234164399905aa51f257c4c6517ba2f6210a946c36b07914a2e1428e809a7f34fc0355289862e0c741f9528780d634fc0595285883a0c02941c80d11954a0601d803f105a1f4c17e527f90161e2293ec70f245549ee4088345105927de4fb8a23138149e650989f093932724508893891e72884479806aa4ef10941cc527593de288c516526182e2022218cc31904f5247e512891e945705ec9304a179456285c421527397c62d0c1ff8b2e97c710042048be2922b289c48a51979e021cdc72448fd91fa465c19f51b5967a0ffc5a74d5180d602b469fd26511e1348e084814a9a3b1bac37686ef1a39345667f8d510de2348a67fc6f30dea345267accff0d7e1b0467a4cff99fe1b2c69f4c41a36a23f25d4c44d17512e866208ba118e549c6441888b18e549be1ad835d17c125de5118976a4db1b9c0ee526b90de28665118a191085241e5128906a4d322f44c65267888e31ca8e9c8890cae474c3ba5265944e23f2931c17d24c303fc044525f88922e862258ba0a4bb0404044525b81760bfa92cc0471242052a68bc6f90df6345a92bc98912e94956026832c928728844a1525381ee0222928c17f0111493e1a284a4a49b0d4c1a88088a4970d0c4088328a4932274371914aa48f0f844c886aca48717fc25a85108c8b0a34120463d8c7a212c322522fa4761ae43ed86070c0a0af415c802ea427064c8a9c41d22a548061b3836523d9473e44f881b240126464c8899d13cd472644f888f1026)) (q (ReplayFast.packedGroup 6 0x38ec71c851f20ae14ac82d851b095a144432f852d20c246ec3bf940110c619ac7e086470ef61e0c029804100ce01a418293ff1ff6027c08f802f044e0afc9fd832512a203d41548927011228840bc8f7ea8031d6c31784eaa7ff147c82b852b20b6146c25685110cc619ac0c1820aa7fb499405753fb8a36147c296905720c246ec3b7878304da40729fcc08f015a062449588faa78f156c38386baa2e34b5c9e3867702a645c29fbc2a104b94fd643e814127e70e641ce93f18546096a9f7c359076a0dda9f6c15b27ae043448593eb9246052a4efc04113bd2ff63af84ee97df2ff45ae83fd18f52cee5f783f916754fa620183f716994f9e04b80c0a7cb035c2324d3b8d9a1b0c69d53e38bfe19ea9f0c6851a814f7e436886f18294f765ad840118f1440688491010e46413a9edd17b14454f660868148a7af024c06353d5806a00e401b8f8ea7a705dc1ce53d19dd639ec3b98f04a79f23c44f4879ca79b05c41e853cba7962e341fd8b4aa797101c1fc8caca79330d44388d48a78f4b5c33d53c5824200ba8dfc531237d4f0e1148240a4e70bac12d4b2d863a03d41aa4a27a4e6289c1fd840516594eb615d93ad109a0fc29e0c5ed0c314efe09493bd922a24829ddc4b9005d4ee640388c4a76f0d649b751cf88be0b048e7885507e5115622a841307da0fbc42a87d311954ed63f09390a767240448c53b185820fca9d7c5490aed4eb63fd841f11650ebe1da8359075d4eae15d841d07d54ea63fd88b2a74f1ccc2b7514f900e453a9d2c8151126143c3c353a3847e21bc3aa53a1907623129a2c3ff144510462089344a6b721dc45948d5a6b62354459539f90ee109c459539d856e0bfa9cdc2b706514e6615b87daa72f03940595395847e0dda9c9c5ef0d4d4e462638756a71f095c1ce536d88324db29aac14126a94e362a688090b5d4e2e90487daa713259c4c083c2a70f224c43153858aa24cee40a933aa70721ec3b253818f7a1a929b8c86b0fce4dc29bfc79125594df604b802ea6cf11449b3537b8682128a9bcc8930f1d4dde1ac886b26dd4dd612b8766a6e709a418748bf911609a495688bf07594dc620488aca6df1cf44458a18a6db0d7c1f651c79012471a9b5c87d028219029b4c2c707dd4d9e1609338a6cb02fc3fe82b706820bfa4cac99526c7245c0945235a46a08629b0c08701061a6232cc5ed0cb14d7e3ec82fe92e725cc421535d853a09fa46ac7c50f9a23529adc845109a232c3e983eaa6b321f40a0863ea6af18fc31e887909d14d5643e8398a6a705ec1e8535189b218ea98bc41d262d4d3e48a88eea69b095c3fb876ca69701f434c5349833a4d0a9a3c7fb086a22e29a2c2bb07d54d0e2aa86db0d71459e2109166a6830aec8d8533f858a0b1c907533d84960bea99dc50f0b914ce620791b0a66f12c42735335911e204c464530d88a24c32999c7fd017e1662998c87114314cbe2099226a65723a435351ff833a0fc23c6c7870f1a1f1440b91ff265609e2996c19d082648da995c22d0ecd4ca62568510a3f705041b091fb0c854c9e3f0868510da17b43659325898e185c2b789bb139d46be3a28663235e1e1c3c7823526470a7c13c5321933201aa98fc7f310e622c2270c7f509c21d9298eca1714714c6e4748a0ca6071fcc981527d898e49f298cc17f0d314c5e15d83f0a62b10641f8531391e22544135531186520cac15f827ca61f195c3ee89e0a61b0b041f5530b91e225ac19e522f8fc248ba93ec6c524fa28128e0d1c111594c2646e8908a60f0534982c91f11c94c0e4398764a6031f2c45852ff885a22da97ec6c10a92284a951c6c125454bee22c881b119d4be61ad83e4a5ef1d4c97ac61713a227ca979c6dd11614bc63fa887909ca1d92977c7f90db222c2515c5d914554bb64e189e2a5d71fe445952e99032480a36fc7f90dbe22c2973c6e50ff222da972c6630d2d4aae3fc86e511614a8e2a486a4a5130a8413052878bde0d2e2a686a4868f0d2c1a38088a4fb185c4e689e0a48f23c44b5833ea47f17fc359522f898e1d4a8fac7df1159479615a83e4a3a7206446451cd93821f7432b51c7855e27ba2e5c7d10b9546fe2568514879b0f344fa51a991d21a92502c549140945fe0199286a2fb228491751579136491a8a7c897237d451e44c91c6a2870a8c1e75141912a45fa691c73d23a52f8e45091428f5f1ebc8be48d5913e235251bc8a3228d28ae4009140944f101c5f14a2591464a22511c89b22ad28860238d22943f227c93e4a1d8fe24aaa18cc0510631286e1538a2a942b225c9514a13913248fa322c0370c8928460b883c8941f1ff48fa4a0b888e4732502c89923c9280629f91a887c3226c1f047538e761d4a094c03502511dd639e8774848700dc1214245806e0912120c0370481133e01c84ce899700e426544c980721322266c039099902c601980b0815b00cc05640af806602ba059c03301650536023814c8297011c0a5414f808e053a0a4c047029104b601a812c818b011406240c9808a0322063c045018d033602280cc81970114065426d809209b2137c04904dd09ae024826a826300d409844d180721342123c037048d09c60248270825f00d4097412b806a04aa4f5c89b229d13ee02584fa89fb012c27e44f9809613e2280c04b0a0113fe02584fe8eef1cf43bb493b946e) (q (ReplayFast.packedGroup 6 0x144428986470ede1dec3c187db203a1994a0e80b100164fac47f466585960b4480a875f045e096a0a7c0a51f82149c82a852120ae12b4029852b20b214bc830811f00ce01a428d89df053e0a9415582a9203a405481c902d04520e9c33285650b123c9c16894011ea216ec28885130c8e1dbc1378951124e053aa00c06300d20c24046941b04d5199625684e90cca5002052c52720aa148482b84ad0a56416429790610a36505c82e858509d202947a885bb2801029629390550a564164a0b905d0b0a18d42cf80a5011a024c79381bb1ff518d629790610a4e41542909057095a146ca0084e8814b02944858063018d029629790610a4e41542909057095a146c2959059282e41742c284e90ebe40543a5804100a6047c0348917128602943c187a1203a022411480fd0206090c79382d120590296a0b905d0a4e415428d852120ae12b429590590b0a139c31b8f7f0a5e418427487590c6a188c305804100a6019c71c8e3b237e46ec96986750b721f6c431811b046e00bc0528ffb283f042c095541d80c601a4184808d04da506e0589419a4ca252aa0bc52120ae146c29590590a4e41542569417282b16dc3388510823f146c08f905b0a4e41542909057095a14ac82c852f20c25064a0a85850e524172a0cc11f20b614ac82c852120ae149c82a851b237616dc38e905ea82f1c5482f54158f3e13a2a09c3730f295046510940f9242503648a812aa8131a749ff54018f3e144a3cac06700d209140988247928e246a08fc17f207205cc7e0811f0f2a416429290550a3e415c8df852d20c21e0c80e83a7048e20543b7851b0a1650043bf81791efe042403780770106019c0348e391c761e7c34784e90c16187c31485510fde218c2cc87db046e026c017836304ba405409582291226252413753fd8e2e417a9fdc3a7045209ba3cac795023e1a3a9dec05d00b2236c114827d20394d8e0469402999349944844795848e167c08f81731f8205e47bf810900fa018c28d8e391c76182c6649061234a14a42dd85b90b6241547a8862f095a46fc3b7918d09d21d2c3ca890b018e022c0468f27018246be3fb87db05ca1d9a3cac069135e1e528c6cf7f00ce018c2b285891e4e023409593b3015d3326123817f02e640e42ee8825105240b425284870cca415c28e90550c5218bc82e88b119721b3c67246658b6e16ec1074247823e05fc81c81731f82146c12390590cca4154294851d20c2415c28b8783203a0e9c414902d094a121c6254665823e091c82c807d0a3617a4332802d02e63f040bc8f7f021205fc81c808300ce136c66488ff122e04a41b5837304ba4052664c179023e091c82c85891e4e199426d8565005a146c994905702e63f047bf810902fe40e4041806700c602bc059808d011e0b2c7a88ffb04b607ec80a905f06e619545fec129277a052a332c51b023e4ca48d2824720b205cc7e081791efe04240bf903900ce018c03484f50aca1624793866509d61d2c3af901506e604a448c8901128a02bc00382448ccb05e408f824720b2162479385650a364ca48d281731f823dfc084817f207201f4033806300d2182c0958919105225a4480902d015e121c045808d067a3d4418280d889eb01f42f442478a36147c29290572652415208fc1791efe05fc0b9807d0a361a3408f82470bd2416428f852520ae415425684e6823f13d408f85dd20b1047e27a8551231a41540b9806f00ee146c71c8e3b0a3e14b482b90610cbe19a433184ad28021fbc431880f25761f6c0508237005e047c10544f5a31a4154346864702e63f040bc8f7f021205fc81c806700d2146c27a90590a3e14b482b9061095a46ec27587830e961d7c80e9015074e08a41b9814d048a251c49344f5a31a415434681791efe05fc0b9807d0106146c2bd84f5234a19a433184ad23764fec40586650f111d6e1b1802e8ccb08cc13c831f041d13d62c48f270b0e15ec2c290391c7238ec414881f205a1f6c252848709ea330232ec891119513d681c848709ea22443328bfd20bd13d681c848720ba15947e0851b1c7238ec9418bfd20be198c82b84f50eb622c432e84eb0f3e33243668ce08cbb197443181090a3600ac26d87ab046e019c0318069235e0c14160833d06d2259c1b593628eb7018c034851b0eb650043d5802d0f1e09e4182831f067a3d444b2808d27f946360bf90390a521474292906120ae4164334866320be1774414922b205a12942438cc117fb1bd467342478c8e3f042cf851b281a502482c8247202a2ff48c654098a36147c292940920ad503628d9061234a14a4a04c50909ce4152123d03906e6191c7e0859f105240b42438247231b415428e90570b76198c7a8905f28121c5c82e42478a3613bc273874b004e091c16582d101823c9a123c06300d2091c8c6833ea817018c03482d308f20ce2a04c06700c62884492890d27ae031c7fd808d03763c9aa03c58b0b1e41642929054a80b02340319403818e4ff448453ff821a06240a58923125d4fee28d8e391c7617a43f787db103e202c28991a48baf146c2cf8e391c76147c2eb852b0a5a415c82d906100a646ec25685110efe191c32f866b0cc63f0482f85a51ea2500443193fb041601040338063013e047c06c802f00fa03d40788361046240b4793901505a202c447f892314423dfc3188142a7f7) (ReplayFast.packedGroup 6 0x21f43d5905520ba4adc130825d073e1dbc292856d01120b2c113901d20b203dca0e405d801e4054152860b00b23dfc052905b023e019c03180690a3638e471d805d20ae147482a861f0ebe0e4c431823104ba096c1b5838306fe0b2c09890492072246423c8969067d0e4e3d588930d2d01760079015054a00fc19780a520b6047c28d919300ba1dfc33487ab0a2e1fac959405d801e4054152811f007e464c3058059014a416c28d8e391c760e4c1b584a920aa149482c80f71ea20174267886309860c1418482792039133e32f869689870dac02c8f7f001e4054033838306fe412481c940b0262245c4b344a980a60a943058f7f007e029482d806700c638e471d861f0ebe12b443181310462246412d802f12020b2c04580ac8727003c80a82a5014a416c71c8e3b0726415430f875f10c61036118825c8727003c80a82a5023e00fc8c9860b00b23dfc292905901ee3d4402e825905960234052905b023e019c031851b015a23fc48b812b02123f04335869680bb02340079015014a416c03180690a3638e471d802d044e08b4118901d10c60c2430e865f20ba14542b6876f015e50641364059801e405401f80a520b6047c031851b1c7238ec02e8ffb011e0e4c318862d0c4218cc82a905d0a521474292856d20c2415c82c80af054a014c47f8089134601643bf84c310c608c41c3825922a60da21c9c00f202a029482d811f0a3638e471d840d20aa14a428e906120ae12a4261814307260e1c431865f0d21130e1528029022a0e4c25ec75d04b910360079015014a416c08f851b1c7238ec20690490722050c01584eb0ebe1d8c8d28115095319a4348440d80ba003c80a80a9023e146c1fa840d20720e340a181d9005613ac273875f0b0a41842969058881b01747fd808f00c60b4c056890312d601a423c833e829f0a6413c405d801e4054197811f00c601a4089805d028606d40db838d2092417481c849d05a611e40a79055081a259419f440d86d6018c28d9265132602cc20685650da213bc12b8b54829f047c089805d036a4124007901502860e3481c847905a6018c03488fd233501760079015007e029482d811f00c6146c318862d20aa4174294851d0a4a15b4830905720b20a948c980f71ea2023405788ff1206268c4b58141036a412402c8783203a0c24a0591432071016630593bd0e96133c25485e30a25003e3d090550a3a415ca1182d1001e053c7bf84c3053e407411482ab2072029482d811f00c6017402c8069284218b482e856d016623fc4a1864504860dbc25e9049026e06d47fd808f11be0434a0b54218f4241540a78f7f05a2018c8cd87a120aa508c168800f029e3dfc261829f203a08a408f805d00b201a447f88fb12861914121836b097a050c083811311b6023c7fd519b815a02cc047856d1ff606dc82e47a1a8460b44007814f1efe130c14f901d04520aac81c823b01520cbc052905b023e019c03180690a3618c4a10802b02860dac1208941128625fc4b288ff015a02cc04785651ff613bc0da87590f42412424e830308f2502c8cd826916b1508603180690a36509a261c03d014a416c08f851b2326022482b80510a3a407482a82290c62130a0a7c14f0cc95006033806300d209044a3891b120618d609480050159130e03180690a3601340108f5109d602343a59400829f508c00782d1023e182ca14814f0986415c28e905513be013c0268fc11ea204240468634829f019c03180070016053a261c00f2846047c02982d12852277c82a806709862464a10541da83a3d42261c06300d224044a280b30986090aa14c06700d20a7c155901d207208a41b98131048e0902a11c2d1014a416c033806300d2146c83091a50a52415425686650c1618c47bf942311fe02b40598005000e159409584e912321d2c4a28242a847029482d852920aa18c47bf860b023e019c48b812b020e0424a0bcfc127d719ac0aa400f85a2029482d811f0a36003c83091a50a5a14a482c90550d3203dc7a8808d095a029482d851b0c6218d4a0b8f7f02121d2c7e084e90cd6177c994400fa8464154292905901ee3d4404682d100c64fac03f942320aa149482c80f71ea2003c005851d20ae0b44034851b04861d2c26193bd0ede1e0ca0e901ca77b01fc3d5400f811a147482b82d100c601a405688ff120623ec4a1896b2852090c113800f045240743c193bca853147482b806300ba016403484bd11b6089c114901d0f0609ec182833aa8470b4403180690a36508c0028007011a3d4407b90590a3e415c2569425284f13ac273874b0aca090c4a188ff01655096052905b00ce018c30586310c523dfc82e812b0ad6246448080b2a84701fc16880a520b6047c03380630cca182c3188f7f015a23fc48b942182620dac1b983cf2071506e24383c2a82f018c03486350016500612193eb928623fc0564665814a416c08f851b0d3118d6052905b00ce018c30586311efe053e05693b302550296033806300d2146c297852b0a42149c830905920ae415425680a51f82053c07b80fd02063d44793902d011a199427486350e961d7c2cf85b7202a417c168864f018e242c49189430296002c12146658a5641640a780fd1e4e03dc7a8808d020640b403f80a51f82149c82a852120ae12b4297906100ce018c28d8e391c7615942bd85870bbe)))) (q (q (ReplayFast.packedGroup 6 0xcee184833aa9071cdc39c8ef2a9031614a3fc53909d151f61a482ab105951ee1d38df4a8c700f4a3154799cd237c41b98eaaa8ef39543a88e9ea8eb391c75384851d2551ce07e85e8a8e30a8c12e4f2782c20a2c793546f90de1d441bb546d9c6638b41b98dd4a8d751ac71984871c6151ae244848b1d0551a67778f030ca2383aa33c1f90ba551961a1882ca8c7044c04c91eaa8c3212445843df93ce27741ef545f886a517643988b8a2a721ec8a94c978de6325aa2dc7c50f9a0ca21b4c23506d151663fb8764a7d705cc9f5545782e619ac29a8694a8ab12b427554538ab6173aa28c29d04f946f60b691bca89f08b412c46df90ea1b7aa26c365058a0faa991c78f26461e1aa25c76d054a1d92a24c7f509b61db2a23c7fd060106a60d49368a88b03ec0818596a8871fbc2f284d30b2d48de0ce86db246d510641388230fb50846027804d042150fe0d391ef034e50f41f951ef90c247baa1ec7d9058a0b1c5f1543b898e506299dc5510bba4ceaa1cc2a304c150de014825ca86b19042c7863ea8671fb49adc41b26b550c611f8972906b4934419c8350f8a20caa17c891119947be35d856123dd50b628788930ced50ae2a385aa8cff19fc0d387d907e51d6e15c82bd0eb5456e43c915aa853039c19c80ad24ca2592a13c56f0baa20aaa12c79f101620aaa11c80d240524f64f7893c92e74fbc1ac8972a84349e44f1541da82e15daa0cc7530ade505e4de89f2a8270a94130540b8a7a13baa03c9c30b55501615883dca80715542af84e8a7fb136425c53e78bee1a5a9dec63707294dd61b181350731492e18182ff04960af401751af8bf21b5c9ac51a583264c5a8cdc4e50c8546362ff9342a2a71fdc9ba5143a55a09a44fe897b07612dce8a18b730d862dda8a1c6bf0d9a2e0a82bc3730481046e0aa811d0236218a488c4f90b3b26d44884595857e09dc40b83248b2316743e585948b0716442c187daa0ab0d9416283f0a09304a41de89851235163628e84ab02561634264502d8ee609b280ac171053a0f3a7fdc91f02913d4601980e911c91d663ac858709d13c9e0728033008e042471dd40d11dd310e0bd80f313bd2806412881f0fb5264e1c6814292cf150c3d589050ed90e4e29e87ef072524163f587aa91bf21ec3b645d1936a24a22e5c5cb0ba11e8640988d0867723c44b5833a8f2b111421e844118850e0e1c1893e8eff13244cc89048edf020c34b4763810e02141e8466580fa1a5a32fc149001609aa322c5f90dae065435a46338a6e145a317c84510a618fa30fc81b08c6233a30ecb750d0a2df22ebc6e10c7d16364cc891c899f05f434b42e782164fe208fc52311e502963e587d905f5017643b88b880b315fc2c687da801f146c03180a520b6003c8168059020603d407d90591ea23c9c28f8525011a415c82a85d7095a0174273862920ba15aca01405d8aca003c816805902064164292905501f63c9c07a8f51011a175ca024059801e40b402c90550a521494830882920b10166007902d023e010402c90590a3e14b482b90610552464a02cc00f205a20a402e905d0082003c81680a520b6047c28d91a500a612b4044829b05420a9c80e903905ce15ec2c3805909d61a443b386630cd6197c43986b31f820e9c62d8c6f0d8e319202cd1a505ce1594007902d0a36010408f805301120a8480a829b203a08a4153903900b23c9c83080a520b6019c03180690c1618c47bf83730f2a04c43c9891312322524480826d015e0c14045808d1ea216ec06c42e7801e40b428d8041023e014c04482a1202a0a6c80e8229054e40e425680a520b6139c274860b0c621d2ca098f7e80bb029482d811f0a360b9a007c0a520b6047c28d805d20ae147482a800f05cf18a434c400f80ba415c28f9059001e3c9c28e90550b1203f402c832f014a416c08f851b1c7238ec82e84cf140217a440f88250b7e1f6c7a8809b01820b9c9259049094622dc4558481155a2ecc4ef8309053e4072267d3fd20b912a645e893c80bb017433243938eb213a21c1c94904d90176052905b00ba416429290550c521cb482e427581e24f9a02ec00f1e4e0174a03905d014a416c13a866327f909d608f80a520b6146c34b405d801e3c9c07e851b0bd2003c7938059023e00ec07e9193053e4074305859f0b6e16ec7a8830900ba3dfc0d9820c80bb01641559039054a405407e806700c60dcca1481310596244c06089070116032202cc0a520b6019c031851b1c7238ec83091a50a5a14a482c905501fa162425684e909ce21e430586311efe17a42cf85b90b6216ec8d78f51018202647fd810b27ae04ac48b890a801f199402c800f202a00fc197811f0a360174014801d020e09d4152808907063d4407b90590a4a41543af94250596096a1c1c01d0a3600fc08f82a50112041c015860b0152030c082838320ae147482a875f231a13a21c1c60b072509d602e81070c1601647bf800f202a00fc052905b023e019c031851b20c24694296852920b241540958913120e09d47a8808d07064ca42cf80c684eb008c00e80f70b76036404493292376205c13a86690f110176305805900ba12a2261c109025512a68d283939efe029482d811f0a361a5c1c1c0a520b6019c323866b1f82089e084941080bb003c80a803f014a416c08f851b054a017443c862f0c56) (q (ReplayFast.packedGroup 6 0x4ca2969c53325a546ee29891baabeb0ac422483dcabe7223c99155af86c656ba0cbd1ed2402065c1f8545f8dca517a9cec343273957c621a88b6abdf087410d808889c31e9c27055ed90f6095c5079449057a0ae401783632bd704d41ce55e9886a460aaf3c5550db61adaaf2d5550f0d578e37d86a8abc31b9498f55df93220f8aaeed1751189576e2168692a4a30a9c92855d989d2009c06055d785420962336c66d02a925d650b89750759575629f869486f30fdc1bc55658a6616dc28b46398a7a5592313c6270c72218aae9c64b0b4213e2ae8c08701020bac93980250181573e023815f11e54e0e12c938304b5573614587512b9708a412152df81ea036405092deab931c3433c55c78f06144aae2c81d0b99570e3af825cab831f4c3ec85d2ab7f0dcc09855bd89160862addc48b067d56e63e287d305f556de02080fd0b12022401084e8ab6b03dc06c557f81fa55fa8c0c2a9230156ce2c286292aa956c643c95828ef71dec2dc8512ab5f0d8401755ad8b0e1d8427455ab820617a20a7c22d029d56a625694f6ab4f16fcad2c0f70bd1568e40785510fde1f6a1bcc35b2a0e386c1bc55a18fca1524364856ea4bb05bc92e525786ba0ec492b83dcab3f2244941559d9036118c465559b8dca0172accd3172342565e0cc819723d556562a3856eab271d1c3a2885d10a219dcac8c5330a251996216921a86570204332432386561f4c191545d8fe65172ac7d2790ead56363a3874309d5562e3f782a91052277c2c95589857a029aac3cf6f2266168c89655858d720794359507d847e41f291fc703247d503e084940e8987056426155838fd61d9aac0c7511a6555fe2c480c0aafb0234abe515b8fea456aabec0dd015d55ee09b869885cb0b943ed554b8b42552aabcc22904d555de3238696aaeb007400a81790a7e0222ab9c535011155c60499516aadf26d4035556d8c161a62181c17d0d310be617c87cd06051306046806324ca245405784c1025555ae323868eaad30534ab3c5d109f9543e0be950e8efb1df4408827aaacb1d7c3d555638a861a62ab0c17f079d542e27e950b0999557e3c1827caabb14f4275555b8a6e1452a2cc5430d2d503612c945904b9276e0bf85430d291a26344940d13b555660949557a36e0862aaac4ad0a62139aaa9c17d238555462c485e8aa9f03a42b480aeaa9b023c057550991221c2ca84554b8a3e13e2aa4c2ab0111551e36b95458bf21ae2a6dc985124d503e0ac940f29b5550e41687cb0ba555060be952eaa7f023406e80c6aa7b05cc34b553b82fe0f42a9cc5350a2154de1529192aa6b04440aa55338bf21ad2a98c819119d54be29f8696823f012c08f4635a4ca18d2006c00d000a15b43bf80aeaa5b15b4057552b808e48d2a94c53f020217a2a93ca1713ea1de2331c53f0b6e198c288552586fe09721c7c2ab0f550e060a18381071e218a500c0fd0b12547c01384af01820b94500552382c2507a04ec09b013a1f6aa90c53f02e6199c348551f8ebe13a2a8ec5a5018d546e18680c4a89f0a64a275519926e0862a8bc5a3018d545603f80870182009c2734e3b806a38eaa89c03502ca14ac71d551189561dcc27d40b1811a15a4058550f807603e404445c18b6a17043ed550d8a3a12ac27c84c92a1726844d6550990322342a83c3f7087a288aa82c46304f14ba638592e899eb12c42764cf1aa0a33d436686cf19e154163618cf4a8cf2064a3388ce8b8f1c1c35945c38b86171c3ed55038ca2052a2bfc0fd0afe0274060550182160dcc09454d9851253623aec75d073d53fe4a8826ea9fb009c06c54fb850a08a4122422782b2089aa7cc5e9062f1fbc2cd40a181420c5c06c518182064602a7bc5390b0a18dc27354f581260312a79c7fb109253c621a88b2a9df37643b98de6a9db194470854eba9d63a1c2428e9aa9d711ec23f8e82a9d3027c8f553ed81be4fb2a70c7d729c1539e027811929cb06448f554c1a982395474d83751bb9538e06f8dc6a9c30c04a6582fea9bf37540b28e44a9bb0564a6dc109029153661d083bca97f14fc34c54bba9763b9c2928efaa51752fc9458e68a9af0dd49e154d582d205846f554d3923204aaa68c03f00760c02a67c0e5299b023c05654cb8e861d249fb54c982f218b434c54c781de03846e354c583de0cb2a61c37518255306a608de106de375aa60c37106e639629e9c3cb27a60f42a5fc29105163942a5ec039006e3972a5dc52d0a523b7aa5cc59f28e552de07280ed1b4918d648a8634a96b0e34a3854b3812e036274bd4b31d2e0a1c74054b3852a0a2c73554858a6a5212a58d4af1c8a392c38d8e40a95f52bc779871f1ded52be39a87231e0552b66f386511ba152ae4f7898d07c52fe6042808707a52fd634e8e0c97e72fd45fc84c717e552a648380c4a8e31d0c3a494709c3745dc4b64dd39c3638541b98dd2a94f16ec28954a58ea238f2a51c15b0295528602580471c0d527e39b8e4ea93b214442e87450e8e19f433d85b70a25526e30a8c12a933150c3d5549781a2173aa4ad4950e6a1cbc77f54959dea1cac7795489a9065222a49c7430e920a9412e52f78fc2131c97b54919c7a184c722548f9baa1cdc6f551a78e861d1c27586df234d523639c8edea9171d0c3a3862909d5522672087331c89521e4f488f0a90b1d143a386630a29) (ReplayFast.packedGroup 6 0x5b762ff87010d755b6e0ce86dd07e21f6435c56d9807e00f41ce56d7a2ee5012af2c50f1126205499152e390165792504c73d100609a450450e3937649e439d87e121c64b8ab6ac79f274957963cf95e50ec95b4e06b8322a83b1f8426387ed113a20441a19399056e151405282ff047602a4a0e9390a84f1f842638549101a1fb491586e9140a278c93c89bb284e48baa05d40b09de14e441554278f22509ab68c8e9140946963fc86e5117221348d256cf84d21de2b66c6fb250d5b2e40785dd105d5b2606b92baa33322844089198ad8f0cbc95a5175a2ea0d2ab62c5e723395b0e107820b013e0362912c811244957ee40895faad8302fc0ec56bf85360d529b6c19d26d95af638291d2919b1c3c466555f8ff2557a895c4f722555aee42488b2a28b06748a256b98e02480ab20c70908c2069cb2056b7885e5ac2b38c5550db64d0c91d86050c0e59c43ed564f8fde1774b2756b58bba5ace2a88596ad630d0c15b921ead5f17742a89332a77f04240ac93bead5b4c140a5569d8d7e5a72b55c8130f0d4e663fd94f327315aa629d84eea2f345e4aca525991ba056492c527d9122206c93e56a790e61fcc3b6527d8e1e49f2b28c041007e1db2b15d62b2ca15a960c983ecad471184b4956a1912219dab4fc46124255a763769286ad37206c93ec46311a1412e2f7927c9e4b3c94826856920955a660bb8142ad2f1cf4400854d13dd5a5613a81d2ad27064c9b65691aaaa1d92680c6d10d8e3402b47d1f12d1b1f54431567b86ba21a4b3d51f186c247c241fc5ed12b91efe3df883f07b95a2e2ad86b6acf717b4b3d464d8c9a2862b13c6c72c4d4c561af9314ad13212c35c5687834e0fbab42c2c12d0711741f7568184764fbab3fc54713dd59f640489eeacf722348a0567980a2014c3c7494f8fb20bf2135c26b129e2492b2cc5ef2cb159de3fb8768aceb1fd43b253bfa77e0522b39c0350072186ab0ec8890e7a153437b84f72c3a23e24aec73d12b959c616182bf005d59be2ad9222acdb02a40e9566b91360d7494d888d22f559a643d84e0accf505c9d756658c2e274450656638e7a20044f75661900247e29d7c6c5275d597e01684db289559763e083e2acb720742ad87daabbf577c7cf50c987ee43224aec88914311dde187895d0eed238e4a388e284730d8411c563b9026223c3c450e3855a27ba7cfc6c52c753e668718f991f3d59662a686aaac931b142a4964884730ae411c56578f961f6418056558962454ab29c03f00760be2b28c8df2ca21d9a8a9d34d22a6594629e84e6ac9f15442cc538f90f64e3ab26c89324fd592e07d80c0ac934744b1d56478fd227ba2b1c2a706a912be2578562a1c73e7c308861521c53e667cc860f1f394d0620b9340ac8b01fc03e83d0ac8730cc1da8c6ea87b50f48f783f0ac830fcc3e987d911a258fe42986baa763117c9d849758e7a222c1348974ac7717bcb1d563da4f226ec971563b8a921aaab1cd0d10c26432ab1bc93b13d958d63e287d10b2558ce25784ecac630a9c1e8562f8a7613aab16c1dd01f64522b15c24f005d5886a25962109cd58a625784e68ed71d9c3b58531095a1fd4273512d986a0ed463850f582f2050a83ec40320f943a63e886baa1cb13dc8964fe3a1ea3f8c32a90e89f3f43cc7cf861321c9589e2f786aa896f12dc304562581ee0832b11d44f0f021d9ab10d44b010e14f412c8766ac3f22642f78a16aa4f223439e84f72a4e28341d4961d93b2196ab0dc0d70419512e3b6944b04b1586645e8778a44720749115617858211741f95615869a584e3f88830ac230ad41ae82692c1f0eb4187895f12f14cf615c933c81a303442e5560d90220d0c3f8882d05f61e4411d8754ac17221c62d47558fbe219c3aa51f190c20d8c8f886baac13155405f87fd0b35581e9e98396abe700b425a95f28473092c11c560586be4c5ab01c8671a8d58063f69283108a22caa55c89b295557fe2018333055e4b32864c3b508764322afec811056e0d0c3f88325073e0beaafdc2b70fe21f6aa23c5370a214fde3fe944727ee0bfaafcc1950d7550161ad83fd2809549e39e9526aa57056ca9551718e1a45c2500c53f140113060b084c08d130594344438182ee0e02824c16320914b6e02992daa28f15248a355ed885e57b2a33c71128cd325e3778c9692cf0aac4b351439116450aafbc5390bd149f6436927cabeb0d74afa55f3902657caaf8c7ed2be1574e29095d2ab7f058cadf55b78a7256da92ec04f24b954060b19500aae3038cab8551781c6545aa8ec0e32a39544629495108efb0a7c3be550382be540a058c0e30161535e14294d6a8fb1fc4a3e55c782c204aa9b1c0dd26c5310e1558c42a05b0a2c8165057851e415a115c741045523de3a088f6a8bf1fd4a2f466d82e619b231cc2a50c71570e29b95c6ab5b0a94ae147598a821d623bdc5370ef5566e29c95acaabf10ccacd44bd854a12f2a92c2a32a49547e1559560a9c314f4a8f54a9853e557a2e3c55b0b8d4f0e14293c2a887154ca2154258f8e53824c9c177132550563f59424a75b14cca0a441f883e4eb2939c2a124e54d962149364944305645104a1f9122287a18cc29b0631282e44d8a0a92c7038419e94a912c5028607a80a0a8ab14c4a2a54b381e252caa45c53b29151e8644787a0a69b21ec9a653298a62))) (q (ReplayFast.packedGroup 6 0x1b842c957e7865e20c2bf2c35910e2285aa84c45b2a11141628285caafc71c3c9014315853608cc18a82788cbf248c4a6865eafc3023406257df8a76010402680f524a15f7639b911a825b0594085812cafb7108490d5431880650c2becc5510bba164a977d16110964bba1e6c3cd25594c6e1348ce2a28b226497e85f1263528de51b86dd22895f5e4708931030d5a0e16081932d0548063f7961710be48049125743a6e2102411f974314595f562f886f70695171e2fc85c68eb734fca674257885e05049a68257271e13743ad57d3821238eabe8c54913dd478e8f1944f0f115f3e5af823f17fd5f36371945caf970ffc1fd8bfea8fb0d24a3e4383850a0e0a269c55309a548964519224a34b10d48d2539190da4e42b2fc7f52cbd596e450965a8dfb221437e53b590da4ed2b52c4532d495ad63f796b4a73322749cc522f90da48bab37c7072cdd580e4369602a7471f8c9d14c43809a310abcfc7ed273d54961189524946f1b74210819d07e22134bcf8a36a3f721348fd57ad878a5eb23fbc21f13c9095e3fb842f02824d3412b8301271e137405a95aeaf93087c24e45758a921b042ba49f18fc64e8c11f89f0af8f1fbc416514b8dc610d43fd914aaf8b1e7c97856c3ad8603d410757c38fc25e92593c2b1164d5cbe1ae972f253d5f06253834d22911b46368967aa6f710a49bd57bf82aa008c06c57bd88b65eee3849214af731c2491549e588ae27929c0c53f0bd11eb62f786c7270222b43d687b1143227848a656ab911e5aaab04c34d2c115ede4259342af6b1fe49cf558b8fde20acac58830af67151427887112f6317742e457af84060602bd6c2a507295eae21692e6af530ff45c8476b829e1daabd3c45b239159463f99650ac13487c3e9960884a3109412857a5898e5652bd1c79f0ed15e8647683dca69702049a551798a8e45e2acac5d92b295e7e3e588b8af3b1b2c687579b888e2e5abccc0bf05f12336448845b11995e5e90e969ca53f0d7494f4bfd82122ff2bcac2b507b95d964499764af271b740c6579187ee0ddabc7c2b904f15e3625684e8af170d0c4175789922e130aa62c1f1298951963f8881128c95e1e40785ccaf0b2d9c3658b76af07039491a5781900a591a9c3c703270d50ae2ec942a8f47087c3d14b638d861b3c5b1538b901e4e2abbfc6d72a65238e01b88e329f55df60248047076159fe3f2967eaef71cec3f0889b100e0ad44f7577990ee1a4abbbd74313155dd6386942ca77b095c9de934caee714ec3215175aec21bec8ba569190165a42bb8c5dd2e115dbe25d8642a737035c22b8341103a4e6abb6c6d703194d3e22b8324825b4d3c096576b8dde4a8a1c1c22907060912bb4c5d51061570622b95c0aecf1fb44b057658a1e1a02b0cc80f2c315d8e3f6927aaec3201437d88c4a6031ad435b884b26011bf640286fd11892f064038bc0aebf0adc193575d8f961f44416575b80fe01f41e742ed85ba0bb43ed4bc1900a2f02bacc4a723721282babc80b0f155d561a684a6aea74ca43c544a98e7a12a495647a382a204ec1e381808a0f1e8c449880b0a0e1e1aba8c8052e29599639d84c72cc95d3e05b819103b15cd605b85570b31136e3fa91ed09b600ba9c3c5ff1142224c9c397350ced136e26d8592ae9b0aec1aa562b90f658aaba5c85311915d26388888f23a55d1e15a9244a70f1d149c34251869a487c3e98250ad7b1c14b1fc55b2c7e5af2b9ec7f1105958263f78429069a0944b04882ca48b0f7492288acadef202cb7b42518fe20d3441696150a8210a405f85e72e7a287412884a6ac130d3436d80bf243e582450e9745857256b2ba1c96f06ed5b0636d96c0ae83054434c573f854e46b2910c34d2441134e2f284d30b255cf61e383c5249a02242f38830ae77142425c5623908a588ab48c7eb0f3e5a42b9cc6990cf95cde21688b2ae6b0d848f8850d03414e1e2ff9386ae67211494157318dba5caaa3ec2a32b7251f2b97c269131625dc1d6572d8f2249eab48d6910f155cae21696feae5347ccb6655c18e1a035cae05727908a1a4a971c7ed10e64b8a9c0ca2d1452286490e9380aa4f2004a9356198bba48c24ebd61913ad570640e850f2b820d14194572582a2558ab91ca0b24d24ab2b90c323053e4c42b8fc1952dbd5c760b88154adef1facb7b571b8a8217a2b8cc2c12e2d235621088d4ae2f10840c983eeae2b226c15896478a8e591ab89c3f52be947be14f827e8cff069c38191ef0cfd4d6e40c91b18e22233a20dc41b23621f349ad5711869a4ad2b87d29525995c36a2a8592ae170d6c158823f07c6386c1bd5709868a48b245ac42111690176219805cae0f1b7498f57059432278435257038fc24e44917823b0f2256e441657018fda5be2b7fc7ed116d5bf6061832cadf745dc4f656f990ee10cc45956f78f3e20b2b7ac8090a8e47e2b38c81111421fbcb38567d8a9a59f2b79c429069a128ab0dc7072c355bc61a283228ecb1fac3b256ef8fe20bf20cdc19b0ac21aeab76c7f105fd598639e9660ad4b104cb5256eba2f65012b74c6dd2be106360ca818cac1b0adcb06443190ee1fec21888b2adcf21cc3b356e58e02508ab71c7090c3d5b7e2ad96deadc31fb445856df8e0e1ada0c6c703031958aeb28962aadb714e42e45373855e0ccc9b948b58dba22d4425884d2db5) (q (ReplayFast.packedGroup 6 0x105c188884d10f7101c200887b19cd27ae4f58417059a5edc686531d8d0a4f024f5c753097628a490e8417059a3434188887d263a27ac6b8531d83061fbc6a4969d2c4e34b42a285dd2d6a479e0dd859293d7060c5149177082e0c440d38caf08020ac44f58c70962b0ac44f54753962a105c432887d1a920c443668a2d139a45e46af8a2f24f25ff43ef87530f2228a48bb921d059a34343f788950e76586493d8d2d17ae5a748e38d710a8a47a40d38c710306282c6574b15882e2c5418850c18aaa1b6c91f42cd8622105c1668b1591b2339a166c87d082e3524bfe83110d9a1f7c432884d059a22b4200887bad4a32ba166c42510fa105c6a497fd098e159418886cd0fbe21ec4328a2f145a49e44dd89cd276a48bcbd29179059a1e446968d5f162a2f5c9b38345195e20cc20085d50bc215e427782d121812c5620b887d1a925ff493c922f0f220c443ef86cd13765e9469693a51b06225439d884b100627bc2a48a15afde35c24ebc84d2d491bee5cf8449174d1ab63f8834d08465c0a166c7c10599105e20b88452f721ab4422980319a91ab620b86ad10fa0c44bfe87df112a1cec42286fb30065a744f192832b3a11845d88c7910ef0ad4b3e46fbb006332a356c6ad108a474a356c311108a600c32cc8d9198115ce8258c80882f236418843d991b2332a188c877062236141ec96a319590f6643b88450622361463783d92f7235ba1ecc35d113621dc1888d8510fa351cbfe873b10ca105c6ae870f07b1105e2f7888d14322784b0f89d30bde203435f86eb0d0a4514b4e8a130cae342cbd98d2a87b3211443b831124563612188c87707b22f54188844d18dd0c4643b931d1ade1bbc43b931d1ade5ff443e8d47082e0f645ea88070d5a32b42b988491a56203c37d873b112e275c58a884d0cb20c444af93408cb321dc3568cad2ffa21f46a3841707b22f54403931d1ade15cc6958849108e2c54ad182c5058e15442f78b13162e2194426884b0e1a357434286bf110a231450a8a3b030627343ee91790c32196432b84bb02460514278812127750c465c692bb01865a941888ce493af58148f3818313ad1bee3f087e31a16479c5c645738bde225c39d86fb0a9a4d244f787e3171a58140c1857318dd4d2637d9341947a438a98ecb1510ee1ab4656884b2691488e25d91798bda45e290fc195268547fe377879aa2f717bc26386c50c351be63f895b910611ab643b8c6f10ee0f645ea880710fa351cbfe88651096221c8bd8d2b0df2357435688c523fe17bcbf78d6ea3ff0d74443887707b22f5444b97fd0e7621944258a191316282c0c193c723fd1be61ae888710ee0f645ea8807112e21f46a397fd0e76219442585ed1432262c51d8a0b118a060c37c93c71add45ee1ae8887112e21dc43e8d472ffa1cec432917b1aba17b498e86fca2f7221c43b83d917aa201c43e8d472ffa219435686f511891ab61ae88870e7628f451c89892c3e282c6b7818323d215142aa977b1a150f6643b83d91a56201437a86ad22f6438ec0488c48d5b21dc3568cad1472262487188770d5a2c54bfe887d1a8e105c65683d9244635bc5898b17243d488e695854d100a225c39d969d13c627bc3f188d7171a4d9467243d9962a21dc3568cad10fa351cbfe873b10ca17749a08d6f0bde154406b92232b8a1ba438686bf09e2357444286850cae274c3ee91f32c3e28ec9c98a1307b21ee44625341962a1774b37521face2060c1f2835d18dd45e63428616962b2c54bfe88771a161f8443e8d47098e105c39d884b22f247fe3778d6e962b21dc68597fd0fc221f46a384c7082e2c54588873b10ca212c3cd91791add466644b88050a8e27bc4c68a3d27420f728bccd0b112e351c36597ef1a5620142ec9178a2f721dc3568cad21c7112463749d7ac92342a3cdc5490d8a17bc3f084c7112e1cecbfd8a052096278c4f09279137627bc4e6922f0aee15bc3ff861b052214b407481650f35105e43b8417171a0ac41578cad17aa1ab620c96828ae71ab444395dc882f10bc43b841717aa0d0c3f8887d1a8e15cc6b787b3055a5ff417d82ff047602a44eb921f1a15275e26396672769105e43b85731ade21f46a386bf10ee31bc44382b5195a58140c193410872105c3f8887d1a8e15cc6b785ef0f821eec15688972ffa212442386ab22ea278c8718d2b2b46342a2b9c8770ae632b420c88770ae632b442682ad23fd15ce3e087b3055a21dc43e8d472ffa212442382b505622f545c688110fe24664afd83431a16131c4eb80a505fe08ec054939113e626f4bb4857293af21dc158842f1719196e4eb865a91cf225c1ae917b11cd602e3428d5cb013221c6375807821655660b09558b00b142c99157fd90f65ff4c0288d31af9474e38891d2b00b5ff443d88453006236466d57758e0a156c35d5725a74a5dd4b929764b007116c941440f881e0fb2954d2a9122560063f79224afff199c34757fd90f621dc6bd4a158df2577450a42cd859a15daa43c5d90a8e4c9a9d3ca0513c626ec2a484c70fc24e9c825479ba90e1e6abfdca0528424ed2bfcc5350a295fde2ad87050d655fd6214834d243d5bb61a696ecafe718ec0e18640a4b71fc492d44df89be18f2bf8c5890c7955262a09548a5ff1b7497f57ef832a4f1abf6c1950da55fae43c8766afd31fac2a884e50bba) (ReplayFast.packedGroup 6 0x3b82c22d8451d7d62b66c887371b4d527ea4f8f04a9df53bc6f858a9b1523ba2c53d8a71c7d62ae29185211e0952063a18747290162a677d87731cf1629e71787731c9d6296294852f1dc151463a2874928a1628e76e87511cbd62863a88e630c26375ac4fd5972c2d62763e383cb2df2604a587ca8b161e09a45325491a9223752c4dd4a51c9d626609a80d323d561e66278bb4b0cb1f5c42f87c707e206ccc3c583bb0763a42bcdc7d710be619298dd79b17e12a5e21d8a96989f4c6c627587fb0fe38c2531cc7d088e313a0d1c7d710be1d243a38a63174629945da843b1756068c1f958979cc61cdc71658958e8a1d0c155981b0f5602141e885430f9e1f1c418849b29115bee9d196fb2809624e2a1988cb1231f3c3e3882d106251acc47c2ab303562361549776b1171f1c3e7882ab1131d0c3a498268ad736842b58edeb10f38c41678e36b10b1f3c3e38495105935fe8da8d7f186d46d68da840908022fc2c41c03b0fae217ca3183f1310202d409a91eaab331f3c3ea885f0f8e2fc453b9599167962061fd8407169d61fe39b8e90b0fb298c5329596b0f7364471882d11c5961e6180987794a62944acb438984b60e2417f58759c2a38641688d8eb0e721743eb885f0f8e1d243a382fd039602d40dc93c4b0e302d4180586f97fe2abc3e787d510be1f1cbe5840918fa56645af586d8a865ddac35c29b23f961a603c807506a9619e42f8849086e07041cd5865ab2e0fc2c31c08100fe5ddac30ce591d0e0b446ce585f9d2639941688da8b0bb3a0c72a82d11b31616e14782931ca509ee3a2874904f5616625d864084f70d441a2827ab0af073c31d4de39cb63a741b98de2b0ab108c25358538b1213a2c28ceed0e5e3ba2c27c7450e8e19ac28a584d9ca21d4473a584b8d9a1b3c67b5849ab2e0fcac23c6313055611639b8e36a94b52947165843837e06ac85d584191124512c1fc85f27421f5c3a187c70e922124212839726ea5c0c8f580b505fd5aee3e396ba9aff35fc11f8b90a4ef217c4249276a6b71f543e3935ab05b1d243a3982cb07b0d6c1ff8376b077376c3098e8ab0731f1c42481c5038e22e2c1bc07b00e6214442e885f10ae21240e181b125b160d611f8b5eb067071c2c95831853e47f2c17c85110ba217c42b884903d2078c96c582d834248eac15c53b2b1960a60da8137039642eaa75d4eb1c6e38cc23c8e3085d31d0c3a482e9304f0a8412d561d8be25872bd0c2b106b6121423797a1259960961ad886f056208fc966897106ed608e73287511dc560863ea885d0e861f1c3a388490a7214ec2cc863f09d91d6e71e8da11c4603940b0875ab03f0014ae3581da6ea02d48f554e9823253a2c0dc5412eed44c6c0d87390e6e44c2c0dd0710e6641aac0cc0e5302f058410c5813b026605646b88d91b09604e67288d319cd32ce2a4854d1965158e07f8562a4a714fc9294f71a26e3dc42d1912eb02322442ff9640af6f156cbdb5233901e014c02685512465603e409888f2cf127ee40787cb0b6620aa4ecc5350a7e172232bc5f113ea27ec8f989d92faa1ca432b5537807e54dab20c04f00a61a02984d309018d514e28a853328a5416638d9058a1d3069cb20885510c243a2c06c70d041560261d3826eaae7014cab951d990120d7421d888d04d247544fa89fd131223ac4bd929f23b2475abfec0f3081f5d6c24e435f86be103a91bc413246d5f0e36597c2accb21b43659664adfb098cb7e48edaa0e23b4aff57f78dc20772187c803061d5c6622e9718af9317e436b97f6af73223cace57b79032174abd9c7bb11895b9e3cf96e6af6314cc28a524f88b2493ab6ec35b10d649128eac88923a95a36450968d0d755a3e16688a10bfe1c04448968f2db95e9644188c4a6031b74980572f91165cbabccc45726f54cc62f79330aef721d4458535b816e166a2bcc45b26b515c62bc87b10ae15dde3a287430f555da6517927927455d663f088670d9222b2b92c78f0f1212cca23528f88724d6a187c447253e09a4947830ea68b0d6c9a283ff10d65ddab86c2ab079d5c0e152825aad8f0d9416283f2acdf0b341ce839905464d4ab33c2af06662822b24c23f1cb5587e90e8a350d521a9c3dc88391189475640091d4abc7064c22a55dd83264cbaae2c54d2bc556ae0c9841ea427114c90953c7813200ba9e0c1950d714eee3428d5ea7430b3401f803d07354c560c993148f1b1c8c888476b8f3e1e343b587889a431bac3788d20a73b1544bd85231901a48c29c9c42f2f3143a687488d096f332542008b78a723202c99147538e761d4a9b3c7f127394d2611782c8a683164c0e88596987320acad5882c942b09e41e2975893d7112c2268c3893931fbc2a880d70bba5c34ae2487d85b6039c16b487b81da08644e485da8ea71f8c8e343118a121722166c31111a60b32356c70d2e49105e22b97c8859b105c1668b8f062221f46a497fd10ca212c46c8ce70ea634b440797112c2a34342ea84c70d5a27cc4de95a114291d4e20b82cd171e0c44bfe87df10fa352446c8ce70d9a219458f8b1b0ea6094468647538d5a505cbd242cd862221f420b8d490d9a5ff43ef8865109a0b3443d88ac859b105c1668d0d10fa3524bfe83110fbe21244238a2f1452256490e8753097627ac6b8969d1a5a568cb5a82ad01524d04b6382d8a683))))) (q (q (q (ReplayFast.packedGroup 6 0x30c41968e6d03ce338e1d48dfc99bb2d3c3a18ca91afe1d2412f92c117e12cae638801d08822caa580c7d710be007421c83f318e235fc580959730ed2c063a18b0106410fee75583a11d010f9e72a8e6907422c84728401d98e20f9c00e83fb19ce0d145eb43fb88ce0fecc094c318e8a1d2414d827c864351ec028832093eb27d471943218f9e1f5c22e925528f500766bf87cf0fae35e4a148c31003a4f1466e401d9af21f3c3eb801d278a0c9a00ec01d1af251ac42f8d7f064229d45ff8ce30fae1f3c9689898a8f7217cc4f4a75a74229d2671cd7f10be2124671839aa8d735e422b933918614f165909610a69f18b43484ce38fae1f3c968885d10be1d143a48747200a0e44193832501a607fc0fc93c4864358441908ce306d600746bf879129264d3c20e8ce7225a2e3ca3581c530b94d3e6bc832119c60dac1fd801d18fa10dc1da934e99c700742098cae813f00f43a48747013e044c0174c318f9e1f5c1928b211db50c866718d790642338c6bc8b211861338e1ea836b0fae1f3c6bc92d107f600746bf87c70e8a10dca14934f076a338c557947b05fa61cc0e594791bc62c840ff8326a8f71f3c3eb87430e8a1d243a390052926097419383251d02021c9f283a70a2607fc62754298f2258429a7c7d70f9e4b446bf87c71d3a3aaca498b2105fa0c9c01d81ff30e54ce63e3972c9cd70ac49224d7987ce2f5a595cb2b0e862f3c6bf874904be565c5cb43fb803a10cc1fd4cdd9cd60c9a1fdc3fb29e62e3a1fdc74329e635fc3a4825f19ba395461a8d7907f6565c6be4eaf979e08fc5954d79885a007266ed12d003a10b46734b218e8a1d24586c29f04f90c863e3927a803b0f9c00e83211d5d0fee5ff983519b90c866bf8e9b07f6217c4248b0d1c022c8419093a1073204440f481ff23d638dc6e0808b02ce2c9606f841101890c861908b0d1c022c845cb845717fd2c866bf8e9b03d2122471b4b0d864235fc74d885f0e8a21241d38e71200a0e5c61a43219afe3a6c1fd87450e920ed41db8b0d1ce20a04190918b200a37047438e5929822c8470f94631b3a0b4404694289643024c4b14b0d9afe3a6c1dc83b5074e38040fa81e903fe387c71b8dc101be53d4208c907126608621fdc04f00a24ce200ecd7f0e861f1c20883fb003a01bc95b8a772982050c9248b2508120ffcc328a9a87f710441f387d70f8e1d141fd96bb16422c341a082fb200a30c2586c7d710be2f645cb83ff161a2eaa590c7d710be29449868b0db0fa0fc2528d1b519625ea461b43fb87f653cc5288aaf17fe2d7c1fe979b18f929465288a75167a0fe4bcd8bf094a3100c1fb8a512f362d3a1fdcb0d07f62c8461b83f72f3632c21fdc405080e0fec53a9598961b61bc674441187ce35fc42f8849072e10445868b8b19cd313e6fc8e110ee6381a5c5cb8b109235fc42f839731126272618c7cf0fae4d3a5c5cd7f0fae1f1c1a682ff10be4e84424981c961b1d1480287cf0fae1d0c3a48071009a2ac4532825b06820c9a208c745109235fc42f8397200a0f9c3e787d70e861d242088071009a299412d8343064d10466bf885f10920e641f387d708220fc458683fb3102620c9b38baa961b217c3eb83e708220fc43a288491afe0e5c80287cf161a2eac65894f3311253ac19381ed06492c366bf885f10920e641cb87c707f22c34a7988b93112070ca754b0d9afe217c9d0884926ea47ac1f38bd9172202d49b349f5a8f638ba208cd7f10be4e844248399022653921f3c7450e920c14140841107ce1194a4f8e7287cf1f5c42f89f507ce0fc41748b0d189e09a43a287431af2217c3eb83f11afe106498b8c311716565e1da92c1847e3952627cb0d10be1f5c1f383f10e8a1d2418282811afe39b420c912c961b104418287d710be0f9c4fa83f105d21d143a482810e8633746278e5108324c5cbe743e788220f9c5588aaf2b2d0f9e3a28749060a0a046bf8b0d1cda39cc1f381e31ce211ec7174b0d860a1d145878269161a565a4fac411060a1d144fa8b0f04d22c34acb8745060a61e46bf87d710be0fcc9608e83074e37ec0f4946aa583217c3eb83f30e8a09a46bf830906662e2cb028c31076a36f4735c1ed28d527d63a28749060a0a0473589f50e8a1d2418282811afe121c73649f599ce10463a28749060a0a046bf87d710be27d42089649082639c425383f11cd61f1c96081ad30ee0b4c6ca564993ea09a42098745161a0c14587979a882327d418287452c922c3c1348b0d0822123cbcd56498e8a1d241408e73091e2c7c58d979a93eb27d465753399c020e9c73844118e8a1d0c6bc87d710be1d2499c841118622e2c12f964893eb0c143a2949f0e8a625c6bf8d8310064ab44fa89fd131223ac94f91d707ea0cbcc4ec21f094d625e3a28749060a0a043e787c710921e44416834d171e625c739848f116639c42008d84b12f0c14c4ac745293d6216655826917556116c4a96118f8e1f3c4164d7fb12a1f3c3e3882d1afe6112adbc88b1006111cb084d7fab6e35fc0bf989d312a1f3c42f87c710925b64415853f163e4932c22c2a72ac235faadbd89d312a6212a4fcd8318e209a45eb4d7f8e921d0cc4e98950f8e1f3c4168351069a096c42f98850fae12441f5849b10921a4c4159897171e611416a98ad1afa35fc1e395b7312e527c3a894a50e6e) (ReplayFast.packedGroup 6 0xd43a1874924e603ec72e82851422125417781b906aa388c1828093038a38f40b088f312160312508c7490e8649cc72e82a728a239d419e8941122a048c42f88491d660e741ba94d705962e2c04c8e23021604a40b081591c7a381424d8a1097171f543e3964b0b2606ec0e38e231c7a260e0858b8a8eb70cf44a094511cea337448a804d263639744c18e3d02c21d6c01d809723d6041c7578eb326270dd40944eaf8faa1f1c17781d10b2609d23adc03528a239d419e894119ba4c6c72e828512ca01244c18e3d02c249946d093131d66125475782cb0eb64e5c9cfc56b25a306f47714eaf9cba0a1407a82a706aa2cb41828ecf1d5e0ea49688e04a6370134153833d24ca1d0c3a4803f28e2096c939836b0596368431a94cd02b2388ca748e0493070cf44a094511cea39744c18da117332e64759931385aa535a5cccda1067a2504a288e7519ba49940d781c91c463b8c2b5954c930707145cc89831d65337676f87430e9203bc07180e901da3a2c6e18da11c7a07149398b991d6639744c1c2cb29ad259628d8964867b514449080351cea012419e8e0502b2337496e88ef2626260c76f5313867a38140849313124214fc299931b1dc1260e07780ed13063a2a99cc49b07a14c4e19e8e0512420424428885f10ae1d1442493131dc2527496d931baa063b72989c33d1c0a24840bf957714414b7670287450e8e146c4b2988f1dce148c76e85150c8e28824b2c7430e8a259223ac0dd2fc10cf619e8ecf25ba11d474552dd867a3b3c96e80eb25814b7673a8287067a3b3c73a8049006a1d0c3a292dd11de146c74d838f1dcd4b760b092c183d238f24b2c38f297511d624892d0867b10e419e87931b8611d400e88c104023b9223ac8510f9e232a19ece7525823a2c14387cf0872259442888cb08ea00744608ee50402370c070833ca58310e442887cf2582232c00e52c1887239d44a587d710be1d143a388c11dca4b4424d84951c7a0fac66e948d10524eb49608ee6a5a30a9c9e652c19dba1dcc138844919553376143828b1d163b9c4148cdca563191c3a287470c9e195477097f91db94956024828b11dd3376a4689839c7a0efe0bd849b2c6105d60ba83a7074238140f48ece82eb0efc4c1817519ba3b9c3e787c70e8a1d1c5428c6b0ee63b744158533249a14542898c4b25d2235c00e41759cba0ecc42f884902ea37941cd837317bd260ec4685410a863b7c3998ee08783072445943bf81fe0a241d980490e861d2401f82e931120a8493994cb1afe3acc6d0836b02ea00cc1df898324aa11f495892c10782146c044834d14f14b0607480dd1dbe370c0269180a56300cc14480491dce1dcc66e8edd0112146c29988f501d23b7a92ac74518d54786088804f03ce0f9a757c0491cba52f411493129d37146cc5285231cd3613c76e4d7f90be21241748399299535e608492dc99bb1d1403980531502623476e87731dcd2c060d5811116012f3e0e28eb297331f543e3983304e92e2e0b081289657622416580ac961f1d143a4827d05024014a288c3105060c1472e8e9f1d160b4424283389603013c85d4aaf91a229d6460801c8887110c5cc47938e8a1d24182830d050239d223bcb570f26491a213c0df01d636ea20dc7d70f8e61c21f3c03d308509ee3e787c704f60f9cc18882c87f7235c66d43e78f8e49ecb8481a3853e606a00ec3e7034631c400e84391afe106c131842726720fea20dc01d0872106c61881a31afe4ac220dc3e70346007421c842726723a021f3c74908361d0c23b825f18e200743a28281312a39441f383d5088e3abc98d43e787ce1d143a4828108361d0c23b825f034631c400e8e5108264c6c557823f169d0f9e3a28749050211dc20d83e718e2007421c87d710be0fac52898851ce111de0d1834d003a106c0d18c7114ea35fc58087450e920a041fd94930fae1f1c23b4b0183461f3c3e38791069a20b2557cca9088e2f3a53ac01d0872068c20d87d70f8e29d41a0847788520bea238c7cf0fae2a5a0d1c471003a10e43e787d7034611dc54bc04d00a20cb253ac7cf0fae1d1480294cb064911de673801d18e211dc53a84710872068c20d83e71afe1f3c3eb874508762fc46588405076a3a6c66e8343064a0ca4741900508e661cc0f38e3294eb2a5c5574477803a10e43eb885f23c111c6638801d08721f5c42f8447088231f45588aaf3091106e638801d087235fc3eb885f274211c420d8447088231f45589848883711c420d801d0872068a238c7490f9e1d0c3e3847114ea11dc2119703105911de20d87450e920a0400e8c7108ee0e841d18df9009e2e2a23bc47108ee29d61a6988888ef1f3c3e3882d0e8a106c3a482811afe39b4587983e88e335fc42f8849084a0e5a20dc01d08721f3c3eb87450836401419283433111106e20d8b211862584220dcd7f10be21241cd93a1003a10e43e787d7065a0134c4c43e788e20074638841b07ce10ec673447190921f1cb9b44278f9e1f5c59083450649106ea79801d087235fc42f87430e92106c12f842716562c0453a8320884f21243e388b3082a339a1f3c8490f8e22cca798c71003a35fc3a187450e9232a45a78477074211c463e842704be2fc411f83e71ca24ce41404477a9e631c400e84391afe1f3c3eb87c719ba4e7c63e844108ee11d45d58e331d06)) (q (ReplayFast.packedGroup 6 0x370c02288ef24ca250419d8e5d06e654040948e23020e002c120875b1b4255f416a856b25a23aca3adc7490e8e00ec9e3433b82ea3b7c31a8035067204bc74f81630006370c02288ef24ca0cf448c804f0246217c3a48747109200fc19d836b073204a4083810b005e388c04c8da1273e55f219dc12f024635fc74580451d3e058c01a87430e920e7c12f8e7505960cea001c1751dbe18d419e89190672013c0978e9f02c600d43a187490eb63a2c0018e5d007e53a4711810b02520dac1b8839f2926097c7598e751dce0b2c17a92551b4249942b14003867a24643ad8e8b02ea3b7c31a8339009e04bc74f8163006a0dcca8081291c46000c00594e911de00ec4a08da105a209023adc12f1d3e048c6bf8e5d2a0207cc711463581c603b46e181e71c790cf60ba8edf128a0cf42a5c0ef01c633747458dc31cea125e14d831b23f90cf60ba8edf067204bc74f8163006a1f3c3e388f5009601240228edd1cea370c19e80870a6e47f418d882e867b00d40ba8edf067204bc74f816311ea01146e1804b1dba1d143a38513309e1714770871b1dc90ce628d852b0a3e39a47704175825e048c42f884902ea0e6c6bf8e8b1d3e121c19c8e23021604bc74f816302ea0dac094891b130a048c42f88490736125c3a29049200a39d4a6c83a71d9e381496083391c46042c0978e9f02ea0dac091885f10920e6c0b18129122a24d46bf833d1d1505d60ba8e3d025e3a7c244812f0672388c0858e9f02c6152c094891b130a125c1e14175825e3a7c0b1863502ea30c473a46359d160ce4711810b025e3a7c0b1854b0252246c4c28497025e3a7c0b1941a8ac7023c07380ac8a970ce4711812f1d3e125c0b18123006a214442e885f10ae1d0c3a287490e8e21241b983711cba3acc01f8d7f04ba524c95b825f073e0bd474580871dce0b2c73a8da101ce0124a6688ff11e6047c74d8edd294e4b6219cc12f1d3e0ce471e854b06e206bc759454b867238f409781230faa217442f87c70e921d1c424854b1b4218d472e839b0ac63acca1282d5149229140d881a11dc6190c2cd8b37166a1b145984635867238f42a5812f02461f5c3a187c70e9235fc31a825f035e0bfa31ac12f10be048c42483990ac70ce42b1454b867206b471e4339825e3a7c0b18123067203ac07280df1d1636846e18d7f007606e402681fb29d253047728e0525622ff219cc12f1d3e12240978e9f02c60ce410c4497852e0a4c9d04477806a0b440568635148e001ca0088ee867304bc74f8163024624dc49c898112d211dc72e8d7f1d160a4c19c836b07850ce60978e9f024635fc745829302c600d43a187450e921d1ca49825f073e097477382cb1cea021c08f83391dba0c2428985bb1b8511de49b898102c60a3c1b983c2825f1d6c24b8e8b165638f40b0812f08ee24dc5cc988f1dcd11de233833d81d60862097c4971d162cac71e80eb02c204bc3ad85d5067a499401a87d70e861f1c2458b590d7a06ec0de84771b420bfc4b28b57016602b431a886f0a961f84a0c4b598e623b8a23bce8b052a03ac5c587d70e861f1c3a281bb037a368475982ff12ca11fc23b8b589733125c7458295165638f40758161171600d449188f31d364b72595c4971d1604bc19e926502461f5442e87c7109206bc0d681b11d6636842cd8ee30c8622e416980e7015a02346e181fb0d6633c224bc12f067a24543a18749092e368401d809924e606e472e8eb306ea06b471e81610252041c08491eb009e381224bc12f067a49945958b991b86023405682cb3112397416a8eb30ac62cac19e92651732370c04680ad05961d6c08182a73112397416a8eb3092a0d5418288291dce0a4424b8b8b122a00d40b081290212381474d88f312165f825ccc497025e0cf448a81e11c7a0584094810903e63812595c12f01ca037471e81e11b85158e0d78e3c892f0daca388e5d06ea2e64759412f892e2f3c71e833d24ca388c5958da126363a2c24d810b0eb624543e787d5025204bc02f816502b2182caa694cd1dc23814a908565059614fca94984f0ba6035c2b14497867a49947118b2b1b424c6c24b8e8aa637039c4b294cc892f2f3c71e836b28e239741ba8eb3092e05ec91c4bcf9c462cac6d0810b067a24549328161299e4f1409489651d660dac98d4b2b9c46042c5c5875b067a24545e78e3d02c204a41b594711cba4e5c595828d05224e8674588291dcd4e5e3ad87450e8e146c031988f1dce3a6c29192dd1dba2494289890d0b3e16ec9eb8dc2971701245c54bcfa72e3a2c9d08bcf278b042c19e891502520dac1ba94711cb94e860bd875b01fa00ec19e894102ca05647708e050a7e467492e8e75054639740e28eb3059e535a9cbc75b0076042c19e8915054e4e5c094816502b23b84702853f24b94e5e3a4874324e639741ba8bce9657388c085833d122a38f40b0812906d651c472e83751d662cac98dce8b173312541e54b8ba8a239d2595c0351c7a0584075848b24691d6e3ad8a118f9e1f1c41849658e861d2416582d127e239723adc33d1282514473a8cdd24ca1d6c6e18a111b4202344b28e3d015a0b2cc448b991cb925963ad8dc314223684046833d1282514473a8cdd0092259476f9265006a05845958e5d2afa0a14479890b0bb2031a508c75b1b860a9c19e894128a239d466e804912ca) (q (ReplayFast.packedGroup 6 0x41c0888d8b1c76058c6cc919d054636546c98309045203248168951121d34ee52a85392b1a182c06180411ad6363c0498d3b00be031c4858917124635146c6804f2176286c0888d9902c6362a69dca55290236a469d830530d636541868d9f03d2363c0498d8d1b4207c46d54da18d3a19549ff4d6b94aa520427888510f9e1f5442e958503be07940f185d31b5623444b24d3b8a7256343058a55018601046c78093019a242c48b89231a8a363402790bb020e04440958d8a99ff13c467f80dd01c234ec52a88291b2d33fe3a187470a7a13a42b284f119fe23fc485957d1a7629544148d9701960c1418498311b2934ee3a187470a7a13a40618d3a99ff1d0c3a3853d09d2159427880c30f9e1f549b18cff1246245c3a387432aba182c29e84e910a21f3c3ea885d29022954ac285dd1ad6363c6a28d8d03d207ac4688d9f14ea36aa6a2c4c3021a362ca818d449ad721443e781df03ca36ac46489649a8b611c6d34d3b8f9e1f5467fc5cd1b4a163c3ea87d710be1d0c3a48849266606b4c1c81c5037e5c0c1f8839d1d7637a45ac8e6099bb1f543e3859901f24ccc1aa4c0d8e861d1c720853914aa13a46c8856526c52c8600185d50e5a2c84723948b29112f9e3a187470a7a557437084e896431cb45908002979f3bfc3288e0c968f10044564b218faa13c43e780c30baa1734071804500821f5c42f87430e921d1c5c58b37291606c40e481c3014e0fc45cc84ed09d21b8c03980870a7a60dc017810716660b2c0f58b21011a02b466495169667182c42f87430e8a1d2412d93f516662d1c731951316db09f49454b4796b23afc76682912a252cce6c58de11bae0b545998b6d07fe2d1a5ccc0c3166e522c370958d306e15940f5936316412e2e3ea87d710be1d0c3a48849035a071cc1c81c5037e0fc47628ded16ae4ccc9f987430e92097c7328b5986ea2cce5f38c0d08022cca5abc85d0e861d1c42484ed09d214ec31f4b378faa1d0c3e387470b3213b4274807330422cd609b83e6965722ac71b4b219b4e369438d8daa961f232c3894aef8f9e1f1cc46883094ab1d0c3a3853930a5291e7838eed0caa3832522c44b0039259600e885110ba1d148dd86811a3a33fa3c9cef70b463bba2b5d4690ad6192c3278e068ad73bac32a8e0a8483013c08c875a825f16942d48ee882273324056405d8a6a613a001c0031bca04bc770805d03861cdc71e405d80063794089811102da1e4c09781a1007a21744248ee30c7660b402e41a190a221740a6c04f00a619f2097c12f1c7a1e4c12086671c0a05345ac412f825e014473a807100e61e4c12086671c0a053477194851dba000c6f287d510ba1f1c3a288490356070435c88b912ca1dccbbb8ee6825f1e4c12086671c0a053477180031bca00f43e38849034229140a081370d1647ac9ad8a471c7a06fc0e083e71b42509475988b92b4e04bc2b58a4996c62d9a523c0031bca00f4522813723d6022c3c982410cce38140a68ee30c8e056c0c88e23021a4ffc0a5892124ca291c6d080e50d8202ba523c7930482199c702815b0c8e05340018de5148a00f409b91eb0322388c086814b124a24349ad868b290a3b7404b8dc32ae24fb4a5c8ede948b000c6f287930482199c702814d1dc606840bc87d50f8e291c3c982410cce291470249638faa1f1c424896280bb00f43e391eb02864d6c02e8cf0948f33c4a5f8592948b053417a49819a76351435f8d6a92cb2bbc3618b0a92c706fc0e0859b117233c20a6c0031bca06dc0a641a18006379401e87490e8e60b40d0814d8386388c0a68e3c8f27000c6f2811308e305b4a9a41139c0a044c4b18e22822709040018de5007a044c04f819103fa47ac6e18ecf00a211c473a8793075229524b1c9630482000c6f2803d0faa1f5c42f87c71092060c4b281c3037e07040f781f11dc6166c75983f111723b3c67883d7026e2a4485d4969809a4df24b2ce3d16b205360ad810d000637940e781cd1d66368404780e5029a533c47f890311f649944a1896b125624d40c3821907ee11ec5878e9f1cea52d49e18e5c92c7000c6f2869b032a388c91d810d039e070c0e68eb31c7a3684072814d27f124de18589628c6b14fca64454b82f254ba19eccab193213dc645433b822247aa19cc2010cf90bd63e3946084833b941208ee3000637943e3884906720bd445c43398faa1f1c120833b0b3636847728ee30672388c34e885d0d66000c6f287430e9233c40a0833d04be397438c8e3d03823acc16a8b6317050cf612080031bca0504771833b1dca509417ac1c105e90cee77282411dc6000c6f281bf05e90ce60018de504823b8c77281ab05eb1c6471e42419dca000c6f281c30e4a38f204fc04d013d05d63a287472f610536165812f85aa0b4c72e98891d15000e001812f1d3e048c149828f1d1635fc72e400382ea3b7c0978e9f02c6000c70281090482368417a8129123205344a2854a85eb04bc74f87430e920dac1b983711cba3acc17a825e8483000c7028109008e05d476f812f1d3e058c09180350e861d24074814d02520dac1b98e5d1afe524c12f8e8b29760b2c2439246829b04240238edf025e3a7c0b180350e8a1d1c4898919123e23d428d94bb0a3e3b7428a8647029a0e9c5908e74800705d476f812f1d3e058c01a804f06720cf448c86350006) (ReplayFast.packedGroup 6 0x2f9c6048b99019203940198745000614e4a4e91bf29421d0c3a384e90aca29540208749009a03dc017808901160a0c6064c4381d603946cb4c0d979e23bc93280af1813369c3958da897cf62ac775852f1de12f3e0b4815b1c152e666e4872b1b952e2e02580491ced2da65e78eec966b217c42483f52bd6289a587d49501912bbe01b80331b252b1607694e2952300d401b8dd692cb1f3c3ea94b3040a17222edcf0529da3bc2097ce6d19c63a72064c0c9000604bc6da85db14aa5204026804112ca611c48081d492cb176ca4089239c8e1ca472246d3855646b22edce412912522c3968e4683cb15748f5412f800604bc54881e488ef16ec8dd41e5b11614ec577988f2916611c5ab853b10522954c15860b10a221743eb885f0e861f1c3a288492a821eac31c85dd05060e6c17e84772376176a097c00303ca2b1409794810da6310c5b446d38e8e1d0caae853d09d2217442494810c7e06ac369804110a21f3c3a287ab0346177403891bb166a248c0f388c92b2615ac4b28e0f18aa3aa41d38e7e825f14f40974ac5958a622a097c7d510ba1d0c3e387471092563427485d70dc204ba562c00303ca14e4ac6885d1092520431f87430e8e13a402087450bba46ec5b4804d0f26248c8f0856b1a3107960f29481158a2c3c5b4cdc90e52372a587c5390b3e1d0c3a384e9234e1d148dd804110a21f3c026821f12462c06464981288ef36bc6c48dbd1b7636dc0b195bf06e6039c9d9847695bf01c4bbb4ac583ca2a4629c91a72a82287c10f98128f27214442e85db83de079c34041e583ca13b6577988a83cb14f4c45412f837e1662064c0030192176c00181e52b1a14e43a2859f237604bc3c987470e8601ccc1584ed0082248e42887cf10ba24040f581f126862a420f2c003018607945628922952319f458749238e8a167c8dd812f0f26030c42e87430e8e2124491863f0dc2071c27481eb306d29b642887cf0926232a491c7450b3e46ec097879310ba1f1c3a187470a7613a43ea948b0b3206b442f81eb024201043a49735005e01c402887cf0fae1d0c3a2821f298a1eac66e883283cb000c491885d2902212431f8a6d0a72167c0be8745237621440f286e90d021a5a0f2c60b10ba5204424863f14da295442887cf15be087c58081db03c607940c98e0f1bde234476c8a91281e2d66224801c960301c43a187491602097459bc42f04b52c0642e88490c7e05f4038860b07a2014458081f11c1e37bc7548e7f074e503a580c85f10a206bc3e787d707e62c04a798b339196604a590c15917f92c0642496e130cd2b7e42e884901860104428885f10ae240496c4a6d8a72295402094e7009e030c02090bb02a6133a526cda30b5236aa491c00314aa030c0208b010006611c3a2859f23762954a4089230ad61f5442e86b310a219f406187430e922cd40e0814100e22b7c570942504ba29b43768a4d047e399a491d8470e8a46ec42e88510cfa52043e787d503561ae4389891783e2232a2edc7450b3e46ec71f85a30b52390472587430e8e14e4274856514aa3644abe88ff122e563430594810bb637540ea84c303ee37d22edca551b22037401985392b1a01043a18749308e050472285210bb637d4ae7828304ba38b4bbb82911c9d176e09b80c3009e539c85d40c980061d0c3a380c90bb638fc29884e90aca248c52a93631b21248e3a187470a6213a4a2a8745237e46ec06187cf0faa39042e794850ce239146fa89230b1e1c9c72349238aca182c3ea87c71b221664abe863711fe5e246ea45db80061d0c3a385db0a722954274856512464d8c6d149238e861d1c29c84e90e8a17748dd4901831e53922edc0c300061f3c3ea885d0e861d143a388490bb614f4aae84e9120246ec5628b210b9d240600185db01861f543e785cd0e861d1c29e84e90fae217c3a4884917ce2b149998b371bce5c0c0d681c53072397c8c78eb707e22d622edc0c3158a248c0618b8b1de224040e38b570aca06b42ed8e24938f349c5b484011911176e29680e30bb6271c48393d69203030c5c58de70faa1f3c2e6892301c6011402087430e8e368c0468b9909d22d5c03980870a763bac0b281b1039242ec712979b020e13b430586e3283e2ccc48c82cb120202b25c5c7cf0faa21743a187450e8e21248dd853128aa173c2748b21a90a175a491c0c30f9e1f5442e87430e8a1d1c4248ee9237614c48df94550b9e13a430594850ce215947048ac51bd250d42618da512322404abe40c98186000c5908c0d19fe03244918ac5837e070c59b492399fe032477d85230faa13c43e780c30b9a1f5c3a289231da62b1461898a91cf20cb41868bbc958b1f3c3e3882e924737a43ea87cf0186173442f87450e922124491831931522b147518d7f1cc20e6c1b98c08958b1d145628de90082286c29d8ef31a7634443088b8b305d34ee42e88490c7e071cc174923806a3bec02280c31d1e531c14a8d3b1de6059447988ff12461d0c3a3860b0c2213b477a85650b1e55f46d24d3bb056182c491c90f03d23822064c7430e8e14e4274856526c629540228dad0a4634ec6cb80e1052a03240ef85392b1a182c52a8d8d0356362c487c1592fa5032607085392b1a182c52a80411b1e03246c693d71216245c4918d448193363c049829501c2148c08080450186013c92e816f2176)))) (q (q (ReplayFast.packedGroup 6 0x2304739444f800612ac3a287732a2232ac4d684271cb6112c2248b9c884f000c01c87430e8a08a43a888dd030a358a120c85f1092214442e968d0192125c02a800300721f5c3a187451cfe399c7158e0f1dde3c2c11484ab0ea21dcca888d63135a07fc46e83f3030a328a004c0c9012e013401d91eb10ba217c0a281210e921d0c9398107039a090424b805f00c6036c001800901b2167c2df85bb084e39fc73b84ab0caa047e08f814a884f217442f81450242041c064805f01b6109ca5181490ad60e9caba82a71d52195475044278192018c49289b1084e1c647774427800612ac27c95110caa20a47854187895613e2004c74901921d0c9398097009a00ec8f5810710ba217c0a28121039a090424b8061060a0c740c389270012254470b8e15089e55e20c3c1070192125c026805f01b6528c0a4864702ea061c1d483a71da23a74a8182a702ee494c76a4187820e39cc73b83a32a0639b473d82a72ae90026064831d060a025c0e5804d007647ac08384970e921d0c939806300c2000c493892112a224b44d08427089e39cc73883d70316061c36086bf00121322227c7490e8649cc01d806101b60ea41d38e5b1d3a08a4153882902ee09b40448edb0a661dcc7684427932e254422784271cb655e4739444f9ce255e472c442788d60f5c22742418192125c02f806101b6399473e822904820364182831d1dae0ea4135c26b029109060a2805f00c6000c2cf85bf0b76291c776814b0956047e49289b109f10326075885d10be109c621804d012e00ec8f580c9028a047c74981bb042f0734090411f81d603b47478003023e183c748853f0c2a376c0bc956c823f310c213804d0d7a00ec04b91eb000612ec42e8849023e04dc321411f81d6310c21380ed1d1e036c0648145009a00ec04b91eb0f9e21743eb885f0e323a540fd82050b7e386409083f31d12036419287d70e861f1c0e581351d0e0e7c1eb8e5305f62fa4647823f169103266fd82010e4a3a52001c0030192047c1208c4314aa085a120c0c9121e058408f800309d2522c1208a6f2b7a3a4a1c4c283052a0a5c14883891d05090649a800309d260ac305890f01922454a91948b308e2d5c2b284770986166452a8a67048238243978e0c94cf000c274948b0192389c3978e288b33000c274948b019236a46c78d8d0e3207dc6d54477a4ca2454c0f80ae842f047c06480ed01d63a3a08fc217000613a4a45984716ae1594c15860b0192243c5378da901ca11dc776811f14ce38a223bc00309d2522c10b8da90f8e611c5ab87d50b3215943a291bb08ee167c9b18dca823f032400184e92916085c5378da901ca1f1cc238b570faa16644148f09121e058401a85650a462a446e5957d11fe499408f9255052e39f4a288ea69523000c274948b0f8e611c5ab87d5042e16644148a6f1e1236a4487982b0c160324020804d092e53a473e8f271c1929be39880c894cf548c9d9954c921f000c274948b308e03243988dec842f000c274948b308e032452a8aef121e06e40018a5509d260ac305948b0192085c5cc872f0e46372c7148f072a4652144899851120e55c210bc0c902c2243c0dc80fb00062954274982b0c16522c29d98470082217442f804d012e125c8f58107024205ccc2780891716614414182a9042e38ec28f85231df5085e0648161000613a4c15860b009a010404b91eb020e04ac48d89852fbe1d243a1927314aa03b410b8e6106e63a8a487c0fb0e921d0c939800314aa13a429d8041161e2a44bef92510faa1f3c02985cd00a2010c02780c9158a058400184e9308e212442f839d29161d14c28890f1cc23aec704837517fa29bc27b8a66921f000c274982b0c16522c064872f0a3e39947068e7d050a243a548c0c9161e058400184e9308e1d243a19273152260ac305948b298204c448c891b130a085c5cc872f0e4639947538f07051e5214776804b0a3e23d25ccc0c9000613a452a948b0e623bd210bc00314aa13a4a4580c900c203b456282171dea3a8c24b83bd0e3239e41d08ef71da6521418e896496db3a8c23d8eba961f000c274984714aa522c0648aef9bda1cbc6f4496b8e861d2474b927325150e263eb87430f8e1d24729838928e113a600184e92902520c06440b3988202ca481c2ab13bd0cee027833a89d3032400184e914aa5252274caef0e8e000c3a1853d09d203243ea87c70b3220a44818e910e563a4a481caef000614f43e387430e8e13a43ea859910ba5574424863f026e04f40208b6d00060104577853d0e861d1c274885d1092557431f813d26b2524c3e387d50b322f9c58780c91052310c2b28745293a2f3c8df8b991cc60b44059890312d656ea5f3c82930b60a341438e552d8a39425cccb9905a21cac7324b99a94245fc2908b98961f30240644aef8006010442e8849161e14e452a958d0c7e04f409b8b6d15dd2e663958eec96db1d1c3a4804f005e539c0aa90bb01aa0804ac94aef80062c3c29c958d10ba212431f93590e861d1c2748a5500821f5c3a48b9901862bbc12f92b730524fda577c0c90e8a000c29c949d237e2f9c5e794a114aa30240018a5515de032406f87430e8e14e427485650e8a1d24abe88ff11e60a0c5b64b9980062c3c29c958d10ba212431f8137027a2e62606d42504bd2e66064800314aa14e43a2949d237e) (q (ReplayFast.packedGroup 6 0x24742614133801236440708d971b16017c0e48d9d17fa0dac1ba94cb1b2503260718da501c2365c4148dad001236446c58109000612ac02f80630976217442486470ca2194c6d3817d0a7e1a4430586430d7a06c46c78093098616344898919125626940c484cd0e9a451a04fcd8d013e191c32a86511b56369c0648d8901c6152c6d240c9801207bc6c8409f813e36940048d9103861cb46d4409f8012364400184ab1b1a017c031809f1b1203846cb88291b5a06ac6c7810d029624944d884fd0ee630c46ca409f8012364400184ab09e23634428885d10be212404f8d8f021a047c2cf81ef1b561a04b4681c3000612ec3ea885d0f8e21242cd8da92a521a746d3863b0c1e34c2004c06301b6000c07280df01920024a5b8d891052125c6d68d9500aa368c2558773026636342278d8f021a0bbc1f584fd0ba2528a1f5c0551b46000c25d87d50c8e19543288dab1b4e16fc29f8179269e53e2177c00901ca04cc6c68063296e037c6c480c9092e36544148dad00aa368c3b982ef000612ac02680db10be1d144248d8b07d619446d3853f24a235fc6cc839b1b260dcc1d38bdc889f000c02a8da30956027c0fd8d8b1b5619541f5d567144104ce0728009019252dc4148dad01be362424b8d9500aa368c3b982ef009a53a409942ef80061d0c3a2803f05de2be2099c00901ca032406f8d89092e3654a5b88291b5a01546d187730fae217c3a28d8f026636741f88cab07ae07fc6cf42ef8ea2364a099c133007a0cec00480e50192037c6c484971b2a52dc4148dad00aa368c3b9800305d2364c3a881ff10a21f3c3eb885f0e861d146cf83f31956080406988d1148a2f2a099c0e50012032406f8d89092e3654a5b88291b5a01546d18773000621443e787d710be1d0c3a2813305d2364c3a881ff1b3e0fcc655820111a22d6463341338426074a004c0c901da017c06d800309761d0c3a28749109200ec9398009158a3abc730804d012e125c75d91eb1cf2041c17787511df6113c2648133067607fc1f58de91da6246c1ba846b130a53641008ea312ce52ba264c7490e8649cc730800309761f543e394631bd2535c16591e7018104ce07680090192000c3a4874324e6398417787511df60aa4562804d0076025c8f580db10ba217c0908133039a02242a19494863b0aa401d885110ba1d143a3831d12ca0814aad919302f219ea227c0ed0012000c3a480c90e8649cc7308ac5092e39e4026803b012e47ac08384bb1d5e017c06d88510fae217c49f894512320fac7048ffb09920e9c7698ea3063a12440fc80d923a60fc49f243eb9d7600ec26842ef81da1d24064874324e600247308ac5092e39e4026803b012e47ac083800309763abc75d805f0fae217c1778ed307d6113c49f89451232132470484d186764c4c6f444c980be0ea47fd444f8452018406d8743109253ec12182cb08120ff406092eb194d0bbe06482ef054e03b43a4874324e600247308ac5092e39e4114804d0076025c8f5810700be018406d885d10be0c740ff8491165a07e44b28e0902420b2c10291ad04863bdc29a893f1de6247c1dec64f02950bbe00480ed01922b1424b8e79000612ec7578ebb0e921d0c9398e6100be018442f874510923a8c5b6839706de309ca7d894112fe0ef4a6c82691da60c745c94009819230c406f800905de371400180c91052373c3a4874324e636dc3a887451b721dcc6ba442780c601844f48798823f017c031811e85df002402984770b6e0bbc06f80090a6611dc2db8dcd309e1c7c6e442ef842608240c7875a80ab16ec23b400980aa0022120c37517f90156026803b012e063c8f54009809a00ec04b91eb0192125c41487490e8649cc02a80db10a2217c004824101b20c1418e8a25089e11dc213820105de5a6c7338a751cb5109e08380030faa217442f87451be604846fb8df91c0e313c0e68229095640b465586b9084e252a23bc7450e8e5642177c003089e1d4404b80db04820364064804d007647ac24b885110ba217c3a1874510920cec10081532d1a5a6c0ba801d05de37bc6ec84c91bcd0bbe04b885101b60364b4d801d10be212442e968d00061d44182804d007647ac08384970e861d1423b837505de3b247388eb70993345c3b98d6285df000c3a8804d0076025c8f58107092e017c03180db03a20bbc06085650992269c4cc8951123a04ac30a8e7d1dda08a481644c980061344265861509563bb223bc05f00c21d0c0948913123224ac4a294fb048a385c73f80071a2e0622227c0c9012e036c12080d9063a002441488511c223b6c100969b14ea3c2a120c009009a00ec04b91eb020e032441487490e8649cc42887cf0b3e16fc2dd8241089e38440ff88d114ea3b6a227c74901921d0c93980090b3e16fc2dd844f092e000c42887cf0fae217c3a28e171c2a37cc7129511045207fc3b989b311a20fcc7108cab12a20074225902c889f1d24064874324e620a404b804d007647ac08380090b3e16fc2dd824110be2124428885d2d1a125c23b81ff089d11de001885d10be1d0c3a281211bee313c0e6875117ea358a227c0d70e9203243a192731052025c026803b23d6041c004859f0b7e16ec120885f1092214442e968d0f9e1f5c46883f3003a113c4608ed0889f013401d809723d6041c06484970e921d0c9398055089e) (ReplayFast.packedGroup 6 0x184c177c37514d62fa46088c17005e100436480b5016e2d82055c85f0016027c08f813303ca071442e81c710921d243a19273231e60e400184bb0c82038c066882901563c146f58e631d7e3bfc3a883752935033642e87d50d72000c25d87c70b2633c477a40ab8e92002c3a1927310ba000c25d88490c8203340ba8829015637b46eb94ad1be2183cac040ab800612ec3a1861301563bc475b8e5f3146530a055c10901550796004805f000639146ea8db50c260424071812b1c82244c0668175123e540c71f41338e921d0c939885d000612ec42486410012217c0d681b91c8a37547168db51c6e0e74309812f86ea038c6098e411052626a08fc00b0076217442f804d01922404090409f8012027c7188e451baa038407781091b6a390402a8e3f01571944055409f80161f5442e885f038e06b4c1c86b90242032404f812f1b92194408f412f8c8e038c0708e8f1d2205d43288e8c813f04bc08f80e301c23a3c066809e823f36ec6e2811f298d04be42e885109e219f404f80e11b5e04240558dc8819300ec3a4874712d102ae03180030c261a2204fc85d000612ec424864130763a4c69b86c31a61002e004805f000612ec42e87d70f8e212404f80e702660794066817500163a347188dfb1d221944bf980c9038607246ed983b05fe04242c680ab16e1032600184bb0faa1f1c2cd80c91d25002e0f28133019a05d404f80dd0012000c25d87430e8a20a4097800b18620efc6fa8db51c8a393c71798a71c7e0ea43288e391aa652940fc82e9296a074a005c12f0266027c06e8009000612ec3ea885d0fae1f1c424800b00a261ac24b8db51b62372424d97f305de36bc01e94b50382070c1f383211b6e0c046e0859b1b9622e459a82d52f090bbe309940e801704bc0f28829026603340ba800900be018c030800305de0efc7228e2f314e38fc255865109fa55a44d9800b29fd0bbe0f28829026603340ba809f01ba00243a28df51b62313c0f7856b18bd04be0f28829026603340ba809f01ba00243a28c31025e0fcc1778c4f18d50fce3a298a718d50bbe6188829019a05d43a28c6b18c24f44328856b03de3712097cc31105203340ba89f5025e0fccc4482e909320bbc1d383a31cee39c4739865108fa124c66944998e8a313c700847d069a337a1f9c7430e8a0fcc7088c4f089e35d21f9c3f305dd04be6188dbd03da04ba1f9c00309761d0c1d38e771d0261343288d54819b214442e80cd0cf90bbe75283a71cf50796099809f01ce037407480091c8238246e38e8f092e39e41778ea3074e07943e38849093229b4459801d07d7234c63741e59de6382442887cf10ba1f5c42f81ef03da078477b867b11a2079476942ef892e39e47798e0910a21f3c42e87d710be126c0f68ed303de07841d48ef70cf623440f2c3f30c9e312461d843f003904ce0f28535013e03a409980e71d1e1f3c3e3988d105507960f2809f01ba03a40998dc7001239043e787d503de17220f2c133013e03a40738e8f01ba371c24b8e79009a00247208e0901b621443e7885d10be1d1442481e500f6150c29a98a903da240476981ef2d1a0ea477b86811192347463141e5892e39e4026817d1c12000c3a187450e8e144c0f2925101123a8c15082a9074e398477d98a90ea2319a0f2cee91c1221443e7885d0fae004c06c94c52d363bdc340801d0caa1bd4561413381b6000c25d87d50a7e04cc0f2952929f205f4370869883cb000c0f2809f01ce03746dd80551d1a12ac6fd813302fa14fc031885110ba167c2df86811d2a1a4432a860b09f254344d6856d122a3a4c261862d1bb5079604f80dd02660bbc02a88291b9e14fc0298175290a37346d883eb1b7a30c46dc83a703ca191c02f885110ba217c42b8849120236cc96c808f27fe070c34e8dca83cb000c3a1803f03ca29f21f5c64702fa017c06d82a7093646b46d7928d17f90bbe177882918620fac6e78dc50ee636e2177c8290a7e30c41df83eb05dd113e00184bb0ea26134a3b83a71bed0fae29f8793099d0bbe00187430e8a36c46e78db91b7a0e9c5408c6714fe1d4493182a11b6d07963a88db6826714fc04f80e701ba002406d800309761d0c3a28db51c62013402a8829092e38bcc53813324a200fcc4d8af8826737d43a28e33074e31aa064c56d0c1e33ba04fc09f1b4600246c880c9290a07bc6c480e31b4a047e0ba80cd8a665272064c09f1b46014c6c680091b22036c00188510f9e1f5442e87450e921d1c08f86470cf6032429a8d8b0a2628842cf8927124a251c48681e51b12173c0708d97105236b4099982f03c6124c18c8079007e363c6ca8d930126573406682cb060a0d52099cdab10a21f3c09941e59b5600246c888510f9e07b4099caaf1b3d047e6d5885110be215c3a2884902ea4b6c6d285350e36369a064c0091b22000c25d885110ba217c42480c903565a340e189631b5103263a2809f1b461d1c428885d0cf614d428980091b22014c01e87d7035604dc0f2409f9b1a027c6c58109019219543748003095613c40048d9110a21f3c08f8a4d1b1207b446886f5003903260048d911b5603240f78d888193027c6c580030956363403184bb0faa21743e3884901c603846d28d97105236b406481330c86166c6d482ef0ea2364cc4482e929e633c40ca81da85df000c30a84cd1332))) (q (ReplayFast.packedGroup 6 0x61a43f69779101a53ccb2b88b307a6468443288750d32204c52d8a8f15ae0fdc40d963906f1206e00c97791035204e00c977914e101d60fe81f103a5004e00c803b007e0be4512831d113a091c03a8013002e01e403d87ed101a20c44d89601116e606c3d59335255e1f6c23082c8803328941238017003201ec4cb8813111e4c8c91591d30e1e14424cbc42100f20fd4512831d00f61eac3f6880d105a0cbc4cb8a8f150a2c1c187c2b5061d291e4379394948b2bf454796fb149d033606690d706ea3e8a512c031163527d6be191c52d3927a613491d493631fb4406882c925b1b14a13403191ae00c449649a58a9a4744b4e4031955200c44c0c981149d00c64c28665085a265c157831d00625cc43498af11486219457e91ff15ad265e1238a5a93030d344c04985af562aea4c0c42b2ca503361b780cc92ff10a450e496990d629c2473c7eb11cd249601f80410fd61da44738791255a2c1a473c03f00825e8a36cc03b007e293c2118a1c8d130d6448d44d187fa08fc263908a85df4dc493a9154848f091c26888a51259091e12382ef1625091e589824712d21a24473823f124a134456b8abb1552100c1e886d908422a3a36cc6d915e22aa4201803b00820ac41ad843f07ba263c47496b52d3a2b1a473cabb2abe29c23fcc88711cd1b663fc803b0082155436c859a92d3091c4b4868888a3114491e496995765ed4538823f085a5ed4538892507a20ff454792eb109a4c321e8cad700ee00f401f804100f6422c7c686130d32423a123cb1312d20f444bf8247149e5e7c2638077007a00fc0208079079e29c411f90831f1e10b41b8908a92ff2c4c344c31d15f90f46589831d15fa1a245548969098e01e403b83d1007e01044bf881b14e208fc841497f807a00fc219839492d3249456b4967885a1fda177c2ef149d25960239306848f10ac123493f85620fe41ee492589a224b443a8924925b234c589492780ee00f4020807b0c7a4f9c321492580ee00f4020807b124a17dc34b86e30c79249601e80410dc6190a487c03f008221e43f5876c89a313444878b1a92371cec935490f921e246c03b803d008201ec320927d0d2d246e422959c921f214cace490d8ad255f2468d01106ea40da40dca71076a2a123c9c8610c851d6e42288530c851a9e430864087bf0f7c35345998ffa0bf2268c4d11635163637890e489f322449f144d189a22b5c03b807b0d32206c5478a850b1a2aa42cc92e915ce13e446c8b128b3316345548ac7150a166494d8689a532293a2ccc98f11d25a74b718af08b1b2a1403b8075002a006403c807b08b24bec8c291c911224624583851502aa2b9c3428711158e13dc8588ff10752443227cc31d15fa21b439d835d113617b444686852cca59ac55d8a4f0aa24e62274c4f72395134658d8193239d13263f38e6a8933023406e81132fc1124e15892cc88ef06548f443f390da4bda1f3d3a307fa5c3a1dfc4c722a90c76439965085df10d4123c2b70ff65342120c051009a1f643e8832c83cb14c4bc6413381ee14cc2dd94fd0a2504be82b811f848e5402066c3731f55027e3f0943a8017002400184bb10ba217c3a187491092002c04f8df5038e06fc0d681c51c1a374432181211c0218540648db101c203346fd8e1124e637dc8c787512985033604f80e301c238244148dfa815716dc23b409f8016002406d800309761f543eb885f0e861f1c3a48849013e06fc0d981cd0396384c72388b91c6e0fc40559273019a39042c980e30ace36d45958c831a0a0f5cc4d831d1c710336004800b013e06fc3a48743015649cc0d98e13039638dc3e38849039a22e47238003097620a4c4d80cd1b6a024c08f88ab0e861d143a48d77040e0c64c53411f8012017c0ba84770b6e191ca048e4a819b1d243a19273000612ec0df88293136217c0d987d703960fc471b87c71092073445c8745092e032402a98a7026a32ac61383ff1aed02ae005809f036600240df81cb10ba1f540e686b91c6203846da80c9026e04d405594932c2102ae3e388491172391c3eb82fb1c5a621c5b9409f801600ec004800309762174424809f035a06e40dd8dd51c8e190c30a80ab1c6203846da804d120102ae0048e371baa002c00184bb10be1d0c3a4884924e6047c716839d025e36d204fc09f0016002402f80030976217442f87430e92048406480ab1baa36d408480e301c23904718853f24e620a46188e2d313638bc06681d11c6e0dd4094824729f5033606d800b007630c40048dd5000612ec42e87431092391c321861515aa503c92889f48157217442f8121013e002c01d805f000612ec3ea87430e9221240be81c7038a60e432186b90156038c07080cd0a7e1a44323813324e620a4618918f03ca37b476282411cc9079600184bb109221743218745130233c42b2935b23d6014ca7780530006042430a858d14d63adc1ba8e5e8267000c70c8e931bb6043430a94108157217c3eb81c507e221743ea81c70d72000c25d88490c8605f406487430e9236bc6e58615015649cc6dd94c70a7e1a4432382268157000c06481c71b9618540e28dc1307200ec42f87490e8e21248c782ef1b6d027e005803b000612ec3ea885d0fae217c3a187490e8e2124320809f24e6047c099812103ca071c0e29839231e1ae41f880ab1b9236bc6e58dc11b6e) (q (ReplayFast.packedGroup 6 0xf7e3ff97a4873f1bbc35e85ef147e263c1ef83f5073e1eec403880507ca0d6c1ae88d311ae182c34d83e10dce31343f78bd52ee234aa1f0c7ed11660b345ef439f8d7a17bc3778a3f131e0f7c1fa860b0d36231446b88d310762204441888707ca479415682b118d60f8459f8c4b014b1fb445982cd0e8a349c4059183069a5854052882d22da15042be839f28e616c43c743e18dce2d04bfa96b117650f7e1ef83e110765eca67ac1e519ea5aa433b4d27913a202c3f687da9a2f178ca4b4a9da2ca54fa04ec09d01812a163c0900492db21bc11f8a9d150a293c23996d712d934462a8944501ea46fc2e64d058fd620c267fc8992fa133be2a984b899c70a8c1e44841806e00d44204cdda82e4552651c5ef2ce5323e40c8461236132261bd897105b521064e6896f2ce621041bd4a71861629c2633c0e7050e34fc2b1451384fe0a04043802d0a2516ae44484f710021bdc2a685f1239a16aa006c00d3051240600689008677003419d4321801a0c82631c00d2f35317e006982c98ab0034b474c4f801a57ba624c00d2ae5310e0069236906b003441a4c41801a480251bc00d146d30ee00697c084af003412b4c27801a4e2a608c00d2c1109460068250981300349c34bfd801a50fa5fac00d287919fe006867e97d30034b384be7801a58b25f1c00d23e12f76006925c832f00340cb4bcb801a57b25cec00d2b5d2e660069250972700349964b73801a46025b8c00d24952db6006933e96c300348b84b59801a4b5a5abc00d23f52d260069148968f003496c4b35801a42ea1a3c00d068d2cae00692629437003450d4b1b801a45f2589c00d24992c3e0069208960f00348f64afd801a483a57cc00d23d52bc60068be295df00348ce4ae7801a467a017c00d005d0226006808895af0b4c923433f82ba4e2419f46fb8df611342258c3e95ab2174bb78002958f219c8fa4ac582a2083a4fcc00d0a7e27e2561c15d0291094e04385892a2a094c2774abb81ea5ff23b5c80b0ed51eb644a87ac925b21b44964aaf90025872554c899266100c61ad8030954b62840014a9d87f25e8243bc89910ed2a464359742951f1afc9d34229809208a21f3c2b107cd2a161fe9824950321acc1e4a7f8fce2d1a53ec7d12e4929d6436917a948b111cb97470187fa2912094c1590251061e28e818680ef14d403b44f98e0213e2538c0df29e929be23090e894d71804b9d4a678e0a5eda269c7ef09a5296e1669374872f0b341cb439d859a0e721ccc2cd073121fe166887e94ab1c04c0844bd859a12f2471c86d283908a611488e2949f0d6cbc84a4d912a59fa525c8972f012916437970a94872264b3e4a258a824b92500ca55140127c600685430552498a094c10902511d76166875c89b7003417592730132592c0dd84da882f1c3434743418682105a2fec00d09ca17f490791ed0172166a4f5c9eb0d861afc56d49eb95a61b3457a499780de014c0278073108a212c43a9738930b1f143e585cc93032114425867c92d311144f549278e621cb483649258a7a13943d5490f940a508491748e7a5fa4bb4515412f845204ba1cdc2cd0735237e9eb86ed0311206e3d292a490270b4c2b14775801a55223b4c4ab0a3a133236cc2a3071a50dc4c9460d8066037447244a98c6205e48e143d18eea27dc2d54379a21e3d9c2d1911286af21bc1fe82b107ce27c423696fa863b1ff415e80b905f9091e3428c988463057c0a540cd9e9e406c184902880f70034027926080f3038c2d180ca80ef19ac9f5802b0a2901061d194dc807f21a436391c12c4d00f61668491072a0e64150823104b500ee00686e102820b341cc937510c247ea00ac00d2c5a128a009c03301ca54aa006c015001a0b340098357084a5b62009c03f0076003400a8013007a219c3ef824714b62a1415a8447248a100436c403f8d7a004c00682cd124e1b3456b403b80762a3a01ec00d007e010401e88df15f900f63f58afc80770034166929c806321ac1ff9746802f1f642cb400d801a005655488d90027004c589400d802a104c006801507ea2a141238a5b151e2bf494f926912490036542824714b629c41ac886f0e9600541fa801300622c6c5218b13151e1f7c00b82b5253e111cb6e8a4f131a262c8bb8a45047e49e44ac896f20ee1d5c1bd934505b621f42948163076e003471d40178e9601e403d87f1069a4a04bd387aa802b00ec01f8a1d002600c41238077002a005c03c8b1b14e2293c589840912d209e41e78a8506b200f457e823f1fa623340aa403d80262c4c44a824714b600f401f8041121e1fac473876915ae2c1c3c8888b04d212a4851860d1f29004e00988128033006439987371f0500667d987391f09004e00c8693063a033403b803f008201ec43a869906f2004c1ba90872106184c56b437986d601dc03c83ce80270c7401e803f1f16004c1bc431d819a004c00c831d007a00fc020836f06e23e3c3f688b310ea2bf45548ad7098e2612066c0192436033440d837300320f4240dc013003200f401f8f8d06f30de455440cd86d601dc03c83cf019a006401f908106f30c7457e823f130103361b5801300320c7403b803d007600fc0208079154a0f4c79a90cb21021d4411f80cd14961fb4b2996571052165c86785691539004e00c8a25048e01dc01d803f008201e403d84670026) (ReplayFast.packedGroup 6 0x371e11691b89b8705cc6244dc183ee19da27fc6512a06174427f4dbd923e540a6ddd369005d09ae2f7826a9b73224c33e40058612001248bc9171191136626c802e9b6f0b2401385109b6b17c498797d49b6705ec08087749b6317dc345864084b308bc12c45cd8faa1f3c2e64daf8b4655c42ce84fa9b5b03f429c95509b4b1d7ca9288630bee13aa6d1c17d0d211ace2fc855b0dae1aca6cac02900460b225c2c23f259a4a549da4a178d62081a4e9c73d11121a142f684f7142e274c8e54b7b846a09f24eac9d50dde1bcc5bd49d5970a1bac5bf46d58daa27543e595449943326c3758ca0844308840c04d8f81ea02226c6cd8d20821ccc81f4d8d8e721cdc8764d8b9e323cec1b98f329b13014414f80889aef0794b6d84ee8ff317b43fc4d6d83fa128266ed7c3098e337260dc6ef0de6306a612cc250dd6307a616c86d10e230b26b5c7390e6e44ca16ac2d50ea22e1a6b3c0d728b52a5e3e687c5152d358e01c803700663cba68ec7250e3a416a68acd1d1a29354e013802d0591353e94887370e72444261ec7510a524f3a5f5cbeb06b230f2354c5490d821aa269fc3e111d25daa66ccaa913c1195e446826909ee195c8ea4b6d88b648524ebc8630c7612ec001435786b60d5a20ac41513ad067e1b3819f07d927ce40196ce93af275c34946258bde152426393b52ff618944f9871b137a15ba4aec40f0181189626392f52769188e15282ab073502963719815014a1b846868b6d014a32bc36b80a51a9e3364312886b0fca34fc37192cb0c4617ac42586bd06b60ffc4568a2d1452246c4ae921d25fa359c5f08d6c8c4b33640528ce716da353c69f80a50dae1b8c96586230c4a218442587e51ae231c461a8caf0a924bf41ae842513c6354c6be873b10ce45126a9c399078e0e741518b1f271e1fac3b28b8f0f3e1e9c1588d8301122c4cb3192b31a59336605286e31b092db605288610dc62db4c0a96a519d12db646c80a510c22db4b528ab096db353c05288610dc21b5c35e8b6d1aa6336465e92fd11d228c40c99315262e2ffc9b88b5e9aa72184b524d4f814a17dc6af4d3f814a17dc69f8d5e9a8b111c0184d3f814a223463840a591a6029269dd6791611029636b86e30bee21842f586e11a4e342c6b79813254623a463780a508925a946564d3186b6246a693c6f30dde353a5f0c79f0ec92e6e21487f12de60d3441682230eea127a31fd7730c7d2d062db871295071084a2e4a5da7be30a44388d4089d714f425884ea822f551435c8117028528fe15b978e915f0a9c15182f890771fb4406882a900f0e5c1b0827889cf162427343f187e2415442f8367184d1efe36e93468f7706548ae477f8f721ed4b8246fd92d22e6c2248ba48cbf553c2b4877e831304340c4426b87c21bbc995400787c21bbcb684005850e197c48580c5000a001c13543bd821a0ef2065c5a50195114622593b88857221c1f088e90dde225c35f85ef0d4a1ee43de88c52fca28e21f2c5330b7656921f0c3e5014a263c21588d707c110ae052972a87c31fb445882cd116e108421a8d3b18f102961f286e301490e7e5e88cab144630ba052c6ef147e0f94228979f07c21fb41cf83df13e634d46a18c1511261bf41a2927b2dee1e446a093a316ea10ac15b80a48dfb0e7c3778a3f178a201cb0588c488a30e7c22888d71995114637183e487c30f941cf88d707c21b8c66543e18dde28fc44288c5100e0f941cf83e10dc62f121f0c6ef110a17c41f287ed073e199421688b307c221349868c9087cb1bbc51f83df07ca234c6c043e587ca234c63786ef147e221446288bb3026234c4038bd5068a1bf4695898f2736477c3fb8b8d2e2632b21f2c6ef147e22ec46998131aba31bc44388c52ec2201c69595c117a90e7e46983e50dde28fc1cf8b410fee29721cfc8d707ca1bbc8c18d3107ca1fb445982cd10ca0e7c0c186bd0f7611442f786ef110e349c8ba9227107511461f286ef147e0f7c6358c3f15065a0c22847bb87ca17bc37783e1110e1b948c187ba87c31fb44598865147e225c46287b5141a0d6c1ae83e08f37087c25043e591ae1efc469860b131e1a6c45d83e50f3622bc5f0842d086a10cc69dcbfb280a2d6a5f0c6e70fde1774b849812915f203c1fa869b115e1b9c2ee8b412c2a10945f04b419176604a457c3f5115e5be42168b408f7f0fd4469898f07ca1efc2168425085232b45f0cb8d280a57d45f047bf91ae0f9463c86ef11ae17bc4c788bb30260fd43df86bd0dca10d465986a513c6330465c975116b52d065d88a2317f50f964698b40873f22ec1cf83e50f3634ec20998129a770f941cf84210f3531b64438c6c9a6f10843734b4191ae10842098ce48f37234c65688d7085a31e21f2c79b147e1bbc1f286bd2c3e272c2f78b410fda22cc432967308a134c61fd8a8f0dca32e2228ca3f0dca1142693ca3f112e221c46287b5100e28341ac8b9488a31fb44598865108a460c3778451118a221c3ddcc69151e3142228c7bb100e11425a0c8d30dde29765ea880721c51e6e1cf85ef0d7a29748ba88870f3529761cf88d32d0632b441dc8d70dde460c6458c79194a0d1454792b519011e6eb418c3e88a3182c9718a5d17721e6c5e643e5873e1bbc51f83df07ca201c462888718d50f9637783df19562f4416088d311ae360466f87ed08a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4394905a9fd31cb4398872920d13f6e38b8fda9cab037c72a4fe181fa02727eed1390e6e41d27edc7290e6241ca7ecc403172135ce97e88e907c1349e6938d610dd635ca7ebc7290e62413a7ead1070e6e41427d8cfb121c20dcc8494fd381ee4e027e8c7f1240d3ece5ec9267196104162f381049f5f01644184fab91264e42790c7251e413e9e5eb88031b053e8e229820a9f3735244698d469f2b3e5469e86c119e53e5635f86cb19f932d600184bb017e39da64fc80d2c25308e61186c30d9e32d263fcc7f0d9e327a7c8c8112e4220b27c7c5430a7e20ba7c6c80b0f4a1e1a7c5cc5504ea174e40785d29f0f14fcad34f858a8614fc4194ed38a763b4a778c0030a5214747784f83887200c65eb8b8f195e30d40188d849efb1b7462f4f77809a014c2e54f6b86920d3c0444f6787c223a4b664f5ba58642fc24490349ea71f2c3e888309e9b15f44184ca993ea32a27a4c7ef2d953cd621e97949e67345c3e592b298db142462a4bdb86ba0d6c5ed4a41a2b211421efd26f08965e544ee8a4107be31b42284f2f889a10aa795c8050fd20ac4a02919913ba20dc97040318fce00c2664d57d199211d2794c55701b13c9e39c90609e431c848354daf8a3e36ba78ed1e922ba158406c4bb5885a1b9a531c6fd14c62ed278cc4ab0a3a13f278ac9ab09f93c4e31491c29e230434a514f0f98be33c201ec48f00792abe44c8aae9dc34d74770426b8d7e09aa786c8992d2d345e4078d168197038c06543bd82d20ef2420c87110810d0621483408c1b011430649278e2e249a142c28527f53be63f696e689cf14e42734ef7850a572a62ac80f273929be52a8c5494d71c2453745598ab229aa096c03502592d5e4308b5687a320041e84ef38882599a608c429182130261668c08832f1f640cb4ee981122e743114ee7840e199c1064a9d9eae3e1c7e58f2b153a2882289c7830a25253e3fe894f0b35062604981889dcb0e8c1d08fd89ae7349c6b947c590f2466a37dc6fb0f8a32bc2238c708f8b1bec5eb43258f8a1f341924ee381be03947884ee1829e0a041b083969dbf10241fe8c82930f00d44c34bef944e2fba76aced522513b76200830e9c13116c2524b839c122e0a705c58503b937ee6fd8e0a9db7152401f4b83970640aa76ac5a91ed53b4e29f85909da309643ed47618dc21a3a304c2590ec21f6a258c4b10c113b3e11982788f5b21a43d64ebb9092217c42e8b469bf703ac6fd4eb383ae075405f8436947f28fc0a782fc9d5f0a248534b83890611f48144af5957e1b0457a4b6796ce1b045c14c23984632ea754c07300de1a5a752c293246939cea5981d48917122c7394ea38ab61544373400582ba001204cc0990181005e3e680168d631ac43734ea1805a182274fc557014d3a767cb8f45061a3eba74dc7c70faa164a73bc7c70faa166a26ccb0709b239da6ddd44d033e36ea090c85f10ba048274bc2b915e13a565ce8398800b0e9c0024e01808e3802748c36107353a3e0b98df285e30bc4953476f810e1dba746c2a91b1d02ce05991b296f70a6c5bd43018f8e1f5c1804e8b85c20bcc3ed4e898f964d7a28bc5350a2d1e161da8c568967227cb1d96ab09661e12741c2b12955329e117825e969b289c7418ca7169a41f463d4e83944e0fdc1fe8b5c9cff08fc5b24c238d82335a600cc050d86300217bc6c118450b9617b82e4929f1f2c4a74e7b971a0ffc5a54e7982c248d273bc02f15fa12e273ac6c30d9e33f2468c8d11eee3dec1b78f7c9ce7605c8db952286e30dc47398fa706e642321b8ce7306e20dbc7c84e73a10a3e6c1ba90ce9cd7012c02480451eb5390e01a803900663c52206d40d081a390a700c04b1c0139a60ad81671e3a3f447ee8fe905aa3f6a1b4d63b06d24642730c53525c92b564248ad49cbf397c86d8fed074e42a272fce5f1fc20e847eb4e5f87460ea484e4e5d87460ea484f4e5b87460ea480d4229a0c63d4c7e3903f1ffa4134837901720ca4084049810d06de1d4425582289c47388c91a4793909a1e4a711ce2321e20a3c84b4e558126031a090c12115f1394e2e785cb0ab21452715c0471c5539462d490e69c9b0e847dd4e438e92218a71ec2cf170d12ce25985109c7706640174e2b809601247ea4e2780a20a6c04448d191a20dc41b990129c4b1ce439b90c29c33053c70c8a149ad71c946b54dc19b8219f2711c291051641e2710c291051641ea70cc36107393736046951c9b9337346e44e178a4a13326c7c04d1b1d069658781a49c17382c7a680dd1e41385670a8e1701d2038c7864e179e5203747a94e1581ca03b406f8f129c230cac5a44bbd8ee62ef2098c1610261383e15082a70735382e07280df1e1d3826240902a9c0f205cb3c4e058b125382151c2a3073938060228f489bf703840738f0c8227044ca9f4df986161262208c1f703a5031e20880c69bef1d243e3885f27060e6a6f9c11902a904c6aab81309be324d4c0c4de987524efa5dac6fd1769376e3f797d8984b37a46ed4c1b983630926f7c6970d32191c30582269bd3087c44f889d3025379e2b2860b2aa9376e6f387391bb5379e77c87251c8537963e387d50b2d376e3908e4c9bb3168cab8859d030d375e166838710c53746175964a9b9f373c85e828d2111373e147829320fd37361458297203537268138289208d) (ReplayFast.packedGroup 6 0x200c81a44e9911213a2836c2b111365982835d1c919bd41a63428d12a0a7441439a905299b33364943506789ee2004832c54d2faa36d44f18733280d0bde17b8d5ea0c7476c61a506188a608420d3c707034d33162f885ef19894126908882aa08f1cf44018cfe9fab3f5466a4fe1910a3f8281fc8891b0540d6134844106b20ed4b07502b90d63072813c88d0d11405e220880326e53fde3f391c68b5f13dc4e188bd0b5e5bf48ea41a7834e2fd27f0c88718c13f5e61a886b1b093f5661083b518c90afe15f903e9f97497c7d94d7790a619024b4d6331aed1bf60b8811a888725a422186fc9f0710fc37e4f0391360d6c43893da9d3f0cbcb9e45fd8ffa17f274bc4612a613986b5a91bf18a9392e43c876498831184941432186421174c00824118812ff63f1823f2c324ad43c8832f252e4e8a108c1a704222ff21e8c4f707a1388645e937e9bcb2914243830e93af21444eb4dd1840e16fc10542c185825d326dec7ed2ef535b6a2c882a8b27325c2c94d6b82f239826add0150645349e229835e92eb0ed41ac844112e92866446835d1431290640883432c25288e2258a41144532861af83ce800b03840024835901e3ddc64b89d91069325e3e587d11055320ea2d922c93f727ecbc34c7f869a5cf25f5cb6711b22dda5f2c84910ba61640014bdb800612ec6f24b67b016351a4ebc84910be21744eb4b6388de33e2235cc150d0a3072234c46b209e416c2349040968b22bc17c838d07a5181e5a28d6b0c0d2d166b590730e4241a25a0cb8f11a62e3256bc29315ad2cc6073829310251ea63d487a7011108be117982695df14e499b49379852308460a890f180523f6049893690270b4c47e881295b75b84c094ac385863a7a559c63d0a724d5a26cd05507de0b1c26c4317a65246ac18b463b8c762b6c31d86cb157d211e29e8d888c771b343678ab28c0f1ccc38e906c88f71ccc7e342eb9ba20bac01295d688df1a1467942f390460bca235c46b21f211bc868446b88d611ec86e42199142156c74b8fd082eb03ec745809c82270e8c56140c7811a044a018c03118c6211c00184bb10921f1c45c901708ce409c48081d703b205d4063935b15f204d43038aef000612ec6ed8712818f217c424885d10ae21444eb846719e209d47238eff1c5218ec6e5800902d21c4c049859f018d05d642f884910ba215c42889d7205602d47238eff15f20cec004949502d208640838e0d02ea24cc6de8eec95df3c1c725872b1e05211e62f80308d6f2bf49a8802e8c7711c410445bd97c60e622d9cbdb17d50d1e35c84a68137448c89e8751213500c6b7f80310d6e11c40eb40319fb61adc04d87130062081c2df8fdc85c33fdc1d490b680633f7404d87130bba026c38985bd0b66405c22986b703b20b84018919705e7209c1a68fe080631adc0eb9017094e05dc0ec80fd0eea026c22987130b6616f41708b4108ae081421c85e12e7a022457783c500620bcc7e582f791a63572179c73711a643147b690b706122f52170c1d903ae33c47eb915f027a0bdc598834705c20bcc29c87db108e216431d4b3181fa129c3ba973c85ef0bdc4c947878bc2178c8d646b79fb6026c35b8fdd0bba1c4a35bc6b71fb50bde59882f68d6f1adc04d87871fb90bde5a283fd05ee30125a2cc7f0d82320a58dc15b0431285615f881d06511e1e0fe809903ba285408187130f0e0a9c2f091ac942b128c80b499396c62d9a059c0e50165181e693860718360ffc6504787a02e35b47ed46b78d6e3f6a35cc34d0fe2287417f88af0572097235bd01703fa5bca303cc971a4e0ffc60d46059fae3f522bfc1fd1fb50926c25979d1a95026607e8098822f2f143428bc6818321a4433886b1825026e80b8b931fba026c2ee8b45202e06545f496c122c2579c0eb81d92966218430386050dd202dc2c4802f018204ec7fe83c504920e5a060c5e50bba458492188530bd6212c2aa96ff237a045c1038177087240b4b3a84a710461e1c0608f9b11a61b347c140c19b0a2f049648d5b112e231451d8a5d195a49bc50c409b9fba06540ec81d7168a405cb7f88a108ce03f458d84f528e6146c299854117ca40d406082750afe0094011809b0d721adc08b89932882212c42987f70dd22854ac184a3272211c421c90471f36234c3668fe91632388483850479b0a4b246ad8bd3118a28f46568d0b171a5c54695503583b251cc2a084f503ae405c3f8834d105a5d74adc838d022d2f9680b819503b203f44508be5018215fc04d9441094d2c6e0ec80fd1142156c40786b90c0e2c6c04e8827206a129a58dc80f0ab61fc458d503f84ee0c9a81ac5e10bc62d240bb91ad078a050a816c829094d2f96baa9016968b40b47ee81952a8a15fc0ec4b318d9e2cc45f2840916892cc61ff8401166140b6bf69017069a46bc7ee84a728fa171c27a83cea05732d467850298e6e3bfa813cebf1d8a1cac71b501b8e76226c1ad963722a92d56839847f218d2d465aa8b87098e2d427e5cfcb20ce19448384d31913634c25bbcb7719a5405eb7f98129fd34eec69c8c938d0a35225bbc68519950fe65bb83f919253f767f491309fb73f6c7ee5011832a5a2a7fec5e70bca022227ac08509e93fee11782a127053f767ee871d0e4a41c2710c7371eda3fdc89d8e2101be54aa61ec29118793fc615c802e9fdb)) (q (ReplayFast.packedGroup 6 0xc42887cf0e862adc465801d07f6235c5f98b5118f2332c65c8dd31bc60f6c5c24b3390a21f3c59981d1037a2ade428885d10be215c424820504062d1a1fcc12d171620a40558ef1092e000c01c8303156e119c24a83f9296a07340db8ba9001209ec9458b3b179e48d259dc7d50fae2cea1fcc12d156e12445c5849518c60c0c41480ab1de2125c6338be508ce20a43a1874924e606ec13d928b07f2384c71b910f1c720f5c6484ab7825a2adc61594b5169930ae55b8c2b18cf24040e94c2b825a2adc3a1874924e62d3255bc12d039e07440de8ab708660f2a55bc8510f9e0f2c2178ab716652e2e5c58af583862bd260bc0232c9523c60058c6711e12e2e096988b31265222181c10306052d36153885f10924f4a181c53f173104b609681cf2d7604b40e1812d0f9e1f1c1818f8f29910c0e096830318c658443eb87c7039a0bfc0db885f0e861d24b818a11311e068c816839708ff289c23f4b3b867608040534303839e04b609687c710922d34459412d825a21443e7885d10be215c3e38849171606c40e38f8f1c5e2cec1814b8bac222d3409687430e8a150cbbb838f00fe1dbc9b086e1094e436c9749812969b584409688510f9e217442f88570f8e21242a197771c5e4d840e881bd16771b845a38f8710610fe688880030072002491a412d8f9e1f1c416812d18c60fe457ac1b1038e37f21fcc743308a1f3c3e3883130360a94a60885f073221244598be50006624481683f90b162fca096c7cf0f8e20b43e787c7106202ac0e881bd03922d34c4891110f9e1f1c418981b054a0a0c0d19845000600e459d8b8b11de04b448a948f30fe491cc2e98750e6e54047314ab7854e214442e885f10ae21249e68b2d168d04b642f839b28da04b231dcaf50d861b3c55b44c988021322167c1a100a6013c55a863b16d104be7628e931d4e39f47328ded1c520b3c09744799d8a3a9c23c8e92980b000c3a18c17180a131c6154e339dfe38c63998ef49bfb214442b8dfc9c3f1f5c3a187c705fa617c5c34dfd83de07ac75d4df59d2639f41848dca95c32b8400148f19de237846fe8e3311e238b26f0cde1052e0a2c7364de19d560a247404c3198c635fca60885f0736000c01c800b1bfa048461880b52516289c47a8e371bc2387c48c89829bd71f5c3e382fb000612ec3a18ec51d263c2473298231c792d46001874316a1319e001803918cd0b4e16782d31b25377629f800309761f54a7c8fd300da00326e2c9930e6261ea59bc39104bd103600184bb10a2217442b87430e92212459b840c98cf48d4534c16102ce37721fcc7d70f8e0bec5f283f930c22cba24bcdc5092e2e2a096cbe51c8a3754709910f14d204b223fc00300723afc70f847f1b3a39647438e710a4e0b440248c6697530c0400187431751248e491873120512fbe39b8ebe969b002471880e71b212b8630786151bd52b4617a8cf0956b000c3a18ab515a2131c5704b3b9dd6000a513cbef144e4fa459d447f9c6e05a475f43f990be0e743eb87430f8e0bec5138bef16760fe45a6847f221d2f3e5e78df49b8b012c0228dc4a2235354a6f510f800612eca484fcb9e0e3bd43918e46975338b471b8d9105aa393a5d0cba11f962ea281dc7cf0f8e5e2a6face4502be37d26eccf4f207a376481d510d8d1e00c2571c77315c5441658b910191a62c7a86dc7cf0f8e20b4b8d88309c5f1f3c3e390da95bf01cc56f48f19c5e37d40058003007252844788951314e0a126fecdfd1c6605746fa4dfd82b6059c6fe50f18f9e1f1c41684a5311e20c2876c81126213a460a78e9104f13e46a2d8f90a1d32034482507d8aaa41f26b6c1732a5e35b2873c3450df534164068d049e9b227c40687ef1e9a1f6a1c9c7eb0fde0e4ca3f88328ce719cc23850e586a61f4c3e68b130f5220ac29c8764a1173ff484543eb87d631c2871d3491d220b2240dc7cd0466206a870c62d0d1d436e33390daa0d341a468c4faf901a3eba86ec7eb2895436e7c7953ca1af234c69550cfae665b8281cd039074e407200dc0250036008c15e8c26a19714cc85b50c3ac2a20cc405838ea17b021404383cea1775a24458462b8c5621fa85bc58b28e52416419890510613bae28e85271dd5429e418883310161eaa5dbc5a3176d428e3b795609aef21146bb509f85f25d1417f4e3b9c7636ea817d0310e6640ba84ec5892aa9426eb218ce49b6321dc4c646778bee14cc29c8677108a36c284bc6f50dde347a849cb3f16962ca41878b88a11b4d2c303481b903609e2845c7cd25253f967f28bd4a11335c43768d2ca10f234c6565085a31a47a48ae907d9ea65c6cbae4fe591a62f5a772c8311066202c8f7481b90360a02757c2971d5d397672e8ee51fc9088634682209107221c441505382ee5c327b4d10120fa414a33dc845109619ea326c64d1829220e4418c6a86730ce433b46698cd24a8276acf691da942068968ce68f0b302c3c28cc09ed316842d28f689f0742047c191350a524472840c52b21013ca6b598f290b2d420e06c82c90b854206292852d22493e0e293852f223d39367268fbc88873e0c221507f85722d6283ec71f0e364132326c64d19953ea67d48373211d3b46b93922a8feb504c15287f51da119361da8c5a8c931924326507b876a318283cc23f0fc60b6a81ac88b206941be1e590d0a06b) (q (ReplayFast.packedGroup 6 0x1bfc61180ab0852072c6e2405d8342004c0048ad5000a000c3eb87c70e921d1c02e8e4f1c82624cc368567054a38b462f8137005e025cc3d82fd16c9025e00987c71092072c05a88b9310e292202ec1210e5e3bea004c0050342004c347934b26c261b4727872f1df64e0437f8ad0800b06840098003007212ec7238009030e182c56a8179000a3c2429480c90aca3a6c73b853f0a9603f4a318647011238a4141805d1c1a011c0ad93051e21017632380130006199c02e833b1e0e3bb404b950d0b52372a064c0130342061c56a8179000a1d0c3a487470192152c12e8139026e05040e5802f1bd602d412f425d8a7e004c3e787c710922c4c61c92e915b504e60098da9000606840c38ad502f2001478485291c8e002401c87430e923a4c1c48319296a3a9ca3a816702720a6473e8049248e2b5c1658b371d8904e60098ad50e861f1c3a4874704ba096c09c839116e10c6600980030976608c70f40c98006004c0d0818715aa05e40028f090a52182c25d87430f8e1d243a388491dea04dc0a0802f01163f2ca428eed0956197c6d481cb019202d445c8ec518c617346e5825f0b46608c4e340058026391c0048003007212ec3a187453126618c2a1986d1d260e3c6c48283054a3a9ca3a8e7d02ce01240029247261609f4c2f83051bea0c066ed94b2800b004c001851d0a4a3bb477a805500ba372c0028e0c84fb004c73e80491d26000c01c924726160b2cc2f82751be9061e0098e470012068400184bb0d1e4d2c9b0864730da0c040448c490a7e3bb477a8fcb009612acbff8e0d02b6061c74d8318830f012c00180131e1214a401c87450e9217642b481871b5226ac472827d12d50c6600180131e1214a4723800909761f3c3a187c70e9220bc1e093832ba20c64165903b1b5252d4c358de122fd0f060018529002600e425d98231cca132c14893208633004c3a1840d2ba20772180c003002661b4784852900721d143a4815702f205fc0b98ded1d4e3834084829712ca0e9c13e8e7c85ff004c6a386c318be34f2174cf7d1f2909ee0098f0e8343004c491412d83422b7c0298051009e004c3a28f091cfa3bb45b48ae282431f3c3e39893106102aec47902c8027004c05587c710920f02009c0ab002621443e78917220902ae009806f00e602ac09086e30d310486009804f179e06840288adf00e21d243a180ab29e6096c94580531de2002c0378043000600e43e3884911661b9437196f9085a2ad41e985db279e113c54340ab802601bc03980ab0d2e1a64370806d00e604842f492e92209048603984ec8157004c4289105300621443e78013220a02aca4481a115be01b4029805100e61c442f486e11a762fac9e840ab80a6013c428885d2c823aa42b58ae880271f1c4248121039e22cc00981210386073c0e6812d04f618d441488510f9e1f5c46482e9015509ee09081c3039a09ea174d8892dda604a096c12d02421f1c42481cf116504b609081c3025a584213dc85f109221740098851024206dcb468bdb0dce18b4a58412d825a1f5c3e38121039e0bfc3a487432e06318c0db87cf10be611441884a7072e068c31a847e825b0734090c7c7109204841e0812d0242004c0e4827b1afe530442f839910a21f3c464906284f7286c24d8762825b1f1c424812d11665844096885f0fae1f1c17482ff0e921d0cb81839d002621443e788c9308a09ea174c1c7024104b60e48121824204b4633427ba982418a096c01304f60c0442887cf05d204b421688c90632007400184bb0e860fec392989a825b09ec00988510f9e04b4209848f11920d1437d8ed90e4a38e218cc7cf10a2232400e80030e863c2c733875107f5048613d801310a21f5442e885f0f8e212407d81d103765a3409083190b1622cc13a86e717ca4e047c5805d04110c66009827b0602622a090c85f10922174009885103765a3413d87430e9249cc0e883010fae53cc20d8a0f02421b9c5f28173069227e4c454301b12620a4a58427b802621443e787c71192284413d882d0f8e2124459988f205a604a13dc7cf0f8e20b40098a110f9e2144464885f0f22606c311827b21e210e42098429085a00743a188d31682418c65696fb1af509ee009874331221f3c42888c9003a000cc0983fb2ece1b9466584c7197104b600987cf10a22c02009caf5025a2e2c1fc83db002618d40e681cf036e20a425080ab2996296c1028b348157000c3a1830117522fbc39b8f051b4e0b54731401387f204b41ed8b8b002620a43a4874509420c646f08d7f08ce02ac7788497040623c2009c3f9025a35fc1ed927708ce2e2c41480ab1de221443e781d1091e104c21688cb14d214fc13d83451626378437d81731b3e38e40098e0294d300743a18be520c63e6c4699479154a35ea1edc3f9025a2e2c414885f0f8e21241ed8635039a073c0db8c63116629a4c4483971752289c5f74a698f8e212445988510f9e509452d8b353026081446543db87f204b46bf885f07362e2c05584971052000c01c87c710920f6c63188b3156e0c045d48a27001229a472c8c3d1d992ade1fc812d0f8e21241ed88b3171620a40558ef1092e1f3c0dd858b18622adc3338d6c956f35fc3e388491166530442f839b00061d0c5f28bf311b230121edc3f9025a0fd40e881bd166653cc37286e3084235fc42f839b065e) (ReplayFast.packedGroup 6 0x4341d481488def11cc1858b248d3f200c13487768cef19dc39c90451f9a0e9c81246779fea43bc1d390b489ff13fc30346698e723f2232fc85526a9170614d85c08cb7042430a812a8caf22547fb463b88c2235231ac4032bfe25c452342a5af5a0a940df82f88c4f200439e854d11361f9c1588e8320da24f4514869f14fd18963cf927f289e560a311c609085a188c90d8cf28c47314430486232f3e300c215844d12ce2ee2311d73119f9182646b8cb88bbf11649bd45db8326349a2e6c80b0f3e478a2e1c7e3047e26343c8895922c626c220dc41b11d24bf224bca630f2a125a2e0c14f100d161e0ca9532892f110c24b8a628b070af47f8456b8b0e15ec167455f8412082c23180d88abb194432790ea8a9710045c744ff8a86325c4ec44ed9f0a43a2255c80f1ca5001627b800489370b34b034311961e0c440174497974610ec5d5447faf9631f42028bf088f3060cb36444f87fa3caa20dc73d100623e21e8c88907a10f361a6985480371cf415a83cc8007000c00d440d80063d321fdc0031f5d0fe600187f487e3000c33443db8006420a1ecc0030df905d600181748433000c10c43d78006375a179c00305e50f4e0018e8a8783000c7e842f180060bc21c8c0030c11046e001811a85cb000c17243898006369204ec00301390bb600182ec8703000c613436f8006489219dc0032cb50c6600195fa862f000c313431580064b7a17fc0032b450bf600185c085eb000c2e142e980060e0216ec00328810b4e001858280b3000c02c411580060452167c0030fb50afe001886284fb12ac27e427b90d2352212fcd8109ee357212ec4dd04b508be013802d0abe2bc2110d44d1c7504fe09f8180835f3c6c7e385691f8506b683d8c1c8347054411041a193f6172a0c3d64f062d04e6437901a80271afc009400b8dc2002a097c315103504b629f8676818f037406341218e2e3c82064c817057d02ae16e822e812f2e6cb0a405d8de2195a02ac5df1a21010e45183f0803b1edc3bf401390da1892006c8890cb5002e1b18b568013148427f40058dee36d2001c8490f8e1f5400184bb00260014004807300de003434c8ad5001607040d581bf117248ec2cd863a8017004c004807300de003434c8ad51d52191c56f80531de2013c00580510086000c01c84bb0e861d147068e7d1dda3c2414584ab0ee62bec27e9823135652d4472815d1d4d003600480050026000c25d87d510ae1f1c42489d7025a003445c9839038206bc2cd8ae124762af43608ad2801b002409688570026275c002800309760b3c4f58e77035a48ea004c013000a00340be800309761f543eb87490e8e0024080853f0d322b5409b81ab037e00bc2ae94f88013622c002800d02fa002400980030e861d14c49854330da558c1c782a515aa05040e081bf284a00742b68d991b26365c6ce82d306de2ce200ec013000612ec3ea87c7001a00140be956315aa06fc2cd81c118c6212445c8141284a317cc3682a5312600246008a491dbe6182006c01305ea00340048ae10026215c4eb82fe801b004c62f885713ae002400280030976258a004c00900260034002817d10a21f3c3e382f5105620b429f8b13122e604a006c00502fa004c3a187453126150cab18e93071e2b5475381c1035606fc76284791c522cc46d44009800a004c00184bb00123a6c73b81bf035a071402e800c8013004c77f80050f8e212400481c1035622e47628c631c52004c00288510f9e1c7478381f11dae232c1eb90870039002600480131dfe000c6f6861310ae275c00287cf0f8e0bd44168f9b1a8e29b41ec400980263bfc0028009038206ac0df8e291b5238c40098ec51052623cc0d8e9308f20a0c07388128013004c77f80031bda184c0b280551b52000c0098eff0a4e215c4eb800919e5015600281ad038a015402ec0131052623cc0d81a3054a04ba02ac0131c6500360098eff000637b43098f09097639dc42b89d70f9e1d0c3a497c724e6608c6a040098ad23bd4414988f3036068c7498ea705060a94073848704f90016009800309761d0c3a28749000a01c4028805315be002472398a71c9e2beca52825b29e62c2c3678cb5157100263988005025a00243238ea880132b7c0298ef1009e002c02880430026000c01c8e0d1cfa3bb4784815b051612ac3b98f1511c90016009800309761d0c3e38749034200140048e9b0a7e32d49ad8af900aa2b5400693610d323754c36938302fe18547278df7294a51b4609405582f255ea006c7310009002600280130e861d24004879100ba2b540a080ab019200346068ba8801b000c00280ab019236442b681a10026017456a80970a96191c3058ddd001a167c02a950d1c7d032605580970026317c002805d15aa068400187c710921c64090856d019236ac45c8f870019048600287190156025c02e80130342048448081d88243004c56a854b0c8e182c0018ddd001a167c2df80552a1a3bba055c1a10026001402e8ad5012e152c323853f0e921d1c09b802f0282317c30587c7109251cc0e580b50b3e22e46318993019230040558edf0e3238da064c6cf0d8235ba055c84900261f1c45c80032a1a300476f8eb7290a3b2204bc0090f22622a02ec2e904f5002600280090e62393a004c1a10026002456a805d0a960014c49986330da5c6c15282f53122)))) (q (q (ReplayFast.packedGroup 6 0x123494f86b28e8f263c47488d90da3342c6ae92fd1add1ace46c8bd4891b2364656448198f22ec466f830f253e0cbc4c68e212e7910ce38881ad086a3b421d7c79f2c750e7e3c888be87030ed421f41ad835a0cce2bc8711266a22720d6c711073e21240d683f51da106b61c08711073e0ccc0d6885d10323b4499a88cf08c232ac5a58ba7055e40d4219843e87034ba41cf8333035a21741ea843b23a62114440888f227e0e04b7092411316263c8bb897711d2266c3888ed10af2217440c88b92ece10cc0e487470d1e0f2c21f85e1076a0ebc28a848d028a15743928cf91a9a281469a439f873e1c446478333035a21744249335279623645ea830f1b010e7e1cf88d906650e7e6478cac866715e4199839f0902323c63d44818af20e7c0d68711103212049068c7489031c4430f84810af2217438888191d2e2d0c63b8ba50fd222642a482af266a233c6558439141112063888a6b25d2187c240439f8e22187c1cf83d506664ba467284818ab61c4440c8381266a233cb5e81f928a6519a1cfd2e90e22187c388839f035a2174359848119a91ace5d68ed1266a0fd41878cb689031524388885d103248ac76887ed266a233c42283f5116210e435e8481131e23a45098cd1061e2eba240c35d253e2c9c1ee439f866606b465d8cd7251e1c441cf861f17650e7e44d8b5d05621fa42a4871110ba282499a8ce0866706b4199885d0e2215e499a861f16b6337c76e8bb08667323c2bc8c78835b1c44a988c8f0e222174231839f090206b45a58b291bca4cd45c441ad873e118c19981ad25d22f1a0d6c39f066606b424084630872323c388885d174e4a6c4c78bb911d21b445e286b325fa2f220d6c39f08c606b43bc833317a91de60d68b8c890312041cfc1ad0e222db41cf8ce483db09d40f681f903a50e7e3888b6d191e0e7c63c871116da10045ad439f88c61c445b68bb10872323c3888b6d10ba206499a8c79065e4a7c15a898d12be22f466f888b10064ab413487910ef20c4c27880c32a850e060108027005600b41648380835b1c4491588450fda22c435e8819119e118421c832f13621e4476883f50c3e4ba499a8b6d10ba22e4371843303921a3c0d6890119aa0e7c2a48cb892030f2c96186eb1faa24020d6c3cb19a64b0c0d6890191f21874199811691f31c94820439f8796284c37589e313ce4b0c45e89dd17624ab41cf4247848e3242478c8c9108a4aaa42ec7110c3e217245cc6dd2021227695d85511032227cb0c88cf256a4ba41548b2d07a6398242ec71123a6220442e8ed11032233c21c84612ece214cba483f52fde10cc61f8b9f18d6319462d8bdf0e7a17bc78148638a9217c4375915690bb2174637485facaa4d3242ec57910af236462548518dd644e215ec7fd059e0af483f43ab828a0eaa424c7110c3d20fe0d68cd28a331dbca9d422f80a608bc28c482f90e220fa10cc82f10920fdc40d8c3280071fc445080030431212640d8ce4905f32b440dc8d91035161e36b87090b0d206e21f83ff18f111fe23f8cb107ee33a2409c47f186d1f263f883432ebe08b417d44558dc25aba21fc813003730cc21f8c2108aa006c3e48c29263e460c372843522a11f2621f8c2108aa006c4098c330fc61f8459c8c030dca57c222ac813186610fc610854d0a92302c60192ab2f5621145fd91d3109110fe4098c330f92258460a86dd2f26065498f90bb2dbe307461485551816521c601401b902630cc3e48961182a11545f6869b00362ce4af884350dca460c4598c03185221144fa8c0b23a630d43778007126e10fc225879117f65d8c5ca401b902630cc3e48961182a1afc2f7882f003630d437791a91035006e22a8bed0562204c619889b0c3e4cd45ca8bdf185e200c223801b14121e4419789b0905f204c61987c912c2305435f85ef08aa2fb437486a513c2279c47487dd13ba206c61a870f0e2230742358c0b09d230bcbd38bfb25362f7a40dc813186611545f683e1087e112c5fd89671729205e2f785492649204e90b881318422294bde9062902722944098c1d143e418a409c8a520c623645fd845b239230bc44486c310262db4388906718151156539881b102e308451b819d08aa418a40bc81b102e578c61a4817882622ec40b90630f92492490c882e90372fec40d884991ae30d2417cc15000e300a40dc7c914e6206c51b8421249248646109183116630546018c29108a24b240dcbfb11b230ca40bc4132d062f7c2268b9490271bb43758c0b2a1230721c0c89d0fda0e02403c7911d3d1e5605b8ac28ebf21e401784dd21b913ae21097cc87af1f9476d438782ee1b840a143178ebe0e1c1eb831709d519b608881550cda1e523fac80f28e51f6e1c6944e8faf24449eb47d58ba23c421c2c385057d1f3e0bf8bf90d211f1e1d3815b27b11ede0478da08f2b1984174477f8a8236223bbc5b726511dce01695ac8b4b02743f595d88b4316847b190ef0b4643aa2d0c5a51ebe16847b045a58b4a39422aec55d1fc51d2646c8d6f0d7e351a3a3d2030d1e181a3a2c0e501ba3d620cbc41d032e064c82a4197a44202fc20e82bb27ee517c0cb91dd101a604a3a1c26304d248146c0472f940a27844e697fb06ea29d2060c7e5018222b234fc88b0d3d1c5e5608add15ee243c58146ff954e2a8c550890f153d1bf61578aae8293) (q (ReplayFast.packedGroup 6 0x7c8724817803e422a403c01f1b651ea600f910c834f007c0d344d9803e13623c6c01f0f511e1e00f973e8ef3007c3c346b7803e1ada018c01f00611dd600f8ffc8e2f007c7b546ff803e3ba236fc01f1d291b4e00f8dba834b007c0d24043803e010a04bc01f012d1ace00f89028bfb007c2fe4683803e27e226dc01f09b500ee00f803a8cff007ca874679803e27c2334c01f0ee9198600f86d28ba7007c62745cb803e310a12bc01f04ad172600f958a8b57007c6084251803e09422adc01f181113be00f8bf48903007cb15447b803e19fa226c01f17d1111600f8be28883007c5e543e7803e2e721e4c01f17310d2e00f8b92865b007c5b94323803e2dc2170c01f13bd0b0600f8b60829b007c5ac400b803e002a044c01f165501ce00f8b1280e3007c583406f803e2bf2036c01f235900be00f802e80a7007c044405180a2396c81c40519c9a3f02027c04f22361cd488a404f8e3e1e32026c04d0e6e11ea026c6691fe5008640682ce803f007c02986650099007e56c8021009e13bc03680510de6013457988d3162e5cac3f686e5003e188c8258afe80db008445d91052e620132028cae9009f0084027805080a70084028c8bb2209013e02689972bb5013655588d7004301c401080510d06013c026980f2ece2a1c58b8ae91612201c1a58a5f00ba106c564404f91220532026c58715e50086038804f00a6008457980710b0e014a010d80f0042175436086c30099014e0288070809f01c40279767220a0084036807300a617a4be48af280a700842ee86e1301e01bc029807315e629545748697161244ac5644051aece4412026c2c10dbe2c2c9198acb0b560132027c07106460cb4027804d00a20b06bb38abe80a3603c01085d50dbe2c2c2d5923315950136010806d00e6014497485e9009a2c5a028ccf90dbe2baa027c04f100e2334574404f804201bc0368051009e01cc32388070d2e2a1c16085e90dc20b8422d9118865b2b0436f9104864701c4010806d00e615942f49767220a0b06c07841a80e301c458f42418fc2205a038c071301e01bc03986990042014c0288ad9161217740268ac9162e201c1a5845b14be2a1cacf826909022ba427b90b0809b1b940264071b01e01cc010806d083617a200fc01f0dcd0136010806d00e620342f4980f00e25eacaf8931f219e1eacbe3846306a90086029804d00420c8c1e4832d2202485416083e7048211121f3c71114f629642238a8c85834a0c42a8071301e01cc4068905275619e4160432d864600841f3959f301e11341968b0914be2a1c1348440889b014c02687d9088b5e1c564444180a242a4754873321550f9e88083c986462c5c029804d2ece1fb42e5801f159206847bb880f24665e1c3c886e90ab61bfc38b432380421acc1f3832300de01440278071150e2c5c3f696f907922aac72f83810ba50f9e35983e7162d0c8e191866107ce298454484470ef10f9e2cf97670fda4bfc21697ab0b96007c34989970b910c8e19183e70b9611042228a57089a29e2222c441088a297a220ca651562110454543e794c22ab42208a888647090454b836f06462ab4549843b15110c8e54b881110561e44026805106460cbc120836f14825d9cb7c801f1032172c54d8a7714a60f9c5814819aece007c408807100e623043d58e07108a4aac45886dd0dfd1ace01091012f76567cc078ae9100e2a1c3308b0915e6017452f42c180da01c4160832d06a9008601086b308b6201a359d101004300843598b1f11ae2aaa359cb170b975d9c3f6801f0b95008622d80210b3e01bc029804f00e64414bb387ed25fe10b4bd5801f0d3222cc4c085c98e26172435947798cf22a4a3a3c2af208d00860108053009a2b240d0898524665e1c3c8855b0e8e1de4bb3801f0b961c5a3bcc779162e201e46c8aaa8ef3116c8824747809a014cbc3855b2466203c4c281a11176441437fc79100a6014403880732ece007c3d5878f108a22cc21688d70dfd172e0388073301e1eac41d402180a6013437485cb1591007eb7c801f0042460c98f8873086a1b94b1046b3959e2bb456e8ac1290e2c0a33cc04d009e087c2298193040d05362fb814c8cc3014402696f0865b014402688110659174e029804d21b2168c7ae45c980a6013c03780730d3219e402686f52b0e13be56c84818d0a2ba21a5c80d301e0134038834508b24c4218fc4091ac10bf6376834a825f222c4f940d19daa3dc2064d3a50a86481414f8893102a59e4064976502e6022406880c92eca05cc9d28893102a59e42a19205053e178c04440c9a74a17dcab186610bee180c430884b274a150c902829f11262054b3c87bb00fa05fc0bc817d019217249c287cb161e09dc1168e9111923b94097981329e25afa097c34d2e6e1b9c5a496a5091e418c37d81211f6103260ab85f70c06216442593a5240a224c40a96790f76167c323933b2daa209441484ef119204bc2e98e01161e032411693d505fa119c8168bb52dc233c46e78209037237ec54e8725246a44bc28e912685fb604c45988b11a6e11940de980c825f0bf418f812e883710cc64783330e2206b42bc885d1032232446792e90c3e214c21c97ef259e120420d8ce5195a2f546c0847d0919106e46c8cb918f2334c5d88cdf19aa1f9415a8549083512361ae95b7100e22fa240c4810e8e) (ReplayFast.packedGroup 6 0x28bc51689bb12de0ddca37823b0aee02a415d87f1250902460c280431b0a090443780910d8a027c0c280c102ca328c1658b1d07ae484c6734165883a0aec3628549139e1fc4b1e40c1830a010c04884c70fc2004c165809f04822a5454c8cb107ae31f421480c1139e49e44dd93b5275e08ec0548a1c8183024412085ef0d8a061402180131962059450284c710de1d2c30d8617047a26e44dd89a9145e03049da423d8d8a131c3f085490e3615ba0b2c4c710de1d2c4f189e111d249e44e68a31276a186c060c375018102460098185013e0904642816501221d443a680431a1e05944379213197a101438e88ac82cb1b1c2a74091802632142f78185048221bc04889cb139a4874516823d00860594687423d8f621f7c355841f1a1d024643780431a1e1f7c0488757135228b40b2c8ad080a484c65e40918086343c3ef85ef10de186c30b82bb11461cec1ba836d115a28b45548881012215142a683c119d902460218d0f0fbe22b4514921d145a10742f7874b0e76226434d86a50dd2192467d8cf50dce43f2009c185013e0904437869b00261d3c1388a29012233dc0218d0f1a020ffc456409184e228a44e589b7013e004c3a88241047a1d3c01b835b030a0b2c437874b0a9219f46a485ef0d8a4ebc53a81650c2e15bc07483750a5e0f8c4779265299a02b404895de87c7010c59142719a92090404f8013030a09c443783418d8a110a138c04306b621bc39d889919ee17bc49d888122ee1d443a7874b0d36343c68083ff115a28b44e6861704e21f042a683e319da1a848bc8cf71a1e340467d870d19ea1b9c893427186b622642f7869b1a020ffc4568a2d243a1e448a6864919f6226462993b71a124e943768cec802709041ad818510de1a6c13887b3056a004c67b8bbb0086343c68083ff115a28b44b7837707660d0435c8cbc802709c43d9801285b72384a69427184e217bc6a4427184820d6c437873b11320b6c138893a85b7061412089ed05b64ed46a4467d8d920ffc06042db99ee0b6c2a7c0431a1d0b6e1ad83ff20ed09c6120835b030a21bc34d917704e233dc0218d0f07fe1f7c68083dd115a314c51683a512de2a02138c7e10027004c6a4422b852e45dc1ad88ef11ca261c46e89492a0e09c447b41858d5a3432057c2b107fa0d6c11f87e30bde21bc47988e511fe252433e8125015e0b6c4ab8955135225bc698917706ee0f8ca028185074a261c47682710eae08ac25f88da84e31dc413840af8a9e02ba33ec2b107fa0d6c11f87e310de1c046448185015d153e1fe808f0a9e19f2356c6ad1a911c8611f87e10025110e2218721151d1c76516896f0d734fbc62946ad8d5a2e3a1ebc6c5098e1f842a4886f080a22b41eb8a2f145a49e44dd89cd276a15dcad08165047a023c29680e91aa11ab63f08241047e004a340c6bf1425027e6a4809f1a190fcebb49370813f17bc120886f0a921b1448783f30e36027a0b2c5ef0d8a131c53a81650c2d090660c8681180e1d2c61686c520961c8412046818e3a30645478c068cfb17bc158835b0e020f8c4c6898f24f223a48aa86150d5519ee210921b0c7718ec20a8ccb11ae352231ac3590c6916ce2d98849191516ce2cf96e3191632742d988e72f7232aa326cc9d191632444fa8ca48b6749f464c45af93ee28aa2bac8d918f10c8e4009663055a16ba05cc0b90645001e003844b1799127e40a98048047009c01180b506450bee7709005056e0bec8d18b7b093511ae221846a88cb087cbcc4443951e1c741204435a3520f82219c2ab00f50c9e63f85412c29010e21983272dd2110c02197011869010e219914b1a9210cc1b5912d08ce0f2caf484351ae21afc6be80431a1a1b948d290d307ee32ba021c43318e21afc233836b079610d43fd89f511c634b40218caf08ca4322235d1831af9110e46b83268087064c15d804288631b74b8f43278866452c21a96ff08624ea497391830dba212cad5846b0aea339c65c8cd5088651949b38a41064e150485b432786860adc40786ad01ae1f2458683268887110c24f45759096211410f834d094e51f4bad9561217a1ae403d867b0cfa430c38690ca893f001c665446bab5610d49d488652dfe1b7435e918325ce10c4219914b08d6087c1a6849f094e10e4a3e90bd0d720f3c86180a90baa13d44078c7f0f2215d469e8d711a9a16cc6b285ed0d0a225c3118fe12cc915d63268cf90a921a043f0809f0aea34e44de83e08d0334cc0038d568c9b17c43268d3f0c4519362f886eb1a1a451c3f08d7c88d7339c65c8cd319aa4bf447483e1087257f42214433a29610d4b4f86812c0210cc21895f123063b4450f92e708b607c446386bd08d633545fd8cb919a622646628cb314262784326892d19b519366639027188d11ae1e5868f08fa2d8c83487bf192211ac32683f70e6e40da3dfc68f08fa1a146a689f51aa911f623e90d10912413a23ec47d09064102340c7bf0dba0654384884b0d690ace3878891269a454c42f955509ae1a04ba096a0812b025415a82b32fad107e0c1841e893f0d3424f84a3038e1ae2064c50f019121760b9868290770ff45114825890a3a9215ed0d10e3e435208ac1152d31007e00f82bc8007007c0014197803e065a3afc01f0ebd160e00f85828623007c1884221803e08822dec01f0b790c0e00f83029033))) (q (ReplayFast.packedGroup 6 0x3ec71a8dbf1b3608dc0b58ebc846f05c46c382371bbe18c433642378066023402280570e821cfc39e87231d8e07dc70e810b1b5e0b6c75a860b28ad08ae39a8eb8844314e4081807a830b149c0c242178e821cec1b98244833f1cac71a41978e7a1cec14b852f0f31061639f873b0c2613320b5ceb901fe05a639a8e3482cf1a7469e4165853602220b1c66b1d6a012c02b81570a4655ba0b0c0ed01d63ae4742829b0d05057e39c8eb882af1cfc39e86470cd63ad429184fc80cf0a1c1458e850cf23b2a032c73f0e7613343b4851b1d6a19ac267405f8e463b1a02bc0571c6a056c6ff81611bbe04440b38e9902d23af403381571b0e1cfc39e873b08e219b49f586470c1618c475a950b1d61015e02b81df1bfe05640d58dde80af017c033873f1c3a015c74c816b02c6057475e8ddf1bfe07ac2388ec703ce191c3358dbf1d6a016e2d487d680af38740328ddf02b237fc085805f00b6015c3a0873f03d6079c7638dbf0126237447089091262237a04fc1e71b7d019602f805b00ae055c3a0873f038606fc7618d9b011e019404f8dff02be043475e88db11f654b4056c4a91d61027e0df8d9b03d2079c10f8ead1b7e48e46718e851cae0b446fc4065837e366c047805f00ca055c1c6809f1cae250c47f80ad05a2087cb188e84813f1d0439d836b071a027a0a6c1bf1b3502be0d58e1c813f091472b4077900a1bd42d6403f8c22130a00bc19f0441004e009803f0bba15446a486bf0fde1d2c057809f032e064c06a80172c9e5acc25d945518aa5e1c0f7820500ee104c0cf809b83a60e1c25040778bde1d2c616823d00ee185c3428d6105de2dfa03bc9cf139a49e4516915502ca2b1c5c840178e96004c01f809f01aa065c3f7855106de177405e80170b1e515462a978703de081403b8413024d01de0c981d70062067c87a4017802602f401f809f032e1fbc2a8836f0bba45ac0e381cd002e053404f8013007e17742a887ef26821d2c06a88a305fe0b141b78193109a2154430836707d20884677849f0a061714103811b00ee0f640418157002600fc2ee85510fde4d043a5809f01aa228c17f8197194e167c2b28fe90f5611a47c18c3506e221ec4684017813e004c01f85dd0aa21fbc9a0874b01aa228c17f8197194e064c6a486bf015e1a6c62a8185109a21541b383e90442082c2858503023601dc10b80171fd2026c4ea86eb063e306a10bc0830e961eaa0c2c03f0026027c3f7855106de065c0a6d6a5024d005e3a58016824f177440787ef20924ad206ac8a305fe0b1416381930bba203c3f7870d029a3154188945506ce054c8b582172d69027e3a580131a921afc01f80af0bba203c2a887ef024e061404f870d18da345c2e78c55184a5b2400b962f01aa0bd48b596b5017e0f6c11b862b07e10616b888a50813f004c01f874b1a921afc05785dd101e1fbc616809f186e307c3ef88ad145e28b45148959139a48748bc868109761f04b5a80a9017e2cf4bf382d8813f004c01f874b1a921afc0578c2d013e32c464d87df115a28bc5168a2912b2273490e91790d0212ec3e096b5015202fc83c8b4e813f004c01f874b1a921afc0578127185a08ac0c280bf013d08aeb8887df0d7e22b4514921d145a273451789590bde1d2c3478fe9002e185c37484bb229a5ad43e080a920f22e3a093c74b0026352435f8127007d06165c882b117f9005e2ee880f0aa21fbc2e78c55184a0bd4a2a801722d64d040e38f68824f604c057c5dd0aa21b94b9589c91bb6515462a97870e1a07ec102868f1fd2459c24b9118807f352435f80130e9630b42b2803f0dca5cac0928127186a339c11f85ef080634b417e89e313c206144ac8841163a32bc0578492830b08fc4f0896f149e32ba093c421186a339c84083cb0806434a092c043171d00fe6a486bf0e9630b4009803f024a303c69793710fbe22b45b783ff032e3232092c0131a921afc01f85ef0e9630b439d822b0fbe22b41fa81251682065c05f8185043e049a092c54d05964dc420391b517fe04940c9824113c508ae2a68d490d7e17bc3a58c2d00261cec44c8c3705fa278c4f089e712de27741158b910fc6471c5ec8c730d120aec0c98320857730dc1ac8b9114a232c452383a5280908ae61b8197017e32c404f818519d2541c5ec82712d0231ca093c34d068d00fe2f78a29243a00fc17e8d2e807f17bc514921d024a45dc516896f007e049c5b78197017e3234115823b04e22f0ca83897f198509c61a182b72ddd08ae0cb8c8d0fbe2a0462c8d45076a2f0c9b28cc2824f5e5c514403f8bde28a490e8125081200fa092c2fd181d00fe514921d2d3a1f7c3a58c2d145a27346518a2922ee48744b78a2f12b217bc6078acd047e0fcc17784c5097e049c1388123024a0aec6468d310562501401f8a8120f221f41d2808f04550aee0c98321178657fc1578cc320f2087c209966c84e325bc1bd835918b1049e09386870c31090616584090cae46d49978b9682cb06140cb81651fb233a20b2d37102c908f661b88d917fd061623f881282cb10145af40c191322692057c337066a0d5c3f1846d07765014057898d098a563a01fc6c7007e59641ad8c0e807f597401f409f869a10a410f8346802702446798013192a061404f8241242631741ac863b1a961b243f0854910de333420283b52eb2) (q (ReplayFast.packedGroup 6 0x366c75c83030252196c74c836b1d86085c2c582eb1cad02c60008dff1442191ca6e891d008e015c035809f1d0a02c475681f91c3a260ca91981706d60edc30584670f9e3a62058c0f5000237fca6e810902260ea474c8e6f06362b9c0a78ecb0522395a04fcd8705260a1c14a828d1d3239bc7658e572a3e08b43ae89db150a0dfc03782be8097004471a8999123a00046ff804b1bbe042430995c68113194478c406781ca06cc6cd404b8072267c4cc80111c6a012c70e80111c6a06dc032c72b1d85012e48f80011bfe011c02b87410e7e3c4408683bd0c8e194446d8ec71d6a022c049808f1b7e366c2e280f101b2081475681491cde0c6c8ca8e851d9603ac14a806a8023267c01c804b00ca3af430980111bbd01964d3895100be268c47f8999133e00e40008dff008e015c3a0873f00ca3ae404480db01fe03cc07c806b1d0a36fc6cd806705260a34058808d1cde3a6472b82cb11b61f6c0848dde8113019475c817d134e254402f804b0c16267c4d580390e7a020c75a956b1e31020e4cc89a7000237fc02380570e7a1cec29a8c49050601ac07180ef1b7e3a1474684271d9501960be804b0c1652fa02fc0011bfe1cf429385250a52147475e8eb91d963ad40be81010efe201ca9b8e6f1d320a1472b404b933224740008dff0096130c6ef404b933e00e4008c0011bfe011c3a0873f037e06ac6cd8e1d011e043446d40018096017c76380111bbe04440008eb527d63af438a805b83863b0a000c04b0022377c0f38dbf08e2191c02f8ec703be38740008eb10e7e147402d80dd0299004602581df1c3a05bc0008eb100721d0439f810b03ce36fc022809311b623744cf8909030a3af4032860b0022368caea85351d7255c475a401180023ac439f80390096077c70e810b03ce36fc02287410126236c4cf81851d7a00444da873d0c8e19ac78c8eb480bf07ac025c0011d6200e43a0873f1c6a017c6ef804b1d8e080410181f71b7e3ab470e804501be024c08597d711b623744998909302e10f4a7a405f9c6a00047588d870e7e1cf439d811108e2191c0258ec70cce080410181f70ce619bc3388ebd1b7e3ab470e8eb50a4e037c049827d135a26744d0890b099a53d4538951b0c160c147428e6f237a0ba42e0404b8e4a38d2000c04b1d7a000475c805f1d8e07ac0b4405f80023ae4025871b1d79012e02f804b1c39017e0008eb901123a1439f81f7023207d474781f31d8e4fac75686471b7e3ad4185954b0b3a01e2025c04b1c6a000475c80830126017a041c04b1c6a000475c808300bf36fc100805e8107000475c80891d0a015c39186f71d8e080c756404b80023ae40448e850e821cfc39e81df03d207ac0f38e1d1d5a3b1c6df8daf061601140498eb501964fac48481070222237401a8dde80030224742853900023af40258e3517ba077c1418e1d03d2079c7568dbf0616038404980c5121626744a1894d023e39bc14e8299053e3a6472b8ecb042e055c2388dde8097022474280eb00023af40b98539009611c46f986911bbe3874305848a8097000475e866700931c9476340018a72020c00080350066377c6cd816d01fa014a000c0011d9614bc0448e85052a027c71a804b0091000604f8e3501123a146c38165000239bc0b18eb502d6012c149828d1d32395c0b8822d097a2a141c4811a82d7361c39e8035006e2c140b58ddf1cae1e0401683172b59012e02580eb00ae1cfc39e88f511ca24e44d584fd0c8e192c2388ec71bbe080c7568473302d05ae01b80331cae38146cd4163895a1dec3ac816280030a1c0004165813e059471a4163a9521e0c11992d3059d047e3a0873d02c5020e0448e85013e38d403f80830506047c765877f1cde00040b2c52100933ad425693ad0091058e136830706123ab40ff8dbe823f0a0c07580570a5e0004737829d1d3212140cb89af2a3100060758057000236fc10080498e3e3b1a000c0490e821cf4184826d12922534472890b0002031204fc53917ba04040ef8e1d050605bc0448e850e821cf40f481e71d5a36fc070830b29ea242c4a689af04da39bc14e88471d32065c76540898e821cf404485390206047c74c809f1c6a05bc5ee832d1c4e0a0c7658e6f02c63af40cb89ff129209bc1d081e91d59058e0b19540813f022408f8e9902ca11c46ef87371d7a217474782830542387404f8e5682cb02240b187371d79058e0b9885d065a0a0c1508ecb0456395a08fc2a7044102260448e351d72047c39a8ebc823f022471a816b1d323ae402b87410e7e05cc29d811f1d960aa474682e11b7e03ec0228d9b006602340b1815508e2041c6ef82db0c161a520b1c73f0c8e199c3358ec71d6a37342ce954a823f05cc07680570e821cfc14b852d023e395c15080531b1e03ec6df8d9b008a00cc7a8808d02c6236c0838154823f0a5c01b81631d1e11c470e8ddf013f047c10b408982d63a6439e873b013e3af429d8679011205947658eaf054239bc72b822b08e207a40f38ddf1d5a36fc1b9830d070508ae01b873d0e76055c0b184271365027e07f816f02d63a6475c80570a5608ac71380531cde0a0c15482a100923b2c72b8197006e280c03580e3013d08ae39f853d0a623b2c75a819713fe26acae981eb1d8d05ae0b882a702d601ec29d822b267238d2115c22b1d7905ae75c80ff01ea) (ReplayFast.packedGroup 6 0xe46ef80011bfe009c4da89292ad62882013c0111d62012484e8eb509ce009c02d8ecb0a461cfc39e84fb0b3e36b202dc04900223ac4abf82cb01fa00e46ef80011bfe361c5008e5700b6251448c812906e63a640bf866880b700e46ef87410e763bdc82b8e6f15ce3a6201cc039002202b201cc04900223ac40008dff1d7a00dc02d8d9b00be3b0cad48eb50a4200e40e189b51c6a24a4788806080b7016c01b804900223ac40008dff213a06fc0d98eb51c6a387429087d50071017e395805f1c69016e0088eb10c6e3b0c0cf805b1b36017e0578037006600046ff80470e821cfc086808f11ba2484118405b80223ac431b8ec30e5606fc71a40378c8e00da025c0fd0b1212b4994959b0b7216c4172809c806f01240088eb10002017c6ff4033809200447588035006e00cc6ef8e571b3606fc71a804b1d7a016c31b806480bf193c3288ec70eee3ad202dc0111d62012401a8ddf006e395c0198d9b00963af42c4873d160a00046ff909d15de3ad46dc865115c9012e07e853902f218c41298052809301240af8e3480930044758804b1d7a14ec75c80011bfe011c02b87410e7e05f402d8e1d021a017c6cd803301d2023c46e88db122623ec0248dbf01e6014c141806311de377c28f954d283e379c75a4049800237fc086804880c71cfc3a080011bfe016c70e810d00be366c0198047011e23744a58eb901d20044758804b1d7a14ec02b807f050623bc033852d1d95017e02f81bf1bbd017e0258ebd00be182c031864700223ac429d876f0cfd018e00082271bfd017e0088eb10096554c75e405b83623ae43968ec280971ccc75c404981c6004475880011bfe011c02b87410e7e237402089210b3e168c0a58eb50c8e4ca2020c7410e7e4c2201cc73f0e7a194427e40118e7e1cec00880411d7a149c0c284cb1bbe012c0208ebd0e761cfc0088527099a183c76181851bbe00046ff873d036e3874086804900723ad2024d5030ba2022201cc0490022010475e81851bbe1cfc39d852709961594266860f1d86070c71a80011bfe06dc70e810d0072011c02b874107ca14cc8658dbf0bd2366c77180930206237446d8e85121223bc47d8563066211d2024c01100823af40c28ddf0e7e1cec29384cb0aca13343078ec3038638d40008dff036e3874086873d0b3e002475a83e50b6e36fc763864f27d90106008873f0e76012475c853f00b638d40be806900923ae429f805b1c6a05f40808053050601046ef85290a3a017c7658eb51296201ca9b89411d32085c72b405b8082377c0248eb90a7e00046ff805b1d3205fc6f7405b8082377c00880011bfe1cfc39d805b1d8618542668769281e089c2948eb5074e191c76591951cdd016e0248eb900221cfc39d80631b36016c2b284cb0a523b2c035848510523a12035c73f0e7600440318d9b00b6159426585291d96012475c857d01ca01046ef80011bfe042402b8d872ab202cc1b583730596395c40f83f880b703940248eb9000237fc0208ddf021200e402d85290a3a3b2c75a882907ca3a146df8485098237c2031c3b30082377c0248eb9042614fc01c80570376162c85b8e1d0b3e018c02d85290a3a3b2c75a83e5105236fc5c18e5480b700046ff804700ae209402d8e85052e20a47654063901e361c07580df1d0a36fc41385b502e9016e0008dff008e122473c40498082377c008873f0e76149470b84cb0c2a15a47618d9b038e1ce471a4041802200e439f873b00823b2c29484cb00b638d40248e99009600046ff804700ae1cf439d83031d0a0a54075806b14061e5a024c05b1c6a1cfc39d801100823b2c29484cb02f200e40008dff0e7a0a5c0318e8500923ae429f81030d06389c1508e6f1cae0a143cc8a0312a5016e39d873f002201047658529099606fc6cd856d00b501060bc80110e7e1cec2a1804100d355b42664063852600046ff80eb090a54aa030c1b71c39012e75c80498ad2159c6cd81cd1d8501060bc87410e7601a4292851d1d723ad41968e85008238d402f8101129654dc4a08e5704860b440a6404182f228940244011934e267c4d0899912a2241c49a891d002238d4020851b00d2018c29385250a52147475e8eb91d963ad40258e8500c2377c03380f701fa36fc6cd84752a7e0c14184859f0a2639ba030c91f00c1019e0008dff0e821cf40bc86611b123a64c048e6e80c300046ff94dd0252605c1b583b52a3e3a62025c0410a523b2c29288291d7101060088e35133e247c0008dff00963af40208ddf02f2018407580ed02c2019c7428eb91cde387418187c71d3101860208ddf007226640088e3500963af44d08935000237fc023805700d60a0c0308e8505260a3474c8e57071a4af42338b1a80c300046ff804700ae266401c806b0506012c75e80411bbe05e44d086831d7201846df8d8f0a863b2c92a82911cde395c18d814e80c3012c75e80411bbe05e44d188ff133e26ac01c80611d6a020c07d890d1b35018639f873d0189010601c8999002238d40258ebd134224d44cf891f135600046ff804700ae1d0439f873d0212236c0458a210c8e018403580b1013e36fc742808d1b3603ec0208e9906060f2475c85351d6a03162d184fa808300046ff828f0512010472b8e6f1b8e3ab2030c0111c6a266448e89a7128e00046ff805700c203ac07280ed1d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c5c04197800e2d6a0c2c00719b505f60038cd481a70644069879482f7108463c416f841608348de8e7282d720cc29b8783053e570c482802d0ef905a6444800482cb010c5ad82af05622ec4b8c8c7882c71c240ca930082c308248b4831482bf05049b580a50c79055e2a0810100a5054e2d98ba6829b0d8411c824b072e0a7424d4149817e5fda09cc463176101ae0358fe31fce192c7ef4113885e10941aa40ff859a0e1207dc2cd06fa0afa07cd413251220b2009c0131af9022639d84c70a921f8415885ef11360efc11f813913da5fec46191f8800f5eac021842d0cca460cb9880ff043e5c0421f81130fda03e4349880f108a502c0a4800707fa2d945ba8b87125a1cbc3778088800f010c216866523065c0421f821f022603e40038d4116ea08fc80987250e6e424420b908e800f10b4bd580430cca460cb9880ff2e0210fc10f81130fda03e4407940b02921a4c4228a5d01f6340cc0187f7000e35f207dc42d0d2621147ca8443300603ea0a4cd3d19fa2e042688d64823f35246be93271abd044e9449439094d03fe3328415192210b48c18ca510da5eac64097310682327207dc6231a1903e6b9897672f3e10fc07c8043085a460c07d80ff1a3e344c5b587211a4903fe216918300865e7c21f80ff1a7a359466e8b8081ff10b4349884523065cac35e80432f3e10fc37680ff16ea3504c0180130fee113c2258bc481ff17643498865108a460cbcf843f2d3a27d44f18b8705620ff40009803149611aa07dc42d2306010cbd580f9113633f46798b6519d61534b4e8d0313c61d4c3fb8bb881f31054bd5842d1902460c32640f782a620740d283290cd619d416182c081e7425c84440f1a0fa1aea077c2550072014a01ac159006903b689b873920e902ae40c80aa81d7176ca1996a33025011e1e383c500a500d602380351af103a62f68a2b09ee1a148e640e78ee65382072c7510f39038e0bd8ce281bf064c0ec40dd8db249b2064cb4120c60ff401f404b8fde14ec2a18592806f0d440bc80730d0614ec2a180370c5a06dc0e68c9721c247a402586e72f3e42f40bc80730a760d4c1a680370c5a07342a183510d06325c0db90e123d2012c37393032f3e4a246b18143020e46f42838647039e087c70a851b1892119c3cd918b1cd6032439c8e691c4503267358d631c2a08a46e480c92d5a05746ec8ff881933efc78d8fc31f9e0b547dc404b8fde165a01bc17906a21a0c0398543192e00dc91f868f0c424f0201bc35102f21a0c1a98c4900e6150cb95804b01ba1a3c2838a1f043e068401b80c880970d4c0bc83510d0601cc29d8543192e012cb958cf101bb03141a881790d060d4c62480730a860684b95821f01ba1c4c064404bac6a172201bc3451fca0d345a082af0e261ba410f832f07d6037c7738439091e114c025803f006e10049388269229e361206fc04103fa064c37d83788193249c06440dd82f201cc10f845b119a11c43478207028206d4065d0bd0f35032606880408043227c01040c58d1a1a2c03940b58fde3ca2027c04f20b6416482f40b3932a102a058c70d015f143c06495c8815b474c447841a813f1e3ca23878881271b342644091837a3f6a046cf27222d022e5d08fb28113182c048408391362862035c1450ab900e643c8038804710bc011401f90b2007a034c02d093d019e2a993fc80cb203463f4063819250b2030c6ed20c9017e2298ca080b705dc5a2405787220982025c04b0e621cb4826404ba0a21ce4881404983a61ac40ee4041a1ae34b201fccad11a632ba01cc4e30f1a1d9201bccab168210046c040279cba009a019c84d0d4d009e8568e5d1fde0e9c86f4025805a0972008c5890a7203f43fa85a480031cfc3a080011bfe00e46ef81090066011c0128ebd006e08c449088dd0116004475880491b0e1cf4013859f00123ad425685bb0b6236fc02580931b3638742c4957f213a06ec55983c1057201ba013c73f0e8200046ff80391bbe0424019804711ba24540128ebd00223ac402485391b5a366c01f808d1d8636fc2c295a4804b00e40248057008200946df802700223ac47058fd280af01040128dbf00b63ad40138d9b00223ac402480011bfe015ca9481e10b0a38740f78ec30f6e3b1a020c049004a36fc02d8eb5000237fc01c8ddf0e7e1cf42cf85bf1d8e195428089b512522882012c73f0e8200046ff80391bbe04240198047004e366c04688dd1242242446d805b1d6a012402b80411442537423a864709e60c14306828304ca39bc13c814f004a395c04f828f1d0a0c0c74c4041800237fc01c8ddf021200cc02380270082366a02dc0271b3600046ff80391bbe042401980111d62011c3a0873f095a012ca9c864700b636fc046925880b7017c0088eb1095a009c6cd80490cc63b1c02595390c8e56cc76180f72bee159402d405f804e366c02480111d62012c6c380db01ce0374afb8e851b7e15ec05082dc80b700e46ef80011bfe2884490871924ca38d4aa681e11c39012e0008dff0072377c08480330092011c2cf85bb1b7e010606e808d0081009e0008dff0072377c08480111d62012429c80571b0e162407e80270c16017c3238dad0fea167c2d280b50fe204ac02d89131d9626ac0308eb503ca012cbf540618e7e1cf429184fa80bf009c30580011bfe00e41138dde804f) (ReplayFast.packedGroup 6 0x279c4ee81e10c8e5d9c347880d0fd2278c3f6836b1132010c07c8d4114ba4f846ba931d105e1d1c1ad836d02a6108484741e18c8e5d9c347880d0fda0dac02180072392057421c80f91a8229749f09405263a329409184211f5241ba0dac1df25fa159444c89e713ba0dac0f08d7d13ce27744f08c711b060d6494d882f036a32ba0f0c0431afa31c40ae929b2fb632ba0cbc73b032d077e0d981df023e0dac0cf41df8fe6077c0f095e112c2047c69e88710bda0dac0218b8102ba35a439e966b18c907863f996f9087d077e08f9183084232720e3c8d7037d04ae9118dda8217042c954812a832f22340cb41bf811206ceb80843e834b001c665419790de50c20bed3a318d1058e37886ed1a99047e08f88d701121fb40be92f2823f06cc36e819525de058c2188d2d2f26058cb838d0d0bb2151c08f41898ece1db43d3962882bb21cc3f981de82af1824686412f9a822dd464896fb0562170ca02411b9a3a5f7482f410f82e6046a086c8d70111038608680e10126236415a8857088e4a7c4c6895f117a055c0878cd5100609a409796e5062613c466980c313d2299c660415781c2043442b929f131e23a404988d90d86287c05681bf19a50436049810d02ae3194361857918ae202450f845b300631848e48881032e31aa0abd7bd0125043604997bd02ae0434070929f13ba28cc4c788e9088e024c50f845b23920574197830f1ad235640c48d2882bb087c22d84a31c121094851843f1fda4dc20abc57901250436049815708520432080d75b020240b20abc0e1253e263c4748093143e5ef42bc8b7d170206245b540e181260fd4200810d01c1052e11182a502ad043622d821f23921e6cb7984a307662e2459f832f2b6d038645588a70126236408680e10f6a20240d2810f13c202b40ae8c450be2020a070c14b021a23640e3873b106e337c1ff88d90802024c0f0885704c603820f0c3af19b5071e08688ab114e024c46c8857021e287c0568cd30be2020c4f081bfafaa33020a5c10d1156229c454809311b2279c0d281bf0296215a0dfc10f0f7a20f450986a50dd2287c99a8cd0834b1ee4404810f1426057650f80ad197d052e15a88950f86052c440888d2456287c0568709197e1534667414b86ba100444a8843021e17bc2a4854d199632e4660845516b5043e66f8cd50e124cd2086c40107fe229c4548093101a236415a88950e7a200c42b835d088e09a444580e113fa1f0c42192ad025e043c3c8829702190386223835d056a23ac4bd831323ae0eb41d880e105260cfa087c48d16b50436223835d101a0ad4056810d076225e44af831323ae169c197973d16a504360ae8653021e0f0ca6d814a812723644698ce711a60ad418283d5114a0fac37d835d0126360c7d3873d04d2222c10f81a51152229c1ff84011156071c21f810d171e34343c883cd18fe0ecc40783ad1a5a29344bc41a591a622941f58b19060a0f5437d80931b06087c44a929f148a0c3c4c6898b07660cbc4af88bd094e10948318fd70349024e45283eb06ba0c141ea86fb11a606fc0498d7d0fbe219c0e386c30d9a35c4bf68f9a838f0d746a284c9087e09445c7409391a62294b7b97c5069a352413d8093168106fe40588a507d6234c1828d0d0fca1b3c6a2843f059a06fc6be87eb2dee1e7c3b294150ece0d4c29c814f008e5a4493f84250cbd06fe45283eb0fca1b3c6a2843f06ba0c141ea86fb11a60ad444a873b10ce491426483f5171e31fcb0a8327043e1e448168047258a02ec6968a1d2dea08ec4f6875483131b0cbea410d888e0d7446c82b51006450c45f97230d3e09a4956815d05260f0c08689fd12fa23ac483891f12560c4c0a580e127ae01740c441a592ee0d6c40182b504d2222c522830f26de4ab4097925706265df414983b9021e038432985232d59065e27b8060830b1bc44e9417d859a10fa0bdc73d308105960ca954681831cf440080c08113001c0d286e901121b8c37286dd199632e40be8a0513c605ec6738165038d05ee00380890dc6332c3728cb90086065c36e817d034a1ba450289e324f20efc66d87e906d605943888cc11e1a337c44785cc8113001c0df817b06b202240d286e9000e1cec0c2817d1b7a332c35f87110e1e330466981bb911a33620c2c0890e1206920bdc007189502260038ce702f631e4021819707fa06c46658165263e061456d884b037633042188bfd02fa022465c41bb8086065c3f1873b000e059440280c119ba05f490f8cb882f70f5445a817d02f619ea0d2c1a50362001c0d28ce7037605f4665817b03c2112462541e18856312a0bdc00718f205ec0c9968518963cbc5d841a5837605f444c8043032e001c0d681a5198231e41ad976719965a744f089e713ba501421c87a119be20bca118cd2838f001c6658cb90086065c93c83bf19b621cc3f987e906d6071c66f81df8b9a588cb4841c78e7a1ffc67f41bb800e5e4c21881950dba334c660977f038e1bc40dd41c7abce5dfc65c86cb199506fe98f8cda8377001c3478b77227106d6275863a8367065436a41b190ea001c3718ada833f067c64e817d11ae05f40038fd51ae2010c46a845f1aca2e045e4863518c90696230842103265c5c1f687d310aa45ca0cfc00719aa067c00381a51ac906ae46b8d70834b0ff41ad8fd518ca291c70d929a833f)) (q (ReplayFast.packedGroup 6 0x224403088d902c602240d88a6b030a0a5c0ae805d202e06944ad800723e6097a14bc85503264ec2030c17b111e337c147888114d6323c66a8cc10d8613dc4008060852b215423093aa851f22441478cd305272154b52428f912223640cf428d8b5e4752144c0710b350a1e40587eb10f21d94bf5814f2c9a5d4a142c787069a2d22141c50d1b7109f64518193021e082213dc54302fe014a13cc73720b909be50f8054840305441378fdd1fb607dc101870f0402015423382790e6e44648068f6d1e0209ec141835111fa431213dc27b00a909e602a8e491ffe41747ab827904f71dd413d90e705e6104c0ec427b8946129421283ce84f3119c141835111fa40ca137c21f03d6508c02a426d91421c0c1ec4265883213ba130d10722423cfc89d82d52131037644a9376800b001406e40c9800a032201fc005007d0126002804880830014020425f800a1b4210cc005043109760028ea284ab00149e54253800a1d0a128c0050e91092e002909a8493001412f4245800a0faa121c0051a4109060028fe4847f0014831423d800a0bda11cc00516cd08de0028bea846700145a0408b800a022a118c005049108b60028a26845700147cd4229800a0f7a110c0050d61085e0028eb2842b001473d4213800a29420f7c0051781079e002964283cb0014b0141e1800a2f4a0efc005259d071e00292be837f001468d41bb800a2c420dac005189906ce0028d7a836300145c641ab800a342a0d2c0051a55067e0028d5c831300146564185800a35ba0bdc00519c9058e0028c6e82bb00145ea4157800a36120a9c005086d04e600286e6825f00146a3412b800a21fa093ca17041d049600293cb19c9043608684670d0a1b340708579023e5ef4c018b6d239222040928c6b18ae05a463241258c8e004c43485ed112a0d740928127068a3e440f789e507ea1eb468f95271ad1049e5df952717a104961ae86cd10d259ec26483f5043e1fdcb798b28823f116c09c410d800a22541f5981311a61b34049835d043e3f944f28457068a109421484a5087e2d041d99371152228b46be882f2dee360a07cc381173d0306166814100de190a044c0051b0101560029812800f1fbc4078006808711c4103401382c6347c3758d18800f4ad402a8126800b001c50f8013008600145be40078026010c00380c1011203e2060c8d7018103e6b808b2e81830494009c013018203e4bb38d48821736c479a40f9aece004c0028a1f1a69030600988bb11ae06c40d240138216030400286e52abe10fc009810d219e03e421c969d13225012086d55f087e21c404484030dca203498f921911e2329464c870b047e322cb4e89e112de4fbc61f40f980862034bf180f880270304aaf843f01121b94085860b263e235c009410b8182557c08f843f2bc2067a060c0c1000a5c0421f811f1a9a047c0cf91830842327408f810b025626344dd8cfd0fd2182c7ca810d0976565468f92e90355043608f810b0256067cb53823b021904ae94d8c64821b0ac44388403131a262c4ac896f05ae121c527410b823e001c0448bf681835c0406040f9835a3462060c0c1021a10fa060c007018202245fd40c1887e03e439088710fd215242f788990c16001408580c1025e047c8c18d37263d0306406872110e215242f788990c16010c097815d018230fc0958caa81831fa415881ad2fc634640608d58825f287c6aa412b8fd24edc779898b2536054a085c7ed0806010c6be8c7110e605746c1873d276e222c779898b12e62f5c94d823b195e06241b740f9800a33e40038a1f02ad023e97e81e713c500160df81c703be06cc002812b02f65d9c37586470086023c5ba861d20962d92047c647037e071c0d9812b2ece1a3c406836b0fda010c002874b01f2100c11f808f084218ec342908e811f06fc0e381df113217c40d98005032e08fc201812b025e191cbb3868f02f620341b587ed00861d2c07c86eb18b61a1484781cf037a07440e4823f20023cc47c99019011e08544b68573021504be08f976702f63e54323868f101a0dac3f680430e9603e437590cf116e10e41fa8421025e1a148258e7f213105ee406836b0fda010c3a580f92ece1cec37586470dca486497390cf0d1e0fd421c812f0d0a1afc84c823f16960d6c0d68b6b03762cfa095c00503be17c444c8043171e065c638400583be010c0bd80051a1a04ac2018b8e8257077c0bd800506d617c437586470086047c3728d7d10e6597c2708a83195e0d6c0da903f1b06145409597e925e21c4c69687910a9a200427b83d1225e1c9c691412b8e7a17c444c93c91a9228340c286bf13a204ac69641b586d617c444c864700865f142e68ef927923524649868f110208ec35f8efd12e631c2002c36b0be2191c0219767036a1a3c002888f0b9a350452e93e11a061afc37292191dfa3294b358c68800b191cbb381b50d1e17c444c80050dca4aac90c931f219e21946528d4127c235d421c835b0d7e3bf444496ea800b5d9c021811f08de341c7ca8889000a06b467541b580862e1c43992ab16c905ee1b581df008615940da8b8723065d9c2108b7502ba2d2c4388b8906b605ea0dac1df25fa279c4ee89e1139a278c36085651132100c0da976703c207948c1842103ce0d6c94d8c5b105e31aa0f3c7e919561d1c0a941e58aca1b0497e89e1139a) (q (ReplayFast.packedGroup 6 0xf409180a70366079430c89cb146a055c44286f308a1029e000803d027601cc08081b7039a0174019868f0922123c52d8353059a087c3f5878d2cd21d9c3b280ab09ae53dc2408c970c0e0814053403d88b60d1412080330002123c075803f01260d3411982af00ba08f4166849108720cbc01e8399048a055c42a888d0de61dac8a78269011100ce080805d08b60d14000848f043e0d341a88353059a12440a093550dae1b841ca803d1d22091442d885503da03bc3f58085027e392c0198be1205a2084087809d03a607f42558d150ced04fe000848f092205041ca8353069a00f4077935510b6040402e821f09ba18a436f813f0322080c0d381a10c0d040602e845b069a0d4c000848f0922087c3d4814126aa00f461d84e50f25017622d834504820004075810100ba00fc11586bd0d7e024c0c6818482030d341a98001091e12440a08395007a068c077405d88b60d14120800101d60d3421c832f046600fc11582b1012601740b981850bfe5fbc080804082e7058c44386ef0bde453c8ba82530349017622d834504820004075803f0126055a000c17308ae114c22d848f092210e4197834d02ba01740448001019208fc119803f055e50144c68959259a06ca02ec45308b605cc22b815d069a0cbc02bc0c900ba00fa000c45308b605cc22b815d069a0d44a0a879f00ae04bc0ab843f10e200040d2843f01920914443803f0dea288a000c45708b6114c0b9815d069a123c9d28233019200fc122823d055e00043fc40578f3e202c3f58061050e392cad8884f2c46015c2d8878a82e7115c229845b023304641204097812e05ca0d3c47103a506860b6821f05360bca04bc097087d05ce10a843e824b049412a93dc82df01140ad8b1b246a24d4294891509863eb20a5c2ed1ff5051680798071f6d001e003920a81eb05d44ae409b832604b410f84532d4a104c36983ef01ea069c3ec836710c2176c90981451f46081c2e284b901361b8431b96948137104c09c858f013505160c9812d043e114cb52885506ca104c36983ef058e03d40a5980d02a20b04789855881eb04b4229819308260fbc16387d90da65a941b3836510c2215442695e3043e176c90980f5028a0834103816f0ce211ec0a884b902e61b840f5417382721d7c31b84d503a65764039840e82df1c4c13684710db61274b2581d2828b2aec06c412d80aa04860038c4081eb204422e81932c2e215446595dd00a90146209803e804f048407a834500a2009c37483f511a60574212843f1446221c12241218826014401f40f581ea0d14028824108260466070803e81eb01440ab405d861e0912028c48f2392227c0138495043e0cbc1fa88cd0af210a4384924f101a578c8c380652126034402e8051028a03d40c48089061e057207ac7e701ea2e9c6558c9d0dfa322a07ad13f01c22f245e88aaf177d034661f816301c22e7a02ec1bd03ee0172028c051040e1ce418a88271cbd0246429884530ae35da013cb6d01ea087c24780910416060c013842907ea0d140de868f047a08cc12096c301da171c15784130bba00fc07086fb030a218c0d54091804e087c0688e8f012103b609080ec81a303440b980f5843e123c08d841321cd034610f848f041a03d4013821f068a01ccbdf80b5901e178427f40278342123c10f8027037a073c0e8820b041a054407a834500e603443038f13018a02d45da40d18bca04b45da4027884a087c7ed848f043e0d141a88027018a082c0b7815110ba558c41a40278372068424a848f01a206f41a2821f2d8602bc8c38fdb2c9e03147ca8027048903460dc81a1023206f40684103820642320d0c5ff032a1aec2b0915d091e087c10680f5068a0362068c1f303ee123c10f942f05523f6c9f585431da614fc34581a11f2a034402042a982a201ca140ce75030a1b040d5400f801e0dac1c680351efd01a602a8157052a35c43618193112a104c9978d272d4a114c909905517ae31c421f885507de1b4c5c7840926e20ab43f38001145e28b45218d2d00d2360c7d3828104d203744f786a320050a5602a819d1a4e172c21f8d0d033a4cbc5eb834b0d7a104c27781570fca225422992130e0e0fbc5c78d2d055a10249b8854710120a52076c92701d90a9e2f08504854b0d3c92d42a1ae9e1ada00fc60300e2007a14ec6cd0d8634f207cc0f9176107ae0f591bd03a6163c0eb429b83a6162c0eb4299833a04e211fc79b08b608fa14bc54b02ad0a5600091f681cb14a407240b98ffa4cf405c802e8297228cb528413109a21541ec879a8203058c443821f0dea20142ff870320c20624224835d118a28f451d89c312ee040427890c1032a57e40d587d1258e030c106820908ae05140ae83b104c609a49bc80888203058c44388050dea1c0c83081890892231451e89c3285643040d5409788120ff40c44065847a067c14982951932067c630835d00ca10040708bc708b246148e488811ab25ef42bc87f71a9a3464212902b0c4d019640682951932067c5be814b08520194b0a8101012e11640708bc6852b067c14982952bc6357a14ac8d3033d0a4e46c8cd282972df4211829301d632641a6814b033d0a4e5be834d033e327c4698d5e829708f40708065178e052c2ef428f8cba067a143c8790c4901863cf828680bb01443988026800f0a4c14a828f111e) (ReplayFast.packedGroup 6 0xf1c1ca807909b5005e1a683510002087c2509561014d005603684a0801f00143f78009069a0d14000821f1146104ca2695e32d26064cb5280172bae0fbc0eb884d28921ea43e991bd01aa0c541034005800a00dc00780270002228c004834d043e04e414c936d03520fb4b25884d10aa074c08a879a801f00c40028009002a1c0c0074015800a002400a88bb0002087c34790e71a9d00c6018802700120d341a283530002087c106820b04ea07640e9813902da044402b8154806300140048195001f04e401b4005801e000410f802709420d44002819300bd001601c800f00e614cc29c802700f220a4000821f0942002400a88bb069a00f409c8f95006200d41008981040e1d9404c800504c209e445d90e6807b00e400780730bc2009c41188270002087c1a6834506a622840ca8703013a0c540d382068073003c03985e1004e01e4411882700120d14000821f1fb604e44508315032a0832007c0271046209c000821f094200241a68353010a05dc1428139114202740074015809200540048139007200241a28001113e567c01b868f022e00f2024c015068a5ef45eb4039802a0d141204015868a0d4c000821f002a1ba401c804900af065478e820c809300043748027069a087c0ca820d041609d40d34039802a1ba45b680270012087c01c803182721ea200ac031004e00e4024801500f2325c23b404980720d141a980570092065478e40578072087c3818606809300e40c688a1004e087c179800f0002087c0db8703041900e601380010f360024acf8231069a0d4c10f8139050a00dc18188290bc214e42998fdb0c0a08044c08765006a081c0c981571a5a34346b8829719522de201ac027069a087c01a4037843e009c1a68be71fba03b401b803584ea023a018c031006a002410f80270d1e00e43d48139069a0d4c000879b009202d41088047042501260138009043e1a3c01c87a90e0e04e201cc009004e0d4c000821f16da1e6c38281391fba17841424035806200241a6821f0d1e00d444f95e3007201247ee803d90520bcc01e4049af7a04e201ec21f00122db4013804900021e6c1a8835300da032c1c69283108a560c1a68fdd0a720984bde8f948073187411c8401048d00d601380010f36002410f87a902721a3c1a68195006a049c0b88155182e069a01ac027000222841a28353043e028406c96870ac20b7402e4031804e00c401a800906a6087c347860501c24b542f4853900723fa4af182468073002409c88a10d36208c41388292212442c87d82210d5e402c16e818b029624bc84789af0522039201ac031004e00241a28001043e1e6c34782390c0a4b548848ec10272209c411822105e60c540e9812702225c72018c80f004e00241a88001043e1e6c347860525aa04e412e88270ef222840ba800f832a074a004c027006a00040048345043e003c01c807302a26034a59879b06a20d4c10f806d03a5003e01a80010012003c10f820702a200c201ac009018a003c000821f006a00f43868ac5054e01ca01ec0012b3e0d341a2821f03e607ecae480af0266142400b803c806b087c1a983510012031402b808d01260004acf800f069a064c01a40939052209c4118533187201b437097f12fed015e000821f0012015c2508823104e20a4062800f06a20d4c04940a781921812049c5f71b82211485e8c3900da175a02bc009018a003c0c9821f069a015a047c1fb03b10236000879a80f3000410f8303094100561a88353000209ec3cd400980020d4400780092ac21e6a004c00f069a0d4c000821f002a1b8400495e30196472420d85e900af025c96a4009802a026c01c8073027a0054370800f069a0d141a883530002087c1978079094217a403d859f0df6046c2db82410192015c7f58fa521f243dc084800880f30d14000821f00bb1bec6a7403d81923da201cc00f0002032a01ac0c925a900560078001043e005409e8031819601ca00ac62f250600c2007c35300021e6c023800f060614e40a0805c801f0d4c000879b008e087c1a6803d028200d40078014806b1b84025400f843e03ac01e80c50dae1d84000879b06a60d4413d83c718920d140a08e192eae011c29d80390a360dac305846701264a0c5b68855073a57440e98e43082207ec715841b1c2a00d4046800f00f21ce47cb8f751f6a3c5c0ad828b2f0501e67bc8f891f024ae45de400f9c2a0dac098808f0252244c483800f20423d2c03c901e801f0dac6f4800e811f3f1c0d78fc5176e3d1a046c36b011e04c405380b3001f02347e0828b001d02ce223830d281e3d1a053d01d1f76111c9df408f811e029c05987391f2d02ce186808d1ee60a2c0b740a78e723d1201ace1519022e9c01a808f0e723a72047cf7f1ef20c347a14035995604c479281af1642042401a81590166099c047828d190d024e000879b06a60d4413d83c71892087c1a28e192eae03ac01f80010f360ecc1a2832f0482091404995b7011100f60a0821f068a00040758d4f0df6087c000834d06a61e6c023803d0c0e353c37083451c320f1c01c836b0c16119c941959f10aa0e749fa95d10052074c0aa81fb009a385400c93bf02620ea48108733204501766bb928302bd00f60a084df002900ce5e2810d00c9000600080eb068a116c120805d02021af4019803f045608f404985ed0d0a)))) (q (q (ReplayFast.packedGroup 6 0x3ea01dc0191fb500e625b94f88033004419984610fde07c40f4821b043a078c2e9801903b6061c2c894f90aa6155c01c8717129e10bc071800d00d6019201cc80d02a60f9c37f8e0f105900663f78009015202fc05b81c5003259bc1b1836100e20b2401040198c7a00341e5822d1f323c7c869816721a900463f7880d0102021c2f280110b2202fc1aa8830802302042f28087010a0b84918400781421d843b7832b0a321a3c230889f0072133ca9e869702f2006410b81fd2456001c076875b017e004200cc461003206440fe803b0372001a00cc1d703aa10bc08980b7003103362f386e11fb9032e1848cc88033438c00c40c9887e0fdc0c440c78bde1bbc35f8434814306ac46c8cb9018e028410f8579101a600c002888f1c125d6c85e85e9120a0aac41940c7814232e402ec21f08b6109402e40c5906220cc3f59412817b04b411640b38fde15f416740af88520002055cf3d05a24252050c8d31a1902760008f852631009e3f79708802f577400b402591b2058a003c80d240602b499a85172456214c42a88450ede0cac347861f000e2db444f809d03aa07743ad863f031e064401281530142009c49285830ad648c2050c009101a227c9c084af014213b2012c39b085e044c31c80252f8e0e4c61c409d901a480c347860b015a4cd428b876f0656187c5b6889f0dc24e04276835505961fc4415831502c252640de93bd001a168404e80ab018e3cdc3918f3a81573d843918f62813b41147de903d0caa0272004c7090011029e1e580a681273894817407f80fe23645d8407f81c2028a033c88f013d002690a97bd000e02bc0ca80ab0012019c03f809314de11c42de40938432003415e903680ff019c00481952c7e5ef40578587015613e49158853111e02cc117807902062e0a033c463032a02bc055880d00ce082430380932e961aea03ccb771982334c2c68cde80cf2034ba581ff0012118cbde8007015e06542c380ab0d361ad435d87cb039e0744033807f01b603141b58a6f1d22040c05e80c90e4a01e411b8487206101e65d88b7700f103267ad8b77028a41ca05ec0bd00f641147d08f5b300d031606d807f02a60034165834f147e02f406280c90e3e3cec1738fa081933c8c7a780cd093103167ce82e71e7102f68038ff90e3e4022033c80d1192065435a858703a21aec2aa81ff0012118cb1f97bd015e02ac34d88910c0e03c427a85e902aa021c083835502260b2c006807b00ce40243a293f880f708dc47c4009832a58fcbde83cb2c8a1d8c537844500120e2c05e971d00f6047470780f080130654bde83cb088a29bc00480bd901a065405797bd2c8a5d2c059d7750336157a004c471001102be0ca80af0d6a214c91540af832a02bc0e484ee815f02cc0e480ae81670654915800510a65af411280f0815f161c055880d0386232442a88912cde0f2c10c800d046e4342055c587101a5ae434740a7814e41043949042814f1cc439b90f2814715d40c440a1800a02840a98be681430bc41e981dc813b3dec1138fbc8133074c457806c812f356c1034093814616d4ada408f8fe2429a046d69f2426015203ccf5520460c24818400f8dc202fc3fe800f22b6139409b824d051101ce149819e80cf3d0439b8f2c80c733546698b7710a1017e052813880bb00142514057863215f4520404f8ffa02fc370909f1d12166a026c0a926cd012e21291af0dae050410f8e10808705f459f401d84b2513c914400d80aa00340258fd4801b09bc02a8043009a04b441f85f10496012442b86eb0d8610fc63c8359111a450400e843907460e84056906b001a13dc3c2404d91b2092a025c1210096092c384861f01c203e2025cc79070230fa021c12d00850126435843e8087206c12540178326228c096800508a65a94209835f22de087c04d96c7109a21541b3804307de075c06f849d0f9a1f4c3ec8177028603d405e905305423d2426c80d9002e35ac13e404383324da201ec6f101d1006644f8018807314fc02540378c020a0a01ac19d04c900ce0028d0480630aac13d40278bf6019a00cc7ef07f50056386806280031e6c00084a6801f456c12685fd0f8900260b8964507961d8c1518052800b00143f78009068a0d44000821f001e009c04d8015006a227c4068b6d2392567c199831504fe1a3c018803700660d441a28001239209fc9418855108a1e6c40683330fde227c18a959f069a0d4c10f846700ca034404b836b008e0f1c1ce85e52cd202ac12d8d4f00320b4c0148e1502aa01340a383a92ab2408a019d59f23924b5487c90a51eca559418690ff00660cf201bc24701c2045a01ac345001e026c08c8014806306dc0214015801e026c00480050db61af41a2835106a6000410f80150af217740458031030600d4386980d18aa370c027403581161a3c6a7401580120d1400080152392567c0c28239033e0224016c1690349005601f8241045601040ab844b1ece0612007c0270002001400780150f35005e25483011dcd00561a88353043e005c036400f800a000400a821f2e9e003c1a68353005a00d43cd83c9012e181201ac21f002d00c60c2812f011609ac0ab402d86a6087c36f8047002f17940258fdc802b0024002821f2e9e003c3f7834d068a0d441a98001005600b42698553059201cc01087a9002a075c0ee80170f46) (q (ReplayFast.packedGroup 6 0x42003c01111b202b40b180070142004421d835d143e226c00480650502061412f81a5002622342f889e313c2279c47385d912ee2774044929b0362002c0f3843f075a246c13183af0365002e0048185001a10bc12b81b30e761f8443b9147009a0572003c011143e001c23383cb03ce0f54006800900ca061406481a5087e002c0d992f12f8a003c319824902a64332005c5f1111a10ec1ae889b0e76065c43781b10f5e25cc05f810b047609c40ae4007801a15940088467143e0f54406814100160c14003828f23920202005c025143e0044166843b06ba226c006880d034a05742a680d32d6e002c00f81b1036624fc15887e3131a598c04491910bf601bc13b8066803f1b848ad84e5049e0302008c01f08b6007cacf8010803f09bc03281210042028400f817b00123354361889518f2008c5ad87e705620ccc660854d2faa278c03f966308c641aa011c00919aa17c40bd800d08aa003c6608cdb2faa1cec43389e10106312a010c01f02f6002466a86c325fa278c47492791462008466d8ac707ea008c092960d00fd008e04680eb01790086004801f19aa0034406802111921c44ace8cc100c2239c66f40218012007c66a888f19be239c0568cc0803f191c00840198bc2178c0234011801a2034002857900ba600c10f845b111e3824251975b217a428c04880110bd25f1c272838e80230014019838f1065003600c81630032008c0bd8009001a0944010400d80561594014800d0032008c0bd801f00120614375864704721a3c3f8880d113e00ec01c802d000e00440e181b708e244240b08b54807700ac006889f00ad00b6015803903e200b201cc00d011a008c014801f0c8e4724042402d801a02fc2b28019004605ec00f864704721a3c003801108fa59143b1878700b50086006802b017e15940108019004605ec21d801f00120614375864704721a3c88c913908c6001c0f881fd00220762015c0210032008c0bd843b003e00240c286eb0c8e08e434780a102723e5497e91192272279c23181f113ba05748388483253d00a600f801900120614375864704721a3c388833302723e5489c4021801a00640468188803f0064097800d003220340048029011a077c0c28065031217bc32e927d087205740b182b506ba007c01080c9087e0f744388975131e022447496d50055007e00c800d001202340c4880d02c60d7493e815d056a197421c81850bde077c0d9886d003e0fd421783dd087e079c4c5898f12ea25dc47480892d3a069412983ab0161007e2338019036621b4095800d001202340c4880d24fa05740b1802d03060d7415a8891030a17bc0ef889f00720694b4e86ed13ea278c4f089e70142270c9b789dd017e022492080c9029a007c7d582bf09e214341b1938d07ce01c406195888073119c00c81b3101a058c0068009011a49f40ae870f030a1afc3f882530666028409c8969098e43f485780c905f60534af2402d801200640c28a0b131e23a4b4e8f9f034a0ccc05040298032008c0bd400d801a008e00c8009030a15e4c018a1f111e08e40cf8089025e1afc016400d84de00640bd801904721a3c090800d06d6008c097400d8796003405e815321a1008e01181ad003200a401c89e713ba06c421f929b2d46062201cc01900575a740d240298032009600481848047006401281b4803300642bc801925d2236400c8009053a1a3c00483330e2204e4031401982420064011805d0cb1008e00c8023005210fc6898c8b06b60ffcc018b6d11021ba43d6402980321962011c0190012347a010c4410565006650f8009053a019400c8c9d048e05a4655888f3006028a00cc0090026019414e88d900325f542f889e10042332cc01805d111e316c21f80dd1a850086004829d00325f544f087dd0d0a13a4070811f021a41aa00cc00919aa043469e4011866607040e78fdd0bce17947ed81cf03823f740e58009113e231c008814101fe04d42588038802300340534007800e0284406889f002200640108023039210bc16f800d079602cc6c64023817e01d499a833308c20212010c0210142006405f800700221b8419987ef101a28fc014802b059a10bc220802300a659143b1935301320dfc06c818f03fa02e401d91910f565f1a01dc0092be612d403c803b00e62364121403b80b200ec46c8239218d016646c815c807700ec46c823880a71b7ca2185d303a607d40fc8181020a014a015c3cb017e103440b82e3043606040fa81d28053006401080a1017e1fbc51f800700221b84199939305f2166418e800d079610fc0e48c9f00f600a4ada88c71ec6362c02c90be805348acbd788168043028400c800700221b841998461010a0d24043833308c2223c03587a52652144493f802b2be6053c9c9967702560da200cc0a1000e004419984610fde006404f8021053e021c03582731b6e12ca010c14f0dc21fbc0048ecf2a0a08d401080290b0212dc8c897a30255027e447880d14fa027c6a9802080b3032c850401988c20284199808480230ccc230801100324ca402c85d300d60212040c17b034a058c0408188810b019403f817b034a058c0c4815d01034764044406b911e3e3202cc0191fba16242bf81d480773dbc18490b8803311844068009113e18f400c803b118e07f47ee821703ae075421780b700b2365487182c91d42) (ReplayFast.packedGroup 5 0x23c0a49472801f21e400785e9004a20cc07386f8802750140d84007803200540048011034a153410f8005000620442328457094a5d6c85e8007004e5f1c2ea82ab003a004c876838f0186456c03b805b025e5ca44df40138012087c0028457094a5d6c85e8811000e5f1c21980310f22009c2ea80d308ca006400a8017002206942a6801b00061654b7b803500ee030c04b820f031e004c01b802e806b00444e08a0713520f8402184490311001e004821f000a115c2528811002a000c2f488311066320c3f5832500620aac3d5816b0f02181c7ee8013000e0ce200cc0030309005600181850012001410f80190e1a017479980b500560054019c425008e000200ac00500ba004437792b50142203c00b8d3f0bd620e400a81e1118a28f451c88bd1312062421f815d011250140b181b1255a1e4463f40198022002400292b5014200646b9806480330044004801703121124016400380325db4004801900065fb421f86d700ae012a00cc009000a004400c80351fc20164212819f025e069401e80a10db6087c019403d807a521c0314059800610fa01ac00300121c0c0338059000a004400d803502c60624224835d0ab6087c23b87f701120004bae815d07660e7a02cc00900be000c02c8067884a10fa02fc0051f0a088c34c4059800a027200cc7bb00060024347843f084a087c38380010032181a001c00900060dac02f805880c706ccb7b808880bf087c0028439094a065416590bd2eb600ac8428811089a586c04b90a3014217a40d2827501263d4c06285d902ca08e40554059843e0654002836b0022017c22b844d2c36129405080970186033c8428fe1037e06942a3805880bf017c0ca801102ba018437a86f3034a45740cf4061802206240b188871075000e1b5801100c6002c00487f10006023421485ab00ce001410f803903120004050815d0dea151c2ec844b28fa0f3c4e2807d09ea05fc049883310623b94184806080cf1fc415b833b0019018e008888702c5009632080250c79018640f803120421cdc859405f81360d2a02ec21f08ae035c386820f142a03da015c0170055016e14e81850d7e04ba02cc5d91389015e16681410bf218fc12b864328060592003c00700bd0156003829480a7001c0344051800e0142026c00702310106003815e807f001c079403b800e00fa01cc007008100ce00387a8805b001c122402b800e022a014c0070455009600380a48047001c6be4021800e35c200fc0071b05004e00387128023001c0ab400d9022001415b842926ca5cf452082a52e35002e003823280070654383800280130154003c0090242001c0c4400991b2))) (q (ReplayFast.packedGroup 4 0x154032804d0bfe11dc0ca845701e258947a94007843e000400292b501421f94367800707ea10942148049115a28a48bb800f000a12940008007084a104c00890152da60132008c0050022000495a80a10fca001c1fa86cf084a01244568a2922ee37440c1842907ea01440058b1500590046002880f1062001c20980011ace0132007c43900a210fca02800a800f000400388d300a5001e00284a30002115c026400391a600a40328055021a00ea000c009000a000c008821f002a071c00c8007084a1fdc2518001034a00ac1e3854d07c2031c47489bd025e050400980410976003c01986b30a7220ca007c0cd001e028435e85d90d5211e42b84013800e002410f8019002200540d2854d084a1fdc01580c7025e05041f08a0711d205740f780050946000c0e388971f0a00cc00786bd0dc2571435280a1030620e441e85f50be64b1c0e988c5008a06ec05d8a3d012a591c0d8400f83ba075c07e81fd01d9001e00c8011000600540e38009002e087c00d81a50a9a001c015815d018e04bc007880b00c206c40028429015e58541938c7f2eb6013c2f4400f8012005c00c8011002a06942a680070056031c097815d100a006c00181c7043e001444188c5147226240c482b504524be400983f5030602bca3e975b217a55840368099001e) (q (ReplayFast.packedGroup 2 0x2843678547115a2a4451780230646004a001c0070002234c01c821f000a005c026803b001a1fdc22b800b084a1294024843f0766005401086450022000a00ac35b05621f9c3618a7f152228bc0118f0d00275bdc00f401188ae087c0028195041a033c842400f843e001c00280010dd2234c01c803f0de2) (ReplayFast.packedGroup 1 0x24007821f000e0014000889511a600e40018017009a00ec408800d00161f9c20087f708ae10942528049087e0ecc1ad801500421c0c0ca8065089a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37966 : (runProg 6 (evenMask 217) (s37966,get4 s37966 0) p37966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h112 h120 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u53 Z2818 53),Z7315,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z3795,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1509,Z5355,Z1509,Z1509⟩,⟨(R u121 Z2123 121),Z6194,(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u68 Z170 68),Z2999,Z7512,(R u68 Z170 68)⟩,⟨(R Z969 u91 91),(R Z4352 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u64 Z1621 64),(R (R Z5529 u60 60) u124 124),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2241,Z6442,Z2241,Z2241⟩⟩,⟨⟨(R u68 Z378 68),Z3376,Z7754,(R u68 Z378 68)⟩,⟨Z1127,Z4690,Z1127,Z1127⟩,⟨Z1791,Z5686,Z1791,Z1791⟩,⟨Z2439,Z6676,Z2439,Z2439⟩⟩,⟨⟨Z595,Z3583,Z595,Z595⟩,⟨Z1317,(R (R Z5169 u60 60) u124 124),Z1317,Z1317⟩,⟨Z1955,(R (R Z5866 u60 60) u124 124),Z1955,Z1955⟩,⟨Z2648,Z7075,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z2892 120),Z7417,(R u65 Z27 65)⟩,⟨(R u79 Z790 79),Z3854,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u78 Z1536 78),(R (R Z5394 u60 60) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2166,Z6258,Z2166,Z2166⟩⟩,⟨⟨(R u65 Z213 65),(R u121 (R u117 Z3148 117) 121),Z7585,(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),Z4432,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1655 u128 128),Z5565,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2310,Z6506,Z2310,Z2310⟩⟩,⟨⟨Z436,Z3424,Z7808,Z436⟩,⟨Z1172,Z4730,Z1172,Z1172⟩,⟨(R u4 Z1827 4),Z5730,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6781,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u79 Z638 79),Z3633,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1346,(R Z5220 u91 91),Z1346,Z1346⟩,⟨Z1982,Z5998,Z1982,Z1982⟩,⟨Z2696,Z7125,Z2696,Z2696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2928 57),Z7439,(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,Z3886,Z885,Z885⟩,⟨Z1558,(R Z5429 u91 91),Z1558,Z1558⟩,⟨Z2186,Z6326,Z2186,Z2186⟩⟩,⟨⟨Z277,(R u64 Z3221 64),Z7644,Z277⟩,⟨(R u117 Z1064 117),Z4512,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1723,(R (R Z5605 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u48 Z2350 48),Z6552,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u78 Z485 78),Z3489,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1210,(R Z5100 u91 91),Z1210,Z1210⟩,⟨(R u68 Z1863 68),(R (R Z5776 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6875,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),Z3683,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1419 u60 60),Z5266,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2013,Z6062,Z2013,Z2013⟩,⟨(R u53 Z2735 53),Z7193,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 Z2944 121),Z7459,(R u4 Z153 4)⟩,⟨Z916,Z4248,Z916,Z916⟩,⟨(R u79 Z1595 79),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2219,Z6378,Z2219,Z2219⟩⟩,⟨⟨(R u4 Z340 4),Z3323,Z7702,(R u4 Z340 4)⟩,⟨Z1105,Z4600,Z1105,Z1105⟩,⟨Z1750,Z5645,Z1750,Z1750⟩,⟨(R u78 Z2392 78),Z6610,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u4 Z557 4),Z3543,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),Z5128,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u117 Z1917 117),Z5816,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2605,Z6986,Z2605,Z2605⟩⟩,⟨⟨(R u79 Z733 79),Z3737,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1471,(R Z5325 u91 91),Z1471,Z1471⟩,⟨(R u120 Z2062 120),Z6130,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2759 53),Z7242,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u53 Z2822 53),Z7350,(R u1 Z14 1)⟩,⟨(R u79 Z753 79),Z3803,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1518,Z5368,Z1518,Z1518⟩,⟨Z2131,Z6210,Z2131,Z2131⟩⟩,⟨⟨(R u68 Z174 68),(R u57 Z3013 57),Z7518,(R u68 Z174 68)⟩,⟨(R u4 Z978 4),(R Z4364 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 Z1625 64),Z5536,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2266 u60 60),Z6458,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z389 1),Z3384,Z7760,(R u1 Z389 1)⟩,⟨Z1135,(R (R Z4700 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1802,Z5701,Z1802,Z1802⟩,⟨(R u79 Z2443 79),Z6694,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3591,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1325,(R (R Z5184 u60 60) u124 124),Z1325,Z1325⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨Z2661,Z7080,Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2904 120),Z7423,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z3873,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1540 78),(R (R Z5405 u60 60) u124 124),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2173,Z6278,Z2173,Z2173⟩⟩,⟨⟨Z228,(R u64 Z3173 64),Z7599,Z228⟩,⟨(R u68 Z1015 68),(R (R Z4458 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2319,Z6522,Z2319,Z2319⟩⟩,⟨⟨(R Z461 u14 14),Z3430,Z7819,(R Z461 u14 14)⟩,⟨Z1179,(R (R Z5070 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u4 Z1834 4),(R (R Z5744 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6787,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z645,Z3641,Z645,Z645⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z1995,Z6014,Z1995,Z1995⟩,⟨(R u120 Z2705 120),Z7132,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 Z2932 121),Z7444,(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,Z4128,Z892,Z892⟩,⟨Z1566,(R Z5434 u91 91),Z1566,Z1566⟩,⟨Z2190,Z6336,Z2190,Z2190⟩⟩,⟨⟨Z304,(R Z3258 u128 128),Z7688,Z304⟩,⟨Z1070,(R (R Z4544 u60 60) u124 124),Z1070,Z1070⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨Z2356,Z6558,Z2356,Z2356⟩⟩,⟨⟨(R Z514 u15 15),Z3498,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u120 Z1221 120),Z5105,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u53 Z1879 53),(R (R Z5787 u60 60) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z694 78),Z3692,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1441 u91 91),(R (R Z5289 u60 60) u124 124),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2024,Z6082,Z2024,Z2024⟩,⟨(R u117 Z2739 117),Z7197,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 Z2952 57),Z7474,(R u4 Z157 4)⟩,⟨Z935,Z4275,Z935,Z935⟩,⟨Z1607,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1607,Z1607⟩,⟨Z2223,Z6394,Z2223,Z2223⟩⟩,⟨⟨(R u4 Z347 4),Z3337,Z7713,(R u4 Z347 4)⟩,⟨Z1113,(R (R Z4612 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨Z2401,Z6630,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z564 4),Z3548,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1282 u91 91),Z5142,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z1937,(R (R Z5829 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2609,Z7018,Z2609,Z2609⟩⟩,⟨⟨(R u79 Z737 79),Z3756,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1484,Z5330,Z1484,Z1484⟩,⟨(R Z2078 u112 112),Z6146,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2763 53),Z7246,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 (R u117 Z2836 117) 120),Z7400,(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z3823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1528,Z5374,Z1528,Z1528⟩,⟨Z2149,Z6226,Z2149,Z2149⟩⟩,⟨⟨(R u1 Z181 1),(R u121 Z3037 121),Z7528,(R u1 Z181 1)⟩,⟨(R u4 Z986 4),(R (R Z4412 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1637,(R (R Z5548 u60 60) u124 124),Z1637,Z1637⟩,⟨(R Z2290 u112 112),Z6474,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3390,Z7782,(R u65 Z415 65)⟩,⟨Z1153,(R (R Z4721 u60 60) u124 124),Z1153,Z1153⟩,⟨Z1813,Z5712,Z1813,Z1813⟩,⟨(R u79 Z2447 79),Z6721,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3596,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨Z2666,Z7089,Z2666,Z2666⟩⟩⟩,⟨⟨⟨Z35,(R (R u120 Z2909 120) u128 128),Z7429,Z35⟩,⟨(R u65 Z845 65),Z3878,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1544,Z5411,Z1544,Z1544⟩,⟨Z2177,Z6302,Z2177,Z2177⟩⟩,⟨⟨Z251,(R Z3205 u128 128),Z7613,Z251⟩,⟨(R u53 Z1032 53),Z4468,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2325,Z6537,Z2325,Z2325⟩⟩,⟨⟨(R Z466 u14 14),Z3446,Z7833,(R Z466 u14 14)⟩,⟨Z1183,Z5076,Z1183,Z1183⟩,⟨(R u68 Z1848 68),Z5753,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6801,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z682 78),Z3647,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1367,(R (R Z5244 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2004,Z6034,Z2004,Z2004⟩,⟨(R u53 Z2724 53),Z7142,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u121 Z2936 121),Z7449,(R u68 (R u65 Z117 65) 68)⟩,⟨Z901,Z4186,Z901,Z901⟩,⟨Z1581,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1581,Z1581⟩,⟨Z2198,Z6350,Z2198,Z2198⟩⟩,⟨⟨(R u79 Z316 79),Z3263,Z7692,(R u79 Z316 79)⟩,⟨Z1088,Z4556,Z1088,Z1088⟩,⟨Z1738,Z5620,Z1738,Z1738⟩,⟨Z2365,Z6574,Z2365,Z2365⟩⟩,⟨⟨(R u79 Z526 79),Z3505,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u120 Z1226 120),Z5115,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u117 Z1900 117),Z5795,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2576,Z6937,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z698 78),Z3713,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z5304 u60 60) u124 124),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,⟨Z2028,Z6102,Z2028,Z2028⟩,⟨(R u117 Z2744 117),Z7204,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u57 Z2956 57),Z7479,(R u68 Z162 68)⟩,⟨Z942,(R (R Z4302 u60 60) u124 124),Z942,Z942⟩,⟨(R u64 Z1613 64),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2233,Z6410,Z2233,Z2233⟩⟩,⟨⟨(R u68 Z361 68),Z3352,Z7721,(R u68 Z361 68)⟩,⟨Z1117,(R (R Z4638 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z6646,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u68 Z580 68),Z3568,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1300,Z5148,Z1300,Z1300⟩,⟨Z1946,(R (R Z5836 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2622,Z7031,Z2622,Z2622⟩⟩,⟨⟨(R u79 Z741 79),Z3780,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R u57 Z2095 57),Z6162,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7273,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2846 117),Z7406,(R u65 Z23 65)⟩,⟨(R (R Z779 u14 14) u15 15),Z3837,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z5381,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2159,Z6246,Z2159,Z2159⟩⟩,⟨⟨(R u65 Z206 65),(R u57 (R u53 Z3122 53) 57),Z7557,(R u65 Z206 65)⟩,⟨(R u68 Z999 68),Z4419,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1646,(R (R Z5556 u60 60) u124 124),Z1646,Z1646⟩,⟨(R (R Z2294 u112 112) u124 124),Z6493,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3417,Z7787,(R u65 Z424 65)⟩,⟨Z1160,(R (R Z4725 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1817,(R (R Z5722 u60 60) u124 124),Z1817,Z1817⟩,⟨(R u48 Z2458 48),Z6745,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z633 78),Z3613,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1337,(R Z5208 u91 91),Z1337,Z1337⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨(R Z2690 u60 60),Z7120,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z2921 57),Z7435,(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,Z3882,Z859,Z859⟩,⟨Z1553,(R Z5418 u91 91),Z1553,Z1553⟩,⟨Z2182,Z6314,Z2182,Z2182⟩⟩,⟨⟨Z264,Z3209,Z7624,Z264⟩,⟨(R u117 Z1056 117),Z4496,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1706,(R (R Z5595 u60 60) u124 124),Z1706,Z1706⟩,⟨Z2346,Z6545,Z2346,Z2346⟩⟩,⟨⟨Z476,Z3472,Z7843,Z476⟩,⟨Z1203,(R (R Z5085 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u68 Z1857 68),Z5760,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6834,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u78 Z686 78),Z3674,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1397,(R (R Z5255 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2009,Z6050,Z2009,Z2009⟩,⟨(R u53 Z2728 53),Z7188,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u121 Z2940 121),Z7455,(R u4 Z147 4)⟩,⟨Z911,Z4212,Z911,Z911⟩,⟨Z1588,(R Z5463 u91 91),Z1588,Z1588⟩,⟨Z2212,Z6362,Z2212,Z2212⟩⟩,⟨⟨Z330,(R u64 (R u48 Z3280 48) 64),Z7698,Z330⟩,⟨Z1100,(R (R Z4580 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1743,Z5631,Z1743,Z1743⟩,⟨Z2382,Z6590,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z548 4),Z3531,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),Z5122,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z1909 117),(R (R Z5808 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2598,Z6943,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z702 78),Z3722,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1459,Z5312,Z1459,Z1459⟩,⟨(R u48 Z2032 48),Z6118,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2751 117),Z7223,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u121 Z2980 121),Z7495,(R u68 Z166 68)⟩,⟨(R Z964 u91 91),(R Z4320 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1617,(R (R Z5518 u60 60) u124 124),Z1617,Z1617⟩,⟨Z2237,Z6426,Z2237,Z2237⟩⟩,⟨⟨(R u68 Z371 68),Z3359,Z7736,(R u68 Z371 68)⟩,⟨Z1123,Z4674,Z1123,Z1123⟩,⟨Z1787,(R (R Z5677 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2413,Z6664,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z587 68),Z3577,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1311,Z5156,Z1311,Z1311⟩,⟨Z1950,Z5856,Z1950,Z1950⟩,⟨Z2639,Z7069,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z745 79),Z3789,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1502,Z5346,Z1502,Z1502⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2787 117),Z7296,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u53 Z2819 53),Z7322,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z3799,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1511,(R (R Z5360 u60 60) u124 124),Z1511,Z1511⟩,⟨(R u121 Z2125 121),Z6198,(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u68 Z171 68),(R u57 Z3010 57),Z7514,(R u68 Z171 68)⟩,⟨Z970,(R (R (R Z4357 u60 60) u91 91) u124 124),Z970,Z970⟩,⟨(R u64 Z1622 64),Z5530,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩⟩,⟨⟨(R u68 Z379 68),Z3378,Z7755,(R u68 Z379 68)⟩,⟨Z1128,Z4692,Z1128,Z1128⟩,⟨Z1792,(R (R Z5695 u60 60) u124 124),Z1792,Z1792⟩,⟨(R u79 Z2440 79),Z6678,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨Z599,Z3585,Z599,Z599⟩,⟨Z1319,Z5170,Z1319,Z1319⟩,⟨Z1959,(R (R Z5867 u60 60) u124 124),Z1959,Z1959⟩,⟨Z2649,Z7076,Z2649,Z2649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z2895 120),Z7418,(R u65 Z28 65)⟩,⟨(R u78 Z796 78),Z3861,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1537,Z5395,Z1537,Z1537⟩,⟨Z2167,Z6262,Z2167,Z2167⟩⟩,⟨⟨(R u65 Z214 65),(R u121 (R u117 Z3149 117) 121),Z7589,(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),Z4440,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1656 u128 128),Z5572,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2313,Z6510,Z2313,Z2313⟩⟩,⟨⟨Z440,Z3425,Z7809,Z440⟩,⟨Z1176,Z4731,Z1176,Z1176⟩,⟨(R u4 Z1828 4),Z5731,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2463 48),Z6782,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u79 Z639 79),Z3635,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1347,(R Z5221 u91 91),Z1347,Z1347⟩,⟨Z1984,Z6002,Z1984,Z1984⟩,⟨(R u120 Z2698 120),Z7126,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z2929 57),Z7440,Z88⟩,⟨Z887,(R (R Z3963 u60 60) u124 124),Z887,Z887⟩,⟨Z1560,(R Z5430 u91 91),Z1560,Z1560⟩,⟨Z2187,Z6328,Z2187,Z2187⟩⟩,⟨⟨Z281,Z3228,Z7673,Z281⟩,⟨(R u117 Z1065 117),Z4518,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1724,Z5607,Z1724,Z1724⟩,⟨(R u48 Z2351 48),Z6553,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u120 Z1212 120),Z5102,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u68 Z1864 68),(R (R Z5780 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6886,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z3684,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1420 u60 60),Z5267,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u53 Z2736 53),Z7194,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 Z2945 121),Z7462,(R u4 Z154 4)⟩,⟨Z917,Z4250,Z917,Z917⟩,⟨(R u79 Z1599 79),(R Z5483 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2220,Z6382,Z2220,Z2220⟩⟩,⟨⟨(R u4 Z341 4),Z3325,Z7707,(R u4 Z341 4)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨Z1752,Z5646,Z1752,Z1752⟩,⟨(R u78 Z2393 78),Z6614,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z560 4),Z3545,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),Z5130,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨Z2606,Z6989,Z2606,Z2606⟩⟩,⟨⟨(R u79 Z734 79),Z3738,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1472,Z5327,Z1472,Z1472⟩,⟨(R u120 Z2066 120),Z6134,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2760 53),Z7243,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R u117 Z2833 117) 120),Z7357,(R u1 Z15 1)⟩,⟨(R u79 Z754 79),Z3806,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1521 u14 14),(R (R Z5370 u60 60) u124 124),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2136,Z6214,Z2136,Z2136⟩⟩,⟨⟨Z175,(R u57 Z3014 57),Z7523,Z175⟩,⟨(R u4 Z980 4),(R Z4368 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1626 64),(R (R Z5539 u60 60) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2270,Z6462,Z2270,Z2270⟩⟩,⟨⟨(R u1 Z392 1),Z3385,Z7761,(R u1 Z392 1)⟩,⟨Z1137,Z4704,Z1137,Z1137⟩,⟨Z1803,(R (R Z5705 u60 60) u124 124),Z1803,Z1803⟩,⟨Z2444,Z6702,Z2444,Z2444⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3593,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1326,Z5186,Z1326,Z1326⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨Z2662,Z7084,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2906 120) u128 128),Z7424,(R u65 Z32 65)⟩,⟨Z833,Z3875,Z833,Z833⟩,⟨Z1541,Z5406,Z1541,Z1541⟩,⟨Z2174,Z6282,Z2174,Z2174⟩⟩,⟨⟨Z244,(R u64 Z3174 64),Z7600,Z244⟩,⟨(R u68 Z1016 68),(R (R Z4460 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u1 Z1663 1),(R (R Z5578 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2320,Z6526,Z2320,Z2320⟩⟩,⟨⟨(R Z462 u14 14),Z3441,Z7823,(R Z462 u14 14)⟩,⟨Z1180,Z5072,Z1180,Z1180⟩,⟨(R u4 Z1836 4),(R (R Z5750 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u48 Z2467 48),Z6789,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z679 78),Z3642,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1362,Z5234,Z1362,Z1362⟩,⟨Z1998,Z6018,Z1998,Z1998⟩,⟨(R Z2716 u124 124),Z7135,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 Z2933 121),Z7445,(R u4 (R u1 Z92 1) 4)⟩,⟨Z895,Z4138,Z895,Z895⟩,⟨Z1568,(R (R (R Z5440 u60 60) u91 91) u124 124),Z1568,Z1568⟩,⟨Z2194,Z6338,Z2194,Z2194⟩⟩,⟨⟨(R Z306 u15 15),(R Z3259 u128 128),Z7689,(R Z306 u15 15)⟩,⟨Z1076,Z4548,Z1076,Z1076⟩,⟨Z1735,(R (R Z5614 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u48 Z2359 48),Z6561,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z515 u15 15),Z3500,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1222,(R (R Z5112 u60 60) u124 124),Z1222,Z1222⟩,⟨(R u53 Z1881 53),Z5788,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2560,Z6933,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z695 78),Z3707,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1442 u91 91) u124 124),Z5298,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,⟨Z2025,Z6086,Z2025,Z2025⟩,⟨(R u117 Z2740 117),Z7198,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 Z2953 57),Z7475,(R u4 Z158 4)⟩,⟨Z938,Z4276,Z938,Z938⟩,⟨Z1609,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1609,Z1609⟩,⟨Z2224,Z6402,Z2224,Z2224⟩⟩,⟨⟨(R u4 Z351 4),Z3339,Z7715,(R u4 Z351 4)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨Z1762,(R (R Z5660 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u48 Z2402 48),Z6634,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z566 4),Z3550,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1288,(R (R Z5145 u60 60) u124 124),Z1288,Z1288⟩,⟨Z1939,Z5830,Z1939,Z1939⟩,⟨Z2610,Z7023,Z2610,Z2610⟩⟩,⟨⟨(R u79 Z738 79),Z3763,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1495,Z5332,Z1495,Z1495⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7248,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u117 Z2843 117),Z7401,(R u65 Z20 65)⟩,⟨Z758,Z3830,Z758,Z758⟩,⟨(R u78 Z1529 78),Z5376,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2151,Z6234,Z2151,Z2151⟩⟩,⟨⟨(R u1 Z186 1),(R u121 Z3039 121),Z7536,(R u1 Z186 1)⟩,⟨(R u4 Z987 4),Z4416,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1640,Z5549,Z1640,Z1640⟩,⟨(R (R Z2291 u112 112) u124 124),Z6478,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3412,Z7783,(R u65 Z418 65)⟩,⟨Z1155,(R (R Z4722 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1814,(R (R Z5714 u60 60) u124 124),Z1814,Z1814⟩,⟨(R Z2448 u112 112),Z6725,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3599,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1334,Z5202,Z1334,Z1334⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨Z2669,Z7090,Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R u120 Z2910 120) u128 128),Z7430,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),Z3879,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1545 78),(R (R Z5415 u60 60) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2178,Z6306,Z2178,Z2178⟩⟩,⟨⟨(R Z254 u14 14),(R Z3206 u128 128),Z7618,(R Z254 u14 14)⟩,⟨(R u53 Z1036 53),Z4476,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u65 Z1698 65),Z5587,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2342,Z6538,Z2342,Z2342⟩⟩,⟨⟨(R u78 Z467 78),Z3469,Z7834,(R u78 Z467 78)⟩,⟨Z1184,Z5077,Z1184,Z1184⟩,⟨(R u68 Z1851 68),Z5755,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6803,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z683 78),Z3649,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2005,Z6038,Z2005,Z2005⟩,⟨(R u53 Z2725 53),Z7158,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 Z2937 121),Z7450,(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,Z4188,Z903,Z903⟩,⟨(R u79 Z1582 79),(R Z5453 u91 91),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2204,Z6354,Z2204,Z2204⟩⟩,⟨⟨(R u79 Z321 79),(R u64 (R u48 Z3267 48) 64),Z7693,(R u79 Z321 79)⟩,⟨Z1090,Z4560,Z1090,Z1090⟩,⟨Z1739,(R (R Z5622 u60 60) u124 124),Z1739,Z1739⟩,⟨Z2379,Z6578,Z2379,Z2379⟩⟩,⟨⟨(R u79 Z532 79),Z3506,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u120 Z1228 120),Z5116,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,Z6940,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z699 78),Z3718,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1446 u124 124),Z5305,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨(R u117 Z2745 117),Z7205,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u121 Z2977 121),Z7480,(R u68 Z163 68)⟩,⟨Z947,(R (R Z4304 u60 60) u124 124),Z947,Z947⟩,⟨Z1614,(R Z5508 u91 91),Z1614,Z1614⟩,⟨Z2234,Z6414,Z2234,Z2234⟩⟩,⟨⟨(R u68 Z365 68),Z3353,Z7723,(R u68 Z365 68)⟩,⟨Z1118,(R (R Z4640 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1770,(R (R Z5669 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6654,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u68 Z581 68),Z3570,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1302,Z5149,Z1302,Z1302⟩,⟨Z1947,Z5837,Z1947,Z1947⟩,⟨Z2623,Z7044,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z742 79),Z3782,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1499,Z5340,Z1499,Z1499⟩,⟨(R u57 Z2100 57),Z6170,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2784 117),Z7278,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z2847 117),Z7412,(R u65 Z24 65)⟩,⟨(R u79 (R u78 Z785 78) 79),Z3839,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1533,Z5382,Z1533,Z1533⟩,⟨Z2161,Z6250,Z2161,Z2161⟩⟩,⟨⟨(R u65 Z207 65),(R u57 (R u53 Z3123 53) 57),Z7558,(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),Z4420,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1649,Z5558,Z1649,Z1649⟩,⟨Z2295,Z6494,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z427 65),Z3418,Z7788,(R u65 Z427 65)⟩,⟨Z1161,(R (R Z4726 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨(R u48 Z2459 48),Z6749,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u78 Z634 78),Z3614,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1338,(R Z5209 u91 91),Z1338,Z1338⟩,⟨Z1975,Z5989,Z1975,Z1975⟩,⟨(R (R Z2691 u56 56) u60 60),Z7122,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z2922 57),Z7436,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,Z3883,Z864,Z864⟩,⟨Z1554,(R Z5422 u91 91),Z1554,Z1554⟩,⟨Z2183,Z6316,Z2183,Z2183⟩⟩,⟨⟨(R u78 Z268 78),Z3211,Z7633,(R u78 Z268 78)⟩,⟨(R u117 Z1058 117),(R (R Z4502 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2347,Z6546,Z2347,Z2347⟩⟩,⟨⟨(R u78 Z478 78),Z3477,Z7844,(R u78 Z478 78)⟩,⟨(R Z1205 u56 56),Z5086,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u68 Z1859 68),Z5763,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6836,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z3675,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1406,Z5257,Z1406,Z1406⟩,⟨Z2010,Z6054,Z2010,Z2010⟩,⟨(R u53 Z2729 53),Z7189,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u121 Z2941 121),Z7456,(R u4 Z149 4)⟩,⟨Z913,(R (R Z4242 u60 60) u124 124),Z913,Z913⟩,⟨(R u79 Z1589 79),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2215,Z6366,Z2215,Z2215⟩⟩,⟨⟨Z334,Z3317,Z7699,Z334⟩,⟨Z1101,Z4584,Z1101,Z1101⟩,⟨Z1744,(R (R Z5640 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u78 Z2383 78),Z6594,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z551 4),Z3538,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),(R (R Z5124 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1911 117),Z5809,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2600,Z6964,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z703 78),Z3726,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1461,(R Z5319 u91 91),Z1461,Z1461⟩,⟨(R Z2053 u56 56),Z6122,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2752 117),Z7238,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u121 Z2981 121),Z7496,(R u68 Z167 68)⟩,⟨Z966,(R Z4328 u91 91),Z966,Z966⟩,⟨Z1618,Z5519,Z1618,Z1618⟩,⟨Z2238,Z6430,Z2238,Z2238⟩⟩,⟨⟨(R u68 Z372 68),Z3372,Z7743,(R u68 Z372 68)⟩,⟨Z1124,Z4676,Z1124,Z1124⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨Z2415,Z6666,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z589 68),Z3579,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1313,Z5157,Z1313,Z1313⟩,⟨Z1951,(R (R Z5860 u60 60) u124 124),Z1951,Z1951⟩,⟨Z2645,Z7071,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z746 79),Z3791,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1504,(R (R Z5349 u60 60) u124 124),Z1504,Z1504⟩,⟨(R u121 Z2117 121),Z6186,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2788 117),Z7298,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u53 Z2820 53),Z7343,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z3800,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1513,Z5361,Z1513,Z1513⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u68 Z172 68),(R u57 Z3011 57),Z7516,(R u68 Z172 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1623,Z5531,Z1623,Z1623⟩,⟨(R u48 Z2243 48),Z6453,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z384,Z3380,Z7756,Z384⟩,⟨Z1129,(R (R Z4697 u60 60) u124 124),Z1129,Z1129⟩,⟨Z1796,Z5696,Z1796,Z1796⟩,⟨Z2441,Z6682,Z2441,Z2441⟩⟩,⟨⟨Z619,Z3586,Z619,Z619⟩,⟨Z1320,Z5171,Z1320,Z1320⟩,⟨Z1961,(R (R Z5872 u60 60) u124 124),Z1961,Z1961⟩,⟨Z2658,Z7077,Z2658,Z2658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z2897 120),Z7420,(R u65 Z29 65)⟩,⟨(R u78 Z798 78),Z3866,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u78 Z1538 78),Z5396,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2169,Z6266,Z2169,Z2169⟩⟩,⟨⟨(R u65 Z218 65),Z3158,Z7592,(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),Z4446,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1657 u128 128),(R (R Z5574 u60 60) u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2316,Z6514,Z2316,Z2316⟩⟩,⟨⟨Z450,Z3427,Z7810,Z450⟩,⟨Z1177,Z4732,Z1177,Z1177⟩,⟨(R u4 Z1831 4),(R (R Z5740 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6783,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u79 Z640 79),Z3637,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1348,Z5222,Z1348,Z1348⟩,⟨Z1986,Z6006,Z1986,Z1986⟩,⟨(R u120 Z2699 120),Z7128,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z2930 121),Z7441,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,Z4126,Z888,Z888⟩,⟨Z1562,(R Z5432 u91 91),Z1562,Z1562⟩,⟨Z2188,Z6330,Z2188,Z2188⟩⟩,⟨⟨(R Z302 u15 15),Z3237,Z7678,(R Z302 u15 15)⟩,⟨(R u117 Z1067 117),Z4536,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1726,Z5608,Z1726,Z1726⟩,⟨Z2353,Z6554,Z2353,Z2353⟩⟩,⟨⟨Z493,Z3493,Z493,Z493⟩,⟨(R u120 Z1217 120),Z5103,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6895,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z3686,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1431,(R (R Z5274 u60 60) u124 124),Z1431,Z1431⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨(R u117 Z2737 117),Z7195,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z2946,Z7468,(R u4 Z155 4)⟩,⟨Z922,Z4252,Z922,Z922⟩,⟨(R Z1601 u91 91),(R (R (R Z5485 u60 60) u91 91) u124 124),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2221,Z6386,Z2221,Z2221⟩⟩,⟨⟨(R u4 Z345 4),Z3327,Z7708,(R u4 Z345 4)⟩,⟨Z1108,(R (R Z4609 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1755,(R (R Z5650 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u78 Z2394 78),Z6618,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z561 4),Z3546,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1279 121),(R (R Z5135 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1924,(R (R Z5825 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2607,Z6996,Z2607,Z2607⟩⟩,⟨⟨(R u79 Z735 79),Z3739,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1473,Z5328,Z1473,Z1473⟩,⟨(R u120 Z2068 120),Z6138,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2761 53),Z7244,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R u117 Z2834 117) 120),Z7388,(R u1 Z16 1)⟩,⟨(R u79 Z755 79),Z3808,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1526 u14 14),Z5371,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2145,Z6218,Z2145,Z2145⟩⟩,⟨⟨(R u1 Z176 1),(R u57 Z3015 57),Z7525,(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z4380,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1627,Z5541,Z1627,Z1627⟩,⟨Z2272,Z6466,Z2272,Z2272⟩⟩,⟨⟨(R u1 Z398 1),Z3386,Z7777,(R u1 Z398 1)⟩,⟨Z1146,Z4706,Z1146,Z1146⟩,⟨Z1805,(R (R Z5706 u60 60) u124 124),Z1805,Z1805⟩,⟨(R u79 Z2445 79),Z6716,(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3594,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1328,(R (R Z5190 u60 60) u124 124),Z1328,Z1328⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨Z2663,Z7085,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u120 Z2907 120) u128 128),Z7425,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z3876,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1542 78),Z5407,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2175,Z6294,Z2175,Z2175⟩⟩,⟨⟨(R Z249 u14 14),Z3183,Z7601,(R Z249 u14 14)⟩,⟨Z1023,Z4464,Z1023,Z1023⟩,⟨(R u65 Z1689 65),(R (R Z5584 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2321,Z6533,Z2321,Z2321⟩⟩,⟨⟨Z464,Z3443,Z7824,Z464⟩,⟨Z1181,Z5074,Z1181,Z1181⟩,⟨(R u4 Z1837 4),(R (R Z5751 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6790,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u78 Z680 78),Z3644,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1363,Z5235,Z1363,Z1363⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨(R u53 Z2722 53),Z7137,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 Z2934 121),Z7447,(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,Z4156,Z897,Z897⟩,⟨Z1571,(R Z5441 u91 91),Z1571,Z1571⟩,⟨Z2195,Z6340,Z2195,Z2195⟩⟩,⟨⟨(R Z307 u15 15),(R Z3260 u128 128),Z7690,(R Z307 u15 15)⟩,⟨Z1082,Z4551,Z1082,Z1082⟩,⟨Z1736,Z5616,Z1736,Z1736⟩,⟨(R u48 Z2360 48),Z6562,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z517,Z3501,Z517,Z517⟩,⟨(R u120 Z1223 120),Z5113,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u53 Z1885 53),(R (R Z5793 u60 60) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2572,Z6934,Z2572,Z2572⟩⟩,⟨⟨(R u78 Z696 78),Z3710,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1443 u91 91) u124 124),(R (R Z5300 u60 60) u124 124),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,⟨Z2026,Z6090,Z2026,Z2026⟩,⟨(R u117 Z2741 117),Z7199,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 Z2954 57),Z7476,(R u68 Z160 68)⟩,⟨Z940,Z4280,Z940,Z940⟩,⟨Z1611,(R Z5501 u91 91),Z1611,Z1611⟩,⟨Z2225,Z6406,Z2225,Z2225⟩⟩,⟨⟨(R u4 Z352 4),Z3341,Z7718,(R u4 Z352 4)⟩,⟨Z1115,Z4620,Z1115,Z1115⟩,⟨Z1763,Z5662,Z1763,Z1763⟩,⟨(R u48 Z2403 48),Z6638,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u68 Z574 68),Z3563,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1296,Z5146,Z1296,Z1296⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨Z2611,Z7027,Z2611,Z2611⟩⟩,⟨⟨(R u79 Z739 79),Z3775,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1496,(R (R Z5337 u60 60) u124 124),Z1496,Z1496⟩,⟨(R u57 Z2086 57),Z6154,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7259,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2844 117),Z7402,(R u65 Z21 65)⟩,⟨(R u48 Z777 48),Z3833,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1530,(R (R Z5379 u60 60) u124 124),Z1530,Z1530⟩,⟨Z2154,Z6238,Z2154,Z2154⟩⟩,⟨⟨(R u1 Z192 1),(R u57 (R u53 Z3110 53) 57),Z7552,(R u1 Z192 1)⟩,⟨(R u4 Z989 4),Z4417,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1643,Z5550,Z1643,Z1643⟩,⟨(R Z2292 u124 124),Z6482,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3413,Z7784,(R u65 Z421 65)⟩,⟨Z1156,(R (R Z4723 u60 60) u124 124),Z1156,Z1156⟩,⟨Z1815,Z5717,Z1815,Z1815⟩,⟨(R u48 Z2455 48),Z6740,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3601,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1335,(R (R Z5205 u60 60) u124 124),Z1335,Z1335⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R (R Z2688 u56 56) u60 60),Z7097,(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R u120 Z2911 120) u128 128),Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),Z3880,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),(R (R Z5416 u60 60) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2179,Z6309,Z2179,Z2179⟩⟩,⟨⟨(R u78 Z262 78),(R Z3207 u128 128),Z7620,(R u78 Z262 78)⟩,⟨(R u53 Z1038 53),Z4480,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1700 65),Z5590,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2344,Z6541,Z2344,Z2344⟩⟩,⟨⟨(R u78 Z472 78),Z3470,Z7835,(R u78 Z472 78)⟩,⟨Z1193,Z5078,Z1193,Z1193⟩,⟨(R u68 Z1853 68),(R (R Z5758 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2472 48),Z6829,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u78 Z684 78),Z3651,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1395,Z5246,Z1395,Z1395⟩,⟨Z2007,Z6042,Z2007,Z2007⟩,⟨(R u53 Z2726 53),Z7161,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u121 Z2938 121),Z7453,(R u4 Z144 4)⟩,⟨Z905,(R Z4196 u91 91),Z905,Z905⟩,⟨Z1583,(R Z5455 u91 91),Z1583,Z1583⟩,⟨Z2207,Z6358,Z2207,Z2207⟩⟩,⟨⟨(R u79 Z322 79),(R u64 Z3268 64),Z7694,(R u79 Z322 79)⟩,⟨Z1093,Z4568,Z1093,Z1093⟩,⟨Z1740,(R (R Z5629 u60 60) u124 124),Z1740,Z1740⟩,⟨Z2380,Z6582,Z2380,Z2380⟩⟩,⟨⟨(R Z543 u91 91),Z3527,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1229,Z5117,Z1229,Z1229⟩,⟨(R u117 Z1905 117),(R (R Z5804 u60 60) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,Z6941,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z700 78),Z3719,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1447,(R (R Z5310 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u117 Z2747 117),Z7220,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 Z2978 121),Z7483,(R u68 Z164 68)⟩,⟨Z950,Z4310,Z950,Z950⟩,⟨(R u64 Z1615 64),Z5509,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2235,Z6418,Z2235,Z2235⟩⟩,⟨⟨(R u68 Z366 68),Z3355,Z7724,(R u68 Z366 68)⟩,⟨Z1119,Z4644,Z1119,Z1119⟩,⟨Z1771,Z5670,Z1771,Z1771⟩,⟨(R u48 Z2409 48),Z6658,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u68 Z583 68),Z3574,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1305,(R (R Z5154 u60 60) u124 124),Z1305,Z1305⟩,⟨Z1948,(R (R Z5854 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2634,Z7047,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z743 79),Z3786,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1500,Z5342,Z1500,Z1500⟩,⟨(R u57 Z2102 57),Z6174,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2785 117),Z7280,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2848 117),Z7414,(R u65 Z25 65)⟩,⟨(R u79 (R u78 Z786 78) 79),Z3840,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1534 78),(R (R Z5387 u60 60) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2163,Z6253,Z2163,Z2163⟩⟩,⟨⟨(R u65 Z208 65),(R u121 (R u117 Z3136 117) 121),Z7582,(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),Z4422,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1653,(R (R Z5563 u60 60) u124 124),Z1653,Z1653⟩,⟨Z2299,Z6498,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z428 65),Z3420,Z7803,(R u65 Z428 65)⟩,⟨Z1163,(R (R Z4727 u60 60) u124 124),Z1163,Z1163⟩,⟨(R u4 Z1822 4),Z5724,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6753,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u78 Z635 78),Z3620,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1339,(R Z5217 u91 91),Z1339,Z1339⟩,⟨Z1976,Z5990,Z1976,Z1976⟩,⟨(R (R Z2692 u56 56) u60 60),Z7123,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z2926 57),Z7437,(R u68 (R u65 Z63 65) 68)⟩,⟨Z879,Z3884,Z879,Z879⟩,⟨Z1555,(R Z5423 u91 91),Z1555,Z1555⟩,⟨Z2184,Z6318,Z2184,Z2184⟩⟩,⟨⟨(R u78 Z269 78),(R u64 Z3219 64),Z7639,(R u78 Z269 78)⟩,⟨(R u117 Z1059 117),(R (R Z4504 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1715,Z5597,Z1715,Z1715⟩,⟨Z2348,Z6549,Z2348,Z2348⟩⟩,⟨⟨(R u78 Z479 78),Z3481,Z7846,(R u78 Z479 78)⟩,⟨(R Z1207 u56 56),Z5087,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u68 Z1860 68),(R (R Z5765 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6869,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),Z3677,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1415,Z5263,Z1415,Z1415⟩,⟨Z2011,Z6058,Z2011,Z2011⟩,⟨(R u53 Z2731 53),Z7191,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u121 Z2942 121),Z7457,(R u4 Z151 4)⟩,⟨Z914,(R (R Z4243 u60 60) u124 124),Z914,Z914⟩,⟨(R u79 Z1593 79),(R Z5472 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2216,Z6370,Z2216,Z2216⟩⟩,⟨⟨(R u4 Z335 4),Z3319,Z7700,(R u4 Z335 4)⟩,⟨Z1103,Z4588,Z1103,Z1103⟩,⟨Z1746,Z5642,Z1746,Z1746⟩,⟨(R u78 Z2384 78),Z6602,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z554 4),Z3539,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z5125,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u117 Z1913 117),(R (R Z5814 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,Z6983,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z704 78),Z3733,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1469,(R Z5322 u91 91),Z1469,Z1469⟩,⟨(R u120 Z2059 120),Z6126,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2753,Z7240,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u121 Z2982 121),Z7502,(R u68 Z168 68)⟩,⟨(R Z967 u91 91),(R Z4346 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u64 Z1619 64),Z5520,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2239,Z6434,Z2239,Z2239⟩⟩,⟨⟨(R u68 Z373 68),Z3373,Z7744,(R u68 Z373 68)⟩,⟨Z1125,(R (R Z4682 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1789,(R (R Z5684 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2418,Z6673,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z590 68),Z3581,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1315,(R (R Z5162 u60 60) u124 124),Z1315,Z1315⟩,⟨Z1952,(R (R Z5861 u60 60) u124 124),Z1952,Z1952⟩,⟨Z2646,Z7072,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z747 79),Z3792,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1505,Z5350,Z1505,Z1505⟩,⟨(R u121 Z2119 121),Z6190,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2789 117),Z7301,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u53 Z2821 53),Z7348,(R u1 Z13 1)⟩,⟨(R u79 Z752 79),Z3801,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1515,Z5362,Z1515,Z1515⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u68 Z173 68),(R u57 Z3012 57),Z7517,(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1624 64),Z5534,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2255 48),Z6454,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z387,Z3382,Z7759,Z387⟩,⟨Z1134,(R (R Z4698 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1799,(R (R Z5699 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u79 Z2442 79),Z6690,(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3589,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1322,(R (R Z5180 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1962,Z5914,Z1962,Z1962⟩,⟨Z2660,Z7078,Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z2901 120),Z7421,(R u65 Z30 65)⟩,⟨Z811,Z3868,Z811,Z811⟩,⟨Z1539,Z5403,Z1539,Z1539⟩,⟨Z2171,Z6270,Z2171,Z2171⟩⟩,⟨⟨Z225,(R u64 Z3171 64),Z7595,Z225⟩,⟨(R u68 Z1013 68),Z4448,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1658 u128 128),Z5575,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2318,Z6518,Z2318,Z2318⟩⟩,⟨⟨Z456,Z3428,Z7812,Z456⟩,⟨Z1178,Z5060,Z1178,Z1178⟩,⟨(R u4 Z1833 4),Z5741,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u48 Z2465 48),Z6784,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u79 Z641 79),Z3639,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1349,(R (R Z5232 u60 60) u124 124),Z1349,Z1349⟩,⟨Z1990,Z6010,Z1990,Z1990⟩,⟨(R u120 Z2704 120),Z7131,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 Z2931 121),Z7442,(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,Z4127,Z890,Z890⟩,⟨Z1564,(R Z5433 u91 91),Z1564,Z1564⟩,⟨Z2189,Z6334,Z2189,Z2189⟩⟩,⟨⟨(R Z303 u15 15),Z3256,Z7679,(R Z303 u15 15)⟩,⟨(R u117 Z1069 117),(R (R Z4542 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨Z2354,Z6557,Z2354,Z2354⟩⟩,⟨⟨Z509,Z3495,Z509,Z509⟩,⟨Z1219,Z5104,Z1219,Z1219⟩,⟨(R u53 Z1874 53),(R (R Z5786 u60 60) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6902,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z3689,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1432,(R (R Z5282 u60 60) u124 124),Z1432,Z1432⟩,⟨Z2022,Z6078,Z2022,Z2022⟩,⟨(R u117 Z2738 117),Z7196,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 Z2951 57),Z7470,(R u4 Z156 4)⟩,⟨Z924,Z4272,Z924,Z924⟩,⟨Z1606,(R Z5494 u91 91),Z1606,Z1606⟩,⟨Z2222,Z6390,Z2222,Z2222⟩⟩,⟨⟨(R u4 Z346 4),Z3331,Z7712,(R u4 Z346 4)⟩,⟨Z1110,(R (R Z4610 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1760,(R (R Z5651 u60 60) u124 124),Z1760,Z1760⟩,⟨(R Z2395 u112 112),Z6622,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u4 Z563 4),Z3547,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1935,Z5827,Z1935,Z1935⟩,⟨Z2608,Z7005,Z2608,Z2608⟩⟩,⟨⟨(R u79 Z736 79),Z3741,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1476,Z5329,Z1476,Z1476⟩,⟨(R u120 Z2072 120),Z6142,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2762 53),Z7245,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 (R u117 Z2835 117) 120),Z7389,(R u1 Z17 1)⟩,⟨(R u79 Z756 79),Z3809,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1527,Z5372,Z1527,Z1527⟩,⟨Z2147,Z6222,Z2147,Z2147⟩⟩,⟨⟨(R u1 Z180 1),(R u121 Z3036 121),Z7526,(R u1 Z180 1)⟩,⟨(R u4 Z984 4),(R (R Z4410 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1634,Z5545,Z1634,Z1634⟩,⟨(R (R Z2289 u112 112) u124 124),Z6470,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z402 1),Z3388,Z7778,(R u1 Z402 1)⟩,⟨Z1151,Z4708,Z1151,Z1151⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R u79 Z2446 79),Z6719,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3595,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1330,(R (R Z5191 u60 60) u124 124),Z1330,Z1330⟩,⟨Z1968,Z5966,Z1968,Z1968⟩,⟨Z2665,Z7087,Z2665,Z2665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2908 120),Z7428,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z3877,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1543 78),(R (R Z5409 u60 60) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2176,Z6298,Z2176,Z2176⟩⟩,⟨⟨(R Z250 u14 14),Z3204,Z7608,(R Z250 u14 14)⟩,⟨(R u53 Z1027 53),Z4466,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1692 65),(R (R Z5585 u60 60) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2323,Z6534,Z2323,Z2323⟩⟩,⟨⟨(R Z465 u14 14),Z3445,Z7827,(R Z465 u14 14)⟩,⟨Z1182,Z5075,Z1182,Z1182⟩,⟨(R u4 Z1838 4),Z5752,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u48 Z2469 48),Z6798,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z681 78),Z3645,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1364,Z5238,Z1364,Z1364⟩,⟨Z2003,Z6030,Z2003,Z2003⟩,⟨(R u53 Z2723 53),Z7139,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 Z2935 121),Z7448,(R u68 (R u65 Z116 65) 68)⟩,⟨Z899,(R (R Z4178 u60 60) u124 124),Z899,Z899⟩,⟨(R Z1574 u15 15),(R Z5442 u91 91),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2196,Z6342,Z2196,Z2196⟩⟩,⟨⟨(R u79 Z315 79),(R Z3261 u128 128),Z7691,(R u79 Z315 79)⟩,⟨Z1087,Z4552,Z1087,Z1087⟩,⟨Z1737,Z5617,Z1737,Z1737⟩,⟨(R u48 Z2362 48),Z6570,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z518 u15 15),Z3503,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u120 Z1224 120),Z5114,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u53 Z1891 53),Z5794,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2573,Z6935,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z697 78),Z3712,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5302,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2027,Z6094,Z2027,Z2027⟩,⟨(R u117 Z2742 117),Z7200,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u57 Z2955 57),Z7477,(R u68 Z161 68)⟩,⟨Z941,Z4296,Z941,Z941⟩,⟨Z1612,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1612,Z1612⟩,⟨Z2228,Z6409,Z2228,Z2228⟩⟩,⟨⟨(R u4 Z353 4),Z3351,Z7720,(R u4 Z353 4)⟩,⟨Z1116,Z4632,Z1116,Z1116⟩,⟨Z1764,Z5663,Z1764,Z1764⟩,⟨(R u48 Z2404 48),Z6642,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u68 Z577 68),Z3566,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1299,Z5147,Z1299,Z1299⟩,⟨Z1945,(R (R Z5835 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2613,Z7028,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z740 79),Z3778,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1497,Z5338,Z1497,Z1497⟩,⟨(R u57 Z2089 57),Z6158,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7261,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2845 117),Z7405,(R u65 Z22 65)⟩,⟨(R u48 Z778 48),Z3835,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1531,Z5380,Z1531,Z1531⟩,⟨Z2157,Z6242,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z202 65),(R u57 (R u53 Z3116 53) 57),Z7555,(R u65 Z202 65)⟩,⟨(R u4 Z990 4),Z4418,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1644,Z5551,Z1644,Z1644⟩,⟨(R (R Z2293 u112 112) u124 124),Z6486,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3415,Z7785,(R u65 Z422 65)⟩,⟨Z1158,(R (R Z4724 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1816,Z5719,Z1816,Z1816⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6742,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u78 Z631 78),Z3611,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1336,Z5207,Z1336,Z1336⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R Z2689 u56 56),Z7101,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z2920 57),Z7434,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),Z3881,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1548,Z5417,Z1548,Z1548⟩,⟨Z2180,Z6310,Z2180,Z2180⟩⟩,⟨⟨(R u78 Z263 78),(R Z3208 u128 128),Z7623,(R u78 Z263 78)⟩,⟨(R u117 Z1053 117),Z4484,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1703 65),Z5593,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2345,Z6542,Z2345,Z2345⟩⟩,⟨⟨(R u78 Z473 78),Z3471,Z7837,(R u78 Z473 78)⟩,⟨Z1196,Z5080,Z1196,Z1196⟩,⟨(R u68 Z1854 68),Z5759,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6833,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u78 Z685 78),Z3671,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨Z2008,Z6046,Z2008,Z2008⟩,⟨(R u53 Z2727 53),Z7164,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u121 Z2939 121),Z7454,(R u4 Z145 4)⟩,⟨Z908,Z4204,Z908,Z908⟩,⟨(R u79 Z1587 79),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u79 Z1587 79),(R u79 Z1587 79)⟩,⟨Z2210,Z6361,Z2210,Z2210⟩⟩,⟨⟨(R u79 Z327 79),(R u64 (R u48 Z3274 48) 64),Z7695,(R u79 Z327 79)⟩,⟨Z1098,(R (R Z4578 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨(R u78 Z2381 78),Z6586,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z546,Z3530,Z546,Z546⟩,⟨Z1235,Z5121,Z1235,Z1235⟩,⟨(R u117 Z1907 117),Z5806,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2585,Z6942,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z701 78),Z3721,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1450,(R (R Z5311 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2031,Z6114,Z2031,Z2031⟩,⟨(R u117 Z2748 117),Z7221,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 Z2979 121),Z7491,(R u68 Z165 68)⟩,⟨Z956,Z4312,Z956,Z956⟩,⟨(R u64 Z1616 64),Z5513,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩⟩,⟨⟨(R u68 Z367 68),Z3357,Z7734,(R u68 Z367 68)⟩,⟨Z1121,Z4648,Z1121,Z1121⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨Z2412,Z6662,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z586 68),Z3575,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1310,Z5155,Z1310,Z1310⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨Z2635,Z7068,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z744 79),Z3787,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1501,Z5344,Z1501,Z1501⟩,⟨(R u121 Z2112 121),Z6178,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2786 117),Z7283,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2891 120),Z7416,(R u65 Z26 65)⟩,⟨(R u79 (R u78 Z787 78) 79),Z3841,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1535,Z5389,Z1535,Z1535⟩,⟨Z2164,Z6254,Z2164,Z2164⟩⟩,⟨⟨(R u65 Z212 65),(R u121 (R u117 Z3142 117) 121),Z7584,(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),Z4424,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1654 u128 128),Z5564,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2302,Z6502,Z2302,Z2302⟩⟩,⟨⟨(R u65 Z430 65),Z3422,Z7806,(R u65 Z430 65)⟩,⟨Z1167,(R (R Z4728 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u4 Z1825 4),(R (R Z5729 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2461 48),Z6768,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u79 Z637 79),Z3632,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1340,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1340,Z1340⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨(R u120 Z2693 120),Z7124,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2927 57),Z7438,(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,Z3885,Z882,Z882⟩,⟨Z1557,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1557,Z1557⟩,⟨Z2185,Z6322,Z2185,Z2185⟩⟩,⟨⟨(R u78 Z274 78),(R u64 Z3220 64),Z7640,(R u78 Z274 78)⟩,⟨(R u117 Z1062 117),Z4508,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1720,Z5599,Z1720,Z1720⟩,⟨(R u48 Z2349 48),Z6550,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z482,Z3488,Z482,Z482⟩,⟨(R Z1208 u56 56),(R (R (R Z5099 u60 60) u91 91) u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u68 Z1862 68),Z5766,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6874,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z3682,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1418 u60 60),(R (R Z5265 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2012,Z6061,Z2012,Z2012⟩,⟨(R u53 Z2732 53),Z7192,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u121 Z2943 121),Z7458,(R u4 Z152 4)⟩,⟨Z915,(R (R Z4244 u60 60) u124 124),Z915,Z915⟩,⟨Z1594,(R Z5476 u91 91),Z1594,Z1594⟩,⟨Z2217,Z6374,Z2217,Z2217⟩⟩,⟨⟨(R u4 Z339 4),Z3321,Z7701,(R u4 Z339 4)⟩,⟨Z1104,Z4592,Z1104,Z1104⟩,⟨Z1749,(R (R Z5644 u60 60) u124 124),Z1749,Z1749⟩,⟨Z2391,Z6606,Z2391,Z2391⟩⟩,⟨⟨(R u4 Z555 4),Z3540,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),Z5126,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u117 Z1914 117),(R (R Z5815 u60 60) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,Z6985,Z2602,Z2602⟩⟩,⟨⟨(R u79 Z732 79),Z3735,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1470,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1470,Z1470⟩,⟨Z2060,Z6129,Z2060,Z2060⟩,⟨(R u53 Z2758 53),Z7241,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z2998 u124 124),Z7508,(R u68 Z169 68)⟩,⟨(R Z968 u91 91),(R Z4350 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1620,Z5524,Z1620,Z1620⟩,⟨Z2240,Z6438,Z2240,Z2240⟩⟩,⟨⟨(R u68 Z377 68),Z3375,Z7749,(R u68 Z377 68)⟩,⟨Z1126,(R (R Z4684 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1790,Z5685,Z1790,Z1790⟩,⟨Z2438,Z6674,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z592 68),Z3582,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1316,Z5164,Z1316,Z1316⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨Z2647,Z7073,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z748 79),Z3793,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1507,Z5351,Z1507,Z1507⟩,⟨(R u121 Z2121 121),Z6193,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),Z7303,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37966 ok37966)
