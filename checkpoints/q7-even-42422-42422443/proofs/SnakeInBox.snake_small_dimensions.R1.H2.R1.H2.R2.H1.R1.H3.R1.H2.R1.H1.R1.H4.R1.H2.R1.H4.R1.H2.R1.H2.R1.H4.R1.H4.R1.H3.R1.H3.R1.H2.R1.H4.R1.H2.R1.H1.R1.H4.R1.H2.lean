import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s37365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 6493974574551758274586) (lf 90117)) (node (lf 99517413499043) (lf 125353386279012) (lf 99517413499043) (lf 99517413499043)) (node (lf 1515697) (lf 1026938369496318038) (lf 1515697) (lf 1515697)) (node (lf 130307766132901) (lf 7305649320498383061004) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384601) (lf 3441009) (lf 990893083829141536) (lf 1384601)) (node (lf 12550791339) (lf 963864886713696300) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1022398488803180558) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 8559982882616152113166) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 981880385338818606) (lf 990893084231794726) (lf 10403094675)) (node (lf 62125695672337) (lf 7896044232040197341236) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 1022439171539320858) (lf 62127843418129) (lf 62127843418129)) (node (lf 958517) (lf 8559964871516177481748) (lf 958517) (lf 958517))) (node (node (lf 10805797013) (lf 102263037575175) (lf 1044939574134423612) (lf 10805797013)) (node (lf 93694038668630720082395158) (lf 7516979254) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 124809065988156) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 7010483406417541988374) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3375445) (lf 7010591495007622332442) (lf 1597575)) (node (lf 56628003266595) (lf 8456634375) (lf 56628003266595) (lf 56628003266595)) (node (lf 6778626117) (lf 119855223930970) (lf 6778626117) (lf 6778626117)) (node (lf 9076870068535266394278) (lf 972854491232043020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3391869) (lf 990899680899006496) (lf 11476885643)) (node (lf 97318390292645) (lf 94566456721452) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 8191093037137563779086) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 98964972765236) (lf 828759092486406192) (lf 1237015)) (node (lf 3691421747) (lf 963869284625989684) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1022439171941974048) (lf 14430134419) (lf 14430134419)) (node (lf 2023641) (lf 7674584206371291693076) (lf 2023641) (lf 2023641))) (node (node (lf 2214813711) (lf 981902375571374166) (lf 990899682912272446) (lf 2214813711)) (node (lf 12416622745) (lf 918836587021303866) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 138003474841668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260709) (lf 7010510428015306260502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7674728324857902694426) (lf 1105927)) (node (lf 2751782949) (lf 8043591158634331406380) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 8322416736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 666610814203101198) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154255887) (lf 783720902088310828) (lf 8560036937906308562980) (lf 3154255887)) (node (lf 26941189316623) (lf 837765194645454894) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1022407285433204758) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 7969822180245194080270) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410069) (lf 112159112134710) (lf 8191291214212866113584) (lf 3825410069)) (node (lf 33538661834789) (lf 1035926878798266420) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151174) (lf 124805710315558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 972858889278554132) (lf 2056379) (lf 2056379))) (node (node (lf 6375530511) (lf 119855693824090) (lf 8560262135479863541828) (lf 6375530511)) (node (lf 1126004372998078634) (lf 1026922977138868282) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451415) (lf 127558584336488) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457327) (lf 7674674279463350894614) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3457381) (lf 7969741125347505913888) (lf 598033)) (node (lf 15637749925) (lf 7896044227642150830124) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022401787203895308) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 7969669057857863204878) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 94565516541959) (lf 120957285400612) (lf 5436219409)) (node (lf 105015105904807) (lf 95665833902126) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966988943) (lf 1130525562327777302) (lf 14966988943) (lf 14966988943)) (node (lf 2023651) (lf 990906276760911886) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 8456159239) (lf 990899682509619256) (lf 1269787)) (node (lf 828761849185206420) (lf 112157702848566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 1022439173015715888) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 7516979207) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 981896877409255500) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 6051207673089068548108) (lf 843875) (lf 843875)) (node (lf 3227961) (lf 8191210135125922136086) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 7231844337501482516506) (lf 286727)) (node (lf 125905692598437) (lf 126452763590758) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 8486529212276024311894) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 7010510422517748121612) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3359091) (lf 936836688792485920) (lf 1138699)) (node (lf 6862972516324592599178) (lf 981879285223211052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256454401242972170) (lf 1022407284896333838) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584194637) (lf 720654009731645454) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 1035923580867362862) (lf 972868784883204134) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 837768495059386420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078722576) (lf 1022408385615937568) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023543) (lf 6789122476433113088020) (lf 2023543) (lf 2023543))) (node (node (lf 14832328853) (lf 112156629106695) (lf 936857579513495612) (lf 14832328853)) (node (lf 1515577) (lf 125351842578486) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1022424880303865918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3490133) (lf 855768595756974106) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8456732679) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 1035947768579670106) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 8191210129628363997196) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 990900780410650656) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 810743596881182766) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 1022418280415428628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 990883187016384526) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 1026919680147488820) (lf 855780690384879664) (lf 5838921751)) (node (lf 3691405347) (lf 981883683135504436) (lf 3691405347) (lf 3691405347)) (node (lf 5570600981) (lf 1022413883442593828) (lf 5570600981) (lf 5570600981)) (node (lf 2007225) (lf 6789194534027151147028) (lf 2007225) (lf 2007225))) (node (node (lf 4228128791) (lf 1035945571099918422) (lf 8191291221909447508030) (lf 4228128791)) (node (lf 34638710399019) (lf 963872582355566650) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956933029609626) (lf 1022435875957178438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 8191102048734865047574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3490139) (lf 8560289133987883630618) (lf 581639)) (node (lf 3288670245) (lf 810742499382820908) (lf 3288670245) (lf 3288670245)) (node (lf 15503794375) (lf 1035953266943115364) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 8191020979543525720078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745222795) (lf 837764097616855084) (lf 7969786163542802956324) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 918829989012013102) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1022418280549646358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 855761998687207438) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 119855827861558) (lf 855785088431390776) (lf 5973155865)) (node (lf 33538930286613) (lf 918836583665713206) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 1022431475763118118) (lf 122610110882003) (lf 122610110882003)) (node (lf 1711436586065690684) (lf 990896381558767636) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551960982613844508686) (lf 119855089664007) (lf 990906280519008326) (lf 10551960982613844508686)) (node (lf 9224227823600260169882) (lf 1035930177198932026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070935) (lf 6051171644292049518604) (lf 14967070935) (lf 14967070935)) (node (lf 3260721) (lf 855766396733718550) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 792721499374354464) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 837764097012875308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 1022413881831981068) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 5903651735997144842254) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 94567060701228) (lf 990910676283883556) (lf 14026940559)) (node (lf 131403384938639) (lf 1035923580129165358) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 1022407285701640218) (lf 14966907023) (lf 14966907023)) (node (lf 2056403) (lf 1044956069359321102) (lf 2056403) (lf 2056403))) (node (node (lf 6107127819) (lf 963872583899070522) (lf 990906279579484216) (lf 6107127819)) (node (lf 1098977826827436180) (lf 1026938369496236086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 1022421581366280248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 8322285575) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 1026932872743518284) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 990874390789013516) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 8191237156723686408214) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8191075029336124031002) (lf 286739)) (node (lf 8412490009117514285188) (lf 126452159528967) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1035945569556414550) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 7231916387398939181068) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5033271307) (lf 3506547) (lf 1044923081459990560) (lf 5033271307)) (node (lf 33538393350181) (lf 1026915280557473836) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 124804099702798) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 7674566188674247294990) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 95666572329006) (lf 990896382766727206) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 8486421107193269551156) (lf 11879702701) (lf 11879702701)) (node (lf 114912656949392) (lf 124805307662368) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832377997) (lf 112157702848519) (lf 999913472794427452) (lf 14832377997)) (node (lf 1405154423445291032) (lf 126452159529014) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12765696388194831515674) (lf 138003474792510) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490079) (lf 6789140491931134230550) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106501) (lf 3490135) (lf 120956614311962) (lf 106501)) (node (lf 127005338443943) (lf 783720899605282860) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026930679425286276) (lf 119855224062042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 990906276626694156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 8191291205416773091360) (lf 9887797121270329483268)) (node (lf 1062946280693907620) (lf 918829986595913774) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849485) (lf 1022431474555158548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958063) (lf 7674638246268285353998) (lf 1958063) (lf 1958063))) (node (node (lf 117657945956486) (lf 98964972994612) (lf 120958090706992) (lf 117657945956486)) (node (lf 12148170899) (lf 98963563479092) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257321074708) (lf 1022425978070679588) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1777849) (lf 8191147083631627206676) (lf 1777849) (lf 1777849))) (node (node (lf 6375858209) (lf 117656804884566) (lf 1044956072580546622) (lf 6375858209)) (node (lf 94905178124558541550665754) (lf 981886980865081402) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832845004) (lf 124809335406672) (lf 14832845004) (lf 14832845004)) (node (lf 3326247) (lf 7305703369191469744150) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7010501426313609642016) (lf 1630343)) (node (lf 7046832169) (lf 981879282806997036) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 125352782299236) (lf 15503909063) (lf 15503909063)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 981879285692973100) (lf 7010591500505180471332) (lf 2214731791)) (node (lf 97318524510375) (lf 963865984212058158) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 1022424877619511318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 999877188910546958) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 125353251864630) (lf 120958627577912) (lf 14563877015)) (node (lf 93091568025196665124454420) (lf 1026922976333217846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 1130525563401519142) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902398014) (lf 8191291198819703324692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830161) (lf 119855223881735) (lf 999920077514719312) (lf 6509830161)) (node (lf 68723570810925) (lf 102263038115898) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 7010402336126691033100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 972859988790181910) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646727) (lf 3309929) (lf 7969786161343779700768) (lf 1646727)) (node (lf 3020251147) (lf 918828889500385324) (lf 3020251147) (lf 3020251147)) (node (lf 15638012103) (lf 1022424876948422668) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 693632411967373326) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 792724797909237798) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 95665968349230) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 124804905009178) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 102261024309255) (lf 999920075904106552) (lf 12550627475)) (node (lf 34638441930775) (lf 117656200593462) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 124809335210040) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7969687076654419230742) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 8456503303) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819316910) (lf 1035940072803582028) (lf 12819316910) (lf 12819316910)) (node (lf 59930430971973) (lf 6493974566855176880140) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 8191246163922941165590) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 6789194537325686030362) (lf 1335429)) (node (lf 1368103) (lf 126452897923174) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 117656200904790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 8191147079233580695564) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3449251) (lf 990896382364074016) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1035922480617537580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1022435872199081998) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 8560009904213916385294) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 98964972421172) (lf 7969930279830390702118) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 8043744285419708792884) (lf 11879686313) (lf 11879686313)) (node (lf 679955) (lf 1022425977802244128) (lf 679955) (lf 679955)) (node (lf 2023655) (lf 6493992585651732906004) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 112158642372613) (lf 1044953867785797692) (lf 120957017735308)) (node (lf 12416622761) (lf 8456732726) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350171) (lf 1022425980218163268) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359011) (lf 8560027923010472411158) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1155205) (lf 3227993) (lf 7969849208440028119066) (lf 1155205)) (node (lf 1035920284480454790) (lf 810742494550982700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 125352782102624) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 1044956069225103372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13758505101) (lf 3539327) (lf 999920074293493792) (lf 13758505101)) (node (lf 1062946280693858444) (lf 1026916379263418414) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960662733) (lf 1130525562193559572) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992464) (lf 8560081961807954444302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 98964973010996) (lf 7969876242132420296752) (lf 2214797335)) (node (lf 1482805) (lf 1026919679409291316) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1022439172210409508) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 990893083023835156) (lf 1040507) (lf 1040507))) (node (node (lf 4228079631) (lf 117656804900950) (lf 8560181070686570725444) (lf 4228079631)) (node (lf 105015911276715) (lf 1035930175722487866) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 124809335472216) (lf 6510338139) (lf 6510338139)) (node (lf 3522861) (lf 8191147084731138834454) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335879) (lf 3514795) (lf 6494001599448057430048) (lf 335879)) (node (lf 12416524455) (lf 94565516623916) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 8456732784) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 7010438366023221690382) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 94567060471852) (lf 8560118002699601379364) (lf 3288473613)) (node (lf 97318524477583) (lf 981880383795314734) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 1022435872735952918) (lf 14966988999) (lf 14966988999)) (node (lf 2007267) (lf 990896381156114446) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 7516635143) (lf 7969849224932702535736) (lf 12416458905)) (node (lf 99517816152213) (lf 102263037575222) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 1022424879364341808) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 999920073488187412) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 125353386082400) (lf 1044957174105440350) (lf 1335331)) (node (lf 1564735) (lf 963882478899740748) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 8190993956846249820172) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 7231979443291280621590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3457387) (lf 828750296393383968) (lf 1646725)) (node (lf 11611234467) (lf 963864884700430380) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 124809334849548) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 7674539167076483022862) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 918829990555516974) (lf 8191147093527231856678) (lf 1812111379)) (node (lf 1450033) (lf 98963563135028) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 1022425977399590938) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1024117) (lf 7674521155976508391444) (lf 1024117) (lf 1024117))) (node (node (lf 14698373275) (lf 102263507877946) (lf 936853181466918972) (lf 14698373275)) (node (lf 30239992635415) (lf 119855089664054) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 124807320944700) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 6125039690877872898070) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 1035953267681312868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819243169) (lf 112158642765900) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280612) (lf 8191075021639542636556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309885) (lf 999920073622405142) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 6789122479731647971354) (lf 548869)) (node (lf 125905692565667) (lf 125353252077668) (lf 125905692565667) (lf 125905692565667)) (node (lf 1515681) (lf 117655261151318) (lf 1515681) (lf 1515681)) (node (lf 128108474179749) (lf 7674584201973245181964) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3457393) (lf 8191183119025716002848) (lf 1646745)) (node (lf 11745452171) (lf 981879283209945132) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1022399588314824718) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 6125039686479826386958) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 95666572099630) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8043618184630142189620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192777) (lf 1130525562596212762) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 5903651739295679725588) (lf 2007269) (lf 2007269))) (node (node (lf 10805797005) (lf 102263642112058) (lf 936856480001851452) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 8322285622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 15235514428) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 7231844335302459260950) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3391829) (lf 7674674281662374150170) (lf 1204363)) (node (lf 56628540137507) (lf 9060728944) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681079912863791333380) (lf 1026940569324912730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 999876089398919180) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624369291) (lf 3416479) (lf 8191237162221244547104) (lf 13624369291)) (node (lf 97318390292621) (lf 810743594062610478) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 1022407285298987028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 6789149494732342476814) (lf 8523751535) (lf 8523751535))) (node (node (lf 3691192343) (lf 98962489376775) (lf 7674674293757002055728) (lf 3691192343)) (node (lf 3959857203) (lf 963869284760207412) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 2023609) (lf 990882087907393556) (lf 2023609) (lf 2023609))) (node (node (lf 4228128795) (lf 117656804655190) (lf 8191237178713918963774) (lf 4228128795)) (node (lf 1515689) (lf 8043744288718243676218) (lf 1515689) (lf 1515689)) (node (lf 122610245001371) (lf 1022439174357893188) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 7305658333195195957270) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3391835) (lf 8560172040397571784730) (lf 122887)) (node (lf 3288670247) (lf 810742497369554988) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504451858438) (lf 8456634464) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257833) (lf 7010429358823966933006) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239499) (lf 810742499852582956) (lf 6789194542823244169252) (lf 3154239499)) (node (lf 34637904994319) (lf 837765195719196718) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 1022408384944848918) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 990893082621181966) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 112159246352438) (lf 990910677089189936) (lf 5972893717)) (node (lf 33538661834773) (lf 98964368916532) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 1022421580158320678) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1711436586065756268) (lf 120956211658772) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6375858199) (lf 119855828041818) (lf 999920076709412932) (lf 6375858199)) (node (lf 1126004372998078618) (lf 1026922977944174650) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087639) (lf 1044959923018727518) (lf 6376087639) (lf 6376087639)) (node (lf 3522863) (lf 990893083158052886) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335897) (lf 3506533) (lf 8191102054232423186464) (lf 335897)) (node (lf 12416589993) (lf 8043618180232095678508) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1022405085738827788) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 990874390923231246) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 94566321848325) (lf 999889283538452516) (lf 9731956877)) (node (lf 96218744414351) (lf 95665968119854) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 1044959918186889238) (lf 16040730767) (lf 16040730767)) (node (lf 2023635) (lf 8191291195521168441358) (lf 2023635) (lf 2023635))) (node (node (lf 3959644179) (lf 9060728886) (lf 8191237175415384080440) (lf 3959644179)) (node (lf 1098979476296319140) (lf 112158508154934) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 1130525564072607792) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 6493947550754970746902) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 9060614240) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 112157703012428) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 7010438364923710062604) (lf 811075) (lf 811075)) (node (lf 3277113) (lf 8560145016600784257046) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7305631313796454940698) (lf 155659)) (node (lf 125906229469349) (lf 126452897808486) (lf 125906229469349) (lf 125906229469349)) (node (lf 4765294659) (lf 1026938370301657174) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 7969741114352389636108) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3391859) (lf 972865486348320800) (lf 1006739467)) (node (lf 1417261) (lf 94565516967980) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1022408384407977998) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 7010483402019495477262) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 95666438012974) (lf 120957419618342) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 837768495193604148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 1022413883174158368) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800679) (lf 720657308266528788) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832328845) (lf 112159246516300) (lf 120959567183932) (lf 14832328845)) (node (lf 31339772813353) (lf 125352647884854) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844703002698) (lf 1022431477373730878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 990879889018322966) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3408215) (lf 882790193923850266) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9060728956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1035947769384976474) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 7674728317161321299980) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 8191246169420499304480) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 810743598760230958) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531337228) (lf 124804502355988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 6789194530728616263694) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 1035926877187244037) (lf 882802288551755824) (lf 84023517546404981246148614)) (node (lf 3959840803) (lf 981883683269722164) (lf 3959840803) (lf 3959840803)) (node (lf 7852466245) (lf 1022418281489170468) (lf 7852466245) (lf 7852466245)) (node (lf 16443580633) (lf 792714902304587796) (lf 16443580633) (lf 16443580633))) (node (node (lf 6375612439) (lf 117656804786262) (lf 990910678028714046) (lf 6375612439)) (node (lf 34638710399003) (lf 963872583160873018) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 124809335324742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 6789194535126662774806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3539291) (lf 6493992592248802672672) (lf 1171591)) (node (lf 3825541157) (lf 837764092583657516) (lf 3825541157) (lf 3825541157)) (node (lf 14430036163) (lf 1035953267077333092) (lf 14430036163) (lf 14430036163)) (node (lf 909421) (lf 8559955861018387841038) (lf 909421) (lf 909421))) (node (node (lf 783705509597364358) (lf 918828887084204039) (lf 8191147092427720228900) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 918829989817319470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 124804636573718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 936826793187835918) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 8926265398) (lf 891813885987225656) (lf 10268893333)) (node (lf 31339638464533) (lf 963872580610506806) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1022435873809694758) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347516) (lf 8191210134026410508308) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613441822734) (lf 119855828140122) (lf 999920076843630662) (lf 10551960982613441822734)) (node (lf 33539064504365) (lf 1035930177333149754) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967062742) (lf 6124958620587021942796) (lf 14967062742) (lf 14967062742)) (node (lf 3309873) (lf 882787994900594710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187975) (lf 3539303) (lf 7010555469509138186272) (lf 1187975)) (node (lf 1400875) (lf 837764097147093036) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1022418279878557708) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 6125012664882062114830) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 94566926499884) (lf 8191327236412815376420) (lf 11879456909)) (node (lf 131404458745999) (lf 1035923580263383086) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040648847) (lf 1022408385213284378) (lf 16040648847) (lf 16040648847)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371))) (node (node (lf 6107389979) (lf 981886982408585274) (lf 8191291218610912624696) (lf 6107389979)) (node (lf 1098979476296204436) (lf 1035945568885194806) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076770979996205891734) (lf 1022424879901212728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 9060712544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 1026932873548824652) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 8191029985643268849676) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 8560172038198548529174) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 8560009910810986151962) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 126452897906790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1035945570361720918) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7674638245168773726220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3539315) (lf 7231979448788838760480) (lf 9597722763)) (node (lf 26941055082509) (lf 1026915281362780204) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 1022424877082640398) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 7969714093854136991758) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 95666438127662) (lf 8191210143922015158310) (lf 1220629)) (node (lf 97318524526737) (lf 918833287546896436) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1022421579755667488) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 990879888884105236) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 112159246647372) (lf 1044949469739221052) (lf 14832279693)) (node (lf 11511025036863824265240) (lf 126452293746742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 1022439173955239998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211553) (lf 738672806287671318) (lf 3211553) (lf 3211553)))) (node (node (node (lf 172037) (lf 3539287) (lf 999883785980313626) (lf 172037)) (node (lf 127005338427555) (lf 8486285994806401679404) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 119855224160346) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 8191291194421656813580) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3441023) (lf 8560226086891635212320) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 963865983540707374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1022435872601735188) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 7969786151448175050766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117657878806662) (lf 98964368424967) (lf 999895880608219184) (lf 117657878806662)) (node (lf 12550824099) (lf 98964368785460) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886631444) (lf 1022431475628900388) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 15638143161) (lf 7010591491709087449108) (lf 15638143161) (lf 15638143161))) (node (node (lf 1812127759) (lf 117656200593413) (lf 8560289153779092930622) (lf 1812127759)) (node (lf 94905178124558541550600218) (lf 981886981670387770) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 138003474939984) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7674638250666331865110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 57349) (lf 3440993) (lf 7674584212968361459744) (lf 57349)) (node (lf 7046897705) (lf 94564442882092) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 126452159610982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 6493929531958414721038) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 981879285827190828) (lf 7674674287159932289060) (lf 3288473615)) (node (lf 105015240155307) (lf 963865986091106350) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415751) (lf 1022425977131155478) (lf 14027415751) (lf 14027415751)) (node (lf 111830139851395718072385586) (lf 1044913185855340558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 126452897726518) (lf 999900278654730296) (lf 10805780629)) (node (lf 93091568025198314593222676) (lf 1035930175722176566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 1044959919260631078) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 8560226080294565445652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297089471455625232) (lf 119855828156506) (lf 1044956073788506192) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 963882476886474828) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 7674485122781442850828) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 120956345876502) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3342697) (lf 990888685782564896) (lf 1187973)) (node (lf 3959808043) (lf 918828890305691692) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 1022425976460066828) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 7010456380421731205134) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 95666437537838) (lf 7674638259462424887334) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 837768490630168628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1022421579353014298) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9224480056518695862450) (lf 6789077440436839301140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 102263641866298) (lf 1044956072177893432) (lf 14698111123)) (node (lf 65425170178103) (lf 119853210615862) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288983) (lf 1022439173552586808) (lf 6510288983) (lf 6510288983)) (node (lf 3195149) (lf 990876590483390486) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 9060728928) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819308721) (lf 1035940072937799756) (lf 12819308721) (lf 12819308721)) (node (lf 59930430971941) (lf 720652910220017676) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195197) (lf 990906277297782806) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 7010555466210603302938) (lf 1138823)) (node (lf 30239321546787) (lf 8926494832) (lf 30239321546787) (lf 30239321546787)) (node (lf 1613893) (lf 1026940568519573594) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7969822179145682452492) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3187075) (lf 8191210140623480274976) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 1035922480751755308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 124809334865934) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 738668408241160206) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925139) (lf 98965106638900) (lf 990906278371524646) (lf 12147925139)) (node (lf 11879686289) (lf 963869282746941492) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 738671706776043540) (lf 2023639) (lf 2023639))) (node (node (lf 120956615032972) (lf 112159112544332) (lf 122060555403324) (lf 120956615032972)) (node (lf 12416622745) (lf 7896125300132025040954) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 1022431477776384068) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178789) (lf 6494001593950499291158) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3277145) (lf 990896381961420826) (lf 1220741)) (node (lf 1035923583082487942) (lf 6862999537914772619308) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687883331) (lf 126451354222688) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282160193960348811304) (lf 5534689832924518449166) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13758734477) (lf 126452897726469) (lf 1044956070567280672) (lf 13758734477)) (node (lf 1433647) (lf 95665028251694) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1044959918052671508) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 828740400788733966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 98965107228724) (lf 990899681972748336) (lf 3825410071)) (node (lf 33538930286643) (lf 1026919679543509044) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 8560117993903508357140) (lf 1007707) (lf 1007707))) (node (node (lf 6375563279) (lf 119855827910746) (lf 7969930296323065118788) (lf 6375563279)) (node (lf 105015911276699) (lf 102262098362426) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1022439175700070488) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359023) (lf 8560081966206000955414) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598023) (lf 3375461) (lf 6789149504627947126816) (lf 598023)) (node (lf 15637749927) (lf 94566321930284) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 1022395190134030348) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 7231799294908138962958) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 855774093315112996) (lf 5435957261)) (node (lf 131403519221927) (lf 981880384600621102) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 124809334931478) (lf 16040730823) (lf 16040730823)) (node (lf 2007251) (lf 8191210130727875624974) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 8926494774) (lf 990896383974686776) (lf 14563942553)) (node (lf 101716973625493) (lf 963882476215304246) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1022431476434206768) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 1044956069761974292) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 126450683084805) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 981896875395989580) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738332016672) (lf 666609714691473420) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 7674701301061115166742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7010591498306157215776) (lf 1253521)) (node (lf 12550774955) (lf 8412679162496524402732) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1022439170599796748) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 7969687072256372719630) (lf 2056395) (lf 2056395))) (node (node (lf 3422724115) (lf 963865986695086126) (lf 8560081975002093977638) (lf 3422724115)) (node (lf 62125695688749) (lf 98964368441396) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 7969669061156398088212) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868947) (lf 102262903357447) (lf 972881979022753852) (lf 120409073868947)) (node (lf 34638307581975) (lf 119855223881782) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 124807723647036) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 6493974572352735019030) (lf 3326221) (lf 3326221))) (node (node (lf 95119098552483) (lf 125353251962980) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564849) (lf 981902372954128470) (lf 1564849) (lf 1564849)) (node (lf 107598382910851810972958756) (lf 738667308729532428) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3350935) (lf 1044956069896192022) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 720660606801412122) (lf 90119)) (node (lf 125906229436579) (lf 125353386295396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1450145) (lf 117656066457686) (lf 1450145) (lf 1450145)) (node (lf 130307497435301) (lf 7969732107153134878732) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646761) (lf 3482023) (lf 8560118000500578123808) (lf 1646761)) (node (lf 12550758563) (lf 981879284283686956) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1022401787338113038) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 6493974567954688507918) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161191059) (lf 1035923578652311557) (lf 855775192826740774) (lf 14161191059)) (node (lf 11216124826914795126824) (lf 837768493180338228) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192721) (lf 1044959918455324698) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007221) (lf 6051252713483388846100) (lf 2007221) (lf 2007221))) (node (node (lf 14832378011) (lf 963882479503720524) (lf 120959432949820) (lf 14832378011)) (node (lf 93696104730989123407855638) (lf 8456503350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374549144) (lf 138003608223804) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 7305631311597431685142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3424597) (lf 8191183115727181119514) (lf 1335435)) (node (lf 56628540203047) (lf 8456732677) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342723) (lf 1026940570130219098) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076843046387410583718) (lf 7969849200743446724620) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 8560172043696106668064) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 6862999539014284247086) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 1022408384810631188) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584210991) (lf 747675607495917582) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838675991) (lf 98965106982964) (lf 8191183127821809025072) (lf 5838675991)) (node (lf 3557187619) (lf 981883681256456244) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1044959918857977888) (lf 14698569875) (lf 14698569875)) (node (lf 2007273) (lf 6494001592850987663380) (lf 2007273) (lf 2007273))) (node (node (lf 6375612443) (lf 1026938371845161046) (lf 7969930293024530235454) (lf 6375612443)) (node (lf 1515673) (lf 963872581281824826) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029675210) (lf 1044959921273897028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326245) (lf 7674593214670058078230) (lf 3326245) (lf 3326245)))) (node (node (node (lf 188423) (lf 3440987) (lf 8191291202118238208026) (lf 188423)) (node (lf 3825541159) (lf 8486313016404165951532) (lf 3825541159) (lf 3825541159)) (node (lf 13490512067) (lf 8456732768) (lf 13490512067) (lf 13490512067)) (node (lf 15638241481) (lf 7674512145478718750734) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448974183116652550) (lf 810742494416699399) (lf 792723698397610020) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 837765196524503086) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 1022413882503069718) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 8191183109130111352846) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 117656804573238) (lf 8191327243009885143088) (lf 3825475609)) (node (lf 29140480991253) (lf 98964503134260) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1022424878693253158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 999880487445430292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375858191) (lf 119855089664005) (lf 1044956072983199812) (lf 6375858191)) (node (lf 1126004372998013082) (lf 1026922978078392378) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523604059) (lf 5534662810227242549260) (lf 8523604059) (lf 8523604059)) (node (lf 3211569) (lf 8191183113528157863958) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598041) (lf 3408231) (lf 8560036935707285307424) (lf 598041)) (node (lf 15637815465) (lf 837764095133827116) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1022407284762116108) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 8191029986742780477454) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 94566926483500) (lf 990896382632509476) (lf 10805715087)) (node (lf 105015105904783) (lf 1026916381008625710) (lf 105015105904783) (lf 105015105904783)) (node (lf 13624729743) (lf 1022405086678351898) (lf 13624729743) (lf 13624729743)) (node (lf 2023603) (lf 990910674807488526) (lf 2023603) (lf 2023603))) (node (node (lf 6107127827) (lf 918836587625283642) (lf 8560181064089500958776) (lf 6107127827)) (node (lf 1098979476296319124) (lf 112158642372662) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 1044959919931719728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3383707) (lf 6789095455934860443670) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 8322285573) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 112158508318796) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 7674521151578461880332) (lf 811043) (lf 811043)) (node (lf 3309881) (lf 7674728322658879438870) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7674566195271317061658) (lf 286731)) (node (lf 125906229502117) (lf 126452159528965) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033746499) (lf 1026938371106963542) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 990883186882166796) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3424627) (lf 120957016965152) (lf 1812045835)) (node (lf 26941055131661) (lf 94566322274348) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 7231844330904412749838) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 95666572230702) (lf 1044926379994873894) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 918833286473154612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027432137) (lf 1022418281220735008) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747853) (lf 1035940071326973957) (lf 972891874627551292) (lf 10805747853)) (node (lf 11511025036863824265240) (lf 125352782102582) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696389844703002650) (lf 1022435875420307518) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326231) (lf 8191075027137100775446) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3424599) (lf 936833390257602586) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 783720896786710572) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 918844288368394372) (lf 1035947769519194202) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 8560172032700990390284) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 8560181050895361425440) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 810743598894448686) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1022421578950361108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 792711603769704462) (lf 1958119) (lf 1958119))) (node (node (lf 83573018345606) (lf 1035926877187244039) (lf 936845484885508144) (lf 83573018345606)) (node (lf 12550840499) (lf 1026919677798645812) (lf 12550840499) (lf 12550840499)) (node (lf 5973254165) (lf 124805576097828) (lf 5973254165) (lf 5973254165)) (node (lf 1908953) (lf 7674638249566820237332) (lf 1908953) (lf 1908953))) (node (node (lf 4228128783) (lf 117656670666838) (lf 8191327250706466537534) (lf 4228128783)) (node (lf 34638576050203) (lf 963872583295090746) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1044959921408114758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 792716001816215574) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3318163) (lf 6789140497428692369440) (lf 1237127)) (node (lf 7046766629) (lf 918828887084285996) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 125352647983204) (lf 15503777987) (lf 15503777987)) (node (lf 893027) (lf 5682272792713718054926) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 963864884028997637) (lf 8560081973902582349860) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 918829989951537198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 855766399216762902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 972855590743670798) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 6442893319) (lf 936849882932019256) (lf 10805780631)) (node (lf 33538661720085) (lf 981886979388424246) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 124809335062566) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 7969930269934786052116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 119855223881733) (lf 990910679236673616) (lf 1318945)) (node (lf 68723570860085) (lf 102262903799866) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018385) (lf 6493893502061884063756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 891795194289553430) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253511) (lf 3211625) (lf 7231916398394055458848) (lf 1253511)) (node (lf 3154485291) (lf 7896125292435443646508) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 124803965485068) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 6493947546356924235790) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 94566456066055) (lf 1044956070835716132) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 95665834033198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 1022413882771505178) (lf 16040845455) (lf 16040845455)) (node (lf 1859795) (lf 5682272796012252938260) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 102261024309253) (lf 990910677626060856) (lf 50031738707987)) (node (lf 34638441930803) (lf 117655261069366) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061472918) (lf 1022431476971077688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 8456503301) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1026932873683042380) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 990876589812301836) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 7969885235038023893014) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 738675005310926874) (lf 1138821)) (node (lf 8412526040113556504708) (lf 126452293746693) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 117656066588758) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 7969786150348663422988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3252619) (lf 7674701306558673305632) (lf 10403029131)) (node (lf 33538393350157) (lf 1026915281496997932) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794251) (lf 1022425976594284558) (lf 1794251) (lf 1794251)) (node (lf 8389500973) (lf 990879888481452046) (lf 8389500973) (lf 8389500973))) (node (node (lf 3556941843) (lf 95665967710215) (lf 8560145025396877279270) (lf 3556941843)) (node (lf 11879702697) (lf 918833288352202804) (lf 11879702697) (lf 11879702697)) (node (lf 712787) (lf 1130507970812559392) (lf 712787) (lf 712787)) (node (lf 7986667575) (lf 8191075026037589147668) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971266199692) (lf 112159112527948) (lf 120960775290940) (lf 87971266199692)) (node (lf 1405154423445192728) (lf 8322416694) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610379350227) (lf 1130525565012131902) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244321) (lf 7010501420816051503126) (lf 3244321) (lf 3244321)))) (node (node (node (lf 303109) (lf 3178841) (lf 7231979445490303877146) (lf 303109)) (node (lf 783718705347707014) (lf 783720901484331052) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026932878649892996) (lf 125351842578528) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 990910674673270796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758472331) (lf 3473791) (lf 990910676015448096) (lf 13758472331)) (node (lf 1062946280693907596) (lf 981880382318624814) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 124809334915092) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 990888684574605326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 98965107212340) (lf 990896383437815856) (lf 1253401)) (node (lf 12550824083) (lf 98964503003188) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650483863572) (lf 1022435873675477028) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 1108019664322756792) (lf 7674674278363839266836) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 4228079639) (lf 117656670683222) (lf 7674737355146901635140) (lf 4228079639)) (node (lf 94905178115550791936065562) (lf 981886981804605498) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 1022439175163199568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 7969786155846221561878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139271) (lf 3473761) (lf 990882088712699936) (lf 139271)) (node (lf 11342766245) (lf 1026915279751790636) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 126452293828710) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 6789077437138304417806) (lf 1007727) (lf 1007727))) (node (node (lf 5435957263) (lf 94566926254124) (lf 7969822192339821985828) (lf 5435957263)) (node (lf 97318524510351) (lf 963865986225324078) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966989003) (lf 1022431474689376278) (lf 14966989003) (lf 14966989003)) (node (lf 2023669) (lf 7674701296663068655630) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 7516635141) (lf 1044936275599523896) (lf 12416393365)) (node (lf 101716973740197) (lf 102262098051126) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022418282294476848) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 990910675210141716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1319065) (lf 125353251864672) (lf 999920078051590232) (lf 1319065)) (node (lf 1423205656064114740) (lf 963882477960216652) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1585320401457315920) (lf 7969633027961332547596) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 999881586957058070) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253509) (lf 3359083) (lf 8191147090228696973344) (lf 1253509)) (node (lf 3959775243) (lf 918828890439909420) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1022431474018287628) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 7231817309306648477710) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 837765197128482862) (lf 7969786164642314584102) (lf 1204243)) (node (lf 8781505959783715618958) (lf 981883680853508148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 1130507970409906202) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007157) (lf 675621311992741908) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 102263641997370) (lf 8560289150480558047288) (lf 12550627467)) (node (lf 31339772698647) (lf 1026940568519524406) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 1130525564609478712) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 8191048005539336503318) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 1035953265466703877) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308705) (lf 112158508449868) (lf 12819308705) (lf 12819308705)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244349) (lf 8191291199919214952470) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 7674638252865355120666) (lf 1204359)) (node (lf 56628003282983) (lf 9060712560) (lf 56628003282983) (lf 56628003282983)) (node (lf 6778560579) (lf 119854284406874) (lf 6778560579) (lf 6778560579)) (node (lf 131407143297191) (lf 8191183108030599725068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3219847) (lf 8560145022098342395936) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 94566322405420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1044959917650018318) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 7010501416418004992014) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 999920074696146982) (lf 12147957909)) (node (lf 797232803100295312) (lf 8412679166894570913844) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 1022435873407041568) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 7010501419716539875348) (lf 16577781975) (lf 16577781975))) (node (node (lf 120957017686156) (lf 112158642372615) (lf 1044957166320730172) (lf 120957017686156)) (node (lf 1515701) (lf 918836586081779770) (lf 1515701) (lf 1515701)) (node (lf 121510733373595) (lf 1022435875822960708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 6789149499130388987926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3293529) (lf 8191210137324945391642) (lf 1351813)) (node (lf 1035923583015338118) (lf 7527082324569524437036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 126452159529056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960214593576) (lf 5682263785514463297550) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7527046280383705464964) (lf 9060712453) (lf 8560289137286418513952) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 95665833558062) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 1022401787874983958) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 7010591488410552565774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 102263507337270) (lf 7969930285327948841008) (lf 5972893719)) (node (lf 31339638579237) (lf 1035926877858742324) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 1022413883576811558) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 855765297222090772) (lf 1007675) (lf 1007675))) (node (node (lf 6375858203) (lf 1035947767908483077) (lf 990906280384790596) (lf 6375858203)) (node (lf 105015911211163) (lf 102262903668794) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 1044959922616074328) (lf 6510338135) (lf 6510338135)) (node (lf 3408175) (lf 828744798835245078) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204817) (lf 3391845) (lf 7010510433512864399392) (lf 204817)) (node (lf 11879653541) (lf 94566456148012) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1022398488668962828) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 7305586271203111387150) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 1035922479140667397) (lf 936838887815741476) (lf 3288604689)) (node (lf 105015240155279) (lf 981880384734838830) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 138003474464790) (lf 14027382927) (lf 14027382927)) (node (lf 2007219) (lf 8560145012202737745934) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 9060712502) (lf 8191210153817619808312) (lf 14564139161)) (node (lf 134702591025317) (lf 112156629106742) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022435874480783408) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 8560289130689348747284) (lf 3293443) (lf 3293443))) (node (node (lf 87650737709102135901454371) (lf 126450683084807) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228341815) (lf 981896876469731404) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401054597152) (lf 7231790286609372577804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178809) (lf 7969849206241004863510) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3375473) (lf 7674674284960909033504) (lf 1384593)) (node (lf 11611234443) (lf 963864885774172204) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1130525561656688652) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 990876589946519566) (lf 2056363) (lf 2056363))) (node (node (lf 5570207763) (lf 963865986829303854) (lf 828753594928267302) (lf 5570207763)) (node (lf 62125695688745) (lf 98964502659124) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 1022435873004388378) (lf 62127843418185) (lf 62127843418185)) (node (lf 958565) (lf 990874391325884436) (lf 958565) (lf 958565))) (node (node (lf 120409073868939) (lf 102263642095674) (lf 120959030247484) (lf 120409073868939)) (node (lf 65425170161703) (lf 125351037239350) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288921) (lf 124807857881148) (lf 6510288921) (lf 6510288921)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383))) (node (node (lf 99517145063587) (lf 125351842578439) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564833) (lf 981902374833176662) (lf 1564833) (lf 1564833)) (node (lf 107598678076771388835266596) (lf 7010501415318493364236) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8560289131788860375062) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 7010483408616565243930) (lf 155655)) (node (lf 99517413531813) (lf 126451354222597) (lf 99517413531813) (lf 99517413531813)) (node (lf 104465954111648) (lf 117656200675414) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229124) (lf 8191093036038052151308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3539313) (lf 855771894291857440) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 981879285088993324) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 1022405085873045518) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 6789122473134578204686) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 936839987327369254) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 837768494254080052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396644407632368042000) (lf 1022407286104293408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094669) (lf 981896878013235276) (lf 999906875724562492) (lf 10403094669)) (node (lf 93696104730988573316399126) (lf 1035953265466703926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 127558583386172) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 7674566193072293806102) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3473749) (lf 8560117997202043240474) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 8926511228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571876035) (lf 1026940570264436826) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 990896381021896716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3473789) (lf 7674737335355692335136) (lf 1155085)) (node (lf 97318390243469) (lf 8043591159733843034158) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 1022413882368851988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 7010510423617259749390) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838659603) (lf 1026919677798285319) (lf 8560118009296671146032) (lf 5838659603)) (node (lf 3959873587) (lf 981883682330198068) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 1022408385884373028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007257) (lf 8560036929110215540756) (lf 2007257) (lf 2007257))) (node (node (lf 2214780943) (lf 1035945570965700694) (lf 990906279982137406) (lf 2214780943)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1022431477910601798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 990883187553255446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3473755) (lf 999920073890840602) (lf 319495)) (node (lf 7046766631) (lf 810742499248603180) (lf 7046766631) (lf 7046766631)) (node (lf 14430052551) (lf 1035953266137808996) (lf 14430052551) (lf 14430052551)) (node (lf 15638241449) (lf 990873291411587086) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745239183) (lf 94566925910060) (lf 7010555471708161441828) (lf 11745239183)) (node (lf 34637770711055) (lf 837765196658720814) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 828744801452490774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 8560117990604973473806) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 119855693643830) (lf 999920075367235632) (lf 5972959257)) (node (lf 33538930286629) (lf 98964503232564) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 1022425978204897318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756220) (lf 7969849205141493235732) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10551960982613844508694) (lf 119855693922394) (lf 7969930297422576746566) (lf 10551960982613844508694)) (node (lf 1126002723126591642) (lf 1035930176393625658) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8523604055) (lf 5903597691702104670220) (lf 8523604055) (lf 8523604055)) (node (lf 3244337) (lf 8560117995003019984918) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598057) (lf 3424615) (lf 6789194540624220913696) (lf 598057)) (node (lf 15637881001) (lf 837764096207568940) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 1022408384273760268) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 8559964868217642598414) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 94566321848327) (lf 8191210142822503530532) (lf 11879456911)) (node (lf 105015105872015) (lf 1035923579323858990) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966939791) (lf 1130491477735243802) (lf 14966939791) (lf 14966939791)) (node (lf 2056419) (lf 999920073085534222) (lf 2056419) (lf 2056419))) (node (node (lf 3959644171) (lf 963872580610506757) (lf 7969930289725995352120) (lf 3959644171)) (node (lf 9002839869819446395028) (lf 117654187327542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 124806918275128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 693636810013884438) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 8926494816) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 112158642536524) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 7969669056758351577100) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 990899680227917846) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 990879889286758426) (lf 548875)) (node (lf 6641602578041397330052) (lf 126452763689062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 1026938371241181270) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 7010555458514021908492) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2885787659) (lf 3473779) (lf 999887084515196960) (lf 2885787659)) (node (lf 33538124898317) (lf 94566456492076) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698520779) (lf 1022418280012775438) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 7305631307199385174030) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 95666438111278) (lf 7674701309857208188966) (lf 14161240211)) (node (lf 97318524526761) (lf 8412634130898297126964) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 1130504672277626912) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 7674566191972782178324) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 112159112429644) (lf 120960238354492) (lf 14832378005)) (node (lf 1405154423445291048) (lf 126451354222646) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12765696389844702937114) (lf 124809335259198) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408159) (lf 8560009908611962896406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 972862187813437466) (lf 7158066364012550996100)) (node (lf 96218610196643) (lf 6862972516317008347180) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412634141899923931268) (lf 119855089844314) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 990900779068473356) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 990906277968871456) (lf 9887797121270128132100)) (node (lf 792728653582860428) (lf 837765192095285294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1022424877485293588) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7010555459613533536270) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 1035926879402246196) (lf 972874282441343024) (lf 963853893275631750)) (node (lf 12148170915) (lf 1035926877187604532) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886631492) (lf 1022424878559035428) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1908921) (lf 990888684977258516) (lf 1908921) (lf 1908921))) (node (node (lf 6375612431) (lf 117656066375687) (lf 999920076306759742) (lf 6375612431)) (node (lf 94905178124558541550665770) (lf 981886979791339578) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1022435876628267088) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7010555464011580047382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3375457) (lf 738678303845810208) (lf 1368199)) (node (lf 3825606697) (lf 963864884029079596) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 125352782200932) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 5903633721598635327502) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 963864887317676076) (lf 828752495416639524) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 8043744282121173909550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1022421579084578838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 120955809005582) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 9060483126) (lf 972878680487854136) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 102261024309302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1022439172344627238) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529086) (lf 990906277163565076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 119855693938778) (lf 8560262142076933308496) (lf 6509830169)) (node (lf 68723570860077) (lf 102263038017594) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 639588116927201292) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 936831191234347030) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3228009) (lf 7674638256163890004000) (lf 1384583)) (node (lf 3959791659) (lf 8486421102795223040044) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 6789095451536813932558) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 94567060717612) (lf 6789194543922755797030) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 95665968250926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 1022418280818081818) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859763) (lf 5903633724897170210836) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 102263507648570) (lf 8191327247407931654200) (lf 50031738707979)) (node (lf 34638441930791) (lf 117656066375734) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1022435875017654328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 8926511200) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 1035940071998275660) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 6051252709085342334988) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 990900779739562006) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8191102050933888303130) (lf 1204357)) (node (lf 8412526040113757855876) (lf 126452763705446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 117656200806486) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 990888684440387596) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3309943) (lf 7969849211738563002400) (lf 11476770955)) (node (lf 33538124849165) (lf 1035922479812231212) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 1022431474152505358) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 8191075022739054264334) (lf 15906676941) (lf 15906676941))) (node (node (lf 3556974613) (lf 95666572345390) (lf 990899681301659686) (lf 3556974613)) (node (lf 11879702673) (lf 918833288486420532) (lf 11879702673) (lf 11879702673)) (node (lf 745555) (lf 1022424878290599968) (lf 745555) (lf 745555)) (node (lf 13798732086115580952630) (lf 8560009907512451268628) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 120957017735316) (lf 112159246745676) (lf 999917870841004092) (lf 120957017735316)) (node (lf 1405154423310975000) (lf 8456634422) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610379350219) (lf 1044959920871243838) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 8191093041535610290198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3211609) (lf 7674701303260138422298) (lf 565253)) (node (lf 8486285992611741450374) (lf 783720901618548780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 125352647884896) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 999920072951316492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11611021453) (lf 3506559) (lf 8191327234213792120864) (lf 11611021453)) (node (lf 1062944631225090188) (lf 95663954509870) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1022439171136667668) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 8191147080333092323342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 98964502642693) (lf 8191210149419573297200) (lf 1677910037)) (node (lf 837768498751226002) (lf 8486529193584326639668) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1531287650886516756) (lf 124809335046180) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 1024123) (lf 7969822183543728963604) (lf 1024123) (lf 1024123))) (node (node (lf 6375563287) (lf 117656200593415) (lf 990900782826569796) (lf 6375563287)) (node (lf 94905178124557991190806554) (lf 1026922976333529146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701915) (lf 1044959922079203408) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 990888685111476246) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3490145) (lf 8191093047033168429088) (lf 204807)) (node (lf 11879653543) (lf 1035922479140749356) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 126452293927014) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 675618013457858574) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 94564442800135) (lf 990893084097576996) (lf 2214731789)) (node (lf 105015240155303) (lf 981880382721572910) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 972859989528608790) (lf 14027415695) (lf 14027415695)) (node (lf 2056437) (lf 7969849201842958352398) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 8926396470) (lf 7674701319752812838968) (lf 14563877013)) (node (lf 101716973740181) (lf 102262903357494) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 124806381404208) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 8191327227616722354196) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 125351037239303) (lf 1044956074325377112) (lf 1319057)) (node (lf 1423205656064065580) (lf 963882478765523020) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585320401457315872) (lf 990869992742436876) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408183) (lf 1044917583901851670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3391851) (lf 8560081971703559094304) (lf 1384581)) (node (lf 11745468587) (lf 8043744281021662281772) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1022435872064864268) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 7305604285601620901902) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 990888686185218086) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 98962489393204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1022424877887946778) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566565) (lf 7010438369321756573716) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 102262903357445) (lf 882809985133166652) (lf 14698111115)) (node (lf 65424767508503) (lf 119854284357686) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401625) (lf 1044959920468590648) (lf 5973401625) (lf 5973401625)) (node (lf 3260685) (lf 8559982887014198624278) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 1035953267547095140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564857) (lf 112158642667596) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280644) (lf 990879888347234316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277117) (lf 990910675344359446) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 8191147086930162090010) (lf 1335431)) (node (lf 56628540153895) (lf 8926511216) (lf 56628540153895) (lf 56628540153895)) (node (lf 6778593349) (lf 119855089713242) (lf 6778593349) (lf 6778593349)) (node (lf 9076870068535266394310) (lf 855760899175579660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3375485) (lf 7674728328156437577760) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 94566456623148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 1022401787740766228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7969732108252646506510) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 963869282075574277) (lf 8560289140584953397286) (lf 810731505810817156)) (node (lf 1466419) (lf 963869283820683316) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 124809335013408) (lf 14430134467) (lf 14430134467)) (node (lf 2023657) (lf 7231862348601457147924) (lf 2023657) (lf 2023657))) (node (node (lf 2214813719) (lf 112159246762060) (lf 7969876249829001691198) (lf 2214813719)) (node (lf 12416622761) (lf 918836586887086138) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066955) (lf 124809335308356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 747680005542428694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3342681) (lf 8560145018799807512602) (lf 1613957)) (node (lf 1384489) (lf 7896017206044386557996) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 126452293746784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 5903624714399380570126) (lf 15638257893) (lf 15638257893))) (node (node (lf 1171471) (lf 9060728837) (lf 7010510435711887654948) (lf 1171471)) (node (lf 34637904994343) (lf 95665967775790) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 1022405086409916438) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488242360368) (lf 7674674275065304383502) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797333) (lf 102263641554998) (lf 990906279042613296) (lf 2214797333)) (node (lf 31339638579221) (lf 1035926878664048692) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 1022418281623388198) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 936830091722719252) (lf 2056411) (lf 2056411))) (node (node (lf 4228046863) (lf 1035947770123173978) (lf 8560226106682844512324) (lf 4228046863)) (node (lf 102816351084699) (lf 102263037886522) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523620447) (lf 124809469722718) (lf 8523620447) (lf 8523620447)) (node (lf 3440943) (lf 7010591492808599076886) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335889) (lf 3424613) (lf 7674593220167616217120) (lf 335889)) (node (lf 12416524453) (lf 7527109346167288709164) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1022399588180606988) (lf 5436416069) (lf 5436416069)) (node (lf 1007691) (lf 7674521152677973508110) (lf 1007691) (lf 1007691))) (node (node (lf 5436088337) (lf 1035922479140667399) (lf 972867685371576356) (lf 5436088337)) (node (lf 131403519221903) (lf 95665028595758) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 1022439171270885398) (lf 16040845521) (lf 16040845521)) (node (lf 2056439) (lf 8191237152325639897102) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 8926511158) (lf 8560145035292481929272) (lf 7969822190145161576596)) (node (lf 134702591025301) (lf 1026932871938015286) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 124809335144496) (lf 135804653068487) (lf 135804653068487)) (node (lf 3416479) (lf 5903651740395191353366) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 126452897726560) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 981896877275037772) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 5903633720499123699724) (lf 827491) (lf 827491)) (node (lf 3211577) (lf 990896381692985366) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646737) (lf 3408241) (lf 7969822190140798730272) (lf 1646737)) (node (lf 11745452195) (lf 963864886579478572) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 1044959917515800588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 8191048001141289992206) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 981880385204600878) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 62125695672361) (lf 7527109350565335220276) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 124809334964250) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564533) (lf 8191029990041315360788) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983751221386) (lf 102263507894330) (lf 999903577189630012) (lf 981886983751221386)) (node (lf 65424633159703) (lf 126450683084854) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438467608) (lf 124808529051708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178773) (lf 720658407778156566) (lf 3178773) (lf 3178773))) (node (node (lf 125905424130211) (lf 125353252061284) (lf 125905424130211) (lf 125905424130211)) (node (lf 12416589985) (lf 981902374967394390) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 7231862344203410636812) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490115) (lf 6125039693076896153626) (lf 3490115) (lf 3490115)))))))
set_option maxRecDepth 524288 in
private def p37365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf419383dd075d1d3e45687e70e721d3c36683aea5ef1c342e3874ca5eb06b48d352f38b7a311a978c8510bad4bbe90d889ea5db120c97452eb8a3616d42c552e98e7a05ac2dc858ea5cf228c42852e582f24b2a971c17923e94b8638586a70e994b7e33b86ed0b554b7624a8680a5b704a41c3521190ae484296cc6b10d014b5e23b8086a5ab1d048ee83c723be0ccc19a92a08edb1db403451dd8e8219fc142828723b94b4e3ca87e1912a1f823f2c84d0fc94b4628d854490f31a8c3a6466390f2198a94fc7410de20ccc19a929f0b594b3e3a085a70de20f223afc75f11414a2e39d84830d264a2a3b2c765259b227c3a252cb8e820a041f783c4a5930a0434052c7890647b2962c6870d461f0e39d88570f864842959d2b310594b0634d92c0a58709ec960c0bb05691f0e420874d0eca1b0c3e15299915e2102908c73b0b1e163432b929882fb1d040be849b24224b023a9c7390ea54b063a0828702fa0f1a95fc1291fc14af6387875090af1cdc45688b10eca1d7c44f884325791d863b08856a4c301a49308396a57b163c2c6864f0d8a1d0a95dc10702654ae63519228a56f15cc2a24fa185f2101a2b6c12907ce08947d045678ada1b8c2b352b58d561ce438783e90e9d4ace44c88b2a563125c249802ea55f1ce43a1927f25554ab6228871d0c4e13e427782e701d2032a955c7390e161a9c3a746198bc21862954c5e90d5a114438e8626a54f096c12a8608a3c317a42f6823690eb1d9443a8662909321248f09228a54b1d8442452a39146210a950c49b253f1264017529d8922123401752138e9a484c421529b90ce22ca94cc6cb0e994a5e2f585ed005d4a564538817910a205a949c6bb25232284451887ea51f479c43e47bb8d1649ec35d87bb115e21f2946c69b248d4a2e458875f108622b43b2889f0e861b142c552898d464a1e39c874ea50b1a5c340528383ce08f2940c5e70d32491a93fd26d11591f0e44f87428ec71d8c3e1527d8f7e219e44c8866a4f709b417d82c8a4f302ec15b5277864e0eba93ac273064e0eda939c5150a8149c628e85a48e9b1ce43a6526f908249b6457889e8f8322143e0526b8e7209cc1f182cf0eaa1f0444288b4a4d308d43578238a4cf03fc08f5265809e08d43579234a4c70e5403492618fc61db643d876c86d700f412a81df04250d861b086dd06d5497e027825705ae08d292ec89d0f25496e08281030de50f0619683c08a9f1b9437885648a9315242a786f2a4b34964833825320ed496612782512109495e01d8155010d49560ef8210a4a70f3c8ff5251809e09dc13c8236a49f491c340873f02fd493612b82550561492692490a508be42ca925c6970c910ef617083bd03ca0a22924c46708c6427a923c74104f61a02922c6ad2487122c340455f809e157a920c04f04b2021a000c00d0002092c0fa523f8b461a0291ec89d0f8948ee03f807d00d6157e11c802d08a515662af85590de548e61f78a6aa46f014423880868f3b22743ce523584aa013c0ef8238a4670b5c918c04f04ae08ea917c00f000a0004034843d0ece201644d88048fd30edc0e587e911461e3a3a5c7370fce1fbc3b28761113e21242c6858f0d8a193c3a5522d84f60adc0c583c6a4570e8c1d28086a4531ce438783eb0ea9489e23d8086a44b223444c87eaa44701ec2c25221886e487e28a85730a81487635884f8a43722bc3f352198e720c9c38783b724161d3a90bca090ba94856457884ea4271d7c45852118de216b28edd1db0b59483e8bb8e1f094245e28fac74123e9480e2ef86ff0d22480a906c32d06d147f6420851708421d94410852e988f15cc2ea46078bce181a608c73f091e16aa5f7c39d06c9282e0b583b69413479c42743b998aa0ee462941c78252071a1dcc5bf0e720ee45e38c110eca227c37c8a0b14121d1c3a183cf079a1a0c3468693152e2cf46238bef23f302ec1ce87050bce083415b836306d6183c13c827d02064796214802ea3c71cfc28e85c9092a1692608c3e50e721f9c45687510ea61b34386865918220edc0b0816b18522e3e39f851d0b9212542d643b98b7e1ce48fe83b9113e1d9445687510e1e2e3a1dcd1e30e720ee439c91e502c247e436186c50ea222c40bc875f1852210c2c651e58e820f1c13d91e5152d47e639c81610e86192c3278753116205e43af8c291086163a1dcc32d07722cf437d91f3152e1d0c341869317de02ec1fd82b4a3e71bec34a91f2a3c71ce48f1828104f62b9c54b86ab0ea622b43b2889f23c947ce1e88744a3c71d0439c83c1065a478c59e88b10df61d7c42191f323f230a2903c739241947fe39c92070eca227c8ff87e90ebe22c4906c7510ea61b0c3258744a3ff0ec436391fea41722c4904c8a30fd1481e39c87e7115a0ec43668750a40b0c8c1d7520383e617f2900c421230947fe1d986510e8947f61f58b8ea3f71d041e051f98e8205e41e251f78e72210442187650ebe227c45887430c961d328f9c7410e7247cc4568765113e1d0c32786950b1e2a5c0b091f584f60f128f9c73923c547c60b582730b1a1b441db48778cc622c44518876a3df0ccc11c51ed8e76145c2c551eb882211ac3818430a3d31cec0b583b2a3cf22bc45651e58d2a1be43a151e3971e1c3c1f58750a3c31d8445b51df8b561bc41e351dd8b56476e2918525005d) (ReplayFast.packedGroup 6 0x1fa639e87e8a3030f848f84a0b84de47a204ec04b013922be2f3935a91470f7497e489d8e6e4c123ddc2fb0f75226e39f91da91331aac93548978e82477a44ac73d1415224e1ef921891231ce49bc488f8bc24d9a444c73926b9221639e91808c2b178430a48838e364d4243dc73d260d21ce39d92ea90e31a9493d486f8d3649e242fc3db24e9217639c92bc8bef177c2fb4119806604620fbc03503ed07e601a81f883eb00d40fa4423806e108a056c031015902be01880ae815300c405440ab806202aa058c031016104ae022812a818b010c0624229808e08a2115c0470455089e0238226845b011c116443f809210fa220c049088110f6024843c8887012422147518e721d4230bc5e10c2d208e451882290b3228c42e476f915e1dba0eec8af03b91f5645787d4802721ec009480390f6200a3d6c87b0f591e8643d87a08eef21ec3bb47c990f61f2240ec87b1039202e43d880a8eb322543ac4809912a21ba3d5c8950f551e0e44a87828ffb225440447db8ffa1f6a3e9c7fd0fa51ee63fe87b8881f2164207483190b220c2414c8591051206642c88188f2321643c84663910a198a426c88511051f3e44c87ce904b2264412483f9132217a3fdc7fb10e5207e3fd883e90231fec40f480f8ff6203a38bc84d0e2d200642688708ff321343fc47cb909a1f2a3d7c84d0f5d1e8e42687a28913227424447ff913a20023f9c89d0fe51d5e44d87568f4f226c3d34717912e1c5a369c8930da51e6644886d28ee3223c369476f91121b4a244c8110911103e3ff840e83bb1e640ee40698ee201a23b4c76f00d11d9e3b480688eb71d9c03440138eb6004a3aec75d00251d663ac80129087108434786fd0952029c15b81ed0bf90ece2e283e502d60ec436887390766198436686590eaa22c445188430b250ebe39e83ae876f1cf41db43b18e7a0ec21dac73d07691d0e39b87428e931cdc3a447558e721d522c7c73b0b1d164e39d85928b171cec2c5458d8e7616322c8c73b0b2117e62ef85f88bf7177c2fd45fd8bbe17f29a9c5eb26a54c960269324a5871a6c96152718e7e49c2941c04f2505499612a9264a4d3013c93452a78bce4a9a933c03b24cd4aee02692ba87831d041e0525584aa49521dec0a1077908d60278234846f013c11b4239809e08e211ec04f0479114e02884528477013c11d4211807a08428f7c04f23dd16a639f85a88b4f1cfc2d343c98e820f222d6c73f0b59169639f85a48b571cfc2d541eb8bda07aa20cc5eb0831189e2f48626825f01340974133809a04ca098c04d0261032e02580ca817b00e405e411f8076047a096c04d025918262f386088c1b179c30646258bd21892311c5e90c4518862f486208c3f17a430f420f807a083a10bc03d042d084e01e8212842b00f410a442f807e10ba216c03f085910ce01f8432886300fc2184435807e10d21e1c74107850f163a083c4878f1d041e351f38e6e47ca305c5e70c15183e2f3860ea6bf1cdc9af534d807a4d3296fc73f25bd478602791e0a3d700fc8f551e9879e05ac3a591e8a6f30fb42e3935c8eaf1d5c009409f81ba038483e409d8196027404f8680a6ef01a408c87810ed14dd622985eb082e1bca9b9c679050e0a1437993718a3e1484017536f8cf219dc0529296a6db43c489083751f594dae0118526a6d306740cb809501794d9e3538616a6cb012c02782f0a6c71a440f98298a6c316fc2e28c1ea6bf1cec39c8c32a6bb1aa43858754a6b717b433c8213056531262ef85e118914d66385870d18254d5e85085f520a94d5613d818305694d4e237847508314d462c1856aa69f415c78a834b21054d36037801f042540267468f83036640229a5d00f1f1606cc74a47658e6e1d929a4c5e10d521c4c9a552e787c64d22450d2e711414d2e1128616a6931aac3a7c7370e9d4d1e0a09262a68b49f416452cd8dee1a3439b92cca6871bdc34687458e6e1d12936c7d10f6f22143db5205807600f46558d2d0696359a3a3c7370e8d460613992048e9f1d14936874ea2ef46042fa91768fcf16640bf47658eca1f9a9a0c54b0de54cfe19b86f2a67b00ec01e9338a41b00ec01e920c90c30d3c43088850fa14cee42f88990f694ce61ce8360a44b4894369533783e634b299ac2411aa54ca69948068a66701a499480b0a663221443046158d4e18523b5c8950ed601a240dc509103601a2986c069261a07d298cc85f1132229291ed3190afd1e2644d87889117228c44586d28f0322743c047738ee648f4186532f879a2992996ca49079a29aa995c06901524ca69898768a64f1e540e9532582a204b2991cc1f0b82301292ed25d0ee54c86385871317314c7e191832715f51f6644c87d8a63b16c40ce531b8dfe223644c888d0da520e644a88388efb226c3be5319907222543ca531790d21fb298ac3db17314c4e44e8772a6230dd493148c3879e0f34461530f81de021a4eac9d513b2021a986c79d0ed1206e3b5889510351e7e44a879ea61703a4043530982ba021a983c26f079e0eca982d1ed0df2193c3a15271892a49c2981d2df0b561a04292852304fa4c0613c802ea5ff0cd4199929ca5fb1cec193816b141616343f8c7f10ffa212a90ac73d07be4af2420d21510814b6e38a92da905b226441652fb81e2021a97cc7fd0fe121a64428868a4ef1cf41ef9276915b)) (q (ReplayFast.packedGroup 6 0x1c1c30353d18e064f42a1bc65b0b1550d6411882aa867145c2c65431812600baa17c6950e8550b638c8626a84f1a9ca1188b324512b9e3558ae6a8230fbca08542186421beca1153c3864e4f0a8fcc64d0e892b6619683c694174d7c2e58a0b185e150462c8a1d1436145c56c8b43283a2f34424c16b1146163432c884895b3145c38783210e02507ca10858a941715045058c3107d6217445a88b10f821d7c56c4c29841a182256cc54107d616c437c87430ca2192c346869518462a1456c91f917612b66245928125861ac435682f915b230a411282c89417172c2a094291416310aa12d1f507f64b0a505d35f0b621504a128a0aa843195c32d93a72451507e3878845254a223445b86532451502634a8a709417145ca0f8bcf07ba282c4518a9f04d609cc05d869b28122bbaa0fc5170df2288c50f941d283e2d148f6858d0642198432786570cb605841e192cb0dba2bbca1083e7284e0ee2a15d29b269150a638791f6a84b1c6c1ec8541143e288c37c8517284a05840b58bcf07de5074a0f8aef168a47b419086610c9e195c32d942718aa1ab422894210c3e189c36e8643078e0a1411a54278e260894a1186d30f7e1f6c16781b3070d508624585e90d5a5084946883f153e22941e88744a84b145c1ec85410b1a507c1f88bcf1416228c54f826b01761a6ca04541f908e4cc442286f91446287c38d848b283a2d14190942318aa17a4356845128424a3430f8703283d508e2f087131119508638d848b0bd21ab4228928d0c3e4f44a0fca9f0c52313c34a81f30bf150763a0871b0e0a0e74196937306ca06241e3541b865a0f0aa0cc8570ea1505e14383c4a82b18a4310541387ba0c9c0b583b70cc24ba2a08c2810781503e13783cf115947e64e189c10e8e1d0c1e783cd0d061a345428b2723f2308aa06c0bb0d36502e13b940986220ad2a03c7f50f060462a02c133257604241e153e78ede227a9f1c2f9258515169da8544a7b304a438a92b78a2a4ada9e1c321160d2fbe3828beea60f19fc15a52d182521c5496843b1864e0ec295ec151026149c612c823aa44349bc2c74b7780f614424aac32d06c91cae24a85a48a832e042a085bf172d15065c089550daa2e549f18b9727861c94325869f0d4e0ee430f872b0a812db6089819496c30534096495596c22ddc5ca86f927c625544ac8b8124422e5c9388b6d0e1a15cc9f393d923aa073c0e885d50e621cb48b891d904a6119c93152218b7a49c45b64b6197022ddc39f8b950df24f8c5cb85bf0b5e2d849bf88a7114a227c998882d23ce4b841dc8719257a4c1c3568b6d0c3e1c3491054038f021d9aa00c20d27ff1a6430753d382fa4a7c1e14b7796ee4f4c5ca53fd8df24dfc93792c6a7a72e042dc93d2a7f7123c9ef4541886e2db43868540a7f305e49fb53f384de0c8c1da53e3a7c62e529f4c27b23f54f8e9f18b97170216cc37c85c916da1c3428a857327ce12549ec85d509f64fcc452889f105a479c9f48544a7e74dfc3a18b610d2a16bc9f953f7891e16bc2d553ed865a1bca9f1d3ed16ee16cc9f18b96a7eb058496553f3a7be29629f6c5b327da2dda9f8c8b10ebe1d0a9f7c68d0dee1d0a9f6cb9527a72e5c5c091f70e164f4c1dc53eb84f60f028fbc51723ed4f4638c93d0a7d306a43a8472b8d5a1b6c36a84510c3e1cac2b253078e3a4c1a9f3c6f90e1a15cc9ec85d6a57b18fc95e868f17114f4e38c851723ee4f4c3868b8916da18fc22892a6a60f12542f4851d08a24c1c2b253e5882a10b29f1c703172a4f4c5c453e187de4e429efc69b017613329eec31f27ab1c0444651f78df24e3c8fb858b11624f529edc2e70c4d4ace9598544a7b32144427875f23ce1d0c325874ca7af479c2c593d58cae1d329e9c6fd0a2e4e3c34688b10e86227c94c858b0b1a195c0b0816b0ea62d541f692cb15754af6314863f257a2e229e8c63f254d4f3e952858ca7871bd436e870317121a343a1889f23ce1d4c1ec83e507da2d549c88abaa54f187c31286650d5e4a9c9e18234a79b49fc3a253cb8d5e187a9e4c1e3041d4f1e0bc92d4a78b20a445453c383be18229e0c323277b0f349de5379a6f222a29dfc19f0a894ef63a292ef07614eee34785730dfa14549dcc4210a5e128c9dbc817104d4ed64188798a767096c11a53b191521d0a9d7c6f926fd4eb604e84f28a8315cc37c85150a821d0c3af882aa7571a5c2158606a7531ce41f283230eaa4e9e44588b0a74b4a943cc53a38136032a9d0c107273f053c096539d84f60f1a978d38f25e14e6e3e5876886171da43e5830aa55b1a3c9565399841a0d8a9cbc8b125464b1a9cad26f0e894e4e34a8744a7230a048fd538fa5461d7c44e538d884215cc28a86fd0a5d4e2e18b8315010d4e262418872a70f0c8c1db48419082175a9c2c5f7270714bc9c0c82910c54dfe3498742a6fb49bc3a1537b834217629bcc7610ba94d9e241858aa6bb093c931535b84ba085a9a8c2650c914cce18d8319010d4c1e28e85ad0de615bc0869324a60b00ac0965303820e04b297ec4830b1d4bae3b487cb06194af637e92ad884217da93dc273076d49e62f386070c161b5c383825d0d020a84107521981824862278c67309e149d62088452a4d74a942c5522d828a498a90cc7570eb547c635692aca3d300c499951df8e7e4c0a8edc7412459) (q (ReplayFast.packedGroup 6 0x91c69e49d7808e275c6a94dbb88de56726dacdb51a3a34842e68d1a9b6b36ec6d785cf1b6936ee2e985d11b7556d665985d3196156ce6d886b71abd32b6656852d1b1156362f385ed2b1956c690d87ccab5f17d468b55ad8092011466955ab8dc21bb42b584d90ad156a668f8db10ba636e2ad3c6610b2156962f385ed04c2084a9c2c68f08424e12ad1c51b0b1956862f385eb086122be039807d01da03c4457559f90021da2acec5e90bd6153422947cb85821f2aacdd31301515666259959788e610baac5c03b2b15565623980ed096e1442ac9c5e70bd201c40378648ab2334ac2fa8d6a93af179c2f489d713ba18ac4f054e981da53a29cdd39b0605563e1b582eeab1b097c109558b8202025494b55898bce17a4ac3c08301021922ac2c17702e600ba614c7071851560e2e085b717492e8e5d185bb175d5606332866d05e555fe1b595792afb1a643034563882210c22aec55d0ac61bcaabdc2590471499e0a59266aaf3077c1075577858e43c2abac333050a47ea9d9c6272766187aab9c60f04c2181aab8c6970852183aab7c69b056d518638c94610de555b671190e3052644caab5c7230e521bca96ac1790b5e4b52ab4c0e527454a7e378929eaacf19fc1428287113554fe210953eaacb1c3c9435563891e1692ab0c0290425557e9e6874caabb06fc744555b8de216542d091dd0791556619087150edd555e0a78130aaab229c42686b8aaa701ec096529f8b5a126c94f55518a3a1592aa7c4510e3a1592aa6c5a125a94c9e3b59326aa971a6415a52458bd24912aa3d2f911724a1a194c3290ead0c1e12880d90152551c183554981b20c0c0549547a6261f12aa2d2870cb20ebaaa1c71d0c3d55069988846aa7f17dc251953d9032218aa9dc261042d54e623b8434aa6f18fc39a5535905a214c2ea55338d461a2427f86b8aa6309bc1d7552f8c520be435d552d83be08d20e3c3eb038d54ae3728362aa53083434c82b0aa4f216443f5525a3ce4a1aa91c33102360d92a90c2b9056a080413e802eaa3f18ac2fb551d8dc61cd2a8dc6fb2a330f343a25517a51e1d32a8ac31f2a2705841db55118a3a4fda614c6991851543e37c874298770ee461d47dba692089443587db070d543628880e909f1542e1a581f4aa13042c08486f2aa0f122c3589454aa0b53dc3ad5503a85a1922268c4d10cd61322258c4c509621a02a80c333050a0f1aa7fc119071a53f63f28786a9f7184c11454f98d321822921c431085a1a5c92154f78f4e089c15d80caa9eb19b433f84cca9e711ec28854f186b6047aa77c4710c36492c92144f7901e1e32278c4f109ed53b602480451fe11f2e3b487cb060d5356a6a879aa9d703c428854e989761442a73d4df0a214fee2d793faa9cb199433984cca8ab1a6ca2a52938d0e4a4aa71c45d0ed55386335867f0561537e25684bd0d0153760a594db81fe04b2a6cc14301ee14ec09554d790d21dc2a6ac7a7045152ce07194b28f47180c218410d821a1bca3bcc6f300cf078c109406580ca018403381f50f461e1c3bc94d38232002c05454d18f461de2a67c79f0eea02a2a66c4110859532e11594c98f4e1e6aa63c7a30f0d53161ba81db0455530e20892750c7e10c2a60c08b018952fe98980aa8d9f1b2436794bda50e52ee90583aea97309741095293a5261d0aa5bc25f042150662db9418a96b1be43a352d7807e4b5a40dc4650ba6037c40d54b3812602f2a58c51d0ad152be2db8acea31b465c8c685d1211552b63259286a957489444254a9a63217daa53c6cd075d529606980d120dd528e06f80d51d093c7e0198037006a3c7aa50c2430459527e2328db68c7b1da4400863ca93b41cca4dd1430ba644faa4cd3710ad1525e38592ab25361852a4ac6e50de215a2a49c273059549d62359274a90b076c0fa4a7b854e0842538c6f7255d282e346869514f50e165058385188216bc5f186930df2310c2a083eb10671c3ca1f48238ea628242ec4385941616bc2cc92cb0a820e1439c83eb0e1e51b4458875f106629c437c8823287e4dfc190864d17aa14544454a718e1e2bb460a9469025222cc41692b690671724505482394e21d0a1c2ca0b0b32150496585af18b22fdc57786f90d260f9ca498b450642172460b94850a2a15cc0948715105620cc411875f0fb614cc3a283490709524e5058c590df2150419685c9182e521428a85731056208c299811317dd524628a8532a91f0534098548d8d5a1a02a45c1b31d1552261909422a90f0f2419a8132a90b310c9ec8c16a9071be49c954818ae6175aa3fc68f289951f63bb8784a8f7105c2935479890612a2a3bd37323f551d6083812ea8e704a41c2546790964a9497c88b728cd51c6356871d08a2187aa37c1f30dfe17e2a36c3eb10b951ae0b59432a8d30fb43a8546787ca1d4c3a886590d9a0edaa31c3ed28c551961e68884a8c71aac3a954618e4a187aa2fc3e104e62252a2ec3e104e6212c97c8894a8b719443a2545984ee0ad2a2bc27705e5515613b8680a8a705ac1da545183e60d3aa04c6932811513e34686951521513621085fca3b708341b44a718d262c4c19686830d261a3434a8a7117d208348ed544b8d8e0e12a24c6f9287d511e11292daa88b1f6c36954438f8e51063f08396a7331c1c9cc543f8e8649fc3a8543d8e3a1bcaa1dc6972873) (ReplayFast.packedGroup 6 0x8949a2965cad7f09b49b154b98d3655bca5c82b490b31a1431588592cb95af61e8826d05f647cc9b187b98f7222aa9e6d3cd250d5aeea8d92ef28c959763159348aa630c8c1e5953090cb178443254e781da539aa77c25b29dd51de3a09476a3e317a48f848778e7221da051c67b01454fc634393f0a6031a1c980561d88d65972057c241015d0d5e0aa8356a8c317a4a3040038092000aa7fc14129fd206e0a3881aa83f1ce4a0f54278e72509a9b9c74126e54dd60289374a3031cf48c052ab8e1e4aaaac1c7412c392e8eac18ba28fb71c4c3ed554d8b2a5532367c6530d9d21262e288488f771a943dd55658d465592987c04d261d0bd613182f4ac070504b0140ad81b202b2b09c4632c25575e12095d6a9f7091ca7d550b8496542aa61c47729850e162d98384ad7316fca3641dd8bca0772207c5e3081d5a4e130969286bf097c1af562182965882b1bc25b2c6d52161209484915f199c45755df8cce577aa78c15529e1530606794c094f7097453d54a581aa5292a51c0e1294550263439408a89f1a1ca27488f8e16223a30ac70b0c29217e39e885eaba3038cae8552d84aa54b22b1c46b0ac5551e23a95a0a8031c1ca00526583be499292ac03d24a94aae1ef954724ed21de2f088772555028e08680a302fd5ade0d381ab1d894fc69f89564ad030cc4b4056b5a53a4bfc0b883c6a6034f34ab251df8176179c24791df099e1a040b9817708524c02b59d2f911561d1ab58c707041a21bcab8827d04f200bc198811b06d15abe24785af0b515ab63f883b4a97b192c32894bca613098c98456ab8d5e188ab54c42f004e02f2b53c25d041d5a9644587d707055a8e216964f08615a8623280e10eb55a7e35893a2ad3b011409e876aa873083ca1c8210ad37091c2fa81f783b607dab4cc7030c115a5e33584f4ad2b1ac427956938c06084ab48c1490ed55a3607393a2a4bb19d433f84f89f9b49740e94fcb9f9a3f2c2318fd708c25a32b47c6650cea0ac23e4c7c90f2d5a0e38d856e9f9b5a0c7e6845d1fae116cb46c72d1fa15a0e22a84112d0610b42598fd2acaf03b4b2b522784ca489ab45c0a301421a02b44c0f12d0f099418e56859faa06bc72b56839f9e11947e884670e5a3f5ab40c32f005d59fe349848309454c3e0a6930ea7db1d049f65247a73a491cb3ec17502e24a5ab3dc0e7013959e694886bc85eb097c15742ed85ea19d417656778d4a0b2ab3ace291bb20b7470c56738bc21a8443a567191721d4ab37c32d17dd071e2e381c6abef0534afb812f0a4a1692264c4c9099a1a5c2b151eba52e47ac20886f3066600bab36c8a7266217f2a8fc6852a3d59ae43c8a090bb557de0a695f728ea16aa0e3d46d038e59a63c888b6accf1a1ca8d566584fa0292b31c273112559863b6883b0afd597e27892752c5e122c35684f4acbb1044921565b81be4c9ab2cd3132c51595e25b80bcacab12dc216559fab3e18e2b29c09908a50436087810caca3022c06780aaac9f1a5c30442a5854a1a02b26c1db044d592e2378086ac9320442835647901e01a2b22c49d0155590e39387212a115906046962aac7f023406d93292c5558f61a58396ac771e1c15cc7e5072d0abe157866d057113de09584f7088158e61fb9128ac6f186c11c5635881610f2b19c477086158c6107957d042548f691e81d2ac5f1044235842cac5b11d42c2562b81b612840555629811a02aab13c4590879589633584f8ac471e4c0e9562181fe04bab0fc261246d538e02494e2ab370364acd561d8e0a0cb42a44017802e0074043435d83c60cda00ac0150036021a1aac35d06aa1bcaa69d31329a5566e0a0824f052a0d241ca94ff0fbe002cacd561b882610ba432c88b10ca18621afc35504250d5e08f835706be1bcab0cd27501331ab43104097812e0264340561788f205442a885848f4711dc3d1557984aa55e2b0ac07d010a02f4013842cac27102c309843eac230544a3a560f89ae138c340560d88f21442b05c4f1091613bca7295d18d625742b04c4150865581e27284eb0d01581616a82df0d01534607684ad013202f2057c0af29a25212b01c0f906960462056c293015958063b487e5071957fe3d7822aabfb10c4015811eabf700b401484310106047aafcc02d042557de2ad810b025d57d60839324a44701fc91155f3892a16aaaf8c237004a032aaf7c24103b607e2405c26704be1822001c80b0eda000c21e522781e2489a42cc5f910b22192af6cc750ba631da1c8c145072157ae6c685d31b1557a604d9296abcf33f42e98cfaabbf19e4aef53119b2e31bc6b48d43199e094c01880d7028a4c42af2cd6d0ba635baaf1cca31a56359c1a68ca8abc3034464b55df856e572c15a55dd8d6e346aaedcca102863472aecc4a101b602c23fbc349028204623bbc7770fed57160889296ab87570c6d2845f1b6d4cd6ae293351a75575e1a69484abab051c09f8cb2a49b493411c55d381c6574604980caab9f00f401c82b6ab9b023405455cb8bce17b4a5c4ca3ab9632ac1a38ca2ab970d241a58d2cab9335041a48ca4ab8f35fc2e98d80ab8b09341238d26ab87119c2318d9aa61b076c98655c1894247a2adfc0d701be31d2a69c78129a556f62608432ab770d6cac655b99b6e174c6de55b7808e010c64547cb8d6e1f2aaced59d1aca090c6a9559d84a2)))) (q (q (ReplayFast.packedGroup 6 0x22cc3aa5437914a227c4469299286d60461f28b84b01f0fac5a756db84fe5b6aa2dd2090ebe516c1d7531790be4c5c9a4580d8d464fc2c05d7bf1125602628e85c92ffe2e3ac03c2772a51569ead383b6a42b4854bda88b30ca62232c02c26f1129600e13783cf2fb24bbc1d75801866a0f0abffc71d08a2553cbfed5f50add5fee12d823aaff30f74193873d0a2e05acb9985930cc2196c9128894a95b1cdc445888d11622294a56573387ba0c9c0b59732af6b1cec3a688b32f6a22c299dc68505f651bc99d9362ab630c8c13781f3076a56c41a857f787ca54c29dfc5c7277d5fd635585c524255fce44688450b155fc690d885aaf870f3cbe19482afdf1a641b557ed8a2e519abf5d1e3030a2e3abf4c5af23c55f9e33a82b4aac716bcab154ada95a1d0abf2c5c715a15f8e22797e188521062befc177093616b2beec675258118663538618a5cf0f3c137869525cd5f6e1f19752ad9f16bcb6757d9879e520ab59c3cd2d655f5e9379432afab486ca2957d3832e067404a817eafa30f84b5d57cf84ae0c72be6c6d90bce49541b157cb82f24e72be4c36b05e15f1e07493a2af8b09bcb6157c3a5de21eabe0c179171d5efe0b08b8eaf7b114438e86ad27655eee22893b290ef1a9c43b5397a72e1d42bdcd06b1f5e069c7575213a4264b1aa33c16b0b8a519c2c64bfb8b8e2feabdbc2250c315ed644697b3a54650da367c7390d9d5ec62e091f6aea71aac9435545a5be5d4c2d555258d461a1c9e646d3aa4a227a367c6cf0da6223497c88b32a891b3e32e86cead675acc44257af8b8a47dabd6c0bb03315eae0bc941aaf53123c2d793f725be5d4e29185252ea61a02bd3c7f128655e9676c8fdf034e4262bd1c48b09955e862398434af3f029c157579d82d65bf2bcdc44f2765210642094329d57069c7555799ae52133abcbc1ed055d5e5623a8434af2700fc01e860eaf2318a4a38578f855e064c1b0578d8a4a4fdabc5c48f09995e26412852eaf0f055408f5785902e128a009c11900261e123e9c7d311555e0e33b86f2af03179c94253738e361c14196937315b14a8619792a0aeff5a04379577d8df21cdc93ec51524f95dee24a85a8aef31adc8d957778e3652c2b6dc2332db55dd63819572aa3b1b6ca8e57738d6213d2a39c71528e536362338506995b32b46c65771889a5dbe38c861e859b011c02182ccaedb1b743728734aed71a5cb4c576983663b9abb3c483094d5d960bc96c8aec708944385761834a06842c58661059508de0ef8236aebf09fc0f5575d8cae129abadc6970c0d5d6607c8118aeaf00cc01b8534aeab1a5c305527d8bc249f23aec7af0eb94cfe015802d267d5d4e141827f005d4e069c085fcaea31bf434493a525595d3e24d84992d0200bc100836286af1c8c1ab574dace621f2ba5c8310fdd5d2629690b4ae8f046c1b05745817653d4960553daa7a51e28edc52f0f3320a43cc480b8a3a1bca383c707280230a410691db2732202c23b82af016e495aba1c02d085255ca96ec6b125b95d0635884eeae7f549c35c56adad5a5bf2b9ec41b0a695cee3f585910cb6223293ec7111119185e164927d0c2d5ce6090856eae6f1f0442682c90d76505610c9414ad9b0cbcb6657358202047ab99c73d108a212c44692f90cba0edab98c47508595cbe34c820305615cb60a19660ae5742f474c81c11f1d5b3613c96ccae5319ac33f82b6ae4f09fc11981ea8993134423584c8ae4b00f401c82ae893f127c35e5723835e3abab90c41508ee10b2b8fc6890d0a2faaa5fd4bf0ecd5c76015817eae3704340bf51db8e0e476ab8cc2af030e0d82b8bd0732e2b3ad40d38fb6ae2703ac05e5711a0ea40040db8f7a9f07080415b4e8d9d1a07047c1570f9d123dfc0e0908ead0b3a547c581c121713b46b4281ab034e3b42b86d6b721063df40e08e86ad6f5adc7e281af1ca95c2e7778f15038238fab84cdf91b8e07046ef5707833e3efab82c1af1ca55c0e8a381ab1f6d559e14083c4a53f559c94f83c6a3cb1c1c8f244af895e130c34056a58bc21c4c11296a49fcf1bf42108fe72dfb145cb7e57018e3615a2b7fd331102e210ab7ec4830b214e96a9386baa22f1dbc42d4fe7aa8217f21bcc5170dfa177c210837886ff4e7c096811d06c90de62418fe7222e16441bf837927495bee23a8430adf31a9435d56f78c7e5bd638c8620ade706740759368ade33b3c84681a71fa5479634b860723ca1822209c41308595926b248068addf1c0c31f93d12ddb1824306846b08221a5c216559f88ce567ab75c157023d113e028844f005d5ba63158c56adcf1ac417753ad8cea19e433f93acad975b2c2d2530581064c12a9dc6af046607aca9d8620adcb45b479c852d22c15b8e28b8590a59f4b3c33f85a8adc3153c992856eadbf1a2c14e51e5840a4792ab9c60f2ae6083a797d1431e5e14b489d552b8daa54aab6ed331109a17e414886baadb71abc177952f0c415b6631486baadaf555c098814b06c95b5634686f70bf14a863788331254216b2b69d6d12b0a169c2d48525093600bab68c52309321692b67c48f01761a6c2675221890648849f756cd840207aab65c6ed0d015b26196939cad8b5b1437885a4ad8f0d84a7082af030e16aab62c5a90b4a1b6c291836304025612b61c74525de22b2b60d209076d597613d82b0a68b) (ReplayFast.packedGroup 6 0x482c93d564b80a2592ac94c48b096e1044279592782f24a7a3f4c3270fd15ffe28e97feb24b053ca3a5923a30a3d0c2969194b2430584beb591f879e09bc1f1991d8d561d3ac8dc263063964661e8955ea82f032c9d19416b22f068476d591584ba0c7245cc5c10a3622e4c3483b7116219643aa577389165dcac89c46d08a521ee905887ab2230c8c37d8764b21f1b1c3a2577f8e0a1cfc33b849b2efd5e0e39f97830b591b3e28a870d0d9d64363858754b2170c8cc0153d58a2e4f52b96c0db2e59642605a84ceb20f227c3a15905a8ea065a255c0ed29e51296255864f0949637605b82aea5a74b4c0e954bbb1ba227a943d3af263251fa3a7c74f250e1b1ca5d5287a50e1b0c3a7590387be5592c80c6870e8963fe34786f70e8963f638685c70ea963ee382952d046a09641b14ef584c20842142c333050a0f22720cef5034e3902c7ccec9210e069c7e44ebb9d76069c7de58f782c250cac7ac095005d29c63468a7090171cfc40558f383da51fac78c705007a00ec1b351a58ba24692383c6990e0d505635286870e86229c3e082fb10e250549494e939d2606fc7c458ef84920c0c3e3879f0ed663b600481f4a997076ca659484a61b011c98658eb82d6514c368858caf331a6cbcc58bb8cc662eac74c4d908315e5ebcb93eeb1cf1a34a5493eeb1c3638495658e5914a4ebac71c3e5079e4f32c70d319275d637e1f4980cb1bb479c95a58db853e036414c53d7a5324f5ac6cc44b09dd0e360a281d325a60e32c6bd1af035a3b9ac6ac3e5294d518e2df9462b1a749fc3a954918ae65242c68c18b098d49de1e79276b19f0f8c3a954a78ea61d4432c94a6b19b4fbc4528825114e205c28b842127fa59fc2e6852eb1971c3c3aa58c98836631628a98c4b18f145c2108534a2ef45dc86d58c58ae614baa9ec4212a7a51fabd8c7a10fc55ce61c384372e7148563879214ab4f1c34bd845898d9a1624ad358c38d461d4ac60c26d05f659dac5fc8a12901151628a85730e7a0c9c09487150a891fa609487e8b16305acc5857d7afae543ac5ec62b30dd62ee45393eeb1731c3cbd758b78e1e49dac5ad29924364602c59c6872a1d62c6b7e926f275d62be02480470c3162b60c08406b157543c2dc97d69797112c2b740e581ca032a5e4d28f250d2d4e5a98bc8978f13fc90b4bb9a58e5504a3f4b5397722f2c2df8bc7113e479c5a952f78d464bdac54c46f08a52d4ea368b52a90316f4a40571b8e361cd29bec6930d961b0c9be9366a7635a2cb8d485790ae4844a0c8753254a1b0c32593b0b14f026c0bf58a58b761c3443c4bc7aa1e1a1c5e358a383d20cdac50c4732a19627e13f92dca3ef16dc8fb589d86421c04445589b8b6e62663a99897a71e22c2c4ac5cb09dd624ea388b4aa61b09049865891826204b438d9508b11f11d401f804b01ce4c22c46c3350791622e95684212a7962262e6914cb05747cc1e881f33056229296cc28125b15d76bae86b8b10f18a4c42d6d526324fbac41c46108ca59fac40c4830cc507e612081f8af9b1bbcbe6544d8dfa5132ba1c6972e8550f639f943ca8ff1bf4a3f46198e161862956c6fd25595c7e343971ea8df1a44a37435f83c60d7aa82c0472a0947ae02891eab0ff0e64c3f584b8622612a430c69128de07cc430464d8a2e50dc3a2864d0c9e5fcac3fc26106c161f61e58aa0b0f7079411e53b3889a4ecac3cc1a129254ede9db84a8b0ef4a8c439587587ba0edac39c3dd30055f76b92873f0b5e5f72c18c695306161c642885d4b0df1a8435c586d87b62ab2167c763059d5cce28b83dd2e6561ae208842eb0d348249518592b0cf13fc34486bcb0cb1a8c35c58638d1229cac30c4df0d01617e24584ceb0bb22c4c2dc75f2a1d60be24a85aca5bb1cfc96e552f8e7e60baa94cc292a5e54a2c2cc73f092a4b742d58173252d615e95192ecb0ab19cc26758538e7a09bc3458662a42b0c9c39e85b70a2e48522c9c5930cc22252c25c277056160ee234876a91734be445c87ef254a146c2e087550cae164a0fcc1db29aa07e2a5ec26f309549de19383df297a1d1493b983ab0a301d408e96f2b09f09dc178584d89ce1a02c25c6a32555612638e86af0c41611e33a93b2b08b0a841548680b0870404b7554d78bc2535c9a451db8bbe10848ed56638d56598abf1d371253a5f8c017583f8d2e4a74c1f802eaa9709ecaa55841883e4c9ac1fc429098d5e5e453929326620be4bcb96d4b07b04a47fb583ba97a4f32c1cc5170da549de44f8659243649da3ddc2250f7560de11287bb151d60d613682fb053550f62f4943caa871abcaa15825864e0edabddc6ad2a021c74bdd573b803a6092b99c3270e7605acb99973b2b4d04260848132b0670f3455447658eca0ebac18c3cf2f895fe62e197f8a95b047c04082128da752b432686530da61d0ac0cd21b30315e3e1fd8fb4ad8f5e3cb6357ddafba477ac17c5e70d324b72980c6a326015e3609992bb2f1960b613c9692b0571f3c1a757ad8b5e5eb2c14c3273005609e3438742b04b01b408f58238c524a4ac10c26324ad607e03d831ca83f0c7c2e2941ea7cf177c9f393eea83f507c2c6581d889610620bdc33502f60f0ac0dc71d2f35601e1889806a54f181cb1792a6b0335efc42f543d8a3a50f2b23d6472c4d605e13792aab02b09bc1e592aab027)) (q (ReplayFast.packedGroup 6 0x4440988b8f19dd54f62f38bc5014e19dc37681930b5633bea9e8bb4993f179c6288bd1193e5374caa4c9f98aa1bb4377811102622e3c619816b193e0d2467743798bce17b42f5816103164c0cac2935f32820f346288bf906f230caca0cbc517420de45da587d8cf21bbc5788aad079a61f456358f18cf21bbc99693e130fb65dc1e3532da65a2f44c3e8b46b15b31546cb83fb32d535a669e885918aa1bbc36c83631ad2572636c8c550dde0d8cae4994b315a17a436c8c550dde0d8c91a98f10cde19e4cb29523158e4a5c06482f099a7330c671861319a562b636c8c550dde0d8cae4994b0bd248d41b298f10cde19e41d3994102024a5c04d82f107e262b2ca0cc550dde1b641b294dd18aa17a436c86ef06c648d465e85ed0bce572410880851dea07b4376816b328265749fb8c32b2bb31542f486d90dde0d8c91a836531e2179c628995598aa32f40b58c330bce17ac21786e10dda1bbc36c994d2f0666140c7998b17f2067c2108cd0b283315437798f10bce0f3c54a8a89329a16bc9438a74ab931b6462a86ef06c607b433c8667248e572415a4cbd99d632f41ba8ceeab931bbcc7886d93281491e2f385e905f20c445728af115de66343469955248d35a62f492350cde19e42f385ed00de012c48b82111a870c441784ccf9ad2350c1ba8ccea48f4e94b6a4d3d8bd2315c42c8aeb18aa1bbc36c8d3d1ace491cae483652f9a650ea6e9996ab9317a454d85e7189617b410a93371681491e2f48c551ace1bbc9f08b53142e286433786790bce199c2f685eb0db20c4415882b5246a350417883750126332c01794dd020e0d94678821302d602046168b8f026134f62f486ef27c22d4c50b8a1918aa19e433386d9079e0f3454d8b410622650a42cd98f0bd217b415d823d0bce666c1128d4307f634f45e28bd132ba1bdc0f68859179d34f66a08d3d0cf21bbc1e392472b92319c14a9972ab93350462a8d3f0dde179c2f686d92b92061c1b2821514920a4469352478dde19e41e38c551a7e199c14595cf056a57243778679078e315436c9247030e2552ae4c1872b91666ecc785e91432285ccb28b52b32f332c1ba8d40b32719e437783fb23f5663ecc783a70bd217b415d823d044a664acc7d98f0bd2179c6258c570d1a5aec5a085e90bce312c62a86ef0db20d8cccac1ed310965766938c550cf21bbc2f386670db23504158836332b9663e31483270576315437086770cf21bbc2f386670bd21b6439a998f332a660c1128c4b142e1a34b5d8b4106c60d94a9181ed02ae551c94b9803250e2a6c5f980b32582132c23c9332b32b0e9c2f485ed047a664e1f88d4298ab661c1fb999b3326665c1ed8c551a85664ecc986ef0cf20fdc8fd85e70bd22f145a999818c562f3a62ad99b0dde19e41fb91fb0cde1004cc382ef0bd2665cccc8d79332e666c11285e90cde100433c998707ee0bbc37791fb332a664c62a839d33020f34ca9599bb326179c2f48b8d172618ac5cb599987b66652ccbd9930cde100433c998707ee0bbccc6599596a6089456359938dde19e41fb91fb0cde1004cc382ef0e5e354c6c38d651b2e0afc5638abf07560dec68293a119c56646c9a8bc4b31f660462c598d8bce17a45758aef0c562b926dbcdb71b4d662ecc58d18a93f527c23484671b5d527ea4f8dbcab33179c2f595989b6f36dc3098d48b31734243098d24acdb1a3437b966d27dd662623184691b39661e2f485ed2af566162f485eb0b92114a698cd990bea34c2cc1c9631432089448b59818bce17a4b744ca7994e3572ca3cc4f328e2d12cb2c6790dde6592c36d86d161565fe5cc8afd079a2d62bf8d46f2fe254c2ca5c5e70bda652acbecd3318ca1284697597b9a160a44688595da65a65745a3532da65a0f441e78b0aa48f19bc33b86ef0cce2c2c49d9247149165e66368d7b094235facbbc913122e59f2cbacc631a160a4c683597391de23acb3e4c85997a32140d38ce4b2e3341c68683471a2165ae3338679056265ac6b2596f9aaa34ac1498c6ab2db092c1278d28b2d71b6437783631aee34ec6c38347052229222aac5e90bd6155422959699a4e17d46a2596787a24cdacb2d67d078d56bead78d06b2c7571c68856e9add23142cb0c6ef31e219e42f386670bda1b641b195231dea4a5c05982b4b2bf0bec578595d98a207cc55059538bce17a4ca9595b864654c413781a30769656637786d906c9655e01a824b264d642633b8667321165362f685eb3299655635286a115d5654e59d862b1681329e653852d1ab165460c884c6b29f01fc03e8648b29b561496f594b84ba0842ad9d5b31b81577669295dd1a15652615a8210b28f07cc54f59459a6e17d46cf5943856a6506a9180b3252d57a608395e8b27f0d241a590e0b27b0c841c1533b84da4cea985c47926154a6e970929b0c315a5e3329696b2771a6431f96988b1f16e42c756258cca5892c38d87125461d7c9b386c526fd64e638591f6b26f01c40368584b26b18ac5a9593388de11e42775931a17a184c855561f807a587a601d9312f82300ac93c04d00a215babffd7ff171d300ec9899270b8e16fc60159278b66288c50f9926adc31b94b705931979e16fc5dd57398e16089495a83e9116a22cc43487d92e721862c97d6f70d3218fca969698b25b173484a592bac0a0272a34c3e528d2) (q (ReplayFast.packedGroup 6 0x575aa47c81b007203e43c5878104c6523c08c8143026e36746688479261d523e2f685e714f634bc1a68d7a9a7b345c67b8d3d0342324a69ecd1719ee206c27081a51b45206e69e8d59330e35140198047048652dc68b8d9b291e206c3988d9ca96f34f46ac878b0f3a661c6a29377262652dc63881911b3d52de90295cd19ee4dd60c28d9ea40b179c2f6828b052652dc6974d3d8f161e74cc38d4526ee4c4c69e8c9326ea31c404580a90516652c9028d2ea6eb17b42f38a7b1a5e661c6a2878b0f3a1e046bd834d2bae0a2ca6d809519ee03e408c813f26e9536e33b86672e26131c0c5819119ee345ca6cc0f91ad134f63c5879d330e35149bb87810096536c6978d3d1a2e04fca6c803901264a5c07a8d7b2a7b0d3408c54d9b30e35143c5879d26ee536ca6c8d2ea9b7012c131878b2626179c2f6803d2b1a084453d8339051631c4a6995cd026e33dcaf48cd09a7b1e2c3ce99871a8a34bc69e94d998e248166bd82972bad34f69028d3d1af54dde6cd85e70bda038406a80db01be35646498c711a2e29ec9028d7b1a5e34f614595d68f17661c0198d45008e4ddc668813729b634f43b3878b2a7a366a3c5cd4526ee334409b94db0066011c69e87672b121e2c63880d901ae5362ac4c80708f211b423d8d9d1b32369429d8613088554f607080df29b335649bac3ff1a2d1e2e01c8d4526ee334409b94db0066011c3c58d3d0ece044c37086ed0dde1b9c2f486d92a7a3674ad593751b3253641bd8d8907e6356406e80d31a2e324c025809303065712a9ecd4526ee334409b94db0066011c3c58d3d0ece0574a9e85390b0954f607b813702560dec6c483f32b12356269eccd12a7a34f43998da508ba366426c84dd1b4607046494d3d88aa1b8437786e70bd21b646ce845b2b5634f2a9ed53d1b355726011812cab1303741fa8d16aa7b1194ae187331b39523e35b948ea6ef35142008d590486011c019872f1b4a4ddcac4876701ba54f2ac4c13f2a7b100c68b54db848e523e3978da4a883011c123876687270e4cbd881f4a6ef1154cc4845d266f15546cc52478dde1b641b295caa46703dc9bb52058cee199cca894b29ad304fc08c4d3da6ea3662665c24506ea089a651c0d101ba323254bc6a30d4e2a5a62acca3033e0684641414b8296332c9198d6907b219e433383dd07ce2b1c9028c5506220ac262ac14b07b235a49198ccb07ce0f7456392050bd22d4c58585e7248e315453581f3330234f2923c3dd178948ce0a583d90cf21bbc8fd52058cde19e42f492352b960bba6b4d2050bd217b411e814b199635a41b78371198601349198aeb2b923502919cccb07ce052a6b4d23303da19e40a583d9078217a42f69205047a31546658d3f333235a4923994a9ad348142f4867902960f641e08ccb0bda08f462a8d3f33324cdccc68d68a66f17a490285ed047a315469f998332c148ce62a86ef0db20d8a902c14b07b2315433786790dde17a436c920505de48d41b1520582960f6462a83110cde19e437786d92f9a0d8cca582ee9ad335dc1b78d529a7b34ac69d836f0c5a349a665cb971996664c2f48b931a7a2afc35485e7171a2e6434682f918aa1bbc36c862b0d76220443f883f0ebe5b549a181ed06c665fa69ecccb18aa1bbc36c831114ba652ccc9836332fe179c5c68c550dde1b641b18d6899972e5c5cc85e91726179c5c6862b199634f46b2814b07b219bc33c82ef1aa60afc55f4ccb8bd248d46654d3d9a7a2e62677c6a12525052e2f4814b1726179c5c68b99172e18ac677814b170a2e644af89630e5a562469e83fb080a489c6bed5eb1a2534f669e8ccb8bce2e3462a86790dde199c36c8cca9ad34cdc57e4d3d92c63154cb095a499df6654c564ccb85620d8c52e996715f932f62f485ed04ae08e2651ccbf0366321a64fc03b0bda17ac04d8101005d3246343868d189d216604695488ecb09bc3b2462d8bd217b41bcc25b0471052e42c8d3d06f235e462a8d67193e052c316920532c918b662a862d1ace327c49c99648c5b1bbc6b385e90db20d8c1b292353285052e62a86ef0db218b4665814b29ba0d920a5c14b0c5a332c58583fb1aae324406e8d11029a523c096810719e22e3ca9e4c9198aa359c0a5862d19960fec6ab824f168e179c59d868d0dee2c2c64887c72f8a0c0a648cc551ace0fec6ab824f29ba32ac49bc141288118b60a58c551ace1bbc2f385e90bda1b6402283750276350411c823d05ce48cc91a823f04b632446ab83631b0e034c49b8b3b32a618b4185414b98aa359c64f85e90bda0e2c0a58d41047208f41739233246a02046488d571a5a578ca6d8ccb036633c4ac58c6d0526022caa4414b98aa359c19c85e70bda0dd46658cbd025a02040a58213194532f619c8c551ace1b842f385ed0db203fc65195a50426361c04286131afa155439a4c9f809a013cccb437998aa179c6b48379003a01b49a6893b023e578a1bccd691a7a1c4c42c866f0cf21bbc2f386670bd217b42f598f12b9e577cc3e93e106220ac40f692352b4a084c17880850102024c017837916762d1c58586f7197a561464f4cbd98aa19dc3768cef032653742d58cbd2a7b05ac5954cef8bce2cec37b86ed0dde04440988b8f193f5ccc5954379814e199c33c95cf0dda1bbc2f385eb017610bc1bc8c9f079a2f145d0868d2a7a) (ReplayFast.packedGroup 6 0x31d424e96590ecd141e0ac85e70bd650c46c481592b32527c6718d2f0a0d325e3ca81d30159141ea8280ad028e0e240ac9599007e179c2f595a1086601c426095bf1b4a1d9c03493131022141c6d38c752c5233ec0559651245e325c29d95e919a9369601980350062369462e5505b30e351aa6dc1591b12179c2f595bca96f32c40c48cfa9a5f34bc0ac54858bce17a43244d3b84a209241278d3b2b7635da6d2cc652b7631aa49bc04d126d36260ac85e70bd658cc6c447c983a61f241814d8982b236246d24dab81ba035c6344da58cde05646d28159015a073401f804b1b564a5c049809b0331351e02480471a8d36ae67181592b4201fc33786790046661c20083f705de032a6b5cd6b1b5534f669e8158a883661c99a5241828a35ba6d1c0df2bc1338e37086d90e691e7e682819f19c503fe2f485ed047102b607f80ad02b2551c37086d908061cd207fcd7b02b102b692081590bce17ac64396331b1234946d18d07049a00d4025803f0bd217b468d8467296e551c68e94db1a16510407080ad0f3e5a7465f80ff252e024ccba957b1a12521419c9266815b1e2467287751a3e179c2f595bd0866318c24e808d0159536e68d85e70bd6541406d94db18c554166d18d0723c234240ed80e7296e551c68e87891a4a346c233824d006a012c01f85ed0bd656246318093005e03fc65f813d2a0a0dec1ba8d1307ee3432ac4cd09008e33946928d1b08ce341c12680350bce17ac04695890ece4c4cb228432ab13551c68e814908023432a5bcd251a36119c650958918c6036ca5b95c50282050c686988f1a3957166d18d0723c234240ed80471a4a093401a803f0bce17ac3b393132b8a3394a189628ab8b478468480e70096026caf48cbf2a0a0dec3c58d12a96f346cac48c6301b6328469284671b46341c1268035009600fc33c86672bba65d415988e1296e57a465f81370bce17aca1891e8a96f23846318ca119ca57343ba876b028652daac4c5eb0bce536e21984c11a3d52deaa38d1ca8831b8436c85710e69368e6d186e10db2551c39a4da39a4a362468d85e70bda17ac12f958d2b76084419c8ca12a8e34740a194b72b7a00cc14584670cf2199c63182b501b6534ca208da31a1152de33b93df1a79523e2a884eea863127421953778096326a99bc0f7261f0dd4a7f524182b236240ac80bf0cde369633b8d2f09e5367e0dc83f918dd3676337867709e5366e2f385e926a1366622d96909b1311ccad04d7b8bce17acb194d6b9b7214ec66d4d59879e1d126a2c5150a6934f62f385eb086534be2f385629a2f1bdcc734cf7829a51d2668c04d020e3692657c6770cde13d22aac46f0aa931c65ef816b173d05660ac8caf29ba31c264fc6e10dda0134028856a98e333446cf8159195e063c6388d169927012ca184c7182b232bc0cf81a719ee1e24649493781fe4a5a3e5c13b06ea332c3d6c3950f5a1f8a3c4c04b193d1dfe0f6966c8c5b17a42f5991282b318b40ac8d6b0226093c1258d59248e34ba316c9371b3605646b581410f96334407b924102321e1431687a1261d18b607b80451b3605646b58141006617a42f5877f0f0a1e243b684552b8611646cc84530a7204ac1ba862d1a891f2e49b8d9b02b235ac0a08033009a36246ce8785266e35ec64980430ece1e743e58d2f0696580c08c8cf701ea00440fa8da51a7a31c26d2c5ed0bd600e4c7a47cb926e366c99b8d8902b235ec64981130dde1b641b281590226491c6ac80431ad6050401985e70bda0dacad282151a8a369414587ca9af736743c2804d02b235ac0a093771a5e00f4af48cf701f235ec08c53779b3a1e149bb8d59126e366c99b8d89009a05646b5814100660d2cb01811919ee001c00895e90ece00e43ce8c71052607d29bbc04d02b235ac0a08113248e34bc1a59603023233dc07a95e900ea04b299bc0e101be35642028d169b3b24dc6cd87a11b3a4c3e07080d526ee35646498d4523c3095c6d1c2d923c1367649b8d9b1b1205646b5814100661b8436c876d009236646ce846f08e21cd26cec033126e366c6c481591ad605043b68043192601246cc855509d236746d185cd008e35140ac8d6b0bce4c3c1b58d2f0696248a987c1130dde17a436c923506cd362622a846508b24cdc6ce4937926e33dc07c81591ad6050492081190f0e1f946c48159261e35aa9bac08d01b202a2920c1591af635aa49bc93726ea345a49bc93701ae03446388c930072012c27095e91b4606ac668493782b235ac6c489371af70d246bd4d898bce17a411f82531b4a11ec3244937a482362449b87750f8e523c1fd815902261bbc36c83671a5e35ac0a08d59296e536c638818b1b3d536e01982930152534c462800d00ca1d9aa5bc6790cce0ac2a47c1590226179c2f692471ab2523c10a836b051622bc6a2830305760b049d18c92a91f05640899958926f056449b8d6aa61f05041cb481b8282092cb1e41599036056468b83f71b1249060d881ad1b4613846495205811602a20acd37502b134f614b8d7a8f170b749d141599a7a345c3c5931319ee0564638920507fe3562902c0d9240a573269eccf7027e49020acccf71a7a523c6ac8159248335ec07c878b0f02046419c834d2b1a34ba0acc159103603b401c878b0f3a050c09b8d9d19a211e4920930f1a8a097c6978d7b0522))))) (q (q (q (ReplayFast.packedGroup 6 0x11c7d494ed046a08eca9681e50c363e5c1598ffd05260014470400980863994a768ce119be0024275809c800b001435b8fb88013010c73280471f5253b46708cdf05c6581a002c0431cca011c7d494ed19c2337c073825705b20c74002960724a2011c7d480431cca039c16c8cdf19c253b4002861d013900160238fa90086399416c825701ce0c7400284011f8900161558deb00863994145800500aa0164a6794ed0012338466f828b134e581c1508810934f0a2c15488119faa3e5c1a381f48f37542ca63960286171adc233830a89ef1a54c7144418e26535a21ec68f2a7d00460318011087a32fc0c88cda887b0044031843d031a064c68f443d8022018c21e81830316347a21ec01100c61bb43778111025610f437686ef022200440c88441036633fa220c1910256326a056cdb9015a32d221ecc5519c90ffe68e80ad194104ae01c85ed0bd6324a056c52d001d0046031800f083602b406c812b0022342c6af818f194d004621e812b2b5618b405680cf00c60334007841b0bce17a40ac879b002232f41ff8cbf190e34746928d09331634641bd853b1a26302416e95af274656ec0ca40118f3602b40678063002247841ff8c8680231e6c21e8159025656ac316806300ba018402f800f10220ffc68e8d0933163464205853b088213dc40680112bfd20463cd806307fe32fa3cdc43d02b204ac671478d9aa60dd46bb443d887a02b2095c0ad025610f606d80631a3603642028d5a82571e3405680d9019e323426e812b02b611e421e478d880a04aa3c5c00f083617d4cb4959106ea330221ec6e10dda13842b78584825702b406c80cf00c6321c68584e109ba018c0ac91e13316349468c804b197e11e4066800f08361b8437685e70bd234842b7853f1812269cad7930904ba491c0ab930a815b02b4639812b18f6317c0318c63087a31840c28c78887b06cc2748c5a8257317c0318c6318f206143cd40ad98be02b462e80f70f161e6c09581c118b504ae29f800f0816018c631805d00c255a421e81c3101e31bc3c682e70256319c1ba83f518d51e6e0db8c608f1702b462f878b18b61e6c63a80e118d247846338c5d01ee018c631805f07fe491c63595e3261d1e6e63d878b09c2316a3c5cc7900c6318c0698c69030a1e2a056c0ad18ea03846348063080a318a056c06318c602b462d80d318d206043c5cd9f18c102b662f878918c206dc3cd406381ae034405695bf18b6018c3c58c5e8f37138463d478b89c206ac63d406381ae02b403195bf02b231fc0688c5b23c2319c26e8c730c261e2c02595e90f351e2e00785e70bd200f43c589f68f3702b406b80d118b656fc63084e1034a31ea3c5c5f518c902b603180df019a02b46d1804b012647846bf8d490f161e6c67d85070346362a3cdc5ed0bce29ec699800f083619dc333958b1962575c14598d101791e2e06f80ad0bda018c2f38a7b1a66368c8f08d4903b6012c01c8093252e03d402e805f019a1e6c3d0878510223354a7b878b06ea362c1f98d6c902335fc01c89372a7a32c23c5c05f019a0deca7b40ad81a202b43c580630bda179c53d8c89007219bc33b84f91022585c4fc4c01900a584a4fcc0d1015a3264007852d1902064c64d481181a23254007806302b232742fa86e10dda179c641881108f232642b5853b03a23002408c0d11906003c0318159193a17d42f385e910223264ad5853b1812184c65e8c8a90230344641800f0bea018c02f80cd0bce17a465e8c8b2c26184c40689f90f5e4c24a628c8e8f170344056846d29d2326a056c0ad031613846688cdb035636fa3bdc00f083634c43099968815b024c031815909c202b43bd81a51a091dee2f680630bce29ec04984e109ba02b406681a523c2003c33c86ef0bd233ac6748cf92c26076c2838613101a0f246798b530f5e052c1f194fa8a0f0b7406540ad80c603340568d0082b311ec6cd40ad8346032c16e8d9280c703746d58ca301be356c03181ab09c23582031ccc519a2138467681a51ac1003e0ac954702b235ec671800f00c636f412399871a95018e0ac8d890bce17acade800f0f16091c2838ce302b23624acc80ad0ef635242e980628ef7661c671406380c6017c11f85e70bda661c6528c67266a5634108833905161dea3c5c507001e018c02f823f19c605646c49599015a179c2f695b919765104ac6821106720a2ca6d8c7f0ef7534cb11450b81ce1e2a283c00f19c656eca20400f99c605646c49599293e02b42f385eb001e36bc6de80df0a0e325cade843318ee062424e8cfd2c521dec408850b0d6e10046ae4c97801e34bc6d48507015a05646c495991b5e037c6de95d5196600cca718c968a0f05642f3856319c60e24a6d8da5001e31dc05681591b1256646d780df293e541469e849d2b42141c67e819f2c5233643ba876b29ba5752283c1591b125664a4f800f29b631dc67183891b4a541469e849d015a36bc06f85e70bda02140c495d50ece4c4c058828b042234d414b95c6801f338c0ac8d892b3202b428385d3001e03742008d5a801f02b42838ce302b23624acc949f1a5e54140a385e70bd648bc019876700d24c4c407843302b23624acc8d2f015a174c6d3849d098231d4055800f0ae610f2917c0ad0a0e174c67181591b125664a4f8d2f2a0a051c1c485e70bd656f421994b71b4a) (ReplayFast.packedGroup 6 0x24c4039801900ee01d418e8079007200f401f407580f201d44608055007600f478c90c50692430c1fb895b07d2431a03cc0551436230417c88c680eb00640398039007a01dc03a82f9063a00feb948055143623043558039007e319c4f389ff00f21a1443e86bd09f613fc4ca869b099501d602a8a1b118201d4463c2fb2e4a239203ac0551436230435589e700f221f403a89ff0e0600f401f97930c1a1a0cb6c40799182479ca3140758d0a279c03a803f00f21aec314862b0bea283ca3889ad0b0a15cc89c48c180aa00644874529807a00fcbaa40558df2015446088c725ce14a449e48c79182015437c801911ea31dc47948c180aa232437c8019007e231c47a88f311820c9c38783df30725b3c47f48c780aa255a294d8df0a51015629488c911ee1a1c351801900aa231c47d88f311e21be438783d107d64f3247dc529119223dc02a88c705f61a8c01e803f0df223ec48386973046182a47dc6f90a52232447b8055118e1a8c1e8891907d24fc2463c5290d46006446088c707d223ea483c5292906227c8f392b512325af44a848f7807200f413d956e919323dc1f6892100aa251c37d88c90a5260344a548fb8df24fc247bc5290d0e006447b86f9275e227c8f38979255e630c94489070b661c3447d85c52ffe23fa4bcc01907d623ca490c01912ae23dc9d7889f23ce24824abc52912ae24f437c98de92af14a434383e32d764cf44a3c5291232250637c980c91870f8c4614921803214a447a990311e5232629488c9121722c4468c75f3165232629486870d460064c52946311ee23ec27f93af114e213435c8629003216fc9709471120d230e139991c8e9f0f3c3a7452992ae006448592b511621d7c9d793ef11910156382920c80334cf44618979003214a402a88d100aa14a400c870f118d14a629480190e1e27ec4a5452992f224841e88941093a00644a388c90bbe31940f991f3114a227c3e7852912ad251e4bc869512420f4446186f900321a8c9e689c107d6251a4e0c9792f5e0062490c9fb124125064bc801918c22704a14894098ff0c844fc4941938231844bc93fd12812706461894712f2230c63086f900321c3c4e0887918e749fcc134c61918625e437c801918c231cc4c7894698e7171400c4c61918600642e289c093f727ec00c8979118627048fb870f12ad285e33684ca93f725e400c98b3113e479c94c86a30df216fc4c7875307ca24f446192cb02c250cc4a3498f8d460fac9f8491d8842319246ac7030c1923264fd898f0e0631ca461d2e500aa4cf44bc801911aa230c63088c9296a25bc44f48c3803225e499e86f90d2a247444f91e7118616fc50b48c3803225e402a933d118625be90d91e70b7e635246ac979003225bc46a892107ca642a4e3cf151ea2174c7ab497992f24b944e3851712f25044498870100324b2c9f08161283e256a4bcc97918fe256a640c8b5109a619263fca1b00aa239499e80190d4660544984c778e1e49da639c03d007e1a5c3074c6b8d461aea294c7010e721c3c190876f0a520d42633c03d007e23b2632d1f32632480a630c0551186232262fc6f726fd2346bd788d098bb14b48e1491da3e61d141e7891c98b70bcc93482ec981307ccc424a17a8da24f24fec4ff2aa927e62ef931a93ef146c9da92d0939f0a5486549b58d0e1d224d3d2e90cc263aa4c8c1bb03663e324afce97036e393a4acd04d069a41e230dd00729163e0202bd0a12e923c4a00cd33d1272289c02b80191406186c4e781f30d2a0f443808075007600f403c8745114e4cc4901944d133616bc791852d2fd21614874461b80ae1a541e887370e02145c3a288a7266251bc314861b28e2257c4da83210e2a4f9a00cc93900ae1a541e8828b0e02006401e803f0e065dd43068a1f0d2e18a431f899b142e1a843a288a7109a1a5435c84ff13dd23b638193fe91c34d5c85d48df8a5a437a46dc1451e6d232e8df91cf0a5a3d4a3b2c6950ec9204637e93848c37287c3158a1680b70c8c38086932779015e475805586225c92029c687255d0026027804b0cfe19cc17b4005808e010ca768fa91cca002402980571bd6016c02a869724aa01647cb8ffd05663ee414988e111b600142fa8ff5096a3fa2159c0e72f9d01560218e6529da0acc02b8deb29da186c7fe800513220154408461b8c36016c02b8deb00a600240218e65008e3ea412d85ff0c023fa47cb84a111960a4c7dc80e70639204602b8deb29da264425094cd1fd1186e02d80571bd6011c7d494ed24aa01647cb8ffd000a27f44c885f500aa61ac7f4405b80ae37ac00480471f5253b434d869900b23ff402d846d00aa3fd4002899080b7002434c869b00863994a76986b1fd20acca7680471f52002434c80591ffa1a6c02b8deb000a12844c8405984b611c430d864880af010c73280532ba50156236846b1fea12847f44053808639940238fa905ce3f8416c8fb90576014c02a805700b6016491a8f9710220a2c7ea82af31de0d3477f8187031a237a408c0471f52016491a8f970086399416c8fb910220a447ea48df9eea068c7c6481180b2237c476804700924a6a30ec46b30d50166a7680471f52186c7fe80431cca0b9c7f082d91f72016435b82b389ba3fd202cc95907d62882004c0431cca002406380431cca00240748ff501c637ac0738fb900fa)) (q (ReplayFast.packedGroup 6 0x1fa61ee87e899671bf4c6645458b7a1512326c7370c9932c639d93d4994f0f9ca234ca5809236623e5c2450f95328e1e6991091731c3445c4ca18de25b8264ec0352619326637d982a930f1bdc4c348ef8cfa23ba64bc74125b1324e23d9484991f1a546ac4c8d8482532a645c6fd318d3226347988a990f170c968489187962242641c68f1fcd19ce09b867298cf03e43fb4c6188ae58d2513c32d06c514de24b85368a0f039c28342b385b20aca50fc2412c99147e28f981c92ab1c144aa4a1b8e0a4fb2507c7052a450da6382836886cb1c141b24005808a0012500c1a32ec127be37e91da86ff1c141bf49d58d0a5b724c9c6972fb9261e39b93e692a71be4c1c49438e7650da486c70d277d241e13f953a91df19b49d648e98d424d1245ec7052dad225ead0924290c31bfc43048918dfe56c2444c6fb2d651bd639f96ca814719dc051467381ee046227bc4a1120d10ee3af92090646546c32883ae843b52ec9bf40c3803205e4aad93d28013012c02884f10b66280c10e80090b96125427996950d5a030c4f1890d135630ec1f68889116622c4412875f143a1be49bf89933192131a061c21d0012014402584f10b96125427986ad0d3e19d4b4a806d00d601bc03880c30876268c48189df0e1a224445a88b1266221343af89eb0d0e1d1427b89d50c5617e463596dd03da0be4b4788d889ef1a1c44b897309ee5f4446c9529124910ee028804b09e200242e586f527f6014402584f10012172c24a821d2d2a13cc34f843b0b664b8445a88b10ebe62cc459882d109a1f0438589b1122223a41f6921f0d160bec33988708deb012c028821d09e210ec2d992e111621d7cc5988b70ec21bd44cb489782f2225a21dc21d0012014402584f10b96125427986ad135210ecc5240c3843a0024028804b09e2172c24a84f30d5a16cc36180c310f210ee458875f3166284a061c0c30df227aa061c0c30d86014402584f10b66087443c88b10ebe0024c5989b08187014402584f10b66087400485cb092a5a5421d86c310f222c43af98b301851bd627f89ee818724444cb88bd09fe030a21dc6c300a2012c27885b3043a21e445a884d0f6e1bd400485cb092a13cc34f96951406133405393fb08762444474868b04da0bec14d86bb03da18a43158609140110ee36185b30443242c43c40098442087400491e3130e012c02884f10b66272c9d7889f23ce51b44a440098442002410e804b00a213c42d9843b27fa257438783eb272d10ee21d91f7132d10ee3878942858b4b84a368952803f06847314009844208744c5804b00a2007c3589695001219fc1fd9364803f00648f189bb003a006c00f8903058a277c356981a858b1c2cbfa422180a2012c24584f30d5a1a7c33a8a03099a029cb4a91e3043a1ce427885b3044210ec4e1890d1876145c1f685e10e162224c4d88b311624a8c9049433230205841628974887713340538221087626fc48483ed3136284a21dd2e111621d7cc59843b139519ce30986ba88774b8445892a311661c2c2f0873923ee145ca19946702c225f4162cad9078e4f7449a42218e7226ec4f1890313be0fb42f0870b0a2e222445a88b311621edc95192090b1a162c8c081610cc2193c4b98ad927be249446c870105f60a6c44683412dbd087610e899f141e288c35889170ce6012c035804d00de4f7c477831d05f63ad47db81bf034e44d41fe9072843b283c3568a1914461ac448b88bf13e613fc16291e31372030e028804f0082012c0268ff3223647247708125024e088410e84390876030c90c42c5941e288c34489f309fe1ab450c86b1122e1a7c0258051009e274c39d8483223647247708613058a5d3435c4a0f8096014427885b309e6122c24a899f13a64ff45154a038cca19ac27949ff835a06fc7c349fb8daa1b6c2b549ef809601347f98ee1034e17624f3cdf7215e1284850493f87d60f9449f49c180a2013428e89ad8e3615aa4cdcee1034e3fca4cac051009a1474b41497f835a06a47324979a58e5504956495bb16649fcc524957820e554c9d1479b83b61e6a4a8c4ed30990d9e382836692971ca43919508928f0a549ba493d803248aa49cc0e72746122cb02475d808e1d7411449318d0a1a1c5c5435b84be0d6cab094f0924300c4067875a885b10242164919809215f42b9964692271c8c394810c921f11e4a7540af852e02ba483c0d72c5123fe22f8467237123ee16182c1222123de75a8ea9057e3b6247ac31128ae0bb4932968e91e71a2c13682fb053123c600c86eb25fe4b221b1c70506c523ae06980d91bad239609e813b22d9232600c86e50de2649cc0e802e829b053498145378506032405245318a6e1b1429848c78fde4be495288ab0b22193c3a448c185020bba43ec3f727d114a635796f700f355e4b7740778df24e54b7140758cca19d415b4019a67a006201ec67f099500e637d9826803300f401c8a27143e01d44bf966700720064489807512fe00f4513889f24360f84a3240758072287c5138687007a1bec00c89130d4a01d44f7807711d623dc4cd937f09fe59e203bc039144e1a1c00c89130d4a47ccb5e88a71406213435e86bb09fe18a4294899a80eb00e400c891305f20becb9288ea80e71a1cbe8405587b65aea01fc1ad037e3dea01ec039127100ee37f9450807300ec01e933900aa) (q (ReplayFast.packedGroup 6 0x56c2c2499183422642a7fc081303d53de7369001034e3d8aa76c573314a16ec90b4bc78ae662942dd8bc6a9971ac4c4a54b5804a52d279ecf3d2995538e0f38238a9b7294c0948a78a9af04849a5819f034e39f2a69c141028a3bba70ece1d094245aa99dcbf7159a29d458b933b17d9510653b9440a99f0c8c1938afca88351045414ad195a2170456b4a77a99e16dc2dd8a76a99f2a242da8a8096d71c3c385870d16d5527e191949ea99b0f6c1f18b64a99728bc53554c7975a16d45da54c581ce021a5fdd3d317f6301c2e18c20a977122c35684f2a96f07a414494b580460cdaa4fc321169d5266190870f2f69522e2dc816b2f4e514aa42c04f04b6021a220c32108811e6628a87991a8951de2b89788a3fb1bf48fe96fca8cb485cc61545183c60852a26c26f3049511e13783b6a883170453c5437a86e16dc2dd8b18a86f2c942e08b1aa8632cd459585b5164550a637e870116752fee2e28bfa9c0f55b44e7c9cf05220a5c70c49cf939e381aa0fc66d0cca0bc41f982f6a5a7094c0a292d3072d507619398048bf31bf42fc4af9960e0f7c57c538b87ca4e2a9ffd1871e8a14b48cb53f187d629229f6c29727cf17d452a53e380fe021418e53dd852638826e7ccf31d360a4c6e753d587ba2d929c5d38b17094f4e2df85bd0b722ffa9c5c3dd177d2a8e1f583ed15453cf679e938a9bff00dc01a80311bfd2b065608bbf279f2e141ed8ae295834f3c56083e9169d4f3e1f183df156d4f1e1f393bf87c20fb45ac53bd958e0fac55753b7a13a17d484953b59eea069c73f53ad810a02042c2463d8bea118c31e539796b20c84585539585ca135c3404a2f87da28ba552c3ed15494e2e52e83db146d3cf61f183df14592a5637d83cd316d2a4e2df98c29523436c8a4834b1e79215e1f285bf02d6215a52aca930df22a5452a898f15214e161978210a41b126490648a18bb222843a45383805a00a4293537584324aa29b9c62b28dd4dc635497b6a6df2e5c5b284ff17094da67a2834b21c5267e4cf8a2309fe27ca9b2c68909fe1b029abc6a510e92ee62dc92c69033145c241842128fe2ee49a288630b9a2064251534588424e0ca3f533d8b7216322c7c4830b1d4ce682c83751ef51b3e38083230d9d2dde0418b76a667315c98dc68909fe61ba98cc0c70626613a987c6f117dd2c0e52083cf160531ce63998a4a61b0c8c4fc530b8b7616dc5fe4ae78d4e1a8c573530988ee105620a8430a5ff16ac082811ea5f761b41ef83e915494b9e1b1832f0469195e07b87f688b704f422d853b0afd127e344884d093e198a21dc3cd0875194e32b86532fe54b660bc91e4a5ab179c38186f2a5a34a7c2db93cea5931a64b4c430b84a20c2a959c1572c594ac609492b6a543062c8f1475585020fbc179458b8e1e4a7c95285b70e72145c2c586570cb61d54c4e88b0a53f16dc45b87510b6e22dcc61870f0a814a76353990ca52f177c1a68343222e17f211bc255046d49de04b80bc9c7349d42794de185f65be24b3c73b3101247e05d972927bd233601a80311bc237ec46689670796247a717c48d083138363908a069c0338bc70686131c71263601880371319378601880351c02381429d8de0a4db22943a248dd8df223749e29482a4cb00c401b84830d124edc46e5243866a348250ac6fd2a3d276e2e381292566276a506c0eb0639281e92d96ea937b1be44de89f5904a63924edc5c7245126f601b80331a890ece1d98a0c931b13fc252492b806a00dc37f85fc920b0cb443e939891bb145cbab48c386a249b414f43b38766281a45dc6f90a2e5d5c4138817006200dc349947887670ecc4c693af114e205c1d9898d006200dc25284ff13b50ece34388bb16a627d446e83b3079a490c49543b3806e003c45d8b53076626f439f868713ea2374a838905118628524fac031006a0f3c93248bb9176229cc5948bb8df221343db933109161a1c01b800f006a17f44fa8697192e241435288bb11ba4f8c34386bd09f649dc9fd89bca4ef145cbab93c5316522ee018803530690ece503868711760ecc97c88ab0e9122ee3438031006e22ec4c684830952205c45393aea4cb09bc14f87b7114e520a1d9c3b3142922ee45d8035006e0f341e7892b11ba3aa4b3689f4a48722ec75489f50d1a00dc01a86f70bfa20fc45298b3140d48de06c824326524dd2917d5d7069a1e843c28672926f090c1ba834929fd006600c8936a4570064b3e52278032659290cc0193299483600c977ea3d70064b2551e580324f4a8efc01930b1477600c97e2a3b70064bcd51c9803260fa8dcc019253d460600c9544a2730064bd4511b80324dca865c0192e9d113e00c844ea09b00648f24fe780325bca7dbc0192da53e5e00c92a09ea70064b624f3780325ad2754c0192d61380e00c96809baf00649844dc98032477a6dec01923d536ae00c93c69b4b006496a4da3803256126cfc019244d366600c955a9b270064a904d8b803255326c4c019293135fe00c94769af70064a0e4d6180324dc26aec0192715356600c93689a9700649b74d3d80324cca698c01925fd34be00c91dc9a4300649584d0580324a7267ec019252d226e00c889a99f3006491b402f803200ba043c019010d33ce14a82911b9133ae14a82911c0533a6328865931a61d0a662d8d33201330600c847925f5) (ReplayFast.packedGroup 6 0x5d367c59099036a403aad7c1a303523dda47dc8fb11ed36766dd8d9ca60f051493051b58cce19e415b518385460aac340514d8cce19e415a5149a0d21adc84451218cd64c1a87ec6652fcd3bce77995ae802f177c2f08c4a802b005c00a817ea18b34842794f2ba18a44841a58f2aa1bb2c5427f8b3295632ac427f8ab69f7b5d341ae92d49e173ef48a4837b21f90a9615682a49e1343748c985f523050bce179867f09e53c16231845d236925664ac8f051e120d1c7854f3faffe453479f834b21b9601669e8406afff45341a483471e415fce0d881af1da95f8e343868b30c55f3e37d9900a29b434c79a834d22993776019803700623772ba4d63100ce5d22bd4c25929c5374e6e997ceacb30124b2c5035833e40d2ad7d5af1dde04ec7844f639ec6068c0cf8fae9ec7406c0d48f629c5738acbd450cd9c5a4332715c139028a3eac35b8fc69c2338ac70857dd808e01147bc4dd381ba374abe7cdd301c203646fa57c583523d2ab8ec0272e395ede0d48ff8a2e74e8c27c515783ce0cda824d049033e06947fe50499eee06ac824510f836e3e1a6b2c6b72a8d34a600782af18d2355c6b293ed1a5143fe8a081ab1f653c3674c8f8f037e427247fc45911fd38fe7778f0d037e38fa876d1730496094c8764fa59f4a455c7ed8375221d3e9687f8fc106de3e9287fc37106f643fa880c37106f64402aa6c37106f6416a30dd54d0c355ed60d78ff4ac7b58f47485757aeae41bc829829121115ea609c81451f815e9e0888cfca67f17ac99f579b836a4012aa3d547033e06947fa56f9a0e61adc85d4f6b808a5be273ace75034e3daa3cdc79b20a55e4e0d78e4cae67037c2339326aa8f41140d58f6e9f4700dc06f97329de301147d14ccb9e4a3ca478c8ccb1de13ac606e8eb08c37186caa38e69037e3d7a78bcf171e1d5e261b78f78ad3b5a74758577f9ec606947dc5761833e06a40d5903c8f9303743e44ef3827e3bcabacce5f0d6e399ab4ec0e12d395d5e7c38f0f2112414c917905e9c5b0944124824f2afe4362715ce2d0d6e38aabaac0432e9f022c018876b12421dd417d80a8a19b55fc86650ad88b242b2ba6d451042a5d262f686f2aaff08fcabf90faa19b092c12990ccae67117c99357258522295278bcf070d6e3c5aa60d0670d6e4212490d4c11241184e3098b869f4701240238fa2adf3011c0218e50a2e7435c1269172adb30114b6c56f7809e095c0434f91adee3e441a68fbc92b325641a4834b209d4ca60219328adef0d241a58f92ade73af40d48e54a03b41bc80e819f1f655b86b6f901b037e3d8ab6fc1b903663ebab6ec5d10ba64512b69c66d04fe09dca1c4e3dada638f2b6cc0431c9d5b5e129961691b7546c46d55af828204fc09b8f7cab4356bcad054c580965312a60c77d29815b4eb6981a1033e38eab69ceef036638fa665c1db19955536aa3954d035a06a472656cb87ba2afa709c20707320d821cfc705073e1cd26e9cdd301ae037c7094dd39be2036c83746c18d823a140678df09b8f374c6e396ca93ff27fc7484dc781b603546e356cb9bea033c7484dd381ae037c0688dd2ac7b3e1c0e090b093ff27fc84a54a5834e06ac75b4ef3828a04e477954a38096038c0434eb1a94a528c7584e43ac7a390c71d4dcd9d0a3dec0e090748d83035c0688dcc8d7f1b0432586be97931a8cc328b6b17915b1619783311c065ad62278418a953617c2885343a6861bdca544e459e1e3be40d38e44ac030dd4b0056b3818e03cab1fc24f2d62534e09d94d28bff17fc34e4f03827e58fa776c4ff2cfd38f671e8f03034e3bb2b58d44306055a760698e90ad23069c7b75683852a02c2b40d1d30ba6475a859c0dd01c242cab3ec29314a959660218e5cac9b0a4c9f3564b81a603646e35647835e069c7fe5645835e069c77f5643834e37aab1fc143026e3e2277dc139028e3beab1ec1a7035a3bdab1ac1a91ccd58b60d381ad1fc558a60cf8fc0a9431e9ca50562381d254f2b0bc46924c157feb21812e9c8706a472155eb81da1442af4c56102655786507812cabaf1a64a1bc7030c0d50c6a1b9430ab370dc4acd55cf88be58faae3c73f0b9557163338677099519c6338867b09dd56fe38283590de556f635883f0ab630a9cb8951038492435a87dd0fb2b6209441219102ab6343ec8778247224d43ee1228253049e43eaad7c24704a6416aad0d065048a4212accd083048a418a868c349069a4342ac8c34907a55626a6f80bcab0b0514cab556f82a247aa3fcc25704691e1ebac83ab0f0e1fe41e95175a24a45ac35b9174aadb1454ab0c70d13b5556e19a8ca0aaab0fb41f58ab0a5a3145c96855538e3a15aa921c3ef27c2325caba92429d133a2480281b31efd55367b49007034e39caaa3d5470372068c0da8e4eaa8f186c0d0819f1cb126464af8991033e0694732495faa8e26444af55479cd23d7c0e09010aa8b090c1278f9caa831064701535784e64d5aa9fc6532f6954f62398510aa7719143238086aa5303acc8d5523879e09bc34a990f075d29b62b98a6ca9073414946542b84ee50062f386990d0123c637788f0a4df50cc93794828e9f09bc3a753998d2a647a955c26f079e4aaa383d42b25690e6ea008c2927321c1c23b839b1a79548623994eaaa3f0784107551b8286051c0a48f088143026c05082f2aa0b)))) (q (q (ReplayFast.packedGroup 6 0x39bc0d39002ae9b5e4cba657c5af8a06a40d38ed8af8b3f7c0d68e62af275e4c0d4819f20755e4e7b981a31fbd46de22c845f236d3cae7fa81a923513bfebe28efe9c33037406b8e189c2f385c83980d91bed385e06e80d71c2d3c1647f8f04845f08bc1784dad88ea3caa4ecc00f08c6115c6d6488987c222224c5c9d90842262abb9c207010d5d7617883f0ae6f16644ca572b8b5e4862b87c437292d5b8666d8cff033e347ab38d2f92ce159e6025805109e14f5e5de8ae12cc62e0a9dad3d7109d443e2eb8761253d41261f68ac29b6f0f945e64da7979e0f845774d4998b22f3cbe18a9e98eb17d40fc475da66a003c01b8cfb1b4e352463a8d331b6e023420581db0eb91e7e3cf8d24a083122cb029772a01b112c017500b8d0e59e44da4fe589c2186a7b6c1bb1d15034606b80d11ba13a3e1ee83e92779394eb708e529cef1144a5d4e5d9a425d0268ac9911d1e3e140d9900a9323264473b81a71ed926460d0819f1cb9257e4c8895f276a06acbc94cf5a082067c7f24ce799ea348c67381bd1a293eee17d8a6a9acb35947dd90492002403435b910e99bb637c66e4cc58d463312b2aced12e1d533e938972a91b704fc46d499182c226429a1c68d26854e5ea679396a83b0f74a0e52a1a5422e3a6f0c68b1bc136766ce8cae9df704fc77d424188e659520fbc24103ed123624697e0ac97191cb25451f8926147ab42c6a52e6d476e01a98eea3031a24bae4dc98d3237224d3c5b9134d0c2e070830a8727092c1c9471d8e3a476a89cc73f2301432e39f9138a15b1c148654dbd8e8236f279bc67f1e6d3abe23390ac9cdb3f7c81d81b7235d394e7578e53036a39b2681d68531a6607267acd03034a06c467a4d039b2a068c68158e3b1a25a140d881ab1fbd637e0d48d909d573aac7d557b996a618ac5e14b87a4c618cc3178b86807f5ee401f8e5303523a12c6bc3ed31ab0f949de58d3835606bc73158d1b1ae42e2b91cebf034e3f02b1acf0d2c5a58d2835d1372e4641aa89fc0dd01be44fac66c1e705dd3fbe0248feeb18f143c043557f84c207aa2fdc6850bf528262ed8a09318515be9f2962f0add38b6abf8e2c9f4f0dc41b78fa69d873f0c0d38ec29c130b0470458ada61630cac4dca8f05f62b8a179c6b105e5625623386389d6b034406e8eb4a883510453b8a8eb11f474471b84a12385622eb0d861d24395aae9e596ab24aa54aac40c41b001e0bac17284aea51f4a249478c6aaef346a4bbc9136a027199433682eea01b42f483a86b72161400680090130d6e4032c3ed87d01be03748a0587da0ea03848584313a98241f2187c313061e021ac37c0df01a23b8ac36cf311eba1adc7a8586ba266467435b9190b0bf051409c8fc2b03b3b9c85c81a71ff15d3e0bc85ca9bdf0a4414a8deeae5754b411e832f06c55c461e883cb173d3d0e1ae833703d20ac271cd4bb1c713ce612e906c9e473d0c79c83471e455c1609f8f38accb2c3c3158b10892f125cb32566b88ba5d3ab25c20925914d1e0199346aa2f03bcb0654e58d462daca8b86bca72b1a143458a54a0ef2dacb35506da122085a71cc48b29ca38e4268500fa01e617c0d281ab1ee5403e8078f8b036e42e2825c1ed11e537c66f8904b20da41a49f690768c1f080c3074e679cce5caa866d39501394126824981c9b9b43346e646c1ac961b02a52c47527ca5e54b988703267d4336a5297051f713eee86697109e5711e42684eb9a0ee3eec0d38eb8948b29543158a9894672d4c5228a332d762a62765cecb034e3f3a642cc851e553b1e76381a71f8d3e8e00793271f46115c6d3415d82ba1612c31c32f23924242c2ad8350339608e9d184f2a1871a5c305943b041e00a4b754f1989165a52326c6f90c9932168618f29068e3c6262acc551909592e06e964aad3b1a6c15a56918cca6152758ceb12d393a461ce83629cf33a4473c81a12d2139e673c819f1cbd3b5676a8f6f1cf206fc81b4ed5b0463b5472f5823837206cc7ed4e999d32404c0d98f8ea2af455c19b81e905e15cfe12f93c8a9ef139cc95500985821f2a73ad0091cea06840cf8e5aa9af53dc9a5d34b0342067c729534b9d0a06cc7bd4e919f0e3a440d9900c9fe713847f9401fae7e535c00f934a9dab06d476a48fb8c86021a47bc8fb11ee608c89a585fa08e61660cf8ff8b09b06a40d68e56a76313a416c8626926f16bc9d840f781ee24da74acf8b037e3a52ad7d5af207e067c7f15647a12a3e1c0da900c9dd741ac0da90009ccf591c7758e66b07f025405e403d8cda00f2c1cc18709a1550690c85a32a8160d62cc85b0a2bf60940c995c48923124405251159fc644541ba915eb05748d4a7183669fdf01147f74fada26641a40d58facb04b199c33b84c6a293199c33b84cea1234e141b24d31a292424250bc3c31a62285c1e25385a70a0d82c11c2c721ed5e9e37786ed2f4d607e7018364b03b3e3c85e81b72025430e795834d0692430ac0dc36506c21bbc1524d13a622344aaa0c1770b4255043795659808a5962c0ad06d0d6e427a209c47508253bae0d58eeaafff0cbc1b357e7809201147c2577fa1f63bc43b54e11806e00c4708573fa9ae3dca6b2d0491aca43328e9d6d12e393c1678291d2a19b5dfc0d5819f203d38b68668e2d2186093489356f9adf242ba2fdc62b2e7e17eaa62c25d2989) (q (ReplayFast.packedGroup 6 0x224cc9a45fb8a823b04ca6939530ba630a183c3f105760f64b1086c1119a07b410a82111dea5aac11f83071d6a17ec54b82951f6a3acc0d39070952f386c6f383751c15285661d8d4925c21a9c45888930ebe2f349f78bc08bf7295450585fb2cda2a822fdca97112617ec5a94307acb21b042a093951c2a0c1c8a78e212332422c0a28031170d0c1e1838b99079e2d62183cbc914120c1ca7248cd87b25884466952b31e2189c3148a151d6a381452a8a0b272a2f2468b8aa0941730ec54f8a9d14164b8250ac541272a38545e48e0517324d0c5c648cd87e20f64b109659023e23348ab8081026a518432490fb1f163ad49968e052cd62a5c52a88b511264cc45a98a1514cd3e2e2a08e151c0a453c5c391989c2b4e5452a8a5714ba18ac5e44e059c0a385414b90c89d6b453c88483751fa1381614a82911c092c762d480b9030e12f475a8fb71f1607846d5850d25ba2c727c5c50d1b56558c3788fb7127a54747c5978d02bd3e2ea42975f24ad3ad62d495950e7e137c28693bd29be09fc75a4f57b1ea426275ac0b91b562c7649e92568ea305cc96096cf0176264c13c8473033a0abc28794ad023a5dca2d4c4950ea206642d495eb09c211ec2d581972c426474a8e47518ea205cc24a8eb509c2138c07484dd1f6e1694a9e94f30a224e8c36d8455163a1004a8e4f5587d6150258ec27f16ee04bc20382ef03be1834a2b82bb31de0a2c7fb8187073a3d5c7aa85cf1e263e2c4709055069a2c727aad0b5228643a47aa8efb1fd93d5e7ab8c5d98ba3d62875cf150a5a428a7abcf57228a42dc875813f1fdb03741a691da9d6b1d445bb81731d6a53aca908401010a4ef4a7899411fda0cbc358827f06c6585e0ef82f6a9e3125439f831104f253c40ef92e7023e067415586810d5a08eaa78c279092a1cfcb66811f033a0a9c15581eb0d021bc426f85a49d6b1d440b984071d6a515e1ce9940a77b12547db8da30b4263a275ac75116ee05cc0978eb531c54bee8d585cf21313ad60b98751080e3fdcaca84950e7e168426f84d928ae3ad420c8da303ce51849384ff7833a53c41574eb58ea2137ca2b84d90b4216cc1458b7702e604bc24a8dab0e7e5654af58187054a106423d8da30c4609e434086831d6a3fdc47b922fad964ef27fbcae716d6644cc2e874c9d6b43948be8fdf222248bc7a44c4995464bec57e4751892a3ad46d583f10d6212543a896d11f6e13e41fd827f08da3fdc229475187f60fdc26c85a10b6631246d583f10d6205ccca0870506720f645bb812f02c212547728751077a4b7434e93d1246a63c41b1832f06f11d46ca1816109f61cfc178826b04fe368cc938419086a4f443a84ee59dca37542b98bad2f862a02760c57316e137562b98c188ea32dac3a888b5116222dc42692090ebe1d842ea8dd50c521c7c379831f076e3b045e68ec3a812543a760d7e330c937565b5965907661d4445b87610d82176487d81471d82585c7614307852a0c1c6ea43b3806238041d956d782925b5aca6c57316dd650e076983eb2832ddcc82811f2bd60672624c49518923ad627080e90b4a53cc1fb951c9893125439f931f06221ac413b868105e21a0c6248eb50b421364a00c73f07ee5b1c1569235033a0d64a304eb587ee3d4a624c6b1062209dc17884950e7e500415d828b16ee05cc09784fb1b56047cbe4836b2b2a57ac78f845508da11ec90e96590b66168420c8da30466312437c83f71de61d0c87688a90ec23ad2b35cb6b0ea13126624971507b20fdc779966aae2b30645e88b9928521512b35cb6b0ea222dc3b090ed1d6b1764b8a8eb527354c7e6d583f08ea72b9c3a94ffb97b204a45b24feda7c653aa766d32d2de13a7e98f83b6860f073c0d383068bb73b342ed4cf3839e3fec1838129034e3acc74f8cf3147d0c1e7da8de71cc23fb414a808b060d3fee2a086a30d7a3fb40d38e9f19e628e27f6c2512cb2379c7f6966b1cc13ba685d8ec19dd2069c7fd4e9f9d3e0d1c76057c9862209dc15794012f9164ae5b5943eb24f11cc236841883fb07f41b1591f86c654ac378920d0b5564761fb861a9fef08cc1784ee5a16a3fdc0d38ee4b0470f941f58b56a4af0fc42034aa582aa495c1cc811e941722dc3b088b10ebe543c6238a0a81e702dc079442f885e187403f9822945f644c1f28aa507a228bac8dd1ab234e174c84c591387ca0fb45624a3d879a0f3c51e422f892a13cc224844d010e368c13f822eb22319b4178590f97420f3458b58a18e1a1c3c5b353a78e7a2a2c53c8a5514a6630c28a870d0bbe1bf419393a6a1531874c504f8b9f1642a429d90b4a61b1cf4986590db29e53cac85c293209d641603f8083023e35627f9c3d903523fccbe258f5af8a13848d3585fac426412472d85f11ca3e2ac78d76d06c563be8ca908d0b9e466ac75d195211a174c8c758adb1d662b42e785d1239963ae85a90b90b9a42bac73c25d28713b367e881a71d9918f6126863c9c63174c71858e584f200bac56d1d10ba64752985d30b183216d4c5658dfb16e301ac69cba3177d4c5674b81bf1f194126578931517a138261f290489b97382415f82c31b9538267048dd0a99b2b34a668ba0b03b0d2c1498a3cafc3003c20d80bb229154fe2db85172a7d440e1279102aed33fe4bb49046ab1303b4ac45793837206fc7b94e6f9eca) (ReplayFast.packedGroup 6 0xc1c35896b300b204740f583090d3a477c13582e51dca08bc35198c3116a22c445b884d0ebe1d841de85a90bf6233444984ff0ba652045cd43bdae3e543c35a4309825e62b400b9621060e016408e8705080e061cb5986b1057616842d1873f05160abc13b820704020d6434080871b461bcc22a84450e3e1c64a008ef121f6374c4728751293907ae08e8407030e5acc3588dd307b262b42d085a302ee05842d98dab11ca5274184869d23be09ac172822f03d50c2608e8705080e1ac415d81870e7e0a2c1578277040e0c2410083590d02021c3e38da30de61154222871f0e3250041d9977e80b3101c18380172c42061c1ec812f315a16842d1817702e605842d998eb1b561cfc1de80590d3a4cb48ef98c305ca09fc45a96951b460854426861d089a2dac08f95870442123c35aca9914e6291498d4059880e1ac415d83d931d662b414582af2f920dac1ae80bf09d2518435a871f00b11ad613890fb1de2374c3ad997f0d6a11a43a996f88d6b43ec7788dd31c6a00c435a906120fe0dd47c4475ba1f63bc46e998ad0b66630c45b87910d7e11a40e48753a936051c3a8c3b327351afe6e998ad0b6638d401886b520ee1adc83846b5a93638ac35b939b08ba471a1dec407060e005c0c383d9025e62b42d085a302ee05cc0b085b31b561cfc1de869d23be09ac172827f03d65a542268da2877b1ac42d982af04ee5f241ae868109d2518434183bc8123024404786628b5338d414a85a8891f3814247862399d6174c6f745a9a93641c2247d49b1be109c6b4090ba802f101c1ec812f315a16842d1817702c216cc6d5819d002e52cc6ac869d00fe01f421a906d2122495c8ef969504d609fc6d1844d329e07acb7c82712d0107ae50a8540802f0674203812f315a168c6d5873f002e56f4c0d4017825e62b40ce84070b4636ac39f80172b7a0a9202cc72504c21de200bc19d016e0a2c09798ad080e168c6d5873f2d1e0c1c13b868125761a0c0af8017045e1c6427493da802f101c95d82bb07b20584c5685b331d6016427482e71de20ef40f580172e2a1be43a188a7109a123ca9c81e509fe643a247c15f04d243ecb7c80872d02526c22a86b50d6e123a0f5cef3315a16ccb3588b5109a07ac3149539179231ac78f85050a06440c9cd41eb8d46057c13490fb010e1154247850509fe07acb408c6b29822564b1f448f9de63cfcbab86bd01ba5ac48ed90d2877b30ec2f083992cd65c545fb8b4500b62f3a1ccc8b3116220943af950f17ea30549c68c4c80b33bcc15d98ad0b6663ac75884f305e210dc10c805907325be4b40949b0d6e094479f96b12e450e6661d85e125365c545a283cd179d0c1e98f840684e3079427f81eb8d6e3214b3241e5a39a46f42968f4e825f16a40978c11032e066429280b903ca055408f83990a1a021a0f2d6af0332304425e86e30db65eb46d5873509be432cb449256825f16a439f812f09c203a426e8fb72ac64e8c28684e30db61bc4371940d04fe24f439a960f0d2e079415982e7080d0796abf9502825f09c4200827102e616a4247812f033a0794b688fb72ac61bc4a8e8d9f08f6099408e82890d2e0ef431f84cf0cea1ac43d1823b03d50a2637186f126124d44b67890729fd0796097819d04e203c40b985a909be14340f2830705120ef6247873f0d2e3724340811f04fe53fa183c32f023a0d8c12e808685130fec247850d005a137c2d9819d2c420be40b9816109f636ac218811f2d9e133ca7f866d05ee08cc76683031876282c97088b124121d7c1de8db723e62be20f2cdab04e204bc2d08da3033a1cfc0f28d9f0e4a1c7c08e933e83cb09c46d585a9025e05dc26c85a11b4612349de84b5091e137c39f868104d614342d9819d2c420be40b084fb2eda51840f282891aba047476683030a820fac50a41e587f609ac2d9819d2c420be4a068319308a4944c7881e5060e176ebe28e931d820f745c343079d1e382449894e483cb16cc0f298f5210e3e0482e907b06ea65fa0f2cae70ea622d4459884d0fb20794a7286bf0d0e24c444997b883cb2b9c61d85412786224c5618ca7175104be138817702e616a46d5873f2b2a02ec0c384bd277a00b4c0f812f2ac65474c4f9688825f12f405d959505f213ec2d984df09b2537c13f81e103ca5a24a7f860b0c4604bc1fd8f571d9a3824181d39529c909c658e85a90ea2123c6d5873f0a1a143c13896d131de3edcab186db0de21b8c49e8735080e0f6418184cf2d2219b427c94ef2eb90c0e31496330f46530c31f836324ba487499681eb043216fc7038753116a21a44478a9907721a1c51942718b52143c2868b1d033a1d440b98161091e13ec6d585b30b42137c26c8307099e4ef433686830d2e24f4b1096590d821cfc20383d92eba077c0f38dff28c20d8c08f813507e23b3415d966b116248243af83bd1792539412885db119a11a43ad876b0efa1f1c1818dcf04e203122edcbc92cd622dc3b088b5109a282467985da877b1504505944d179a47cc583430789b2137c2d085b30b52143c2868b1d0ea2123c27d873f096a1a040ce8173154a09ac20d819d02e605846d5873f080e0ef41f8827f1b461234183942d119b0f642fd83f1142a4e5446680171baa2a5cbe18b878ae62eb254bca5524722a0437b8544919b1a8c46688930ae62e9a466c6a31792))) (q (ReplayFast.packedGroup 6 0x448487e82af09f2040408f820d06b2643422685271b2619a4184439b96ee5db435a819d224243f470b8101023e0ce41cd90a92c424f4c8ec80050bf51ad60c3959527a61ad23a8c5cb31591afe0ce81011fed1ad662e91d48c47005c2e544c7a616131ca1883cd298d17ee8b891d5238600dcb6b45a987c649ea263cba326160f34a1844538a1e143449e442ba5f646ba1d4c473099d0e66358942a86131c9438f86f283d73204c61412f96d61d3200bc12f002e065caf9849503d605541ce92fe83d7148c29286e30de212540cb9621033262b42d998eb1b56547431481eb27f602e405a802f06121ac486586830d2e0cecc8f811d03da4954b0f86272e9a0f641d483990b520f3cc428bc4875359ac45a88b3116220b43af950f26622dac2fc8b8b2562303219dd2ff120e561a184c3f12d0e101a0f5d51d0a46149437881972c420664c7598ad1b560c0c1f88407323603ac13281eb063a0a9cc8f4303892a1cfc358913904e2191431f942b08a652cc5014271a2721cfc34e80b3054a00bcc8f97272b0e4bfa00bc12f31d662b46d5873f02e6168400b83f7323609c49fd83f708020e7499687230e5228bc37986b1066e07a4c664271825e005c1fb991b324a62b42d0817702e663ac1fb84011b561cfc1ce87230e521bcc19b81e903ce07ac80991de83d7016462481eb299a13fc7f990ae83d7644c74783cd0d69005e09798ad0b4605dc0b998eb1b56005c9fd81eb07f6646c138869723925e2c263802d030e10acbc6981f02be4cb46ae8a2e84e307ac6d5812f002e0c0c18b8315315a1ac41fd991b27f616842d181610b6663ac39f833b265a0e648488187023a53d426892d72c3a5db4138969528c202fc1849991079e0ea454087e914b90ceec5685b331d63d549ca833b0e0a42440c3811d29ea134496b961d2eda09c439a94610e1221e4458985b07ca5ee219dd35b06760f9437c85fb07a231cc58045fb98e6298219dc7390bb60f945848bab17861c34c5285150ae607cc45989f9067643522edc3e514d10c1e6db83e514ce0f44583430387f6646c9fd98eb2d1a53fca3a85da83d7005c09798ad0b4205dc0b98dab080e07ac34b91c907e209fc8ef41eb880e0f64097801727f662b42d085b331d636ac39f83072f1a07ac18183990b520f3c5d68b59170e60f22d4ca5514ba177c54b439998a230645e88b990bbe1bf42a24303a72a630c458875f2a1e630c4589209116620b445a884d272a05841818705073216a438c87350de618a4321832f270a31ac10881870c4638122d4d8c311624824459882d116a1a8c9ac85a916ae4ac45d545a984de51341db8b8b17221b1c31589d486070e642d48b5706062eaa2d4c26f1d3d0e6652d8a7f06071c3c95841eb82c215046a4870f10ba22cc458882d0ebe07ac110d44f2a1d07ae9588c14802f04bcc5685b331d636ac00b83fb323608840f58311062e3f9c089855f265a14a41cc83028abf61441de439986225f8c17c8b6b29ca21e427f88b10ebe543c5cf83dd16c50c0e6db94090df2543c4528825292229f41e78ba883d70fecc8d98ad0b461cfc02c98eb315a16cc1fd991b06065a3495d81eb29990c0ec8986bf05f20c0c356984532750c0e34385a8844304bc00b83fb32360be4c5685a10b4605dc2d998eb1b561cfc2fd83110d3a477cb02827f2d2a157c6d184451aba4d44c288271265a2dac1cc8303044213fc86e971114890e666db8c3b28120e6497045fb825e005c1fd991b31d636acb4685fb1fce58842edc5db0d7f644c79e8e8f079e1ad69df8aae8bf736ac097801707f617ec6d583fb32365a340bb86b52c42176a35ad91b00b20674ad883610d6a617c041843503ca13fc58b8ba1159a01cc5fc46b58bb6646a2fdd91b00b25a34c5685a30e7e17ec35684f30c3a11346d182790d024aecaaa82ab09fe266c4f345fbb2360164b8f82f9315a16cc2d4d4e509fe55522afc6b12d2a11346d1827f04660bda247cf5506132f3c1ee854083d75f1427f89fe80b338246d34017825e62b42d181770b6663ac6d5873f080e005c18386b1285607ac02c8309033a5acc08e83bdaa7663c4102820b1b46021c213844508fd0c26bf186b107b205840c394b3303e0d841b29695089a48d418f976d086e0bc4314826b06120ef4247887f0abe0f3c5d0931b16a5157e9998bf8891f48243af83b72a1e2f421ded8c3292e22c4b608b5286135f8c1ec8309154248e452e8a8115361be42f085448613525c5e484ff14dd016639f98ad0b461ac4a1592bb0e0605ccc75932d00b206742949905023e020409a8309315a16cc1ec98c3116a21341de86292a6629cc51e8a5e877b62b42d983d9318622d442682bb077a13a4173827121f63bc46e986a30d7e29b423484ff30ce1d4c9cd80311be90ef635896950abe5bb4a8f82f083d71cfcc5685a3060e1ac4a15840707b205dc0b085b331d636ac2a081eb1a922174458875f077a0c247618a9c877b061ca59981f06ca5a54226976d086e30ec314949683d7101c18385410e7e62b42d186b128560f642d998eb1b564f0c996885d11660164184852903d630ea184d49d0b520a547188df683d72a74bbe8a7c80b31ac438194b3307e5a5403f852924ea114c91d802d05e219b4ab94017880e0f6409798ad0b4205dc0b085b331d636ac00b81872c42) (q (ReplayFast.packedGroup 6 0x171c42e8c44898730145d283cd16350c0e0018017060511ae101860f259221bcb9043bd81765b3cafd819c86070a2c95d8a0b235e42e41fd83f107ee451c15d917111ca093c3e44271af8a3a54bd2422f8df6263a001c0030b95071e5478a5307be2992001c003032e16cc0e39621033236ac00b95f30b3e0c0cba641c78006065cb1097ad033236ac39f95f30b3e09c4ba640039b5616cc00b81610b4605cc0bb86232576000c19c839d045e0ef4235819d0aea04740e3446b8d6205dc0b9818709862fbc3bc832f27790ef650592bb0d6908be95d80171b56188c001839d0b66058450581770b461ad436b819d023a0ef411786c0877b0e742d1873f062e0ef427096050abe1a721dec317062a3574358839d0b461cfc1de96950abe11c4235869d31e25b4c34043bd862e0c54358839d2a42367c1fd89e7277a5b4cb0b422f9b564aec00185b30b4605dc505839d0d6a1b5c0ce811d0b42101c11784e1018e0b941de869d23bd08be0b08dab2576000c50494090b661be43a1889f23ce2294412839d080e168c0bb8a0b0d6a1b5c0ce811d02261ac42d0873f045e13643a9832f04fe5d741b19461246908be3588a0b02c25acc1de822f146659ac5df47538b6613649de841b2f4235149e8966b180d1b5e358839d02c2061cca194b32e262fbcc0f9695063e0cbcbb69637089a282417886f9281209ac3a1889f23ce486cb3583b7177d1ad61f886d7080d000e505875b232a42347e9917d2de2051c1f884e109d2142c173913f231e462c898910b03a6119429d824300061e5a311c28b0b42168c6d5873f002e4aec3118705073a239435a819d023a1d4c15d83110d6209dcb8c8e17040e0d6437983090e3248d417890fb09d2031c7f783b3010e1154993939b20e51d4e50583f10fa61b5e84c968d2f891ad60c386d70d621d4a311cdab002e282c95d817702e616842d181610e7e16cc26383110d6209dc92786830d6a0674be482af022602fc27481ed06ba518449886230df264ac42e46b58b4605dc00b8dab2576131c358817304ee493c18882bb0516061c15687c7211a44c487082490d691f1e2d18177002e36ac95d84c70d6205cc13b924f055a02dc0c386830e7e282c2d081610b66233405f84e912621be442e87c7127a1fa4c9547c790ba1be41888a0b080e1f1c17386e50c4e64aa466c0170d620c448ab956b0f8d1fa6320871908924f2a3e3c3110576282c14588e5061243b43e386f910ba6284a1f47c7988a2ccc3f487c91909131e50583f121325f14ae9968d098d183e34c860e8677421c7e4819f20510c0eaf985251416148c37186f107e20fdc358951d227218a418180b9016a1a5c017833b023a647c0f692552c3e189c3e388cd13aa59ac5df98291709275645a88b1266248243af96d52a462eda466ca8f274e29923e3ca8d177a31146208b83186e59ac35186fd116a2754c0b430389560c0a138c5230a4a1bc41f883f70d6250ac138951c899b0c7420341c7880e0be42668a0b0d8228cc5db8ba5177e2ef45a78bbb0d1a1c3409481c7251e3efc6f180d725a5133682686971b3e13322bac3fb002e5d3c1ec85b302c215d4360c6c1177e2ef43e38bba8d8327e4be191ff151d15d600b974f0e7e0674b1083f10d620f642d98161073a04740bb81010aea1344a7a96b3077a58745198f19174a2efc5a78bbb017e23322bac5b302c2138426c850f0a1a1b04b2c8087047e28545198ba5177e25b45a78bbb0a2a1c3435181c713b615dc2ba9326946727e41e793a7151d2856323904c93f327e45464a0ba716603c5df4a09951a2ef44fcc26f177a31146208b830d46224a25ac4b530c1279e39f870531e254ac67c95408fa70fc426346238c46527c37d83510fa61d12498cc05188a31045c188cd8d4604a49149669039510be30e893109e610bc46693a29263565ca9e88cd805a01f4109485d977e0f3459a47e9980a071c5c147c78df233123bcc39d17de0e7cc31475b8ef21d6c1e8932e898702e439f84c3313e368cc9484251272620449e84068ef32ccc58283cf14851d6e54683cb17791d4e1ce836107e20a9c20346d7873a606a35fc43508660214afc46b59df61f22311cb33160a47fc59a45fb854e3ce21cdce0521be4f748974017802e0e6cb108196885740440da8f8c802f188c1cd801727a6411cc2c90b88737005c1cd86bf0c464aecc77849d0d6a061c2fd842b27a65edc85c45fb8bf600c4c5683f707f6385c36b829514ee02c48ea91710eea093c6528d0309ba472a35ad8ad0d6a06723a8d4ff023d0e7e5f7987f0dca0e7a36fc453080d1afe1cd8623315a650c0ce81010d7e05d429380e909ae032c1f793912aea1bc401799270a211afe311839b315a650c0ce8101002e629c35f46d7a28e450c2e790728d7f188c1cd98ad3286149c0ce45fb9c6e38d42e78df68a4f5884681439b802e0e6c3a844c78d7e101a1cdc017073602eca06819d098e188c1fd93d32d1a588421597c52629131e05d819d02021a6c96192c1224209f413c84cf005e172cc53841124b90e6e00b8b770736367c311840107f65db429384c7033a040408f962106c60a84154960f31c5131e1fd84012eda4fa429398ef030e0a8c1558bef2c1e131cc6845278dae1b7c39a439b802e172c293839b0d6a1afa293cb7708f653ccaf580e9033a) (ReplayFast.packedGroup 6 0x3d9c0d38e709b4f06a40d18f669b33115c2308da89903079435b8c8097375bec5cd4d898bd21cfc24a948c9a93158cbd14d45855e60b415a4d01aa3e4a1410b4b018622574a57cc6df2af12856228955285870b0c57c47d78fae2c041f487d7142a2b0a66fccdf1e163f241ba910499e73eec56342cb8d560b2a675c4591f61337e785837106de3e7a662d1011f4e3f0a657ccaf028a5c12657d08102823c4a652c6f10ad532468ce90e3230e381c9f342c3857e0b0a583d10522520b047644a97a31a2c1c54b413d9df604f25e5c02f1ac22f2a36ac56700a236222b4c6d50db615a2640cf5b23ae14b48e24c73996a14b46dc4c5dae8600bc5e4c1ff2c9d154e2a993408f8f1734838413d9e061f1c09e8eee96ab2d545e491cf08c646ea5aac46518b9236e46d951b18e52c065aa8a15172d2a967e786b71fad239679f88e50b9a2c04552455d89e232bc2ae4c73a0fe05040a28f1098bb117c23391c098231904b7a4bc988c211a48df4bc38d6e3b4a47dc5830b02021a320c64111f52f06bc48f7c8c273c248c491070c26464a5d3cdf3321641a25d1d0d11e3a0d1c79942c385863a925cdc5630ad52e1e47f80e127352c7613c8d60963311942bf4b078b9e17348444b019e820d2c86f4af9aaee3ab2552d889229d2a5e8c885d3211d29de90b92e094df0bec80549438a3616d44a14a6daa5a48c493882af0306101a530c7030c8a4eaa432c7030c8a575c23a87348faf31646488bcf18b22d145778055172d14fe11283e90d4e1784190870d14c2222c43287d70a7e0e1a533c71518fd298635583e90642508cc0948f18d5e23c251ec6af2edd0a7634582fb04da0a72224c6ad08921904bb742318462190cb7a4a1587c62852519c73d06461c04a554a1587be2aea313c6af0466189a504c20d327527e63db904a93cf0fa494749db8d5a5bd24eac8b311625ecc65849478e321c0ca9b49318e2a0c9c4464921849e5ac22d4d20b0b51241e97c88ab136923969b49152919b4f5c62247e9a2ba1fa47f0485d808624823f4c37522251b063609128885740140db8f7e872310ac1c8909a8fc310bc80381c31ebd1f4e680819f19bd1f26580816b16311f1e77d8f031e21157e019940318cd00c6018824f052a157a3d1c00f083657123cbcd990b551de68169179036a3f3a3b9c0330062376a3a9c25f041d0d5e1ab96468deb1bd476c8fdf036640ea37ad7931cfa06d473146e39e9e45a41a4918e8d6b1ad43718fdd03663b5a371c1b503723982311c6230a4e06d47324575a28241148c88e331ea215d48b546dfa85609dcac7455f81c2157c27f92ea8daf093caa446c1a2ee436cb3e8e1e8b4b036412785a48d6b39ec81c81bf1ee1188e0dc85268b4b0a543b989468aeb319ca3e89468abf038412791e889230a0c248442b872210aa293cedb207a06cc7f04525a08e3fe40da8e6c8a1f13bcb4f84f088ef11dca4244eb81b2034c6e844e5827a050c77b44c7898e068cc8b44c7a07a06b473f439187225d847ba81b11ed1130e07894f288b737d4844829520dd10be0db81bd1f010d5e1ab81a3033e3f6a1abd03703523dba081c357020655aa1c8c1a3033e3f82083c1a1033e395a075c0eb230649da045d6451c91005e03187892b16326c9028c788007005c0018bfb0b9636fa00bd2190007041c0018dab17f5000e0838003002e4b2c0cb81992c42574c4af4017820e000c00b919b217247540a383910116127426181872c4238dc7fc80d703a61e4c989965101623b9c14a91470352142c8d74391a3aa42e40a38339065a5044b3781872c4238dc7fc80d7073a074c1b191710f2a54b43f0911d06ea0e42045d1d52172051c26181872c4238dc7fc80d703a61e4c3ca93131072116c8e5808b07de06a48d7408ba17238dc06b96211ff2466c04594db0a4e0a54b469146811738dc3a0828b04f602a4058808b1dce5a3426e84eb2c0e1394157988f0d3210ba261d0b909860fbc8d794052f6d130e0ce95d32576340a235cdf92c8637621decedb1fc2069c84d43038e820fbc18893e1080e0abc89090fd28560d7a144cf9706c9041e0838197000658848074107820e0e74507828900060c0a083c1070512058400b875b077a634ca189441064609bc1da92f9115611ac8f98c4488d747cc99143bd802e041c3ad80032335041e1448003020e0e74507830386065f4a083c28917f6000c00b8107017650340ce9621098d041e8cd91d509860c0cbe98f59020e14b47fc91c30a7658bc8e543038202629c293428980065b441818289073a12542d286f12a3a2fbc1b187a3092a1694378836304c23edc0c3811d040a07841de869d09a211ecc6343bd892a1bd4c4f86ad07e2653c2664289802e0c0c00183bd0eb65b447db846b05121a5cc4f850f030e1494c91450f802e000c18183bd1f6e11ac3ad82890d2e627c0ce978b2c42143c9d196548a4b0904ae9965e85133edc24a85a52da2157cc9185250dc61bc424a811f030e020c0408155099e1344a8e828924961b7c48383f08abf158c218807f0a1a582a235c46b177e311454786f930622e12235c75b02c215d21dec75b23350c0e0018303073a05cc8568f528607005c0018161060612542d286db1f6e09e4235855f077a58242ba8be7240230e22bad08d0b8e06c46028ba51636016c5e9455f8986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56a44c5818719fa371c0448d1f1b6231e47e6962a81031bbc040826106c65cd2057c065031200c2032c031015a338c007841b0cce02bc03295a9192611ec037807d295233445db4065815a338c37783652b4a578c0578c950cf2179c33385e901f2324c0ac8e05047e096cc8682b11c36127420383d9029604ac2df8d4f18f632dc69c8e07008e076c03291e88257338c649825b047e056427d86290bce16cc27084d92b6e3324704939503d503e60578db5006102be0188161015a338c00786790dde179c2f685eb06ca5694af18925165a368c915842107fe2c945828b0d10de290c3ad8b332f8606c49374031815a338c3778031015e324c037826106c634940188196815f00c40568ce30bce17b422f95a9015e366c2388049033229ec68f8d711a6e018cac240af801e179c01895a9083660944c580ad192a33b46dc8d1f1b62074c00187950a7220e458c4031815a338c33c86ef0bce199c2f480af078e00c464981591c0a096c130990d056a11841b1875b0b5e499cad5814b0c5a1f4c65f8d1d19ca65c468c853b0f9100c633c86ef078e02bc0568ce3001e106c33b85e70cce17b40188d9b08e204accb1824b0996385c3c98ef506c60fec6be80f91a363394cb884a107562bfa3c9ce17001e0a2c3c98d1d1a363464aec840b0eea1ff42b996268f27579c0d183fb1af9012602491e11a8d04ae01886790dde0f1c0568ce30bce17b40958ef506c60fec3ad8d1119e2068c6bc412b815a02bc018819319c6564c64a95df0236352c8f0812b00be342414586790dde0f1c0e9879307f60c449898ac119f631ba095c0ad19c600c46cd84712b2602bc0c995df0236352c8f08d470516117c64a800f0256346c63180db2b8104ae0568ce30062366c2389593015e064caef811b1a9647846a3800f192a00dc0318fa28063117c33c86ef015e02b464a8ce30bce199c2f6812b32c6092c15a8e171dea0d8c07c8d1b1a1a65c4683997b1a16231401840f9abce067c93380f88497064c057412b815a33b422f80af192a338c007841b0cf21bbc2f386670bda457c0c982b51dea0d8c6678c6911ae2624491996f32fa0d1ccbc40f999aa174c66c40af815a338c0578e05032902be05780ad0dde0d9407c83fb134a35f409583fe81f302b467182f90dde0d94ad295e30c52325414589d707fe117c007803700c656d4af38d3301f204643c287810f42349c12595e49a4f63b43b349d78bce17a45968b2f16622ccc37e8cee815f117c0568ce30dde0d94ad295e319da333c1ff80af1246349a057c0ad015d269633c86ef078e1d6c695412b8346579a057c00f2b6a579c699852d1ade580ca7e881a815b02b40aa89a513ae06644eb80ad015e046c09594dd18a902be05680af2e7634969338bb7ab56000a4ebc0ad015e064cadd872f1836275c0a594dd0fa731542df84e10fa5275e05681932b7619e437785e7078e46d439784011a52382c27bc39d0eb5118600780371b0233c470a8c6d1a5a355c6a084610526011c91b40af815a56ec0aa800f0836179c2f485ed0bd613dc0809735067255ec4eb98252b52061c4c5802f011236c469b8c791b06353425080ae93af02b40c484f7976e02b4add800f0bce1cbc27b8e1732c646d460d95b927da34ca27bc0ad2b762edc3978c1b00c646d433c86ef078e117c1ce998708021d6c4eb8e1509ed306e8da800f0bce34925dbc0ad2b76003c33c86ef0bce1cbc69a95a925be0f1c67f8d371b8217d460d816b176d34d60c980ac9a6734d42e98d32815b36640564e0b801e179c6368d2d2c9a361a6ccc4011b321cbc0c5866f0cf21bbc33382b51ab60da4cc383f723f60bbc0a58d2b145e382a710c5ed0bd616c455d8da29b33065c6cc8195080212ec0768679073a563433382b1296602f4011939f18a9386e0318d0b01b2318a6ccc0ad1b32386c6dacdb5306a062c3d14e1b873a003c20d86770bce199c0c584cb1a56577c4c5922b0eb536662008d9899f7003cae695d919f5385eaf68c629b33117c33786790dde199c676872f073a661c1fb958d2b3a0f1c177814b05623664cb18a2f1af936664eb8d269ab7003c20d86670bda097ca1c4ced80c6346c0708d0a934b0e74b9a4985801e179c4c28421134933266cc800e98d3003c01b8767264e4c4c68d8ce52c82318a27bc00f006e074c993879319924c4c6348d5b09ee33b270acd11028e3602705c00f1b5f106c6564d2b801e36042968caa9a4f382c0078037264e0ffa684cd09048a3432667cccf32da09246954c959a4e490468e40498092010c64a445f801e117c2308dae9c175754aed4e09801e00dc3b487e5072e3554cb792ea9a4b341c6888c6327da3492702c4bb095537fe6498ce29a4f05240a38d0c999f65b46aa4cc3808e01146614cc98492090c6934abb80e201ac2884ab195622aea09cc1391a1a04ec65f41398272051466440598a8217a42f6823d00b2333a6fbd52d2ffe08d26fac253048a092c8604df3a9421f726f8c73f247d27fe4ff86b71e1937be31484ff2301379e87e82af22424a0410945ff897e17fa6edcddb036a06a48014ddb9efa068c7b24dd99ec63bac7bd4dd1a032067c7d54dcf9cde373c74381b31ef9373e0d0819f1ca9369e763908486770cec6d3979b1efd372683d837520b936fe75d90789b6f3b74b16909c9b53) (ReplayFast.packedGroup 6 0xbbca6e95b300b1020633786770dde1b9c2f385ed06ca085436f95b30111019639880488033489c0088049080a00440c8818f0ae219e437785e70cce17b415a873106ca0854af1801900c700440e685e70bd21d6c0a585bf0bae2144427875f23ce4b8461d8b37167e1bdcc134049802200c49138405001e106cc128667002219e41fe8d8f1b72360c6d88d5f0a5a32d40c6818118f20ad467f829509420eac52f40318dde005c008818f06ca06443d18ce32b4a578caef81850c5219dc37685e70b6216b42d9814b00620884453889f2662479c97085e70bd22cdc9568b108063003c2f38b1508422ce200cc6ef06ca577c3d1800f0836355c6558d2d18da65e4c0e8d66802f100c008c0650256012419c80310e5a005c02781d300a2276400780370082013400881390ece1e0400c804b18aa062407a404980ca04ac018872d002e013c0e9805113b2003c01b8041009a004409c87670f025cec00cc051009e013437785e70bd2491c1b395e3123624a4497878b19a635dc6c386571975005e018872d02560194007803708361bbc2f385ed00c6055c024801906c629ec12e994b19820a2cae181990f12347c6e08d711936005c6e3814504a64ca200cc667009200c4031815700ca003c20d808108f203c448794a9030e642400c80f88103018c01880af010201240cc40818092018c0c392672dc10126018806302ae1cb409580650ae2003c01b841b0dc21bb433c86ef0bd21b640c483c70326020419c8363141e0974ca58d4b1982478407395c30f4623ec8f585b12c420124bc180110b660fec188814b1a262b9c560812f116e1d842eb811b03a7074c12982471a7d074e6bb82451aa5046e9838dda8103018c018926700ca5bac01181930312055c040847901e203e66ae80cb18a90206032812b197a330cae580310e5a4cd409c80111836003c01b841b2b861db43f183fb2622052c6ed83eb0729018e07c8d1f0256019492386ef06ce578c04080f9032e19e4018890f10de489c396800f083645246688cbd266a330c6c1875b047e0fec0788063062a4e8c13840f98256019492380310e5a020448784bb01e211e4af186ef06ce003c913819507f603e42c196f71aba4e8c62493032b6e344c2318d9681f3019409580310e5a020448784bb248e306c37783672bc616bc07885e90bd662a49d694310b96012469c8063049a370a040c12b00ca491caf180310e5a003c20d86790cce17a42f695c3010260940cb8fe7033a3344145924d1a6e32bc6a6801119390206007841b0cee199c07c84cb0256019492380310cde19e42d7886f01021554a478677275a532c50640f98062019407c8d9d160252ca056c04b1b39020605a818b2f4d019637780ad00ca04ac040836506c6003c20d85e70bda5f84c84811b042201bc67e408180ca02b42f385ed01025f8410a408180621cb403280fe80c7018c00780370bd217acb9588fb0b9662a46b989d9260d01960568031001e106c33c86ef0cce17b404084bb056a04ac396806506ca0d8c0c49439078e01bc08d8d4b19fa101c06483f080cb00c439686790cce02b404084bb056a1bbc2f385ed042a306c6948e0b00ca062493383c70eb61f4c0a54065815a020425d8e1b025600c4396800f08361b6471685ed0cf2199c15a85e7042a578c2d78c1b00ca13ec2b8840707b2052c0e98213047e1754a328851164e4e3c5a1423f8b7e052a109c00f006e179cc208b2c810302b4007841b0dde0204109915f06c9084e04080ad0f4600c439982130176356a109c00f08361bbc8af8368810302b43d185e70bda020405d8214810304ac05682132bc60202109c00f0836457a040c00f083604ac36c80310e5a38b405685e90b5e101c1ec814b03a602045938b3d168664e45984081801e106cae18ced006e5774983808083a7179c2f48933124e29c4496412b8e6200c207fc6790cce0ac4007841b0bce360c6af8dc11a6e6514b9240f5801e00dc10940af8f123672056c0ad00621cc437780af01fe03d41b184790cf2179c33385ed2c1a57ac03e994881ff00c439687310dde0d9423c85e72c1a57ac03e88af042e04ac6c140af815a00c4398872d001e00dc20d8ced2b8602bc07f833903a65f34ace824b03321e2411f424b801e00dca59823fab6e084e68f93071ae1074e676828b1a3e357c6b895b31a760c340a2944281ff02bc01880ad01eb499cb7581012dc102be018872d015a1cc437785e70bda0d94057821504260954145914d001e106c36c86ef06ca38b4ae18ced006e065c66881391986357cad992ea815f00c433380af015b02b401885b12c1a38845c79222815b00c4396800f08361cc433c86670bda02b40c481930b620ad407a9439171e4eb207ac6ef0db21bb437097831b76179c1b18d2924ce5bac09c879f004603d462a8b8f2b5a003c01b93ad244603fc06582bb06161d72056c6ef00621cc41b286e10dda179c2f685eb0db216c4056821504264d348a680b3275a368cbd385512f0502b601885b10cce19e415880ad254216c407c9737032902b6c9b80ad01f104ae00785e71b8234dc9f68c7881f317b42f585b11b460652057c19d0cf20ac4056d4b31b3902262f387d71b1d02066b68d550d6e35da032c13f028a32a2018c00f0836179c0568ce3192a00c403281010f12020464980af304a)) (q (ReplayFast.packedGroup 6 0x52615c814891e30fbc478939098db05ac1f292d098d30f948f398c298c7428c76f81a71fd131560de81b71f9111866198461258d312635887549837093c12986ba97d3635c4c54bd79fc606cc76e4097812e14da5eac7f125d9020638085170e1e0c8404046c39faa067c84745578d86155c95e47c9865a3a42248c0b509211e564aa818128350cc61988364829311940a487688caf0d24b1d86568eef051cc1d46db855e43f489086de84cf099c67c448d8ba645ba1f9c5d10b9e459a058c0d7019e3a5a045c08b25860fecaba408ba586369405d869b17a609ec3a094b91e6e1f24a12831102ea1e543fc802f0852132c2678bd5031206141f9808b0db61232045c4291bba1a6c265849d05160e9c3038d9f0a3e137c26d813517f64aec778970d2caa11ac04595991d2e418c85590a3019e115c93183751f19022e06b808b01621ddcac84bd58de2123626d848c97a70cd40b8939c976f1a4c3a446178e26185a5adc3792af61cd25a6d23503be49a4bb746178d52089430b4b3d8b720c9c13988a30d8a16e40b598b524f6227c3f78743254a193c97446c38d864c9259bc11d21212c0e12b8a0694c7416c75181a71f391ee63dc8b0307a20f3453147b997662a1c1e58b2885331a549c987b905312cb69cf976c8adf58bc2b785810acd2c664528825114e205c99885170d261be4210947f255a322cb3f94790a5e0934233972c96231a4c37c8323079a32c49364355a5aa1c0c306957d2eda0d54b9f4b0f8d8604ca586c49d083658bc2518481160313e4b1184ee8bcf1c6c3b240818102179a57fc16b0a2e1714c34496f8b7e0f941e6896f0876227c458920694e32d6c5e98bd92d7222c43af8bd731662f52537c199032e574ca6e801e94bf080448d4a1b84de0c8c1e5948a92730cbc49c4a07aa5a4b9a4ffc8b328d927de13e98e493b32f3c03b8b4493af5c4c0ca49a584b25b9a4c5d3c7245d0e46349868d17d108fe9f292d482830e4411f8140931345dc548920f161d261669098d9005d25461938952885f0fb4217494b87ca2d3249cc20106c524de356968492671c0c31f8699254d24be1f792cb27c255d40b88175201a556a24bc0b30192125a496d47117e524a6bde8aea80ef05ac37c8323079a1d1403b889f0cc25f52493c6a514dd10ae0b0842a924725e4628491b8e36358437649198b8a6262489c6a3313117b638a85ec87e70fcc8fd48d78d622302007c00f1be123160078d008aa7003c2a940eb801e03aa45ec00f2b7d12d600784b4915f003cc4f4309801e0c22437c00f230520e6007956a8207003c0814819801e4102405c00f2b111ff600790cc8fc3003ca7b47d7801e24da152c00f05491f4e00792428f93003ca4147a3801e57fa3d0c00f24ed1e7e0078a068f2f003c7064795801e24e23c9c00f12251e36007894a895f003c257478b801e25423c4c00f192d1dee00798448ecb003c405475d801e62423a7c00f2d151cce007967a8de7003ca8346ef801e4b72376c00f14351b9e0079582812f003c04b46e1801e5812086c00f02191b66007960e86ab003c1aa46c3801e5422340c00f29cd19e600794548963003c2584677801e537a04ec00f013919be007925a8ccf003c9464559801e15622a4c00f0a911956007924e8ca7003c340463d801e1bca316c68730c9188e13993868bdb1784a228ca68bd749fcc6145e987ce5d8a2f3c9d52451157e36198268aab070c7be4551892a5d02263c1ad1f7d11c675e8ea706ea3962121c243049242fa230cc190b8630ca22fce3d0a5a39d2217c3eb156910ae2e292c487ff022cb8543699cce37344ff86b72fe63caa1b3c25127350c2e0e181b11f0d069621581a503563d9a0a0c39102821f84bb08f6884973bfc78a423f83621f82118c231047e06f40d881c51cd108fe11884c7202206e474b4231846208fc7b69006847f06940d78e728463131c84d4213892a05f419988c883a7058431141598f2e4b3a0a5d6791cb9042608488bc828306942174139864e61d2095c5bd27b1046e357823081ff4a2c9be887881f31cfcaa040f588b22462078c71513ed03be37f9296815f1bc4b6240ad8066573a044c0350c79020632a865280cb1bf440c40638d5a4ec202cc6950e9d012637e9344803316e49fe401781e211e46eb40118282157a007c00f0836199c00c807100d6012400b94a900920064008804d03064ddc67f81b319b5005e00b80ad0031012600b801900a2013c02680110dde179c2f4818f0e621cb41b2934d2bc624a4497891b0ef61e346694031879e1d9200bc011001e005c018818d18e500c600b800f0836006433b8667099e012200bc01900de00c400b8dfe8093327c028804d1ad6261200cc011080a01640248011003203bc23c8667001e106c031818d2951018e02c872d0092005c00c80110cf21bbc2f385ed06ca545c960821501fd0166333804900220064077800f083619bc33c86ef244e005c6718c9302b211ec12d826129520d8c0c695e307fa0bbc6248cac8093004420280170022063c2f686ef06ca179c0c895df042a578c91380490ae21cb469480631c15012600b80110032003c33786790dde338c649815904b609841b19227031e578c1fe82ef189236ba00cc011080a006433392270092004433786790bce019439683fd01fe02040c682b524aa) (q (ReplayFast.packedGroup 6 0xe9c036807100d60054293895f07ea0fe4162804f10ae05ac4d88e7f1172405c7ba901f204a0cac804400980420b1400f80090a7613ec4df92e1116e1d84623404180820144010870d058a007c4a491f712b9014600d89448083006c00f8021058a1c3c02089b123ee2682020c02107d61c3c00d801f0b960b14004853b09f6012c02681291cca01044df8a13253e50643b0937a8083006c00f80210b9601341f581291fc2013c7d48225008225ac1f78900808300841f5929d11624a8c459882d009a006c00f85cb00a204a47f88439009e3ea4112821f1fc2012c73282c5001201b4035806f00e2321c9c485710af221746f5804107de00544b284bb2ed1010600d801f0042172c00488f909760102162c01f0a76006c010804f009a268c4ef89bb0b82253c16289730b9604a41f58fa91fc208941f78902858b253c00d89a30042007c4dd85c10a76277c4f583df064e4a74bbe88b2803f007c4a780210036007c4d185c70a76277c162817912e60f9494e88b124120584205804f00960ae409c890304d61ac46a142c58042006c00f89a30b8e14ec4ef89eb0a2a1be4162894f284e0c84193892512e60ff4bd542c5803e012c026861b07b2253c29d801f13be006c4d189eb0042171c94e88b32efa0c7c45a87c1064e25cc9f097cb12062364bb189e2803f007c004853b004213ec16294ed07710b1601085bb0e1a002427d86a70ae624ea120c6853179007e010801b136214ec4d4870b00a2012c24a801f243a26ac47e85bf0d0e1be41f6943e803f008400d89b1001214ec4d484fb0b66137c97088b1116e48243af8761003e1be49d785d9285e29c40e697ad119d007e010801b1362013c025816102f225a41f29253119e251442f88fd0622613a00ec5b7276a175200dc01b132a00744f58051009a006c2b385710042002427d89cb0b6e14ec53b8a12803b006c4ca802104820074010801f28da253a00fc01d312e26ea00ec051009a006c2b385710042002427d806b009e012c03885bf0a22122c95484f9243a1a7c00e870b1275007601085bf001213ec1dc890907da519200dc01d003601c4004806b0a225fa402792a9004207342d984fb00960ff420282ed127e2b9c41189bb13d6244c4f1401d809e002400d92a9004216cc27d801d058a22c445b875f0ec20ff41e184571381007600d818502c2013c004806b00e24aa428897e9004216cc02583fd080a312416288b111ee4a8c48b89108037002426f84d512c6007c00d97e9003a05fc333804f255205842d9802109f60144026871b058a22c445b92a30ebe1d8422b856b0a2616343f389ca88af16cc2b886e70baa24944f5803913c5102e4f589df11b221ec94e401f8096013430d83d9197e16cc29c80210012242c4b1849d003e12cc25d8e7507f60fdc630840b08ae535c6e781950df2201c406824f2e761ffc3f2833908460e3c346883292c72aec004490b8b920084004853b14261a9c4f5804b009a186c1ec85b309f6013c4e592d102d6208c4be81a1033e4b2c4858e509277485c3a648eb8b7616dc4d0453b8d5a14ea45fce8303663ffa29dc051009e50b2120c5c50b7e26ea020c051009a171c7fc91cb0a764752010c009157601044e98cd313e628ac2dc8020808301044f9800900d601c44ca89b9326e15cc28885af0b7a4752020c00919a616cc4f9806b00e21444515802194461a8400484fb0d0e258c0108a05127662f2010c6870e6e127435085e1117e002427d8051009e0104010804b196a090425998b31c02229c4548091109a1d8435e86b90baa23ac31786310afa52fa4b1ca230d0e002427d86290d7224ee468887e87b70f6c59e49358d1e31ca485c911142608944ae48d3abde532450f47e78ebe1be49c7942f11a50026b3c89350fce242c34385b30012274cbeb816b130624ec4b140098012012c02685af0b32267c73c83fd1da924ee34387370b6601ac028804f0096274c66c8ccf1e3223bc50c98b30df2145cbeb88a52912058456c893a921724d4b3c87e70b66013c4ba8cd5199e242c16249758b6625d4485893f318525d600485b10d0e16cc0358051009605e49728a030b9223bc6c483c516d60f64a2447e780a2012c51189e300da01340388009070a1f9c4ba8857138612542e496950b0a33441f886b48fcf007400d87e6922f245c90889009383014402686e51949265e47783c4856f597413d83fb056e062c8fa493593d62874b3c85b3009601345158935132e13fca7689b119b227042b8800928ca16641ec8ed499b316c40044935acf2014402594bb0916284c2798675126a33562d78008926b28ac2d992e111624a8c38585e10e72272ca19851702c205ac4be8ad912ba627449a4cd380a2013c50c86ad285933462b989aa999f4aa42e54cc989fe39e2661c6fb323132fe028804b009a345265ed3790e9132ee3899370996f147439f871b25a932d634b9436995f0664c21819c995b3a340d781ab1cb532ae3969470995303b405e4b01a4ea2c023e3c5d10f8d326e2458c9a915722acb334ca78e0a380c31e4c9f8d3609e43294c9d88a24f4264dc69b0ca52c7634d865304fa2c72483c26f079e241c1d749438e2a250a64bc70124f932560338308992753740cd4c7b8b7262d263cca39079e2bea639c51709064ee2637c2770ddd0ae6193870f28d1) (ReplayFast.packedGroup 6 0x540418f86e50ede497c310816d043718ac3898b9682db4ebc62b408f8286023c5e889f50286287428b808f17a207c496384210dfe14d4297821b102a205c41f88a702da51fa10dc4210d1e120c25185cd177d07c621086ff108e21149529331104a22a4a3f853502db0d345db414380d228740a185f117f2145c31486ff0bbe1cec5b29907064255640b6876e8287145c0348629143a1bfc2ef873b0286209c41088252662229410d85fd17f21d141a081f10edd086e3468bf88287145c31486ff0bbe1cec29a8bf90d1a050c2fe885b107e22943a280ef03e32d94aac816d8e2624b45ec414397f21a3428b86ff0a6a18a42ef8587069a0d143a288a519621c245fb862b17e61ab430f962f0b624612047c069143a1bfc10d85f302da227c047951917f1023e0b6889f1042204c034821b0bea28740f885f3006a0c8c032828b0dfe120c116851728f2322c0a1852f0946036c1a6846914521d9c98995cd0152023cb56421b82da287442d947f043508b61e68bb684372fe40eec3cd259905b650e816d25325e720b6cbf90d1a01da08ac253268d01960348a1d0dfe177c39d81150a2e01944ce899914ea2e8434881f306460f2c137828d051e4d8cc6d829f04a205bc10d80ab022e1dd41a888910f561f443e6816d2662486c3b785fd2a6210743ac81dd06fa0afc116428f8f6e229c8f98bf882df09bc1e5832303e61a4428b86ff0ed61dd40b7828f053e1ed43d987cf261a486c1a79531058b0dcc9a3422d8c2208b2147c21b015505be13783cb064607cc34886ff1122230c0b780aa851b145c23484631375086e1e5808d090e2862032c0651439045650e811500cb086c0f9868f123a0194622421b954232cc5474115943a17bc53a81f317f20f442c385b121c20854a808161137249ba034c0690a121a1450e86ff022a227c3a18bf8822b01a450e850904362e8408a84812532145c37f85ef0bbe1cec5b283212ab21dbc5ec871317e6112495484350a3e0a3414797bd004a5404aba8161286616cc162428f97a608cc0178175092d0a362f7828d0d3a1e22146c5ef14ea4cec1e88bf8822b04545ec821b17422fe494c85170dfe177c39d8c092dc629d40b0939d063e1dbc5b2871317e6540496597bc84371a1403b8bf8822b4a644398be680d325e42e18a1d0a121cec28b8c8912f2204437f8483087a036c27f8465255a216c94c96fd10c620a464581430842045404692650bbe15fc41e8835106e207c4029313015206f40db806904361dbc1908325051a110c20789610ead0a36956885b0d0a0a3210dd2ad0afe20f442d86850d9a218410d8717051b1a84b39828d2ea1086e1c589f12cc101a640287d50d0a0a3c0778343069259cc38b84430702103c0238757043601a2284cbf70a2e287437f8483191225e49568811087a218c23285cd1052050c284883b0b8615fa284c0db103a14220a1c5170842322c0a1852e943b2c5c59a8cb3168d286628b826f06460ed43f792a50b21285e59a84ff162d284e2108483258e25e442386b72f0902062e2808093cf0bec4f34a058b8a16fc60e49f7850e05d41e249f3a596611c1e249ebafee0f94b3849e38a3a5f7c00449dfa6fe15cc45487610b7a17524e9cac7158a1be4561898f155d272ec5f98b28b5316a44c249c38d624c624e0c2791f0526fe35693b28af3009c01180b30af126ee37e93810a5d019e033835f04c24eb4bb649b98b7230e46418be693630abca7081830b5519be337810d032926ae42688170d12129c35e80a705f251624d4d26b253d268e1f28a928ad315a426c89fa80a3014483f907d0b9a420a4d0c66f023d24ce38c89328ffb03a43fe499f87ca01624cac3cf04de0a62105c64704165a623cac40307fa1e524c9ce1920ea03646fc409d8cea19b4074809c8f4705443d149858d56633a4c1c2f930cd25f6b9986bc875f0c9c1d749758bbe1a34c5d49738cde5e1a004c009194d25ae0048b1c91e30024478408b8012022a4b4c00913ed259600489849237002448d49638012297a497c009125d0a260048288802f002400b495d801243124a7c009182125260048c5c8c83002432048fb801223ea4a2c009179505660048158927f0024c1044538012114a001c009000524f6004991e861f0024187493b8012607a07cc00901f124960048a16922f0024c0240af801202ba3e9c0090fa5244e00492d881870024061491180123302485c0092419242600491e4920700244c949018012477247ec009237123e6004913891d7002486548d98012446a467c009215922e6004904c913700247db487b80123cda42ec0091d511f9e0048e028f8f00246d546a780123692333c0091b4517060048d9e8af300246c945678012362a29dc00925ad13560048d7e891b00246bd44578012358221cc0091ab9102e0048d3c87f3002469743f380123482195c0091a090b1600491f0843f002444d402f801200ba043c009010d01c6004893c80df5b7489e406d80da55346e4406d97823e02035d6dd228101461f9848d22d5013e02791ad0ba646a2027c5cf23490136004848b248a327c9d989f6809741d43e3906e80830e74203402187f6186a00fc1bf1ee9006e0d58e8a802b3d840d38e6a8013006c010801f058a23ac00f801b002a00244d040158096013400d801f0042172c02083e500de)))) (q (q (ReplayFast.packedGroup 6 0x38ec0d583fe8ef71dc40ce94dd2e6a01ec9d18d028ee305e42d84759878a506ca8f474f85220d343c3404f809e425cc96909a8b6b2b742da8ad48e97501c1e9400f82e605e4c51800e8e8b424c81a8fd88e770b9caf847178c564a3a36fc26f079e16e40b5874b134e0ed495286c71152323a354c74b113e4a644d3453d8a7a32ea167c32704e60b3a0d9c6a9044a06cc9a442cf8d5208949a4931703671f6c43581b3059d1b3629184188d83644c824437781760dda347c73d126118ee39f89e28c4f1cf49ab462187ca2bfa2b7c71b0add12d624584b488c313b423040978e9e025a308c6e912d517ce01689be8be309545a6409d8cfa02721c8c68707211796655954e8bc70abc64845c3855e1b0207cc70501f115fe069975481e31cec078455f9172252229fc7390a7d149e28b89d48a131dec36f44978e7654fa230c0e70fc1110e1f988c8887b1c9c3cb4381b0aa06521bec37d070110765a783cf14a50df61be83d1079a292a207ca5307a22bda1c5caf507a229421c0ca5b16ae0f2c57d437d98f22bca1bbc69b06560ea49ef434f829a0d3a1b9caad15e20f4451b436b87d60f745854325998a0c921a9d17d1fa606fc767434f87860cd45b0434597462a42198d4dd06622d821a1c3431faa40cc0da917e8687315481481c31ecd013634d804c868302ec157891f2f3211cc205433f89c61ff2192d111198a3f7c1ba915a858b37a46f681b51c4d0afe086817e853f5a6ca6494fa851f0a8c15586d8802700cc2f285e300250a3625994ea84374c4c436421588f254120f8d5f30b9506ee16c968c836f53740c6861a82df149c0b6c16d037606dc72c416d9ce607047b4414382860fac1f38ae282872adc1f68b8482235474376408f914e22d42af8878811b10843448a13227501a6088802e80cb0234034806501162f3c0b68bd0811b086c0a1816f011a657c62c408d8436023c1e88069028605bc14f91f3114e1edc99888a518ca107c60482510c5223740f985170bde50a4032849d0e760854870828d030a063c0c890151e3637ec0f88117011a0364055877510121dac31d88f312290a368f988a518ca107c604825107a207cc2f794290bbe0a3210ac3d10a2e17bca14873b042a54040f8828f02c230fc2dc926e853f33cc5e7428f86d6276a146c7410f9e413c06e828d219e05141478351064225849ae428f8f9e0a34867833f0a5a223486f87270aae3e4c022837724590a361c4873111be0d4a0b7c08f0436050c28b873b02de0f4460491f30c52229c45287b726c609b4577862b15d62afc533947115a905be047821b0d22050c2f7942918b22bc43528c4502de315cb7493a526e505be2ef8c590e7605bc4408b99064237843149471183216d42b980f082df145c39d816f1731086e547806914d62a7c0a1808f0bde50a45508a5d0d1a145c39d98b30b722294beb8a672912058454097bb153505b60a1806900ca022c56386a5017617bca14979700d20194045862b16a618a49f788a5011e145c39d821a8287023c0348065028605b210dd47116b2299c5d6416d97a22f3c28b873b281a29ac8f98c09114a18a43158b530e321abc30f8b5914ce11445d641438e82023c28b85ef285201942ef873b0de605b462c8aa117320c840a18c5726e64c8488b41438e821bcc55085170e7605bc4228143188905be41f8a6728de5e4460c416d8e7617bca148517011e0194034816f23e62294453933103e23024314816d187e2e14a388a67180d05b6047806500d205b40b741f1a6e652245cb416d82da47ca0b7c7410de6145c2f794290e762a7c52e98b3114a227c5338c7f291205bc5408709153611443139299286648e40b089f282df16e4547408f966a01a4585808f168a2d1cc59816d913e4a640a1c5b927ea50ca047caad00d22c2c5a280650116292417d8b35168e16e435286850a2e17bca1498b32526229c44f86290c565f5c3e0929916822804a3889cb164501a6034808f168a1a141d385ef28524cb45a38745113e4a6490d89a71669023e03485170bde50a42ef873b0646023c54f994714421a441e5826f18b21d146048c65193200c40ee88a7114a107c129876f0f6e1f3c1b998db268e0d42047c32300d20e9c28b85ef2852019424e85df0e764cb40b68c45151e27c40a1808f0edd05b63428a1b00ee2a820a1c26f03e61a14191885b0f661f34966892b28de636c1a88a290c6618d408b816e80d30e9c0328143281a01a20a1cc590d1a2762034c16b0a2e01a45a38af10646517c3f792a5267a3112034c68502d662ac034408f8d0a1d1445287cf114e1edc19181f304de302464c803131b60d443198635058901a659a8c43188a1a1403b40658436287428b814300d218a439d8587051a01945cc94711832299c422846080cb01940478143143a145c0f896fd02c24e748fa86ff084201a40b6852f0ae218a4116428d943a1bfc0a18517084201a4032808f02da14bc2b8862918ae07c4b7e8161273a47d4116c3f72ed9086e28b8143143a1bfc210806900ca023c0b685350d1e177c39d862b043603bc116933128fe0d1462c8cb1114a63fa116c6ff0bbe229c3b88bb706422e6210dc21b00d105b613d84210d1e120c28b86290dfe177c39d88271042209499888172dfe4a64452947f28f21994b7e81ed014e0584157939d23ea) (q (ReplayFast.packedGroup 6 0x418c05880cd1a46024c17180ca802f017c13280b104be3a5c0699075002e018482b81db217a0334075909b058e053c236847327c642ac851828b053d03ae12f8e9701a60fec83a405f84be3a5c069907500be0b1c1fd909a80c30a9c12e8a0c80bf005c12f8e9701a641d405880cd00be0a9cc8a405f802e097c74b80d320ea02c413290bd20ae287c3d4879d00be428c2fa969b2bde0a2ca94830480bf415c50f87b1101e1ea43ce801704be3a5c06990750162033425b847300be0aaca9496a90bde0a8202fc0cd016211cc25b905704be3a5c069907504ca0184691805f09b642acc98842d087d017e3d080eb0516586c2f781f6802f1ac400b828f0576097c74b80d320ea02c402f846d08e6428c0aa82a729a213e202fc25f1d2e034c83a8d230162005c14782bb04ca017c851815504ba5b4c340415584ca42f482b830518e9017e12f8e9701a641d469180b1002e0a3c15d80cd096e622c2f7805f0f42181482b830503f1017e15d82a702aa0c3a00bc28f0576097c74b80d320ea02c40668263002e428c25b8473127e021c146988b1fce17bc1538154802f106c12f8e9701a641d400b90b7051e0aec13290bd00be033415482290f62203cb0990ab08da24fc2968f148553097c74b80d320ea0864058826503b2076c82b82a7283e639a147c2653262136c132993108da02c4691828f05061a02150d057060a234a147c25f1d2e034c83a82653262134c0588d2310de11b485e80cd1952595c40584bd214609fc1699279213629ec82b85f50856053e1b7814f2106098c043425f84be099426e993084bf02c4ae9825f2106138c05880931a460a3c83a82d505ba202c84d828b054e0dbc82b830519190a3e15d825f09c602c4049805f1a460a3c405828b0db20ab482b830503b653540fa428f8576097c841805d00be0b94150909a84bf348c06680b1051e41d42718219055212f425b86772ba6099413b82c104be5b4a160d0a304ca42f482b860b058217d41808a548553348c06680b1051e138c0498219017a0aa413b83f705dd0aa6ae980b0851f024c13182a3051e5c4a151c4bd095a02ec370831c85430dbc6f9839484571c6431240b18456264c6fc80b101b642c4151906305160174691908f05d2415c15082a90db10ba60ed840107f6420c84d834706de0e4a151c9931bf202c406d90b104ca0b6426e84e32ede48c2115cdf9016208ac06d84d7216108ae6fc80db216202c44c98265019a0a8c18e94ff05661374131825d20c6420c82b993103b608ac1b7837521363e34ae485068457017402f87ad04550a8e6fc80db216202c44c98265217a018402f80cd1a460b64370906309ba42acc9882a32a7a428c34e96130bde20344008638854737e406d90b1097242e2132cd2301aa11ec151830d1bf2264c058968904ca130c16c82df05aa137426b97812a050b8e04982e905c6202a175c09305d60b944054305a0ae420c1a3908e829f0dec1b78f8d029e420a0aad05703f2055484742a381aa348c18280b11d2e37e4069907505460aac153847b2bd6565492287cc860b0c144c9830d81aa033485c84bb29e50c1606a8d23061a1a6c36c830501a90c3626180d4860b09dc04e40d5860a0354188987c81ab035485880db1bf252cc06a987d060a0b7c85880db1bf2348c16a84b121710c1685880db1bf2574c06a4155869a0d1c78a815521050b0683181db01a63a5c17c899330fa42f416090a3061a0c1415d95d2861b0be44c9987d01a63a5c0499657051612dc03087a90f621e7440781f70bde565c30e8409215664c421f4305a9f6137485542c1a0c60b0441a90bd00be5a6c3ce87c506090b0685e85f508c6418c12482f905823a5c41a969b0f4a1e743fd8637326213743e2987d106a092418648358522423a06ad86f2162035474b450baa8e3fd479581a70a163b8a035c06b20e9207e1f583e51691205652a80651511204e8f389a2902300dc983480981b20a544904805a07e40dc35b901a83fb0cbc0fe47fd9d8a39241a58ea0812f1ac404b442b97162df45c687fd16a210ac5ba8179171e2012215c5b70ffa2d44c4b946315724b2c21585408ffb20245af86f90ff9202642b8b752fd220165b4895b0a811ff69bf889f23ce16fc1f298c317111fbe27d89c70ba2173478847d1826e1f423f0cefd034e391a3edc11d010d0e861d0811d12a916d62da85bb295d1f560ab80028fa3011401992328f9b23b49a847b598620194627416d82da070c0e281bd1c9908fe11f84348f671994c88477baaea379a3aac2ed2ba20bba36dc277056a19a436d4235846a49a43aa4509b27e435c1a6915087eb3fe488e837522e10d7e181827b03060ff41e2430386b60c0c13d969d0b610c0e0808303195e09ecb4e83032a2e448487e82af0e8204041fe850923ea55a427a435b82f223f2181c27b2a960abc181835f07ea09ecaa582af06060d7c1e3969d02f20d6c98e430384f65a743da87b307fa0404181877a8f670abcaba93eb0f664fa23dac2af04f65404b6483c70f67379c130976c87eb0fd48fd47ab8e3248d23cbc2610e821bb464a42018312000a080d12121fa0abcb6482012cde50443cb8101031205d448d80028203040439086ed02ea00bc48d8417244645ca3cbd66f03025b223c4c24f048a43e23c3c14d29ba06721ffd70b2c8a) (ReplayFast.packedGroup 6 0x64ba256c9f90fd910ee4fe937e8597112c65042a1887622c41e694a725de481a14ec5170b72228a14ccbd5112901ae122806a843741447ca81a71d3907be39c826d0d4a0bec34591f30df65af445393cd05321edc3e0884d0d921c2c0f7829d0596378435e82a12ca2086cc4a449b8d46267a24cc5bf104511fe0f6928688f7108494384a503da5e7a236d3a1311a4e7a17ad3eb05ea1dea22fc6f1066a38bc017443f8b724d9a216c63d2afa4f2430643f98c564c6c9488c5e858b2d245d082c517390ece37b898e858b2e7c37c898e8457008c39a421596f60c9cc018c3283cf30cc59583cd07a22ed40458a88838316e4621413baef204ea082c1d7020901be0378c18827744dc81e915d0b4a38a2082c18d031e4acc0e0872d0e42100cb10818d0302063c20283fd2c1a0854378810507865baca82833906c6115423785f1045604ec1fc81e70dea13b4162901311f10b1687d8be9058a44441d98fdf226a456c06c806a87f35dec09dcbfb0b9604ea10ac1f10b4e2fec09dd17123b247448cd90471c6e451c35b85a48113469c8d08fdf226a456c87291b101c2011409d86b70111070610a84d08037070400d43c9a56608021b4c157122104f6560813c837f0c9c21541b99daa394c35b836903723a040da9758837306fc0dc8f7686d3394c76a86b717ae2012171ccad18c506960d286c32065008e1ce8022846b10144d841e78b3e242a06dcfd51c4646747a291332322036c12887d083c71cdca10415981b24caa09ed1ab234214b47a440f387f20a140ac83c90932126c071c335005d008e1fb802308061cc439f83a50e521d7416980030b321cbc39180f32596186cae980e281e70e9407984090e7e0e943ae82d30006166424a83a30b5e065430d84e109d2574ca5194b308fe0e6421940f38e7e268206aca951749008e1d2840307ee1cfc39187290e621d74a5880030046166c0a0402388061cc4391873f074a1ca43ae83a308020fdc397883901e6078c22a807f2962000c39f89130b5e5f7c4b980cb027a079c145802301aa2fa402740d59d620ffc733836901aa00cc12889e125d5008e39f849508da008cb128f4283cf032c9e480bd046a079ca9e860d085a4cb451785bf077908d6505875b31f108c605e866e83c7244c2048449305e5ea433381e92dcd03ce39f88390e461ca41d1840107ee01c407980c703c5079e54b804f05c64cb20f1c73f05da079c11a849500460cda079c0710e7e20e420187310e460e94394875d2962000c1d184010e5e08c40f193c92a5a58c4b0c843f01e61254a7484b321fa543221fd5d301d243f489084ee84631cfc41c84030e621c8c1d287290eba10041fb872f2962000c39f89130b5e10244b996a30c1a08c421f8195055e1674a5b84f70d3a4cb43298a2f0b7e013c27183bc887f062c0a04231885a062cae98230885b2fa42e144098e7e148c99f43958df2557a12cc251048e3e6a118c45f2116041c817410bb1d6166454b40e391fa159c39f8103032900a66738231028253740ca81972ba6024c0718395017a09dc1888755080e0964aab939f0052042c2f28238872b12ec2628819080e1e349cf4393830e257a0a9c1530fa90a362b9812905190deec5988a5105a04aa1b7c5091e450d46129824714c50c3e5298a5b14ba0c3c527835114a20dbc52583e506f616bc52686930df24abcc048a5686f70d44528830f23c6293a1b7c30f149e0d44528851d06de22c43af837b27f229321bdc30f149e0d44528851d14b64dfc37d871b0dda28e21b7c35114a22974a3192e514590d4652e8a5b06a2227cc598a5886a3296c42b8a4b0b6e4a648f3921128c605849658a2c861f296452e895b14b50c361828c450b7a3062182c5bf0b8e3012149c293060a383c1488dfc860b0a5c14a90c68527436c89482931c3d0bbe412853085d3063c0c085aa85c70fac1be42dd82ea4e72037c129173101ae022813b2c01012e025806b0b9e01ba16dc06516750b5ea37842a85a71724bbb42d1966a171c58d42c790720d92161c5150dfa1a3a160c4950d6223e2156c7190be500ee01d97f0855705ac2dc8c7b113e609c36286c728ba1632154c70b0e2d0a8613687b7093e0a7214fc16111b100ee0f986910dfe09bc1e583230fda1fac99887b70f9e480c9b198db00760d44231824f268d0a3e31592ad2a4e090212fc323079609bc12f9530819b03347be8e87037e41ea119d8492a8608cc22740238052008c086821e851b335c2a242658e024ea212fc1b50769097628f802e84af0fbc47a4229a44a514a104c69b017606640cd81d5080a075c1a097452242133c2398087040e0824afe41f98f0e324a0fbc02f08ae5ad20e9cfbf20f606ac8ae416fae0641ca0aac7470e921b143638651118e0ed20a7c2c3160d007e0e9816f003e39fa075cddb20425c1c83d40d5a0d603540e281b11d09035675b81ad20e90336b7981a7098d02c601981372735005e00b80d480bf283c45c40178162033402f8017016603ac83a80d301963a5a075c05f016202ec85c890f0326565487590b6802f02c400b818b2171005e808908f0162017c13b801720c6017469180eb20ea034c74b82e70db2426c15690570e9e3c540c990b881d70c4402fc05f1d2e034c83a801720c602c412b8a0d05ae348c16d82d110160254118405f802e))) (q (ReplayFast.packedGroup 6 0x60c442b80f104262824c038c2910ba0ee45648629059d084e15c9409150a544453e40f185721a3460583912a22308a042c5410572087437c83750426021414b8c3105ba2d143da832107c6305c2b9812b01e220ac32d987687c72d1428b82b927fa2fdc0458a9f23e622940f18c9d18750b7610e8085052e30c415c86f9073a5044b3787c9022654b416e8a9f0d2a0ed460b992111b10ed6095943529210b76a6e832d273a0b740c489630b960fd214bc2b9043a1be438783eb106647dc34a86930d1a2a145ee852d1845084e14b837482fb0cd438d851d0b9232840be8dbd04250dd615c821d0df22f3c24785bf2d721c3c45991f7287e20b45d8869302560b14bf48ba885430f94150407782d601dc1e683230ca2193c1da87f12dc50876621837517760ae437c84a1166211fc56f83e309ea3a4418f86f117021c3c10e966312a62f8c0b093f7183913d615c837517764e6454586ab04e60f8c39b81ed041a30d42ef868d27de4a1cb3688a7113e2f8c20d86632532479c90d96cf130a5f6c60e86cb0b1111fe2508b31073a0dd45dd82b90df22e0463b83df0e1e0c9c54589530da60c44a069807183a144cb638be308fe30d2250c2b906ea2eec54a8b8086eb0ae42508be3275e227c8f383a718860dd460e8c0328da2e02250c6a7183a0dd66218b8131720ae61ba8bcd18820ae46178c6d18b10dd65ca84a109ea0a7c62c8c41057230bc1ba92d089eb316462082b9185e0dd42c58b4286eb0fac5ca42b998820ae42df8c58857312842e48c59094214742f28c530ada2f341f2929d116e1e444589209116a21a440b82b915da1ac45c78161092a1cfc2a0944d02722a7432886610de60e645fa92a1189a15d427a8551017e031c21b84470c3a072c30c837500e2169a2bacbf509f61084251456daf82128215cc4a1171e058415c817917990ae662c82b9172912862508b948a7f1d5436d42298e7a146c1144525858622ca250cc59182a171c4ff882d0a8230540958c4088fb07449834385938e1fbc7a685cf1e1d017e02f909086974bf4ad18a70868f25541f843439d7e3f040d3907c867f14fc5a942f385e65952183c9591b7e39041a58f91034e3a6a179d70d06920ffa14bc7c702f20e1447e40a982ae47aa000c79d26260d1c14b8001015107a63158c36838325a4b4e40e989720cfa027c04f1b2a1d045f4404f8382505c07384070052026cae9830301d255d44ab81e9061e07c47f087310e46013c36a94da83e30fac1f38a3683d3381c1ce8752838300a4b46858d080d056e7ea917f0352423a09dc7150c99045e8d184a123510416b5d8ae281b329ac5858bc52d7e274a056c4af2e2502265de8c4507be2e0a042ca05038230c2002c15b000a161201ec0d92d0500161fe81d7020a1014201808508fa11e423a846f000a060c0c28cf70e421c9c01e95c70b9603e42d085a3021a05e436684490c7a199ca71835d03d25b9c5f48088807b00f471b91af228e45c47fc8f592b36466a01ecbfb092a143a002c40508f211bc1fe8105080600140c8803d257a0bcc23e956708ea11e4ae880ad022e172c0f884e705821bc48098bef15f202241b7836b15fa0f945794117aef62fec29240ad8cf6571cc99403d800a06441fe95d3257a1bd2002c40307fa1c9c390840503ae11e4237847508fa02140828571039a066c01e873f0b5e1e8c00285b30b2a165c2249353022e02b409d823b13160c1c7d2911506862b8c603856d187d0d0e2eb8853105a0d0c0958c16868713fc35b8ffb1f5d0c1e2a08289970a2dc44e58b98827718f429b893b29c61b6c996877919be4dba056c1d707fa11e42378005022e04140cd81cd0ae2100c202847d08ea00f42ca859726a61c84393873f0c7a11242d987a30b5e0214056813b0a6e24eca71842d0b3e337c4c486130a82282c27f881e827708ec0978cdf116222dc2a0875f0ec226d42eb8b82822f4b2c4cb40ad820a066c0e68571080610141fe847d08f211d40eb803d000a16542cb9353089216cc39f87270e4211bc04280ad06c260ac0048b6b0b3e23bc09780a5116222dc05f878b0ebe1d8434185d72a1e2b845c18bbd187a089444c40db95c22e0c2f48c3c815b10b4ba482af0eb6175c428884f0ebe479c11092e10bd5001620183fd039a15c4202810508fa11e423a803d0e7e1e8c393846f12120a247168005092a64cc87e8343265a16fc3ad4005921211542ba8005027615445f44005800a388c8c390331e8a036c08b80ac807b066c04285cb17f616c45308925007a4b0484882171c0e178c40a83070eb517c636b800d0f9517ae5a98b3f07962a62207c40f1705176e8928f311f7244cc87c878906924cda1adc5b306b62fea097cae7025d170e2df97e488bf0ccc22f45a79c3a458a2d2c4670fa10c1e2df87b90bae167442883e5060e176c3af803914750976064825c8b3f5b4cb73459d8b6e443a2c6c0230f26629a296c9050115148618b80c7189108060c082008a1307540eb80868343183c12e4015834222fc0cf801483433de47b081a11ca1041e74481071b51141e83e9629204513de2de92be89b716c465744278c8a109ca1b44d7b1662c4a269c5eb31651346290832b0c2112ee0ca84bb032d131eb1b82f6898b06743eb81948987009c9b542658a2a1c342e382648587177c16144b18d5a) (q (ReplayFast.packedGroup 6 0xc44b464297880e0e8c0c3828c84af537402b93e927c221f41fd83fd2746574c03f807d0606552c87e82af031213a4a96800313f6540cb8d41e58e421c9c31e4101a4c20c4a02bc08107ee0fec0ba817900ae59bc49c81871236172c0804057802602041fd817907760ff412b8741052e062c02b83750e4e0bd468140578026095c04083fb07fa0eec14b818703164b0c5e9874100061c6c02b8d03025a020c5bb823f1e5e3204392855c80af1d0404083bb0026095c1fd83fd07ee0a5c0c580030e3602dc96180572a7a58bc11f8a0310ca1afcb2e40578102004c1fd92c30e820eec12b83fd07ee0a5c0c58003030e0d7c3928309095615642ad8eb11e5e3fbcc9181e5236e236c02b96e50fc200cc1a4824f07c711f4993435fae360d7c5bb93030ad10d7e6408f2e852f4b0c0bc82af0606552ca968ccf07021dc493397352e2e2ddcac396f91dd21adc4cd408184f60f049f495750dca0cd4040840506be05d40bc808b26aa060c01785cb0d320a5cbca851e810302049f483350de21b94aba817502f200bc15b848f0e6216042c18916856f2fec2e583bc8103004c9f483352aea09ec1e0825702c21d04a6e92bb025a0dd49d08b2d010601ec2a785b30ac205d40bc808b010200bc28886a50a3e280cb4982b707c60dbc86e8597142e1a1c3e1991b1649153e95d95750a9e27dc19a844b005d0ef62c683bc8aab0534c468b60836316cc0e981b10aa9167e6d386b71d55165e5518afd07ce2ab22c6c97f26290bbea8782ef114916265df8b8530622a3a2bdcbfd28e62de22bac6092dde1834bb5866b160115b621693832c61150659f862b167114fec7c8527b09a149a1c9d4dd072514b6a2c82af2fde1eca293d55d1efd071600d81b1038a393a27ccc450b7230ca130c2610c9113d66228b35151e319461c44d7a75a281a00ec5170af6140c00e44d58e3224da250d817170511fecaf8aa0885f1494c8143b988363bb21dac17501c50dce37c98b3278a5242183c51d2ffa554216bc2d7061d0bd62a485ca829700bc22284f10296032a134c0bb09890886063808683e309dc809875528b105f613b853e823f5cd4c00811e82f72b940328adc827707c4187412f85ea030e0618081083a004c0978161030a0604250836f069e54b41928abf157a4b1455a412f818602040ea81d7080a004c4fb95750e8247d41e183c5069e1b7418f86e50de20cd4071866d0cea04ec4d0848f0e3a1cb447d987b04d25144bba855f2c2a16c40cd40c393ee02040eb80cb2aea1a9c0bc80c325c605ec1e183c5005e1b94336812f2eea54f46de88ee825f0f1433a83c30dca1b741a7817b083a55d40be82ad000a61ec39a862929e6257421b8ed51562337c1b9812f116a22c4434875f0c2a0884574408193ee101c04086a702f24b8c0bd875107690206203841d002627dcaba830727d20f0cb5394ff02c205c408f84a106de0ee49ca811f025a0202183c407083a004c4fb87410dba0c7c37286f101c611fca7f875d027655d4b538741091e10f425f9743272a02041e28675072102060b0968d09420d140408373060d0206351842f0f86020455e44bf8b623f9a23fc9f701c61bc43728407083a004c8fa808b06360c640b0847f11f6123ca6e85b1033a01841b784a195562ab49628aa688ff5a34a0285cb0b62340a17ac41d13ee1d0439187310e52008c20083a508061d7423f831f0de2038c2478003094247d40c582f4894304ec009448f889615aa23fc0230e521c8c3a083c323f620e426a87930cea19fc2e5947b009e13e209dc13b15c62b8455b8aa914621a8c56886870e1e330a09dc5b508fe123c5788abf06e604ec56a448f891e2af4555870f0a4e4ae2247d1f712b61c3c559447f95ba2b6c4ad8ace883b107423f85c50b7e5f0456b447f883a11fcbe08adc88ff16e4571441d8b862b542de8ae286671d042ab9575078a47ec4fb81710dca2512071c33301c50fd60c186da852f4fa437886dd055e0bd414b873487c73b8497a90ae879358d46db43b982e21dc40c5802f011621ec34b842929fe5a9c26585c10c150ed620291f513ad0e463a083c50c3619b4399438b90365ec4a8543758e4e155a16ec4e709d205c40ba87410de20ccc1df802f033a0e043c584bf08310b3e0c083c885531a1415442b9a3ea1d6214bc71f0f2d098e13189a4851b4fac3bd421d883a2e0a0e1c38b16f1006e0e1801a84271bf449a40f991762c62026c6ad009903c62cc80f8810b145c0f14013842603c40428297059e042460b816702c60ce451082b9043a1be45cb854502520ed4146839d198e044c009800529a50b3e0788085052e05acbdf8c30852f084c07880850572087437c8b9730620e7454f829702561514415865d241204e214bcc17052e4fbc9bf8c4f10ba2fda14bc0f105721be4042821d30622a7c10988a7113e4cc494c921b2826217c6188aef0a3a601ca068311189e2fdcc7996c6842703c40428b45074e123c07882b9010a2224577807718620c8c1e686f928b600c44158a9f281a2fdc02d816104262e3c60b4213843a04ac2a040f1810a0ae410e86f90b7e0f944b7885719d21504b5c870f064e20cc45886d30c961a4c3af8515112605840788b27163e544426b40f1843a0ae42a080850b7e1be41f28ce91066192c44981610e1e0c9c36985150d26) (ReplayFast.packedGroup 6 0x27dc07182810d620fcc17b85672c6e487425a841881cb55d400f83090566039cb4696a70fa619ac00f809b27c2038c19a86f1057655d404080e5125e4aec1ad8fe12226439c0ed87cb0296074a072c01f02f21ac427485cb0832054c16e401fa8360a1496589f707860f1407183350cea040c0ea80e5069e007c09780f30b96147c225895d2b2a047a097d1f502061014040819128360f0c1e2866d050a1b744fb80e3025e1044ab9945105260c3c0c78ddd259603941a78e5309d6007c0ea81d70dca17cc28f84d92506001476a816d1ed6090c35a846504ce13949cd92eb08e215fc6e5412f82064b2c4fb80e5078a19fc33a84f3078a19d433f92cb13ee040c07283c30de2038c20c812f03ae54f2097c4b309e5040e1e2867f0cea19b41e183350de227dc07192cb23ea1d04014809502060654ae9861b025a57a403d841909821e82081c3c50cea0f0c37892cb0e8253741c88103080d02560cc81972ba606da041c9e913ba4abc4f8408187b204bc04091f528360f0c19a8083012904ee3a996a7080d02561ec83510276165c1e8833b025a4e7c04a408187b255d409780830102255c0a195d327465f1cb46835100fa101c146813b0082165c107873107a22e9c1cd81a90ba63f3a040c12f01060f640a793032742101c04094fe829f020c1a883d92aea04bc293805702760f442cb83c102f20adc143891a825f020c1ec834f06a21e544fb859701ca04bc02b818502760f441a9412f81060f644fb83c3078a1b94071812f0be661ea097c08306a21e542cb83d923ea04ec1e889f701ca10140a7812e81434e849818095a9fe101a041d2e5012a020c05093e10de21b9436e83d92aea100418b83150502172c47d971b0ad61ac427484c6812b020c05092cb02c20c44a0893e1066a1b941ec9575080a004c04a8175128a05741f592e517f6056c96281c282bb028418892cb080a0f64041801b0fa60b7c9f0833502ea1b94aba8945062a50449e483170de2038c1f981870dba100439a85750d3a1d043cf92e507b22fec0ad815d05b6079a0c3c40508021cb400185ff083233e40c4815e810702849f086e50dba0f64965840105021d040c3822f0e6a020caad81750896038a041d2cb0502061c9f08561076a5374041802706225c4c20283808107009c965930301060c54188941127c24f2436e82810e8255c422f93510d5e23c425785ff03f1061e95d9486814302849f0831f07b255d4965809528220a040bc8013030e101c02b846d0ea61cc4a4a835b0006062c703830f07d607149f88a89151e1bec4a18038830f4f840eb81d511ae061c043844923dd061e46b957505024f8437286dd02362d6c199800481430f6414092cb2aea4f8419a85210d62028446086f1189213a4273802f0832061c3588263074a14ec2b34187812a0f64965817928224f8437285cb066a1ac405095751892163400984e70e82230457c84e90b661bc41408407039a15540c2856b06de15c446888510bae2cd41f58af682a70a043a084af0b1d0256972855b07b24b2c04a815325760ada0a9c09507b24b2c497817102ea55d401783f3089612d428f4095812a156c1ec92e52596015c1f38559030e4aec2e581530502098ca0893e102b64f2420089ce829701c4c93814a830f02542ad83d905ba24ba0a9d2e50b960f642ad92cb2576026c02b8559282215749f09575080e1bc407196a7092605740c4815304024d4c21c415d87b211aa04ac55b07b24b9496580570ab250442ae82810e82061c04a858f02e2062c8fd9575005e1b74378974328a206b4ae884af1c5e097427484452576000c0ae846ba69e092c0d48f90835b50442ad83d925ca4b2c02b82810b1e47ecaba809502e200bc36e974328a2061c2ac855d08d625640d687fd0b961ac4c94851e88d70a04aba840108d6101a2c7c095050202f4b8994b300fa55d462d44b58d620a043a08c4909e612d4a9042ddaaea4b2c0b8817527c21b94a0882dd0b1b00bc22b94dd2dd6123a2b4c60528a1159e01797710471156e972855a8abb2d1c1f58afa8ab70f641408555080a0734a0892cb02e205d40b08185030606049f0957511ae00bc36d86e50de255e41f385591c0e172c24785710806156c1f58c33108231122adc36f15f515669b084f887cf0c3c1f58aa086a30d445cc83e715e11446011840689df1c5439b8515025620ac3af91f9111513266e783491c7911ae1318c5a87eb122c2648e38877b5a34981853e86bf3f6c0d5909486a30fb41f58abc85cb58840c4818f12bd07a60f48c3c852f16e40b586872fad09d635085e102d61a2424184ff0b1e211c40b884d12ce614cbb398670d7209cc13a86312a9106beb84846b035606bc6e2401b80360ef212bc2e52745066e1a88df51b4d047e08f819a845f1b742ab41c5947e08bc540413f8b661cac5fd4137827e04dc7c0409d8cea19fc140809d09dd006e0e2801a8373390c71f401b803639640d78f8082db06e4009401f82da007a02bc74100ae0c2412b87310e4e0a5c20383ef0776574c0f283030ace0bd214bc27b07fa55a40c183c10db5095e02b830904ae59bc14b83fd07ea55a214bc25700ae0c2413d829707de574c181969d07010a5e02b8309013609ec9f484070dca1bc407183a308da123c146818b0005095e02b830904ae0eec0c082968613))))) (q (q (q (ReplayFast.packedGroup 6 0xec432c866130ce10ec253825110b104360b586a902a9014608680e517a231140288c330ab209d462b94710c5218fc4914051815e01445bb8b8f26060b4a028d7eb188a02bc2e48050829f0c4429640518e36008c28e970100a21594a6e8385092a16b40858349168e112c31d40af81ca311427f8bd10ae202bc0e6814f18661774c2b8850829f054c057cc45021a16042c1871b01ca13fc3988727015e2d1c0a784db0b6257ac6d989a10dc5053e0a785b3015e3114393872d021a1c6c07284ff0a3a1024b98817118a20a3cc048c5682e35f7c39f842d0c1a50dc0ff866b0cce087a0a7c0af188a1c9c396810d0e3615c407284ff0baa2154428814f25464b1c619873f0a3a179c20494b52e62575c216860d00fa08c47de40af988a1c9c3968b99021a1c6c2b880e509fe2f44057817118522a840db826f0baa214490488ac82e30434622872d173215c407284ff17a205c4550826f036e175442892a324124b1c61997bf027106de398810d0b061c6c2d984f92bc218ec2b7851e815f15c407284ff18a25e540a784210dfa0a3c109882710aa14bc62b8c330baa144ca1e85b312165f7c0574171867213fc1458c2907ae31440a787f508421bf441388550f0614bc29885dd0a3235a20a7d33118a24ab431494712dd104365cc80e5188a13fc60c830d0ae654d409540e5821a2fe40b882c5021a039453a86f930622d92072c2c50026070c343810d17ce06dc0728b65064e053c58b83cd0df64f040b08b8f09de29c20a7c311021a2f9c382839d300e24e45078bed119e0dec538851d0e365b1c0f698852cda18a4315841b04562fcc51e814f03ed070e0868be7052e2f820dbc10d17ce004c1628acd3166227c90d82ab17c209cc5b2837b02725efc53841ad8d0e62aa0b8c0c302e204345f34171821a05c45f08b6500260decbe08a7082e3161c0b8810d14ea04340c38b170df606b4c138012835b16e42c3889f253263dc00f819b8b6229ba0c3c0572d9105c62dc801f02e2227c94c81758b6250cc0b08a6e82e31a54a87410d802604340b885bf0b8a2f6a0b8c171010205d2086c171010204340bc88fd0b66134a0bac4d3021905c6086817116ba0b1400986872a1e204c44f4171821a1be4162815d87be052ec068012821b2f945b1815d002604340a58bdf0b162c520b6c3f70e690576040881e821b04340094153afd60012086c153021a60245f8410d82a61c6c5b1810d0e062fac315870715964b945c785c9058a0c1c1ef970e821b054c38d8b63021a08ac314870715964b9416283df292e10dc2e4955082a7052c58a8a7102ba054c5f8415d8e320574381863f021a08aa0aecbe5314a22cc0a58b1516c61ce45f5851514cd04362b88be502962c5439c810d17e2057453885bb0e1a629428a88b3105a49cc21b8b6327a2299c5f5415d962a1c045f286a330122f7c28b85b729322d8a086c14b162a1c045f2870b02a629c438d85830b022d8c190849717be179c5f28b150e021c2c5b18321092e2f7c39f851d0d4616fcbe08b8f23c61724162810d03165ce44f5835d159629cc21c82ae82a71c2c2f08be50e72629428a88b1313a2d8a0a5cb63029618a41ce870502a62b2c95a83e9116a1f040ae893918522fac3158bf10e321cd4bde84d70131057653988712ec608644ed8bf082a72f94a0882c5064e0f7cc8188b3116220b4904815314e6511c0ae812b14e105760b09411171e31c20a9d411058a640c45888b3064e1c3c0a58629073a283c382873918522fac2ef86fd0c560b0c310888d17e229c45ef85130e324f2cb8d8233029f1534bef414b873a283c5f2814f1272052cb8f8beb0bbe1bf45b1815328220b141ef92150b7e15145ef81eb14e213ec5c785c90d6205dc4b2415396c61c3c56592b50e0e0fa445a8bf1251e4cc417c85f9055a07b401780b3055d053e5f28b632fc629cc351814d15965044162826f3206224c4598161105a31c40958b8f14e1053638789e68297601c5048b6315961c1c5f8413b83a606a47e24137aba252cc27484af1c5d04be840915b03523f0a034c7e700d1047e35c98650d4a1a84494410381e6190412d923529c63a42079c7350f5663c2073cfd307563dca072c2c5103e4f52068c30b06bd030e1f78000808f06ac7798fad1f961dcc7e78f9f2a8a174402393268083574c1c9401f87fa000600f89f7000255d40c0966f02e200bc0c1818502f2053420281cd02c202043a080570806010438d845701421cb40f283bf01a216cca38851f018602fc3c581c90ad21e3c149834525461d7c523889d1481030e62480c3250623da068c9f7003e05e4aba817100020614020871b029a2512020c0810b960d6c8d74001803e0204000804113ee05e40b89575080e00bc02b872327421cbc398813b0142172c1ad909b22fe44dc8738fe1235a46cc06e824908d208047a5834d0fa1028622b848e8003007caba800128220f049f5968d050e028448d97ab056d0006aba80e70ff2039400f80810e8227dc0bc8171005e03cc2e58ccf08ae1c6c08196a729fe4f8c05083bd091e5cd425f840100021c9c2a44001819a086c0dc834d026e55d40b889f7005e1b74ab89351033609c41cb865703161f7c6f18f8101a20002081c057003d03ce07380e5003e006cafa80a10a9e4fa2073c0e52aea4f8418a86f1066a) (ReplayFast.packedGroup 6 0x3cec22c8291016102a687d8c8501520e5c79491270b4a3eaa054cef10fba1f7c3f187a70f02332c019867319d61db204fcef301be038469883131e2e195c7bd4035892a13b40ce8083066e07641ae8ef3006a3cfc04f83970fbe1e74054830101ba07d482940a9a25a3ecc32b8f2c813f027c89140a38e424acc078843c806b13b427484951de6067401a80839276606c09b403588120d7479f803501061db43f183971e6a1f447e04035806600d4790408388aa225c782400b808e172c24a800500165a5404180a9014639e2054c00501060fec02385cb092a002c27986752d2a5964ae380130e5a1c9c39087310152373ca6b8107049e1adc74c8e2b132211641f886a715b203943cf84ff00c6132458d89bd2cb502a604180470b9612540059695014705e41f84083808e172c00280828017011c2e59223275a001439880a90016020e30d859904e1002e00980050e5a0fec00583430b3e0c4a005c3fb000a1cb4005824f04a63ae2005c00507f610dc2e585b300261cb42b8800b29ae1664b8b400b87f63ac4779800b0106195c78b8e45034e1adc72540839a623b2c0d38bc280175d64030800b1549018678086b71df1002e1ec8349072e1f743ef877d0f021fcc3fb8c67001603ec07e80c505760bec15e834707a616a41db8b230fd620b42a14047a4464eb400980050e5a1cc4023801b09e25c3473383fb0152094c6e696551de60ffc35b86572c7a5ed472f4047a4464eb400980050e5a1c9c390873100c20f641fd8d652746095c05182bb01861ac417380a908de5bd487d96192ca63bcc20b971d23a61024ab186ef03160ce4341804730d645d4c3685db0cae20246f540479c22374c0728ef321f60c3402384fd09fe1be404193270201011e02390ff20dd011e6e98ef301a206ac0238de510123f02068ce111ba643ecbee924908b64e6a051d3a30a1e030c2a880a280c3488c00287270e42050400093a3013601842a88671057d0186911800502824e8c3588001017e004c396872108de013c18881bb2dea5864b2984172e3a474cab1818b01ca018418680d109fe1be4057ca0b0b12014ec06805316fd018617c8061141613fc28590b080c3045cb3a404f800a1cc42034049809e0014000804909161c84393806317f6172c03086b1326616140a882b70282032415f8d23012b36540d48ce080c31cc400293ad24461332027c00500020124031940d17f6172c02780292c220ada024d2232c1a018c2d880050e621cb4393804908265e54b1792b32996356420394f900c20672024c0512446583403185b101ca001439887210e5a1c9c9d680af00921bc4087809511aa575c21683591ab1043e2109161238a42848de82530c66051427f89e513d2596a057c6691b42181c21080948093012402880630b62039400287310e5a488c9d6935f0ae2079428984c3015e043c0b081c3012a575c26641c393de47f43868bfc821f066405e8407054e065c748843c815f144c02480512446583403180e50e421cb4393935f0ae202bca6593cb0cd64d6430389ef012902be91193ad000a55bca3d810f0b960502024c0512446583403185b101ca001439887210e5a1c9c9d685710da20c7c05781ed009202540e195d70c0e19a433581e50ada283c203947b29960c720e1c5b108ea104cb17823f29961b046c840af863e02bcb4c88d50cd211d411f40af8e6243b436892232c1a03942b89795012a108402488e122c246848de80df067a0db427f838c812b30345e38c3680c702bc18680010e7e001439887a30e421cb400993ad0ae2070c28882f904c616bc13380290c36065c04a820900c60acc95990c3064a2e442158b9930460aa2133c5af141e05dc45c826706c217ec0ce4267a5660da4c1c41c3815e000439f80050e621e8c00985710386099c13484070a7e0c2419d426984d2311460c8bd1154204ac1ee8b472e9654c2134c6a32ada2eaca5e8a7e84cf2e645ab8b6f15f6608c36741c3815e0c3400080050e62004c91193ad092a15c428882f904c616bc11780bb063a0df499686b107d6070a131c0e500a21a8cc1198c3116a2134c338c052ada2e0a121c4950e7e00a430d8197032a13b42d7886f296502be911873f000a1cc405780c30f8e05e435392bd11fa165439080130dda583421e81952ba6041c73c84c921b902be0098731275a488c1ec84950e7e00141f886b1038602bc6228c1917a22e642d7867902562a84417882b0d1609bc9989209075e04e4996816111f224f40cb872d0e421a5c0f680a90c3e3144b7485f883870c342b881c3180a2dbc5d598c3116a22c499892090486039427f946484871cfc00285af0cf229fc3459531289a2c840b088f9127a065c39687210d2e07b4054861f181a17e43158c1283871a8c186873f0ae2145438698fd2ac222d445988b117062d5c998882d24122f1c90f80e5086e16bc33c830f04de54c457d872d0e42187c5c88243063e544c0e14243861e1a2c1b283632566430c0f6842b0c5617e2004c59b02ee0022118c5252ac908be6d69505195d087e314821b8e065c6a109c4a1151907fe34d826883b702fc1fa41d38a2e16dc4d441c584823092042cb59010a2d4a0e1c6e50de2242c2d541b790061db421182ff0c6a1aea0aac5b90219054e9bf889f2436229c426881709fe1a1c1ee9831075e)) (q (ReplayFast.packedGroup 6 0x333412283970a8e30f4c2987dd081a088c3ab403f802a0fec01e8bbd188a09bc5c180130d46224c0b58c1f0e1e022494488b30fb222d442681610d160c9c19c89e513d20ff401f82ff0602011c35c8b8f180a51ccab685770291011e62280130d460ce44f289e9008e2e3c6024047a8e65b5cab6403f988a2e0c3878013251222d4426839d141e1a8c382928f0d7a18a45c78c05000a04cc01f812901e6096201fcb83188a27944f48c05026604a4ab685772e663dea01ec013006f31140408b830e1e030c5709753116a1f04136868b05f6135406d4015988a2e0c38780130d460054546868b006e0204061928915c222d40a682fb04da1f0431482c92ec608644ed8c3c806f31145de875b0425005600a838916662e0c1908c450e1e004c1f5928911661f641c19473043230149548c3d044a2b8418883f702f9005634c8015006e503413b80e50dde31145c1870f00261a8c60f8559242500de5de8c4517061c3c00983eb251222c490488b316660c8457083f1119a517c0b08037183d00566228b830e1e004c1f5928911661f6434c8b330642030c00f800115c20fec02b954b2cba4e7405995d32a5a038c00a8225187a11349e84015870e048400a403780262ccc6228739171e01246028947192e30f2019d21b03b9006e39b8974802f1a1c072834b09fe61c4bb381690bb2620c0e78158801f60cc4e9400b84de09cc51a4007b19663f45b74005a57a488c9d680050e5a1cc4005960d08f2161409a8157000e011c0198035006e5f9c00b85cb2b8e137c27085a12ede06e41e481e504a6006c7278f8508ba00f49a380cf01a6377c01f84bd04ce003a01ed4e300d9006e12981b90cae14fa00bc0372fce006c12580171f1a42ac84d90bd08ba0dc408a401b806a006cbe3940d0136138c5fd873f0b5e226c13f880b033900ce0238479000a1cb41fd805f24b2013c01e83ff1b9a595417996d90066195c1cb8f8d1c9e1f8c5fd80d30eda16bc231819d096e0b8a01ec4bb07f65f1ca06803d033a16bc0748bfb1a45011e00287270e42343c030805f09765c3484184e32f8e011c1ad81ff00b9018606681b109c2420a003c00b08f216140ab92232c1a4eb40028731000e018406681b109c204ea030c00500be12ecb5b97c7281a011c0ce82eb0dd204fc6ba40478b5e03a45fd8d74800f002c23c858502ae04d4911960d275a00143968731008e0fec25d805f009e001cbe382bb05ce503401e819d0b5e03a45fd8c7d1ac635446708d85052a17c201ec2e729d20bac374813f1ac6354465c8ce101ee3612003c253093a0ffc6e68ed105e600cc06e83970fbe4c4c3c0803d023206bc00384b7260e118c171405f800a12ec39687270e42172cae384df0b321684353817302ee07fc0ce81e500be628c405404f89760fec73397c705ce50340278bfb0e7e16bc02ec2eb0339013e2ed8ffd1eba467407b911e808f00140058035000211e42c28157244658349d687270e42013c02385cb09c21664be24047806a006c271804729d233741514047833a16bc25c87d717f6025201bc4dd09b2006a01acfe50281002e91193ad000a1cb439880470b96571c24a800b09d213b401a803706ae16642d080a3080e0d5c04d93a300025dbc18481bb05aa06746ac8fa5015a020c4628cb506fa184a01bc035000a1cc402e8fa1006d017601a80470b96001439880eb0b3204ba01bc035008e571c2e58013000a1cb401b80df00ba3764ad78243087a0ce496984ff2e9a16bc072405d806e051406f8047001613b427485cb092a571c91193ad000a1cb439885990b424e8c04d80a300ba0c240dd82d5033a60fc77880ad0106231447f8df51e3e0dbc1f1405d806a013a01bc035000a1cc401b8407008e172cae3800b09d2028c04d9223274616842cc803500021cb4276976f092a16cc00980050e620c2423081bb05aa0674341806d01060a241be80630d462dac1ca4037806a011c00584e90e5a13b4bb793ad000a376401b82d9047500de39880050026011cae3800b09da00d40008dd90676118433685cb048610f401b833925661cb42748eaf2fce5dbc2d985712b4201b4049838f05121acc3f18b6b0e9a207445888b70ebe1d842eb8d8d275e2e0a01bc5050a02039464d82b300da087201ac047001613a439684ed2ede172c24a95c724464eb400980050e421cc41fd873b1de200d40308157256610f42c2833908aa017401b85050a02374c06f80e101ca064c698831326725d14353821c806f43ec04f86b7015200dc7bd905900d6605201bc6b7260e00dc7088193227502a66e88312813f43ec0498313204e067c7e34093813e024c832409fa60e00dc821819f1fd5024e852806b1f1d017677890fb203a141c02e809f0126417a04fc81119e9024e7c3909f00d700dc035405d80ba42cc06e8397214e417c84f8c010fb901860cb81950b5e024cae980bd0576030c14582a530365294030901d0a0e3cfcb1f80dd2002417c3cd8f1680c33c7c7798ef121f6027c5c380a8806b011c00584e9275a1cb4276976f24461cec778873107f643ec2e584952b8e004c00287270e4216642d093a30136095c0b9817903ca0aec0518ef3033a020c19b835d03b200d404f80a90d6e02c40628f270f960182062c0c51f323f5c148838a818b195c3e5910c816345947e390d922aa) (q (ReplayFast.packedGroup 6 0xc02d877f046900ae072800f0d0a002401e873d0bbe00ac0bb8173000a016c10098e1275e59b445381ed102e128c25484fb0d661adc053849f2e520abc03a826b080a0c2432a83812d2d00ae072800f0d0a002401e873d0bde177c011802b0a26582402e8c45180a2ccc386832300c203bc3cc4061988a00248c28595060a461a02ec51331c24ebc31488a528ee5472015c0e5001e1a1401e982f0b66016cc7093af2cda00ec453889f03da4cc440b84a9014e0abc18884a3001e177c34286272436479c072873d0bde13ec35986b710ea09ac421805d0cca10cc21a8563004e00ac016807f0196257202ed02b22560eb418894a715c5016e004803d001e177c6228c0516661a8c132403ba75e0f3444f8c69166900ce1d398d7279d0026007851d0a7200f41d385ef141600cc00487ed2662205cbf480e500be1084956947f0c5207b401d801307f6101418c831b0c664edc47d919f028e48f428080d7094900ee95082ae801300ec019851d007a003c2f780090b5e4fdcb6793fb017605842b1847303f204e4441840b04d64b02004c03d074e282c28e800f0bde039402f805d188a1c6c01e873f171e478c28f81610012016c59a405d807a0e9c01d800f0bde01740728013320622d499892ad301207a202ec00f14161bf40a5403b807a0e9c505800f0dfa2e0c5c280133012014a019c03d074e282c007805d00c200cc033894d15ee0c3c01d97f680cf00f41d3805d00c21d6c00786fd00cd00ce0078b35151e00cca984067874e62dc2c44061801e017401e83a714161bf438280130bce0c7c2c49803131e0c3a02ec03d188a2e0c546826f00261a8cc054059afd2039201ec05900261a9c072800f084205e447e85b30102017403087c903da59b401e8a8c80c3003c21085ef09ea630c45a88b126621d7c9d78b3324062a3202fd795086610d42b193051359017600083fb003e1a9c072800f084205e447e80c30bde1724be586e50dba2f4cbb28179000a04cc033822b055e54e4ae98e7480b32efc0098b4f001e0ecc5de40158d462462007c015008e017402c964b0d321c0c007874104f62f4c00f800107f60ac4aa58203016e02cc017842700e2021c02b939d0dca01240028b0f0006064c0af4049ac961c0c47d81a10c0605b2007c01300be003c64e80610df60122030caf7160a0f7c4a0400f8026017c0078af7160a0c9cc8188b30df22c6c57b805f00b21cdcad38b250e7e125428a8399284612c4597400f80be003c06a8b66801f017c02c86992b4e018428a800e80c309dc3778bfb05422eba007c05f0e1a1bec02c8013028612c4a9283cd001e0cfc5a7405f80b21cdc5c28b350df60c8402f8c070e2a01ac610851b00c25fe45df4061970a030c030406b8e7e017c6038b85166a0c8437d80590e6e125428a839900c32b8c25885ed187d017e02f80590d32004cbe08b35170a2efc343805518de2b8a02fcb3500b2004c343805f1842039424186fb170a1cdc28b85b1126630fc2f0871329122c444228bbf0b22030c0b0801f14dd017e59a808b281a2efc0a1810480b3004c02c805f166a2a3c1e880610102030c57191f3114e1edc3e088f32ec607b4b778c3e80c3017c59a8a8f00262efc505953125f222aa02fc05900261a8c02f875b00c21bec505930080c3290c9558b0480bf016402f80130102030cab288b511621f043af803914862aa4bb18c9d165d01660098b85061e103c57b80590102030c0f78ab680b3004c5c286a3169e282c02c405f8026017c5c2830f16ce2bdc386806080bf004c02f806b14861bec54a8a6501026032035c0130d461c3c34392ab00c22c1404080c32aca2aa445a826d05f605343e082c90c525d8c10c89db165d018637d83d12a4a0204505405f80be1c6431f80790131017e6038715166a0c845478013187e017c5df808101862b8cbb182250f7e1f6443381e30a7a0e1a02fcc3f151e2cd41908c070e6e0e9c64b87eb141654c2023c015008e01762158c39002a1be44c78012808f0174505805d0026011c3518063007e0e74507806127a2251c0028919089e15342a597df00bd018e102832f1d21018602e8013008e1be4024405f95062dcc9558bae80bb011c37c839d00261c143a08081065a014c027d3d100be251a023c047007e1be41ce80130e0a2a3c02e804f187e4f444a396ef03da26545df8741065a017e2a98004809f004c1ce86f900ba2a3c5c2804f07f600045df832730065f644ca8ac1114a07b418b83152efa63c447d8c06809f004c54786a1073a1be402e804f0c622e144f689f10d0e162404080c30f920e843ca952d15c65784bb182250ec63e6c82c8887024625f202ed89b01861622027c6f92525011e01f86f9002618fc02383a1015d01265058052808f18fc32286470c5200fc37c839d00261a1c04381d7008e101c1ec8053170a30fc547858901861eec571404785f210e40a1804715c62e14c1b8c3e808f4a3c387870b16fd00fe1ce820d1852592c1b08645023a021c20598dc802b311461b8015007e21746149807126618a45c18ae10e0e30f201fca8d188a2e0c387803d0112004c94488b3105a1f645de826f0d46224c0b088b502d6059c0b18c1f007e2e3c00a839d141e311400986a317060c9c387833913ca27a46028005060a04cc09492db28e655b42bb8515128e) (ReplayFast.packedGroup 6 0x4454988b30fb2007429c8023165215ec1908b78803b0074011839d000e16fc00886a3150e00c41fb800080cf001c2df86a3164229fc4f582fb00f10076008801d00462de200ec007152622cc3ec839d07120044387801d08a650349fd8adb16522ff4c9e8219044a4aa4615401d8e1e001c54988b30fb222d442683a3073a0e2400886a301ca13fca9998670c520be40118b2917fa64f438d9471043230ac1208225184a2b6c38189c302fa23ec0b64011802201b42e29823000e4a7c952946b010600440369823000e4a7c41492a50b8a2d5c2c592c725a22c2407281610e0a0e745078067003a18a403494712e3611d4bdc85710d2e082c45c85310a1202d45b6401d80ce1714008806d3046001c94f92a5258e03940e9864f16ae1c3c00e92d10a2e162c4bb897b152622cc3ec8829251e0224035859d0a5e067c23e944a81130bfc17e8a69281a274a035c01100da001c2be982303a6193c2e281eb16ae1c3c94780e10b162c241ce8485003a25dc4bd808301ea1d9c3b494970fe61f945a983d5072e11448a5406780da0044003982316ae162c584839d141e4b440b285c5253e4a9496380e503a6121c242865b0c9e1c3c00e851712ee25ec0418a93116a213441488b30d461ce420d851f00ce29a4034928f03d60bfc035910f0afa14acb508329111901ae0e781d1036e1e14a6c85d30ece1ffc03540698c5251c4a1d97b880cf503405d869b00d20fc4bd1840500cd020e008806d3046001c94f92a50b8a51ac008806d3046001c94f8831175604ac5ab4011800e00041fd8083090603949618081253e20c4061806d0112004455e812b0b164b44569829f1555022694f8831061e4b44095858b02c229fc46c8a46802300041fd80830c9e020454988b5109a1f0494f92a5003e1a8c17d98c110e2378435e82cd017e0304123846707ee145c9688a01269641a483394dd00223c1a041c08103a501fe2c3817480f32eac0618ad28083007c0159501073a283cb378ad905ca01043368287013a1374bd1802f0852352203ac947193a0012036c5c501fe039434386a30a2e5ebcad3950f31324e3c384870f0e16229c44f946707b202041f6804310fe4cc494c8b532db650348f6811b31261204314863f0c5a084427d8b4b05ae39dc57980c9073a5d1c48081f7046610ac20d86291a2d01ae29985310dfa108a034c0bb0381019e27d84531f421af2030d40d01c901765bd8add00aa2caa02dca8105f62b52029ca4905f62ab2021c08131a900f65858afd281e292201dcae516765f445e24037a83a2e62019c0450086072a018cb2913d62eca00dcc6d15b6188c59440158c5251c4615400f8d3602ec709819d03aa075c20280872e8a44841d44009873a24e45078377007e1a6c05d832b099e1054382811d0682102c1ac82072582021c33e81d70c7a066438d82ce800f004c0038009001e1a1400a8bbd177e25c44b686a30036569c9f78ba501f2229c072884d28e218a463598851a2e18b4124841f09f60384b248e77026a190448c83ed018e274a00dc009002a2d4c5df870b177a5ebc0034015802a00c400d8a8c8063005401b401b988a2e0c38780c315c200041fd800725865fd407240158186001c007801515c61a9401880e500362a3c0c380648037001c241800f04da006a018c01501022e1400780c315c600041fd92c3151e09b4c4d88e9187e1ab437b8719282900560408015000f0024003800f1842307c5d786f70102052c5b9402b800a000a004c007001200ac0078c1f0dee0574610402b80120c9c003935f001e177c37e8517005600c4387888d116600cc95a8ae080670024018870f074e00ac560895080630e9c004802b1582145c00786fd064e31140328031073a2a3c49c89870e2a1c4c60397bd187d00ae28b800f0dfa002419383a7000e4d7c2ef802b188a0224387888d0fd621142ac816b0b2500ae28b800f0dfa00244249831151e5034c5880e48013001c5b997ed1709001e0038009007a0e9c0078013006600ac547830f038e08c453c40338026002401e800f188a30142178b828057004c01e802b09362e12015c03d079e003c37e800900560b0cc6f402b914a5f62003c02b0026002401e83a7000a282c01986650d3603941ce8705001e17bc003862901e663c4b7a81ed250e07a2003c00f255a63840034033805600cc029818f261e00ea029c0330b5e00f41d38a0b001200ac0848013000a003c02e86fd073a17bc02981ed30960d84c7883f1040254e43a24053801e1a142fe966d000f216c622830523ce1a8c003403b806600f41d38a0b001200ac0848005073a24e4007805d0e7e10140c2818f032215e4b638069058e516415a81ed063e5db4156826b2cda18a45c18ae1119a06cc61e403380120014015839d141e233c49c8705007a0e9c39f800303aa075c20281030af20ff40f8802f0a465b1c1748207058e04f429d976c8057004c00786fd001e002402e8685007a17bc0158661007616bca06869b2d9e4fec05d85630a1a08bc20a800300b600ccab1840509be328c6a2976f00a62cd201dc00f00ba00ac33080e500b6003c3428009007a4ebc44f91e700765b0c03098111945018659a92f7163500ee02d8009007a0f34168803a80bb106c21096cf01c900ae004800f0bde00ac2d796cf27f602ec286822f082a)))) (q (q (ReplayFast.packedGroup 6 0xcacc6484ca802b1be43438011000e1d0c453884d007e00540898372802b0e74343800306c22fbc0f6976d0c52621435c86a515c9004600380110df214e434380030e862294454882d0ec2001400a808b003b039427f92f2802b262c1f88573025665fc8bd40118df2001ca0680e509fe277a006c3cd02a5000e00180070b7e134c00a80110019005600a8003000e007435385bf12b61be4269898f07ca2d2a00ec0e5003a001c35180030d0e543c4ad889f23ce1be421d8629000e16fc0008a9307ca0fac970989316a5005600a801d87b2000c00385bf09a5005600a80030d0e001ca87889f23ce00345494015802a004200dd4dd1429004600180070b7e030c00886f909a6263c4a540158006001cbf480e50d4616fc04797eb109a260c288400d87da010a001c00d0006004400a8bfd000e01a454988b70ec216fc623400d800600440068a870d16005400385cb17fa27244e2800500d22a4c459882d116a213400e80070a06141438685bf0d4615cc09592b722de049460d9262801b0054008800317fa1c3400385cb000a01a454988b70ec222cc41688250b7e0a2c00680e5281a02ec34d8adb003613ecbd1841b0a2a15cc95b9481318a24348cb8531024a049c363870128d21d2a00dd4ed000d003600a801100062ff45e3800680070054002800700d22a4c45b87610b7e1a8c006800301ca13fc00d85d4800716bc9fd800309f6073424c401b800e01a454988b70ec216fc27f801b039a176200dc00d002a001400e800700d22a4c45a884d2a6618a4bb697cb0d46619c17c846909fe006c14588170a22263424c81cf03a20d9c15d83f0803715cc4d7400d802a00140038069152622d44268869102e00742df86a3092a0034314976d2a3a006c07284ff30ce094401083390e0a04245f7873505d2080438c982f131a519424c846903a200c498398af142100c628384e11b9d00860038069152622d442686a330ce00545e3806680370054002801d001a18a4a8e976d000e125439f8069152622dc3c885bf0d4e16bcab193f702e608040bb801b17de137c26c946100625dac01088c48063001c2df86a32f7215044f58a4480431c0c2af400d802a001c00284950e7e01a454988b70f2222d4426801d0b7e54cc07285af001a5db4a8e956327ee05cc100817717de006c27d84df03d61a0c9ca86530e06157ca8f976a8037058400181cd0306076c0e4400d800e01a454988b5109a54cc07285af0d4e005400288b1241221a42df80110d46006c0f586bb0042378417f800303aa075c3208031182600345d54031800e01a400a8005152622d4426953301ca16bc2df801b03d6000c24a95f70d461aec01085030a0a00742b9803107fa3f72018c04502520bfc1fe917b22b20a549a38e25031a3d1a010c0070a06141400a800500d22a4c459882d003a16fc53f88e711c61c342b9812b256e04949ae916c80370054002939514c2191c2848002802b006cbe0801b003e030c0088015150e061c04580570335005600d80c300222b6c5bc800700d22a4c45a884d0f8237842f480148037001c0348a931162482445a87c1003a0044351805900665fa400d86510d0a1a2c0358c25150e2ca4530964b281a02ec9c3850915b605840ca926700420be492b4021a92602fc01094d6803700ccbf4800700d22a4c45a884d003a0044351806d09f6006c35d82f9010600c4543940d01761a6c96080792f46351487e89c104fa30ac507871c8063020c351800700d22a4c45a884d00361aec03684fb00665fa424e80590a7222c49048869003a16fc008828b0062378417f8adb001a30ac31f8e770892190c84880c70fb500361379497111e21dc2069627100e203424487af001a059ca26822681071a8c0038069152622d400d806d00665fa424e80590a720044a388c2b0bc2525c03c8a8704de614c2069627100e12245bc8167112501e6a068adb0e0e2de200dc00700da140c28280332fd201640348a93116e1d844589209116a1f0400e85bf00221a8c31486b728e230ac2f0862b0c62309410d976b0ae201e4543940d007e2b6c00d98790bad01e60f689c9138a12743db85bf0e7209bc14d80910156175c3ba81cf0ed501b600880332fd2001c0348a93116e1d8445a884d003a16fc0f5862928e230ac1208c25043615c42ea406b8d161a14328871b0e0a01ac543803f184901aea8895150ec900ce02c8033003a001c0348a93116a213407295330c5213fc2df86a328e201ac4f594650ae25c6c10d87050a8101ae00e800700d22a4c45a884d01ca54cc31484ff0b7e2914a328571043500ce00e800700d22a4c45a884d01ca54cc31484ff0b7e004401994650ae251c410d81c5185500ce07280590516001c0348a93116a2134a9986a330ce094417c84ff0d1222dc3c888b12412205c2df97eb171e478c2e481610312062c019898d28ca126487e89930ae211a40a38777161a0d9c3fa93ff0c460f5a02cc00700d22a4c45a884d003a00443518bb300b25fa4072986705f25fac92b405980b21a2434580e5281a29a202cc011176601640038069152622d442688170b7e147439f871b000e1ac42e497e901ca13fca998b0d28ca18a42b8835480b300445d9800700d22a4c45a884d00d65ee4a99805880d70044c048bb2803b0074034c081304500761ce8389000e) (q (ReplayFast.packedGroup 6 0x4fcc5ff8161037a125445084ff01ca16bcafb80e68023478c015400f873a030c004800f080a0c540088005021200945f7909102be5db43228438804b00d4003401b8b960adcc53802880231c141ce800f062e0c5447d971b0c520be4061800900061be4949869f0d42004400c863f166e253a00ccb53153660c45c94011862e0c5400e8705073a23ecb8d81030472047431f9090801f006400e801105ce001c06198b311521d841ce87050012006c0078005006603cc089837904b601d4848401b80860e745078019003a0fcc00882e105ce001c1ec98b3114e213440b87050012009c00d80450cce00940528491000a029c0728def01e5011600182151511010e00c801d00220b9c00380c3316622a43b088a5105a000c5ac812b175a003c013801b176a00963338b8e803716e49fe81ad01ca0584248400f8e360e74507801d07e6001c38280c3001e115c28f844b2d2a487427d95950b6617242ec85d502fe07342b8819500362d6a00ec02d004a003a00cc0c300220f64c5988a5104a1be41ce8a0f0e0a1a1c001801d0e3600e47488bef0bce0dfc0f68113008601145da86b10a2e0bc429980190ae2018cb8d98871789011600e871b01860e7400883d900723a445f78043022607b4507837f0e0a002434380030d620bc4063801903fa018c47d971b0c5262140df80168033032412e802f0836006405040438cfa0a0c0f08457117900e637c80073166227c90d9299114a0e7450780090e6e000c18f832f0072241c187941315122e3c33385c9059500e618f800316b24aa45a994230a2e2ed45c791e3065e199c1ce8a0f0b320b2a00ec0c30022001c004801d006b044c019c00900060dcc37c8a81175a60c45b8401d873a0424002800706c22fbc1cf976d07fa424430086450056236c0af808704421ac400e80b901da062c66480e4803b2fbc37286eb073a1c1419c80c30576065426298352caa3734b868809035d00461ce870501860024001840700220cc4019836117de1b94197801d000a1cd41cf8ef50c8a142200ec0030012030c1ce840700220cc4019901305da075c0ea801c8067063c0c0832516b20c3c1e7903122fa06d47e9401d873a1c145f786f1003a5c6c1cf8cf9135900765f7832f063e0e741b081ed141e030c004800311f6082c00b966d0836097200bca55085661cc5e24011873a101c0eb81d50e0a004400b836104aa23ec0814017873a101c0ea81d700221c143438113031a060400b841b08ee5c6c00cc57105dd005e29b851f001d00461ce8705000a040a007c39d141e1f9c01781df1d21002600b839d127200fc507801107e6007400c80bb0d3600242d7800f023a53740c4818f2d920fc448b8141006a186c2e584cb09da1c6c26884251735003e00485af007e0e745078705000659bc1a3836117de384c6fb898b0dd61b94378804d001e00cc01c85810b06142448b4039ae3626b4223826080674c9409695872e35003e1ce800700062dc408485cb27a61fa2004c009001d006600b839d127200fc50787050022000c072803300320014607928731c207b431498f08067007400b839d1272004400180332f7a00c45d698b117fd00ce00b8007299e62cc01988a705f200864268020803b005c1ce8939007e283c382940d0622039400e80190067001c27f8017007e000cc5988a7113e205c94c847b1772309a00ec007281a039427f8311007e00440018c0f31664a5423d40198a3a179c2e4805f2fbe110a00bc00705161a1c00180170e36006400e86fb0072229c40b884d00861474bf480e509fe2634bf598090b922e3c8f197df02c205cc0c483070316111c225962f005e011415d83110066053c36d82af04c2031c26e83d903f601c46e993c111f6236c4c0804b11962d541b3404581ca0fc42888a6d05f20082021c01d0072229400c80170d0e000c021940d008a01dc02e40458d0e000c5da8065010a327401d4043800e007401c889f2532006400180e5008601140398bb9176901164e992ed15b9010e00380e5003a00e444f929900320aec5dc800d8df6000c5da800d16f500ce188871b0e063274b2586992816612c05380b7246a460447d803303e100760018019272e005c0038afd16160dac00e8b2b0b720f6c0b58aad281a039450b829925da120c9108659108e26ac34c8b3a803b5fa40018b0b15fa1a1c0728a17003a2ab418882770df21d0c453881708f654bc59d401d8df21d0cc0c889e8033005c00380030116039400e80192f822caa019c62902d9007604580e50186005c00186fb0072229c44f88a9102e4a643b097c1003a10749638adc803b001c07284ff00020fec00f80c30e361a1c00186a5087618a4a38801d0baa15c40b6870300fe11ec613401d800e13fc00083fb17a6000c2d985b9060630b405380b307f21294613841b0e06068200bc00700220a2c3438003164626cc4db80050df600e4453889f1152205c42692990ec200745d680c301160d6c0008ad501ca1a9427f843b0d7a18a4128801717fe08b4be5401d8df600440018b71000e1a1c1e6805515aa054c03040118df21a1c003874311521d84008940d003900c6b3796c9000a0802008c539000a0042010c00330ce4d9435286a10c5200564ed8aea80231be43438011000e1d0c4528825073a24e4507801509f613fc07280bb0d36) (ReplayFast.packedGroup 6 0x89425580491baa4462007c007001a00240018b4701862bc45cc87030002007c1fb894718ae08940079283046e5fecc3d83c7190a5c6c100400fa1e243bc82c90f50692174c2e78f2521ee43cc87c926703121384a6b400d800600240618af10e821c0c398843d001a2a8423f826d018600240018b47190a54b45788b9901021d042ab8001003e4db400780bf2ba659dc65781950f7a1dc40b081792546079c2ac9432801f1d04a6b8dcd02f20eec17a400d8e42592c34c954b17a6597402b80b3016e001402482b88013001c00c800f0a2e62cc4538817114a005c2c3800d0012000c00d8aad02f62afc01081e32af2005200dc00f3166229c3e080170006019437c8587001a0024343801b05b6205401d842b01025d8c190894310e2312c9ba8c0e80371a9400c800f0a2e62cc44f9299114a2094453884d102e1be400b80090d0e1cdc0018703004255e400d86bd30ce0394530975b0836631429a852f0ae21734beb91ed02c2196c01187090e362234591832116e1008e0898735080601c405c81948037005c00680090006014c17d830f13b6006a010c703001e593c46a83b901c90066c5988a5001e145c00b85870012000c00c8a49102a18fc187801b83c62a6a00cc6293166229c42688a5001e145c00b8587001a000c6f08aad02f62afc31f81e315d5005e00b800f000e003400c83f111b205840d640198032005c0078007073a003400480030002101c4c594ff27c62c0caf08039035a3a440b094c50c35006600780070b720e7400680090006101400f833113160fc40d6938f02d61ef45358cf313a65b7cc604017800e003c2c3800d000604242e580250dbe005c0e6801f0512262c1f884f71759005e00785870b9604241ce8a0f001a00ac2d880170002006a00bc005073a0fc41a382010081003e0068003001e262c00b802300420034001898b00120ce437d932d3202229c44f87b70f82486c013953119e6274c5ac80d90bd201d400c4027801a00240018a3700e629aa010c00d0006262c00380090042292401287050bce00e4c0494ce8043000c01086f9161660c457e4021801a000c4c580070e0a00844e98b5931660dec4538bad0f82179c438821900710086382800d0006262c01085e7063e600a010c3cf001a0fc4001898b000a45ec0038003120e15cc1938b70802f002400180451769003e003800d000600041fd800f002e009c0108add16f62cac17d837b226212345ff4021800e003400187c70d4e039427f8927155a12340104027802e001c004800315122924012848d0f8d005e00380090006005c54497c10049005e00797cf114e213400083f7000e00343438003002e05e435388fd2a0203942d984ff124e32f42b88573123a2b54572821f023d005e00797cf114e21343e087b700020fec00f8081000e00340018add139a27445bd82fb11e663042f496bd1bc2249c834824d0182073cacf400f800e000c007802507a2005c0108b7b06f62ffa012c00900060c3c1bd8a8080431a9c072800107ee0034513966f2a5a044c003800d0012000cc598373114e016c010401780062c8c1bd8afc801f00041fb871b001e5f04006800900062b7454486a505f60f4437c9293165618a4088400f80020fec00f8741001a002400183752f822b7454482fb07a22cac24686e702dd003606180090006003c9968025001a001400b8007005616bc2e58a9727a6009c259962127fd009eb2a8d8501d2056a00bc00d004a030c0048003001e4cb434380e5000e13fc3a4889f1152486c3b0801716ee04c4013816125e64cb45408bad27e62c8a013c1a509c2041a00bc00701860024001800f265a1a1c072874911521d8444f921b09fe0034002802521122a5c2e5810b205a4bcc0d18a81175a54c4591400d800e000c00786f9004a030c004932d3202229444f921b004e003418b80170a5200d420383d9006600f201ac31707ee1cbc06382ed2b0255e4b4c4017804a003403e80270006003c37c80c300124cb4c80889f2436005a006c00d062a23ec06180090006003c996840105f2009c37c9901113e486c01280170a52086c00c862919dd00360138003001e1be40618009265a640444f921b114a009415d803d0096005c021852901ca00d4006404b8006003c37c80c300124cb4c80889f2436009401e88a50746046c20383d9006700cc01ac5b90069010e001800f0df2030c004932d3202227c90d8025007a009c453884d114a1a1c47d80170a52298400c80710d42101c10d83d90c521ae427d8a970b6600cc01ac10d010900ce5da95311511005e01e9397265a205410b801700ca07cc5da995b209d009e06180090006003c99680230df2640444f921b004a009c03d803d171e478c2e480c703124c0c17940278006003c37c80c300124cb4c80889f243600f4001800f0a3a030c004932d00461be4c8088a7102e1c6c34386b12fd22e3c8f185c901ca05cc0c4817709fe2c3428f802f115e1a743818cb702e20d7439694f311c900960e681d503ae001c20180252fd6030c0048003001e4cb437c9901113e4a640198bb50b72019428b843f25e22f140728571004d00ce06180090006003c99686f902aa2a24c188b7a804f086c5308647010d009606180090006003c9968007039a1a1c37c9901113e486c4e58a81175a2c8c12f86df2a62))) (q (ReplayFast.packedGroup 5 0x2f4428a86ff0bbe1a3c5cc40118012000c5a38bd106461cf40078c3300a216bc00586ff001a306434285ef2d9e4feca0680bb0412106c2b1847315e2058421883e124f600b43f687eb29724cc464b86750bee315c314976e801f000c032800a801b0024001801117a2003c0068c3302d61564a19884b25f20054550940d15e2217c5cc4015800600240068c3300222f440b585592866212c97c8003001200346198011006e2f42008c00f000600240068c330016030c0408b9915e200041fd92c3154211fc13688e918ae5ef4954801d00c9003e004800300a203940068c330e36002c2f7806500021bb4246855907f65824046400d8012000cbf497c100a1002e007840507f60024001800d17a22e641ee80110ab2002c03785cb1fc24aec014400b800600240068bd1173200446198007001e31440288a61002a160c205843900160a7200ac003001200345e88b99002230cc003800f080201446288703128e5c6c62b8629002a0a74a06826f1541004600784050012000c00680510b5e004200ac00300122e6400782f9001a2f44578835104e6185a007c003001200340288c51002a005c5a3870117a20c8c007940d265a5bbc62b85e10d2e2a84137873d003230643888c9704521fac61993f30d6205844754019801a00240018051001e503400b8b4715422f440038a1b2fd230ca00bc0090006314400680510d2e00543819571001e0e74507806306c600bc3758096802b0024001800d17a20144007940d154209bc628869714c200545a380630416001c2848b99053a30cc2d7889b0b9200aa00ac00900060034028800f281a0ce400a820f000e0024001800d17a20144a068aa107960c8c1378c510d2e522c4578c32802b003c001800918a2003402886470e062f24a0683392e862f4455083cb064609bc34b8007291630cc2d786670581003e004800318a20034028869714c22f443818af1001e1424b25864704160f84550932d2c9e2d1c2568884801f00240018c51001a0144530800f073a01c41a880b9002a11fc9969638802b00241a88003001a014462892c1120619d413c82af1866145c004800318a200fc5a3800d0e022f44191964b15e21cf43818b99325e315c2f093212d4a11043b78a33069218a4410973d2c61003e20383f1001b00240018c510e0628a45128741018602045cc8af1001a0ce41ce803f008e018c1968001154211fcc7d804f07f609b400f8c570c2e0894317863121de11f482c400d801a0fec000400d801a000c00480c315e22e64003800f08fe1a64aa58bd304f6022c02b972f2cba02cc05b80e5126647d41e3823d09fe315c1fb86e52eda) (q (ReplayFast.packedGroup 2 0x3460c85df0a8a2e62000c0090006003460c800f000e15cc1ce8a0f018600c4000813308fe0014037978e801f0024001800d1832002c5a3800f186600443538b9901ca001c38a832109fe14542b993bb0cbe27ba008c00900062f440088aa1168e00543f5953107ba2e6200ac00300122d1c0068c190016) (ReplayFast.packedGroup 0 0x4c004800300022f4400586fd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37365 : (runProg 6 (evenMask 217) (s37365,get4 s37365 0) p37365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h64 h78 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s37365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7295,(R u1 Z4 1)⟩,⟨Z895,(R Z4688 u126 126),Z895,Z895⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5796 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2599,Z6799,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z171 68),Z3828,(R Z7440 u46 46),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),(R Z5164 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6930,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,(R Z7584 u46 46),(R u65 Z418 65)⟩,⟨Z1198,Z5331,Z1198,Z1198⟩,⟨Z2046,Z6282,Z2046,Z2046⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7051,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4419 u127 127),(R Z7739 u94 94),(R u78 Z679 78)⟩,⟨Z1362,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1362,Z1362⟩,⟨(R u124 Z2276 124),(R Z6550 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3413,Z7193,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,Z7344,(R u65 Z27 65)⟩,⟨Z930,(R (R Z4719 u120 120) u127 127),Z930,Z930⟩,⟨(R u42 Z1729 42),(R (R Z5822 u112 112) u127 127),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2661,(R Z6843 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R Z7464 u46 46),(R u65 Z218 65)⟩,⟨Z1103,(R (R Z5192 u126 126) u127 127),Z1103,Z1103⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z6956,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R Z4286 u112 112),(R Z7633 u94 94),Z493⟩,⟨(R u57 Z1239 57),(R Z5388 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7089,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4592,(R Z7772 u46 46),(R u15 Z707 15)⟩,⟨(R u124 Z1436 124),(R Z5531 u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2334,(R Z6616 u46 46),Z2334,Z2334⟩,⟨Z3493,Z7218,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7371,Z88⟩,⟨(R u4 Z973 4),Z5080,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1789,Z1789⟩,⟨(R u124 Z2700 124),(R Z6891 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z289 15),Z4122,Z7499,(R u15 Z289 15)⟩,⟨Z1135,(R Z5228 u112 112),Z1135,Z1135⟩,⟨Z1968,Z6178,Z1968,Z1968⟩,⟨(R Z2885 u64 64),Z6987,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4322 u91 91),Z7675,(R u4 Z560 4)⟩,⟨Z1293,(R Z5411 u127 127),Z1293,Z1293⟩,⟨Z2210,(R Z6410 u94 94),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7132 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4634 u120 120),Z7810,(R u15 Z723 15)⟩,⟨(R Z1495 u94 94),(R Z5573 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2413,(R Z6694 u46 46),Z2413,Z2413⟩,⟨Z3540,Z7242,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,Z7418,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z5106,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5966,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6912,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4175 u120 120),(R (R Z7527 u46 46) u94 94),(R u4 Z353 4)⟩,⟨Z1166,(R (R Z5296 u112 112) u126 126),Z1166,Z1166⟩,⟨(R u103 Z2012 103),Z6224,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2936 121),(R Z7023 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R (R Z4367 u91 91) u127 127),(R Z7708 u46 46),Z599⟩,⟨(R Z1335 u94 94),(R (R Z5450 u91 91) u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,Z6482,Z2233,Z2233⟩,⟨Z3337,Z7175,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4659 u112 112) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R Z5686 u127 127),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6750,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3583,Z7262,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,Z7299,(R u1 Z10 1)⟩,⟨Z903,(R Z4694 u120 120),Z903,Z903⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨Z2608,Z6809,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3833,(R Z7447 u94 94),Z175⟩,⟨Z1070,(R Z5171 u127 127),Z1070,Z1070⟩,⟨(R Z1893 u39 39),Z6046,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2756 53),(R Z6936 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R Z7592 u94 94),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),(R Z5338 u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2055 u39 39),Z6298,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2999,Z7071,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z685 78),(R Z4487 u112 112),(R Z7748 u94 94),(R u78 Z685 78)⟩,⟨Z1394,(R (R Z5495 u91 91) u120 120),Z1394,Z1394⟩,⟨Z2310,Z6570,Z2310,Z2310⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7353 u94 94),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4731 u126 126) u127 127),Z940,Z940⟩,⟨Z1744,(R Z5828 u120 120),Z1744,Z1744⟩,⟨Z2666,Z6853,Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),Z3878,(R Z7470 u46 46),(R Z249 u14 14)⟩,⟨Z1115,(R Z5201 u112 112),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z6126,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6967 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4292,(R Z7643 u94 94),(R u15 Z512 15)⟩,⟨(R u57 Z1250 57),(R Z5395 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2145 42),Z6354,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7107,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4604,Z7784,(R u15 Z711 15)⟩,⟨Z1449,(R Z5555 u120 120),Z1449,Z1449⟩,⟨Z2345,Z6634,Z2345,Z2345⟩,⟨Z3500,Z7224,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,Z7395,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z5087 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1797 103),(R Z5855 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2715 u120 120),Z6898,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u103 Z323 103),Z4134,Z7507,(R u103 Z323 103)⟩,⟨Z1151,(R Z5254 u120 120),Z1151,Z1151⟩,⟨Z1972,Z6190,Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z6992 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4340 u91 91),(R Z7688 u94 94),(R u4 Z566 4)⟩,⟨Z1300,(R Z5419 u91 91),Z1300,Z1300⟩,⟨Z2216,Z6426,Z2216,Z2216⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7141 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4643 u126 126),(R Z7819 u46 46),(R u15 Z729 15)⟩,⟨Z1499,(R Z5579 u126 126),Z1499,Z1499⟩,⟨(R u103 Z2438 103),Z6717,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3548,(R Z7248 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7424 u94 94),(R u4 Z158 4)⟩,⟨Z1018,(R Z5113 u126 126),Z1018,Z1018⟩,⟨(R u4 Z1838 4),Z5982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6917,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4184 u126 126),(R Z7557 u46 46),(R u68 Z367 68)⟩,⟨Z1174,(R Z5305 u126 126),Z1174,Z1174⟩,⟨(R u103 Z2021 103),Z6238,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2940 121),(R Z7032 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4388,(R Z7719 u46 46),(R u15 Z614 15)⟩,⟨(R Z1339 u94 94),(R Z5475 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,Z6498,Z2238,Z2238⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4667 u112 112) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,(R Z5694 u120 120),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,Z7269,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7304,(R u1 Z15 1)⟩,⟨Z913,(R Z4703 u126 126),Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5807 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,Z6821,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z182 1),Z3840,(R Z7451 u94 94),(R u1 Z182 1)⟩,⟨Z1087,(R Z5179 u120 120),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R Z6062 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z6940,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,(R Z4248 u126 126),(R Z7601 u46 46),Z436⟩,⟨(R u96 Z1210 96),Z5358,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6310 u94 94),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7077,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4499 u120 120),(R Z7756 u94 94),(R u78 Z693 78)⟩,⟨(R (R Z1417 u32 32) u60 60),(R (R Z5501 u91 91) u126 126),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R Z2320 u46 46),(R Z6588 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3465,Z7204,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,(R (R Z7358 u46 46) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z950,(R Z5066 u112 112),Z950,Z950⟩,⟨(R Z1762 u106 106),(R (R Z5834 u120 120) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,(R Z6870 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R Z254 u14 14),Z3882,Z7476,(R Z254 u14 14)⟩,⟨(R Z1124 u94 94),(R Z5210 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1959,Z6146,Z1959,Z1959⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6976,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4306 u126 126),(R (R Z7648 u46 46) u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R u121 Z1271 121),(R (R Z5399 u112 112) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6374,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7115,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4616 u126 126),(R Z7792 u46 46),(R u15 Z715 15)⟩,⟨Z1470,(R Z5562 u120 120),Z1470,Z1470⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6658 u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3506,Z7231,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,Z7402,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z5094 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),(R (R Z5862 u126 126) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4158,Z7513,(R u4 Z339 4)⟩,⟨Z1156,(R Z5278 u112 112),Z1156,Z1156⟩,⟨Z1976,Z6202,Z1976,Z1976⟩,⟨(R u57 Z2928 57),(R Z6998 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4346 u91 91),(R (R Z7693 u46 46) u94 94),(R u68 Z581 68)⟩,⟨Z1313,(R Z5425 u91 91),Z1313,Z1313⟩,⟨Z2222,Z6440,Z2222,Z2222⟩,⟨(R Z3234 u64 64),Z7160,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4647 u127 127),(R Z7837 u46 46),(R u15 Z767 15)⟩,⟨Z1518,(R (R Z5586 u126 126) u127 127),Z1518,Z1518⟩,⟨Z2463,Z6722,Z2463,Z2463⟩,⟨Z3568,(R Z7252 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,Z7429,(R u68 Z163 68)⟩,⟨(R u53 Z1033 53),(R Z5134 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),Z5998,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z6922 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R Z7568 u94 94),(R u68 Z379 68)⟩,⟨Z1178,(R (R Z5312 u126 126) u127 127),Z1178,Z1178⟩,⟨(R u103 Z2025 103),(R Z6254 u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2944 121),Z7041,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4395 u112 112),(R Z7727 u46 46),(R u78 Z631 78)⟩,⟨Z1347,(R (R Z5480 u91 91) u127 127),Z1347,Z1347⟩,⟨Z2242,(R Z6518 u46 46),Z2242,Z2242⟩,⟨Z3359,Z7183,Z3359,Z3359⟩⟩,⟨⟨Z879,(R (R Z4671 u112 112) u127 127),Z879,Z879⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5700 u126 126),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2572,Z6781,Z2572,Z2572⟩,⟨Z3596,Z7275,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7332,(R u65 Z22 65)⟩,⟨Z917,(R Z4708 u127 127),Z917,Z917⟩,⟨Z1706,(R (R Z5816 u126 126) u127 127),Z1706,Z1706⟩,⟨Z2639,Z6826,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R Z7457 u46 46),(R u65 Z208 65)⟩,⟨Z1098,(R Z5185 u126 126),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),Z6944,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4254 u91 91),Z7618,(R Z461 u14 14)⟩,⟨(R u96 Z1219 96),Z5382,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6322,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7083,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4509 u127 127),(R Z7761 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1431 96),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2325,Z6602,Z2325,Z2325⟩,⟨Z3477,Z7213,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,Z7365,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R Z5073 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,(R (R Z5842 u112 112) u127 127),Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z6879 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z269 78),Z3886,(R Z7483 u46 46),(R u78 Z269 78)⟩,⟨(R Z1128 u94 94),(R Z5216 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1964,Z6160,Z1964,Z1964⟩,⟨(R Z2880 u64 64),Z6980,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4310 u127 127),Z7662,(R u4 Z551 4)⟩,⟨Z1288,(R Z5406 u126 126),Z1288,Z1288⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7124 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4620 u127 127),Z7801,(R u15 Z719 15)⟩,⟨Z1484,(R Z5567 u112 112),Z1484,Z1484⟩,⟨(R u15 Z2405 15),(R Z6674 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3534,Z7235,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,Z7411,(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),(R (R Z5098 u91 91) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6908,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4164 u112 112),Z7520,(R u4 Z346 4)⟩,⟨Z1161,(R Z5288 u120 120),Z1161,Z1161⟩,⟨(R u103 Z2008 103),Z6214,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2932 121),(R Z7005 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4355 u91 91) u120 120),Z7700,(R u68 Z589 68)⟩,⟨Z1322,(R (R Z5430 u91 91) u127 127),Z1322,Z1322⟩,⟨Z2226,Z6462,Z2226,Z2226⟩,⟨Z3321,(R Z7167 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z4652 u112 112),(R Z7849 u46 46),Z811⟩,⟨Z1553,(R Z5679 u127 127),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z6728,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,Z7257,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R Z7434 u94 94),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R Z5158 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z6014 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6926,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4208,Z7575,(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5323 u91 91) u120 120),Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z6266,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7047,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4414 u126 126),(R Z7735 u94 94),(R u78 Z635 78)⟩,⟨Z1355,(R (R Z5486 u91 91) u126 126),Z1355,Z1355⟩,⟨Z2249,(R Z6534 u94 94),Z2249,Z2249⟩,⟨Z3378,Z7189,Z3378,Z3378⟩⟩,⟨⟨Z888,Z4676,Z888,Z888⟩,⟨(R u96 Z1640 96),(R (R Z5707 u126 126) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2582,Z6790,Z2582,Z2582⟩,⟨Z3603,(R Z7287 u46 46),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7296,(R u1 Z7 1)⟩,⟨Z897,(R Z4690 u127 127),Z897,Z897⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5798 u112 112) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2602,Z6800,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3829,Z7441,(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),(R Z5165 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z6034,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6933,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z421 65),(R Z4228 u112 112),Z7586,(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),Z5332,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2047,Z6284,Z2047,Z2047⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7053,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4420 u127 127),(R Z7742 u94 94),(R u78 Z680 78)⟩,⟨Z1363,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1363,Z1363⟩,⟨(R u124 Z2278 124),(R (R Z6554 u46 46) u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3415,Z7194,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7347,(R u65 Z28 65)⟩,⟨Z932,(R (R Z4720 u120 120) u127 127),Z932,Z932⟩,⟨Z1735,(R Z5824 u120 120),Z1735,Z1735⟩,⟨Z2662,(R Z6845 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z219 65),Z3875,Z7465,(R u65 Z219 65)⟩,⟨Z1105,(R Z5193 u91 91),Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z6114,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),Z6960,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4287 u112 112),Z7637,(R u15 Z499 15)⟩,⟨(R u57 Z1242 57),(R Z5389 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7091 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4596 u112 112),Z7773,(R u15 Z708 15)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5551,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2336,Z6618,Z2336,Z2336⟩,⟨Z3495,Z7220,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,Z7375,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z5081 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1790 u39 39),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2701 124),Z6892,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u15 Z295 15),Z4126,Z7501,(R u15 Z295 15)⟩,⟨Z1137,(R Z5231 u120 120),Z1137,Z1137⟩,⟨Z1969,Z6182,Z1969,Z1969⟩,⟨(R u57 Z2914 57),(R Z6988 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4324 u91 91),(R Z7678 u46 46),(R u4 Z561 4)⟩,⟨Z1294,(R (R Z5413 u120 120) u126 126),Z1294,Z1294⟩,⟨Z2211,Z6414,Z2211,Z2211⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7133 u46 46) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4636 u120 120),(R Z7812 u46 46),(R u15 Z724 15)⟩,⟨(R Z1496 u94 94),(R Z5575 u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2414 15),Z6702,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3543,(R Z7244 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3782,Z7420,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z5107,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5970,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R Z6913 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4181 u126 126),(R Z7528 u94 94),(R u68 Z361 68)⟩,⟨Z1167,(R (R Z5297 u112 112) u127 127),Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z6226,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2937 121),Z7024,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4368 u91 91) u127 127),Z7709,(R u15 Z611 15)⟩,⟨(R Z1336 u94 94),(R (R Z5452 u91 91) u126 126),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2235,Z6484,Z2235,Z2235⟩,⟨Z3339,Z7176,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4660 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R (R Z5689 u112 112) u120 120),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6755,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3585,Z7263,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7300,(R u1 Z12 1)⟩,⟨Z905,(R Z4696 u120 120),Z905,Z905⟩,⟨(R u1 Z1663 1),(R Z5803 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6813,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3835,(R Z7448 u94 94),(R u1 Z176 1)⟩,⟨Z1076,(R (R Z5174 u112 112) u120 120),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6050,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),Z6937,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4238 u120 120),(R (R Z7593 u46 46) u94 94),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),(R Z5339 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨(R u57 Z3010 57),(R Z7072 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4488 u112 112),(R (R Z7750 u46 46) u94 94),(R u78 Z687 78)⟩,⟨Z1396,(R (R Z5497 u91 91) u126 126),Z1396,Z1396⟩,⟨(R Z2316 u46 46),Z6578,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,(R Z7198 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7354 u94 94),(R u65 Z32 65)⟩,⟨Z941,(R (R Z4732 u126 126) u127 127),Z941,Z941⟩,⟨Z1750,(R Z5830 u126 126),Z1750,Z1750⟩,⟨Z2667,Z6857,Z2667,Z2667⟩⟩,⟨⟨(R Z250 u14 14),Z3879,Z7471,(R Z250 u14 14)⟩,⟨Z1118,(R Z5206 u126 126),Z1118,Z1118⟩,⟨(R Z1950 u46 46),(R Z6130 u94 94),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2821 53),Z6971,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,Z4293,(R Z7644 u94 94),Z517⟩,⟨(R u57 Z1253 57),(R Z5396 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2150 42),Z6358,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z3092 124),(R Z7108 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4608 u120 120),(R Z7787 u46 46),(R u15 Z712 15)⟩,⟨Z1450,(R Z5557 u126 126),Z1450,Z1450⟩,⟨Z2346,(R Z6638 u46 46),Z2346,Z2346⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,Z7399,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5088 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1802 103),(R Z5856 u127 127),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2721 53),Z6899,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4143,Z7509,(R Z328 u79 79)⟩,⟨Z1153,(R Z5256 u126 126),Z1153,Z1153⟩,⟨Z1973,(R Z6194 u94 94),Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R Z6995 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4342 u91 91) u112 112),(R Z7690 u94 94),(R u68 Z574 68)⟩,⟨Z1302,(R Z5422 u91 91),Z1302,Z1302⟩,⟨Z2217,Z6430,Z2217,Z2217⟩,⟨(R Z3183 u46 46),Z7142,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4644 u126 126),(R Z7827 u46 46),(R u15 Z731 15)⟩,⟨Z1505,(R Z5580 u127 127),Z1505,Z1505⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6718,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3550,(R Z7249 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,Z7425,(R u68 Z160 68)⟩,⟨Z1023,(R Z5114 u127 127),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5986,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6919,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4186 u127 127),Z7558,(R u68 Z372 68)⟩,⟨Z1175,(R Z5306 u127 127),Z1175,Z1175⟩,⟨(R u103 Z2022 103),Z6242,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2941 121),Z7034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4392,Z7720,(R u15 Z615 15)⟩,⟨(R Z1340 u94 94),(R Z5476 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2239,Z6502,Z2239,Z2239⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩,⟨⟨Z859,(R (R Z4668 u112 112) u126 126),Z859,Z859⟩,⟨(R u15 Z1572 15),(R Z5696 u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6761,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,Z7270,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7305,(R u1 Z18 1)⟩,⟨Z914,(R Z4704 u126 126),Z914,Z914⟩,⟨(R u65 Z1692 65),(R Z5809 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6823,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3841,Z7453,(R u65 Z202 65)⟩,⟨Z1088,(R Z5181 u126 126),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6070,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2761 53),Z6941,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,(R Z4250 u127 127),Z7602,Z440⟩,⟨Z1211,(R Z5359 u120 120),Z1211,Z1211⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨(R u57 Z3014 57),(R Z7078 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4500 u120 120),(R Z7757 u94 94),(R u78 Z696 78)⟩,⟨(R Z1418 u60 60),(R (R Z5502 u91 91) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2321,Z6590,Z2321,Z2321⟩,⟨Z3470,(R Z7205 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3724,(R Z7359 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,Z5068,Z956,Z956⟩,⟨(R Z1763 u106 106),(R (R Z5837 u126 126) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,Z6871,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z262 78),Z3883,Z7477,(R u78 Z262 78)⟩,⟨Z1125,(R Z5213 u91 91),Z1125,Z1125⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨Z2865,Z6977,Z2865,Z2865⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4307 u126 126),(R Z7649 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5401 u112 112) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6378,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3098 124),Z7119,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4617 u127 127),Z7794,(R u15 Z716 15)⟩,⟨Z1471,(R Z5564 u126 126),Z1471,Z1471⟩,⟨Z2401,(R Z6660 u46 46),Z2401,Z2401⟩,⟨Z3527,Z7232,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3760,Z7405,(R u4 Z143 4)⟩,⟨(R u4 Z990 4),(R (R Z5095 u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R Z5864 u120 120) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6905,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4160,Z7516,(R u4 Z340 4)⟩,⟨Z1157,(R Z5283 u126 126),Z1157,Z1157⟩,⟨(R u103 Z2004 103),Z6206,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2929 57),(R Z6999 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4352 u91 91),(R Z7694 u94 94),(R u68 Z583 68)⟩,⟨Z1314,(R Z5426 u91 91),Z1314,Z1314⟩,⟨Z2223,Z6442,Z2223,Z2223⟩,⟨(R Z3235 u64 64),Z7161,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4648 u127 127),(R Z7838 u46 46),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5673 u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,Z6725,Z2472,Z2472⟩,⟨Z3570,(R (R Z7253 u46 46) u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,(R Z7430 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z5136 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z6002,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6923,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,(R Z4194 u91 91),Z7572,Z384⟩,⟨Z1179,(R Z5313 u91 91),Z1179,Z1179⟩,⟨(R u103 Z2026 103),Z6258,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2945 121),Z7042,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4396 u112 112),(R Z7728 u46 46),(R u78 Z632 78)⟩,⟨Z1348,(R (R Z5481 u91 91) u112 112),Z1348,Z1348⟩,⟨(R u42 Z2243 42),Z6522,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3373,(R Z7184 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z882,(R (R Z4672 u112 112) u127 127),Z882,Z882⟩,⟨(R u96 Z1637 96),(R Z5701 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2573,(R Z6783 u94 94),Z2573,Z2573⟩,⟨Z3599,(R Z7279 u46 46),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7334,(R u65 Z24 65)⟩,⟨Z919,(R (R Z4714 u120 120) u126 126),Z919,Z919⟩,⟨Z1712,(R Z5817 u112 112),Z1712,Z1712⟩,⟨Z2649,Z6834,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3866,Z7458,(R u65 Z212 65)⟩,⟨Z1099,(R Z5186 u127 127),Z1099,Z1099⟩,⟨(R u117 Z1917 117),(R Z6086 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R Z6949 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4256 u91 91),(R Z7619 u46 46),(R u78 Z472 78)⟩,⟨(R u96 Z1222 96),(R Z5383 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7085 u94 94),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4510 u127 127),(R (R Z7763 u46 46) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1432 96),Z5523,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2328,Z6606,Z2328,Z2328⟩,⟨Z3488,Z7215,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R Z7366 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),Z5074,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1779,(R (R Z5843 u112 112) u120 120),Z1779,Z1779⟩,⟨(R Z2691 u60 60),Z6884,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z274 78),Z3954,(R Z7484 u46 46),(R u78 Z274 78)⟩,⟨Z1129,(R (R Z5218 u91 91) u120 120),Z1129,Z1129⟩,⟨Z1965,Z6162,Z1965,Z1965⟩,⟨(R Z2881 u64 64),(R Z6982 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4312 u127 127),(R Z7663 u46 46),(R u4 Z554 4)⟩,⟨Z1289,(R Z5407 u127 127),Z1289,Z1289⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7126,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4624 u112 112),Z7803,(R u15 Z720 15)⟩,⟨Z1485,(R (R Z5568 u112 112) u120 120),Z1485,Z1485⟩,⟨Z2407,Z6678,Z2407,Z2407⟩,⟨Z3536,Z7236,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3775,Z7412,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R (R Z5100 u91 91) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5954,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6909,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,(R Z7522 u94 94),(R u4 Z347 4)⟩,⟨Z1162,(R Z5290 u126 126),Z1162,Z1162⟩,⟨(R u103 Z2009 103),(R Z6218 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2933 121),Z7006,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4362 u91 91) u126 126),(R Z7701 u46 46),(R u68 Z590 68)⟩,⟨Z1328,(R Z5445 u91 91),Z1328,Z1328⟩,⟨Z2228,Z6470,Z2228,Z2228⟩,⟨Z3323,(R Z7168 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4653 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,(R Z5680 u112 112),Z1564,Z1564⟩,⟨(R Z2479 u64 64),(R Z6738 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,Z7259,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7435,(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z5159,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6018,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),Z6927,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4218,Z7576,(R u1 Z395 1)⟩,⟨Z1186,(R (R Z5325 u91 91) u126 126),Z1186,Z1186⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7048,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,(R Z4415 u126 126),(R Z7736 u94 94),Z644⟩,⟨Z1358,(R (R Z5487 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u42 Z2253 42),(R Z6538 u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3380,Z7190,Z3380,Z3380⟩⟩,⟨⟨Z891,(R Z4678 u120 120),Z891,Z891⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5789 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2583,(R Z6796 u94 94),Z2583,Z2583⟩,⟨Z3613,(R Z7288 u46 46),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7297 u94 94),(R u1 Z8 1)⟩,⟨Z899,(R Z4692 u127 127),Z899,Z899⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5800 u112 112) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2605,Z6801,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z173 68),Z3830,Z7442,(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z5168 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z6038,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z6934,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4233,(R Z7588 u94 94),(R u65 Z422 65)⟩,⟨(R Z1204 u32 32),(R Z5333 u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2050,Z6286,Z2050,Z2050⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7068,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4480,(R (R Z7744 u46 46) u94 94),(R u78 Z682 78)⟩,⟨Z1364,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1364,Z1364⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6560 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3417,Z7195,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z7350,(R u65 Z29 65)⟩,⟨Z935,(R (R Z4729 u126 126) u127 127),Z935,Z935⟩,⟨Z1739,(R Z5826 u126 126),Z1739,Z1739⟩,⟨Z2663,Z6851,Z2663,Z2663⟩⟩,⟨⟨Z225,Z3876,Z7466,Z225⟩,⟨Z1108,Z5194,Z1108,Z1108⟩,⟨(R Z1946 u46 46),Z6118,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6961 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4288 u112 112),Z7640,(R u15 Z500 15)⟩,⟨(R u57 Z1244 57),(R Z5390 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7095,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4600,Z7782,(R u15 Z709 15)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5552 u112 112),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2342,Z6622,Z2342,Z2342⟩,⟨Z3496,Z7221,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,Z7385,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z5083,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1792 103),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u124 Z2706 124),Z6895,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z304 u39 39),Z4127,(R Z7502 u94 94),(R Z304 u39 39)⟩,⟨Z1141,(R Z5233 u126 126),Z1141,Z1141⟩,⟨Z1970,Z6186,Z1970,Z1970⟩,⟨(R u57 Z2917 57),Z6989,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4336 u91 91),Z7679,(R u4 Z563 4)⟩,⟨Z1296,(R (R Z5414 u120 120) u127 127),Z1296,Z1296⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z7134 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4641 u126 126),(R Z7813 u46 46),(R u15 Z725 15)⟩,⟨(R Z1497 u94 94),(R Z5576 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2417 15),Z6714,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3546,Z7245,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,Z7421,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z5108 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5974,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z6914,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4182 u126 126),(R Z7535 u46 46),(R u68 Z365 68)⟩,⟨Z1169,(R Z5302 u127 127),Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z6234,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2938 121),(R Z7027 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4376,Z7716,(R u15 Z612 15)⟩,⟨(R Z1337 u94 94),(R (R Z5453 u91 91) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨Z3341,Z7177,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4665 u112 112) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),(R (R Z5691 u112 112) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6758,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3586,Z7266,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7301,(R u1 Z13 1)⟩,⟨Z908,(R Z4701 u126 126),Z908,Z908⟩,⟨(R u1 Z1672 1),(R Z5805 u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z6814 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R (R Z7449 u46 46) u94 94),(R u1 Z180 1)⟩,⟨Z1079,(R (R Z5176 u112 112) u126 126),Z1079,Z1079⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z6938,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4240 u120 120),(R Z7595 u94 94),(R u65 Z430 65)⟩,⟨(R Z1208 u32 32),(R Z5356 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2057 103),Z6306,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z3011 57),Z7073,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4493,(R Z7754 u94 94),(R u78 Z689 78)⟩,⟨(R Z1415 u32 32),(R (R Z5498 u91 91) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2318 u46 46),Z6582,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3430,Z7199,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7356 u94 94),(R u65 Z33 65)⟩,⟨Z942,(R Z5058 u91 91),Z942,Z942⟩,⟨(R Z1760 u106 106),(R Z5831 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,Z6861,Z2669,Z2669⟩⟩,⟨⟨Z251,Z3880,Z7472,Z251⟩,⟨Z1121,(R Z5207 u127 127),Z1121,Z1121⟩,⟨Z1954,Z6134,Z1954,Z1954⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6972 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4295,(R Z7646 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨(R u121 Z1268 121),(R Z5397 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2151 42),(R Z6362 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7112,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4614 u126 126),Z7788,(R u15 Z713 15)⟩,⟨Z1461,(R Z5558 u127 127),Z1461,Z1461⟩,⟨Z2347,Z6646,Z2347,Z2347⟩,⟨Z3503,(R Z7228 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5090 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1803 103),(R (R Z5858 u120 120) u126 126),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2722 53),Z6901,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z4153,Z7510,Z334⟩,⟨Z1154,(R Z5257 u127 127),Z1154,Z1154⟩,⟨Z1974,Z6197,Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R Z6996 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4343 u91 91) u112 112),(R Z7691 u94 94),(R u68 Z577 68)⟩,⟨Z1305,(R Z5423 u91 91),Z1305,Z1305⟩,⟨Z2220,(R Z6434 u46 46),Z2220,Z2220⟩,⟨(R Z3232 u64 64),Z7158,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,(R Z4645 u127 127),(R Z7833 u46 46),Z758⟩,⟨Z1507,(R (R Z5582 u120 120) u126 126),Z1507,Z1507⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,⟨Z3563,(R Z7250 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,Z7426,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z5129,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5990 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6920,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4187 u127 127),(R Z7562 u46 46),(R u68 Z373 68)⟩,⟨Z1176,(R (R Z5308 u120 120) u126 126),Z1176,Z1176⟩,⟨(R u103 Z2023 103),Z6246,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2942 121),Z7037,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,(R Z4393 u112 112),(R Z7723 u46 46),Z618⟩,⟨Z1342,(R (R Z5477 u91 91) u120 120),Z1342,Z1342⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩,⟨⟨Z864,(R (R Z4669 u112 112) u127 127),Z864,Z864⟩,⟨(R u15 Z1573 15),(R Z5697 u127 127),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7273,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R Z7310 u94 94),(R u65 Z20 65)⟩,⟨Z915,(R Z4705 u127 127),Z915,Z915⟩,⟨(R u65 Z1694 65),(R (R Z5812 u120 120) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6824,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3854,Z7455,(R u65 Z206 65)⟩,⟨Z1090,(R Z5182 u127 127),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6074,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2762 53),(R Z6942 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4251 u127 127),Z7603,(R u42 Z450 42)⟩,⟨(R u96 Z1213 96),(R Z5361 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6316,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3015 57),Z7079,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4506 u126 126),(R (R Z7759 u46 46) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5504 u91 91) u120 120) u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2322,Z6592,Z2322,Z2322⟩,⟨Z3471,Z7206,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,Z7362,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R Z5071 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1764 u106 106),(R (R Z5839 u112 112) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z6874 u46 46),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R Z7479 u46 46),(R u78 Z263 78)⟩,⟨(R Z1126 u94 94),(R Z5214 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,(R Z6154 u46 46),Z1962,Z1962⟩,⟨Z2866,(R Z6978 u46 46),Z2866,Z2866⟩⟩,⟨⟨Z546,(R Z4308 u126 126),(R Z7656 u46 46),Z546⟩,⟨(R u121 Z1280 121),(R (R Z5402 u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6382,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 Z3102 124),Z7122,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4618 u127 127),Z7797,(R u15 Z717 15)⟩,⟨Z1472,(R Z5565 u127 127),Z1472,Z1472⟩,⟨Z2402,Z6662,Z2402,Z2402⟩,⟨Z3530,Z7233,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3761,(R Z7407 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R Z5096 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5865 u120 120) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2727 53),Z6906,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4162 u112 112),Z7517,(R u4 Z341 4)⟩,⟨Z1158,(R Z5284 u127 127),Z1158,Z1158⟩,⟨(R u103 Z2005 103),Z6210,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u121 Z2930 121),Z7003,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4353 u91 91) u120 120),(R Z7695 u94 94),(R u68 Z586 68)⟩,⟨Z1316,(R (R Z5427 u91 91) u120 120),Z1316,Z1316⟩,⟨Z2224,Z6450,Z2224,Z2224⟩,⟨Z3237,(R Z7163 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4650 u112 112),(R Z7843 u46 46),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5676 u120 120),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6726,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,(R Z7254 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,Z7431,(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R Z5137 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6006,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z6924,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z4198,Z7573,Z387⟩,⟨Z1180,(R Z5319 u91 91),Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z6260,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2946,(R Z7043 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z633 78),(R Z4408 u120 120),Z7730,(R u78 Z633 78)⟩,⟨Z1349,(R Z5482 u91 91),Z1349,Z1349⟩,⟨(R u42 Z2244 42),Z6524,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3375,Z7185,Z3375,Z3375⟩⟩,⟨⟨Z885,Z4673,Z885,Z885⟩,⟨(R u96 Z1638 96),(R (R Z5703 u120 120) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,⟨Z3601,Z7280,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,Z7337,(R u65 Z25 65)⟩,⟨Z924,(R (R Z4716 u120 120) u126 126),Z924,Z924⟩,⟨(R u42 Z1720 42),(R (R Z5819 u112 112) u120 120),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2658,Z6836,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3868,Z7459,(R u65 Z213 65)⟩,⟨Z1100,(R (R Z5188 u120 120) u126 126),Z1100,Z1100⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R (R Z2805 u120 120) u126 126),Z6950,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4258,(R Z7627 u46 46),(R u78 Z478 78)⟩,⟨(R Z1231 u120 120),Z5384,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2121 121),Z6330,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),Z7086,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4511 u127 127),(R Z7766 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5528 u120 120),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2330,Z6610,Z2330,Z2330⟩,⟨Z3489,Z7216,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3730,Z7367,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),Z5076,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1787 u39 39),(R (R Z5845 u112 112) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2692 u60 60),Z6885,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z277,(R Z3966 u126 126),Z7486,Z277⟩,⟨Z1132,(R (R Z5220 u91 91) u126 126),Z1132,Z1132⟩,⟨Z1966,Z6170,Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z6983,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),Z7673,(R u4 Z555 4)⟩,⟨Z1290,(R Z5408 u120 120),Z1290,Z1290⟩,⟨Z2204,Z6402,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7128 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4629,(R Z7804 u46 46),(R u15 Z721 15)⟩,⟨Z1487,(R (R Z5570 u112 112) u126 126),Z1487,Z1487⟩,⟨(R u15 Z2408 15),Z6682,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3538,(R Z7238 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,Z7414,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R Z5101 u91 91) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5958,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6910,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4169,(R Z7525 u94 94),(R u4 Z351 4)⟩,⟨Z1163,(R Z5291 u127 127),Z1163,Z1163⟩,⟨(R u103 Z2010 103),(R Z6220 u46 46),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4364 u91 91) u126 126),Z7702,(R u68 Z592 68)⟩,⟨Z1329,(R (R Z5447 u91 91) u112 112),Z1329,Z1329⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨Z3325,Z7170,Z3325,Z3325⟩⟩,⟨⟨Z833,(R Z4655 u112 112),Z833,Z833⟩,⟨(R u15 Z1565 15),(R Z5683 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6740,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3581,Z7260,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,Z7438,(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z5161 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6020,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R Z6928 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4220,(R Z7578 u94 94),(R u1 Z396 1)⟩,⟨Z1189,(R (R Z5326 u91 91) u127 127),Z1189,Z1189⟩,⟨Z2042,Z6274,Z2042,Z2042⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7049 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z645,(R Z4416 u126 126),(R (R Z7737 u46 46) u94 94),Z645⟩,⟨Z1359,(R (R Z5488 u91 91) u112 112),Z1359,Z1359⟩,⟨(R u42 Z2255 42),(R Z6542 u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨Z892,(R Z4679 u120 120),Z892,Z892⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5794 u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2585,Z6797,Z2585,Z2585⟩,⟨Z3620,Z7290,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7298,(R u1 Z9 1)⟩,⟨Z901,(R Z4693 u120 120),Z901,Z901⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5801 u112 112) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2607,Z6803,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3832,(R Z7444 u94 94),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z5170 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z6042,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z6935,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R Z7591 u94 94),(R u65 Z424 65)⟩,⟨Z1205,(R Z5336 u120 120),Z1205,Z1205⟩,⟨(R Z2052 u39 39),Z6294,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4484,(R Z7745 u94 94),(R u78 Z683 78)⟩,⟨Z1367,(R Z5494 u91 91),Z1367,Z1367⟩,⟨Z2295,(R Z6562 u94 94),Z2295,Z2295⟩,⟨Z3418,Z7196,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7351,(R u65 Z30 65)⟩,⟨Z938,(R (R Z4730 u126 126) u127 127),Z938,Z938⟩,⟨Z1741,(R Z5827 u127 127),Z1741,Z1741⟩,⟨Z2665,(R Z6852 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z228,Z3877,Z7468,Z228⟩,⟨Z1114,Z5200,Z1114,Z1114⟩,⟨(R Z1948 u46 46),Z6122,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z6962,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4291,Z7641,(R u15 Z506 15)⟩,⟨(R u57 Z1248 57),(R Z5393 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),Z6350,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7105,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4602,(R Z7783 u46 46),(R u15 Z710 15)⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨Z2344,Z6630,Z2344,Z2344⟩,⟨Z3498,(R Z7223 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R Z7392 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z5086 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1796 103),(R Z5853 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2707 124),(R Z6897 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4130 u91 91),Z7503,(R u103 Z317 103)⟩,⟨Z1146,(R Z5234 u127 127),Z1146,Z1146⟩,⟨Z1971,Z6189,Z1971,Z1971⟩,⟨(R u57 Z2918 57),Z6990,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4338 u91 91),(R Z7682 u46 46),(R u4 Z564 4)⟩,⟨Z1299,(R (R Z5417 u126 126) u127 127),Z1299,Z1299⟩,⟨Z2215,Z6422,Z2215,Z2215⟩,⟨(R (R Z3181 u46 46) u64 64),Z7140,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4642 u126 126),Z7818,(R u15 Z728 15)⟩,⟨(R Z1498 u94 94),(R Z5577 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2420 15),Z6716,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3547,Z7246,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7423,(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z5111 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5978,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z6915,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4183 u126 126),Z7536,(R u68 Z366 68)⟩,⟨Z1172,(R Z5303 u120 120),Z1172,Z1172⟩,⟨(R u103 Z2018 103),Z6236,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2939 121),(R Z7031 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4385,Z7718,(R u15 Z613 15)⟩,⟨Z1338,(R (R Z5474 u91 91) u112 112),Z1338,Z1338⟩,⟨Z2237,(R Z6494 u94 94),Z2237,Z2237⟩,⟨Z3351,(R Z7178 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4666 u112 112) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),(R (R Z5692 u112 112) u127 127),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6759,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R Z7268 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7303 u46 46),(R u1 Z14 1)⟩,⟨Z911,(R Z4702 u126 126),Z911,Z911⟩,⟨Z1680,(R Z5806 u127 127),Z1680,Z1680⟩,⟨Z2611,Z6820,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z181 1),Z3839,(R Z7450 u94 94),(R u1 Z181 1)⟩,⟨Z1084,(R (R Z5177 u112 112) u127 127),Z1084,Z1084⟩,⟨(R u117 Z1905 117),Z6058,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z6939,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4246 u126 126),Z7599,(R u65 Z431 65)⟩,⟨Z1209,Z5357,Z1209,Z1209⟩,⟨(R u103 Z2060 103),Z6308,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z3012 57),Z7076,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4498 u120 120),(R (R Z7755 u46 46) u94 94),(R u78 Z691 78)⟩,⟨(R (R Z1416 u32 32) u60 60),(R (R Z5499 u91 91) u120 120),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R Z2319 u46 46),(R Z6586 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3462,Z7200,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R Z7357 u94 94),(R u65 Z34 65)⟩,⟨Z944,Z5059,Z944,Z944⟩,⟨Z1761,(R (R Z5833 u120 120) u126 126),Z1761,Z1761⟩,⟨Z2672,(R Z6865 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R Z253 u14 14),Z3881,(R Z7475 u46 46),(R Z253 u14 14)⟩,⟨(R Z1123 u94 94),(R Z5208 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z6973,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4296,(R Z7647 u94 94),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R Z5398 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6370,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7114 u46 46),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4615 u126 126),(R Z7791 u46 46),(R u15 Z714 15)⟩,⟨Z1469,(R Z5559 u112 112),Z1469,Z1469⟩,⟨(R u78 Z2383 78),Z6654,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3505,Z7229,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R Z7401 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z5093 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R Z5859 u120 120) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z6902,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4156,(R Z7512 u94 94),(R u4 Z335 4)⟩,⟨Z1155,Z5277,Z1155,Z1155⟩,⟨Z1975,Z6198,Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R (R Z6997 u46 46) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4344 u91 91) u112 112),(R Z7692 u94 94),(R u68 Z580 68)⟩,⟨Z1310,(R (R Z5424 u91 91) u112 112),Z1310,Z1310⟩,⟨Z2221,Z6438,Z2221,Z2221⟩,⟨(R Z3233 u64 64),(R Z7159 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4646 u127 127),Z7835,(R u15 Z765 15)⟩,⟨Z1509,(R (R Z5583 u120 120) u127 127),Z1509,Z1509⟩,⟨Z2461,(R Z6721 u94 94),Z2461,Z2461⟩,⟨Z3566,(R Z7251 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,Z7428,(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z5133,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6921,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4188 u127 127),Z7567,(R u68 Z378 68)⟩,⟨Z1177,(R (R Z5309 u120 120) u127 127),Z1177,Z1177⟩,⟨(R u103 Z2024 103),Z6250,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2943 121),Z7038,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,(R Z4394 u112 112),Z7724,Z619⟩,⟨Z1346,(R (R Z5479 u91 91) u126 126),Z1346,Z1346⟩,⟨Z2241,Z6514,Z2241,Z2241⟩,⟨Z3357,Z7182,Z3357,Z3357⟩⟩,⟨⟨Z875,(R (R Z4670 u112 112) u127 127),Z875,Z875⟩,⟨(R u96 Z1581 96),(R Z5698 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z6779,Z2560,Z2560⟩,⟨Z3595,(R Z7274 u46 46),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7329,(R u65 Z21 65)⟩,⟨Z916,(R Z4706 u127 127),Z916,Z916⟩,⟨(R u65 Z1700 65),(R (R Z5813 u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6825 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3856,Z7456,(R u65 Z207 65)⟩,⟨Z1093,(R Z5183 u120 120),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6078,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),Z6943,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4252 u127 127),(R Z7608 u46 46),(R u42 Z456 42)⟩,⟨(R u96 Z1216 96),(R Z5362 u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6318,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z3024 u60 60),Z7080,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4508 u126 126),(R Z7760 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5505 u91 91) u120 120) u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2323,Z6594,Z2323,Z2323⟩,⟨Z3472,Z7212,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,Z7364,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z5072 u127 127),Z966,Z966⟩,⟨Z1765,(R (R Z5841 u112 112) u126 126),Z1765,Z1765⟩,⟨Z2689,(R Z6878 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z268 78),Z3885,Z7480,(R u78 Z268 78)⟩,⟨(R Z1127 u94 94),(R (R Z5215 u91 91) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6158,Z1963,Z1963⟩,⟨Z2878,Z6979,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R Z4309 u127 127),Z7657,(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),Z5403,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z6386 u46 46),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7123,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4619 u127 127),(R Z7799 u46 46),(R u15 Z718 15)⟩,⟨Z1473,(R Z5566 u112 112),Z1473,Z1473⟩,⟨Z2404,Z6666,Z2404,Z2404⟩,⟨Z3531,(R Z7234 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3762,Z7408,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R Z5097 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5868 u126 126) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6907 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4163 u112 112),(R Z7518 u46 46),(R u4 Z345 4)⟩,⟨Z1160,(R Z5285 u112 112),Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z6213,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2931 121),Z7004,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4354 u91 91) u120 120),Z7699,(R u68 Z587 68)⟩,⟨Z1317,(R (R Z5429 u91 91) u126 126),Z1317,Z1317⟩,⟨Z2225,(R Z6454 u94 94),Z2225,Z2225⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4651 u112 112),(R Z7844 u46 46),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5678 u126 126),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6727 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3574,(R Z7255 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,Z7432,(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z5157,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z6010,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6925,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R Z7574 u46 46),(R u1 Z389 1)⟩,⟨Z1181,(R (R Z5320 u91 91) u112 112),Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z6262,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2951 57),Z7044,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4413 u126 126),(R Z7733 u94 94),(R u78 Z634 78)⟩,⟨Z1351,(R (R Z5484 u91 91) u120 120),Z1351,Z1351⟩,⟨(R u42 Z2246 42),Z6526,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3376,Z7186,Z3376,Z3376⟩⟩,⟨⟨Z887,Z4674,Z887,Z887⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5704 u120 120) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2581,(R Z6789 u46 46),Z2581,Z2581⟩,⟨Z3602,(R Z7283 u46 46),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,Z7340,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4718 u120 120) u127 127),Z926,Z926⟩,⟨(R u42 Z1726 42),(R (R Z5821 u112 112) u126 126),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2660,(R Z6839 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3873,Z7462,(R u65 Z214 65)⟩,⟨Z1101,(R (R Z5189 u120 120) u127 127),Z1101,Z1101⟩,⟨Z1928,Z6106,Z1928,Z1928⟩,⟨Z2806,Z6954,Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),Z4277,Z7630,(R Z490 u106 106)⟩,⟨Z1235,(R Z5386 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z6334 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7087,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4512 u127 127),Z7771,(R u15 Z706 15)⟩,⟨(R u124 Z1435 124),(R Z5530 u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2332,(R Z6614 u46 46),Z2332,Z2332⟩,⟨Z3491,(R Z7217 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,Z7368,(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5079,Z970,Z970⟩,⟨(R Z1788 u39 39),(R (R Z5846 u112 112) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2694 124),Z6886,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z281,(R Z3970 u127 127),Z7492,Z281⟩,⟨Z1134,(R (R Z5221 u91 91) u127 127),Z1134,Z1134⟩,⟨Z1967,Z6174,Z1967,Z1967⟩,⟨(R Z2884 u64 64),Z6986,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4316 u91 91),(R Z7674 u46 46),(R u4 Z557 4)⟩,⟨Z1291,(R Z5410 u126 126),Z1291,Z1291⟩,⟨Z2207,Z6406,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7131 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4632,Z7806,(R u15 Z722 15)⟩,⟨Z1490,(R (R Z5571 u112 112) u127 127),Z1490,Z1490⟩,⟨(R u15 Z2411 15),(R Z6690 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3539,Z7239,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,Z7417,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z5103,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5962,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2733 53),Z6911,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4171,(R Z7526 u94 94),(R u4 Z352 4)⟩,⟨Z1165,(R (R Z5294 u112 112) u120 120),Z1165,Z1165⟩,⟨(R u103 Z2011 103),Z6222,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2935 121),Z7013,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,(R (R Z4366 u91 91) u127 127),Z7703,Z595⟩,⟨Z1330,(R Z5448 u91 91),Z1330,Z1330⟩,⟨Z2232,(R Z6478 u46 46),Z2232,Z2232⟩,⟨Z3331,Z7173,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4656 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R Z5685 u126 126),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6749,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3582,(R Z7261 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,Z7439,(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z5163 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z6022,Z1865,Z1865⟩,⟨(R u117 Z2751 117),Z6929,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4222,Z7582,(R u65 Z415 65)⟩,⟨Z1195,Z5328,Z1195,Z1195⟩,⟨Z2044,(R Z6278 u46 46),Z2044,Z2044⟩,⟨(R u57 Z2955 57),Z7050,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4418 u127 127),(R Z7738 u94 94),(R Z651 u79 79)⟩,⟨Z1361,(R (R Z5489 u91 91) u112 112),Z1361,Z1361⟩,⟨(R Z2267 u60 60),(R Z6546 u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3412,(R Z7192 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z894,(R Z4686 u126 126),Z894,Z894⟩,⟨(R u96 Z1649 96),(R Z5795 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,Z6798,Z2598,Z2598⟩,⟨Z3629,Z7294,Z3629,Z3629⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37365 ok37365)
