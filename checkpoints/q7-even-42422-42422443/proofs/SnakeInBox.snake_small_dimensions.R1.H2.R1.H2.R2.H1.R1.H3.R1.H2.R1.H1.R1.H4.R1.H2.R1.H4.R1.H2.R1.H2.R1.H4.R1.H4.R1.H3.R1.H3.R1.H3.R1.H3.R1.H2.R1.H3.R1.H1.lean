import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s37210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072701) (lf 8117261029244364079126) (lf 90117)) (node (lf 127005875314855) (lf 1080958476085460999) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584323) (lf 8265060179407863906358) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973774) (lf 1022424877887946778) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1384601) (lf 3277079) (lf 8117288053041151606810) (lf 1384601)) (node (lf 8707709976289488486540) (lf 138547525812344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 8855419052257054507084) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422740499) (lf 3408207) (lf 7231970443788607258660) (lf 3422740499)) (node (lf 134702859493557) (lf 131955086458956) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569875) (lf 9298140915524447191126) (lf 14698569875) (lf 14698569875)) (node (lf 9224444023323630321834) (lf 8191147079233580695564) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 119859250946186) (lf 3424633) (lf 8191345261806441168952) (lf 119859250946186)) (node (lf 94905178124558541550665754) (lf 9371783753541599313964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 1022424876948422668) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007267) (lf 8117423154432903200782) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 6936723451720333836310) (lf 1597573)) (node (lf 7046897705) (lf 927841587722567734) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878649892996) (lf 8855446061760190873654) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800609) (lf 1022438072430329888) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476885643) (lf 3309863) (lf 8191183115727181119514) (lf 11476885643)) (node (lf 1071961176731336846) (lf 138550008840236) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1062970472097464516) (lf 1080977167783460942) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 57731273498697) (lf 1022425980218163268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840614172431630340) (lf 3424599) (lf 6936804530807277813808) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 15033172052) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 8486511200076538052698) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484325) (lf 5534689832924518449166) (lf 16980484325) (lf 16980484325))) (node (node (lf 6375858203) (lf 3473791) (lf 8191327249606954909756) (lf 6375858203)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 1022425976594284558) (lf 1810525) (lf 1810525)) (node (lf 8121131109) (lf 7010438369321756573716) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1155205) (lf 8121098337) (lf 8560117995003019984918) (lf 1155205)) (node (lf 10994520700901422022666) (lf 102263507845178) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486466157489772093574) (lf 8265069188806141919290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709958062240) (lf 1022420480646676518) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 918828891447050372) (lf 3424567) (lf 8191345245313766752282) (lf 918828891447050372)) (node (lf 16174686377) (lf 102266795671606) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 9298239990318203011150) (lf 122609439694991) (lf 122609439694991)) (node (lf 132506789404841) (lf 127558583386192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963870386017198214) (lf 3277149) (lf 8191210149419573297200) (lf 963870386017198214)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9298240000213807661152) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974511) (lf 8117243010447808053262) (lf 1974511) (lf 1974511))) (node (node (lf 3422904355) (lf 13691297868) (lf 8191327250706466537534) (lf 3422904355)) (node (lf 8523341883) (lf 8855274923874838855732) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295962) (lf 1022425976996937748) (lf 138553499295962) (lf 138553499295962)) (node (lf 8121147479) (lf 6789194534027151147028) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598033) (lf 3178765) (lf 8191237156723686408214) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1080981567373705302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 9298167921729048674362) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288604689) (lf 3359043) (lf 8117450185926272122912) (lf 3288604689)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1144037459110920276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811083) (lf 7010438364923710062604) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3391851) (lf 8560289146082511536176) (lf 14563877015)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 1144040757646000230) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587504) (lf 8191075022739054264334) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 99517413531813) (lf 16107217008) (lf 1044956066809086032) (lf 99517413531813)) (node (lf 12819308705) (lf 8855446060660679245876) (lf 12819308705) (lf 12819308705)) (node (lf 6376087631) (lf 124804636737558) (lf 6376087631) (lf 6376087631)) (node (lf 8121147481) (lf 7969849205141493235732) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 155655) (lf 114852565098911132447113276) (lf 6936696430122569564182) (lf 155655)) (node (lf 15503646887) (lf 1135001673023848492) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 1022438072027676698) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1138699) (lf 3211553) (lf 8191093043734633545754) (lf 1138699)) (node (lf 12819243175) (lf 1144052852877934716) (lf 12819243175) (lf 12819243175)) (node (lf 44535388872717) (lf 9298167931624653324364) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 1022438074309378108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3178833) (lf 8117423166527531106340) (lf 14161191059)) (node (lf 103915996881045) (lf 13825114190) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 8855446079352376918102) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194637) (lf 8191183108030599725068) (lf 7584194637) (lf 7584194637))) (node (node (lf 6375612443) (lf 3219847) (lf 855787288662622268) (lf 6375612443)) (node (lf 105016045559963) (lf 9298086849239174463532) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 1022438071088152588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023651) (lf 972855590743834638) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 6936768487716607623190) (lf 1597575)) (node (lf 15637749927) (lf 1026920779524898870) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 9371972910223507357750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 1022413883442593828) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217707533) (lf 3375405) (lf 855768596964950042) (lf 42334217707533)) (node (lf 11216124826914660876304) (lf 112162266251316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707854107422429315212) (lf 963883578008715342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500754985) (lf 990899678416175172) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 98966046916740) (lf 3178841) (lf 7231970450385677025328) (lf 98966046916740)) (node (lf 65424767508503) (lf 983124) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 8855473103149164445786) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484269) (lf 7010429358823966933006) (lf 16980484269) (lf 16980484269))) (node (node (lf 6375858191) (lf 3309953) (lf 882809985938522174) (lf 6375858191)) (node (lf 16980091067) (lf 9298185928430976794668) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 1022439170734014478) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389566549) (lf 8559964871516177481748) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 122887) (lf 3227907) (lf 846759198686937110) (lf 122887)) (node (lf 1532075) (lf 963883579015348302) (lf 1532075) (lf 1532075)) (node (lf 5436416071) (lf 1080966172667183162) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 124805710479398) (lf 843875) (lf 843875))) (node (node (lf 9961593089371192508422) (lf 3227961) (lf 6936768493214165762080) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (node (lf 1071978770998051014) (lf 1035945568885194836) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080992019110461608) (lf 1022439175968505948) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214797335) (lf 3391845) (lf 7969876242132420296752) (lf 2214797335)) (node (lf 135802505322663) (lf 138553095848026) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 1035953266674679908) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718415) (lf 6493947546356924235790) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013838499) (lf 1089620) (lf 8117459212916736180292) (lf 12013838499)) (node (lf 17114325179) (lf 9298086853637220974644) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 1022439171136667668) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523800631) (lf 7231952420594004721684) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 79791760605869320014184452) (lf 3293453) (lf 990874387568263190) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 119855693889626) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 9298239979323086733370) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644037) (lf 1044959919931719728) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9731956877) (lf 3227973) (lf 8117540257918819696672) (lf 9731956877)) (node (lf 33538930286629) (lf 126456320278586) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1144039658134208596) (lf 1728595) (lf 1728595)) (node (lf 1958125) (lf 8191048000041778364428) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 3285391) (lf 7969840217733447778360) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 139653412798566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 1144052852273938552) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 958563) (lf 7010501416418004992014) (lf 958563) (lf 958563))) (node (node (lf 8412526037914533249156) (lf 1106040) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685025441) (lf 9371972909123995729972) (lf 12685025441) (lf 12685025441)) (node (lf 8523604055) (lf 1022438071759241238) (lf 8523604055) (lf 8523604055)) (node (lf 8121032761) (lf 8191237155624174780436) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 548875) (lf 1139548161054703804) (lf 7969714098252183502870) (lf 548875)) (node (lf 3288670247) (lf 837768495663366196) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 9298122883533751631926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 1022408385615937568) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5033271307) (lf 3359011) (lf 792718202181648410) (lf 5033271307)) (node (lf 11476983951) (lf 112161729380396) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 1026932873280389196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3293521) (lf 6936768496512700645414) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 125358150811726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 9371972927815693402198) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315693613) (lf 8117423153333391573004) (lf 7315693613) (lf 7315693613))) (node (node (lf 4228128783) (lf 3441021) (lf 7969876248729490063420) (lf 4228128783)) (node (lf 9224227824150620029082) (lf 1144008871808499756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 1022399588314824718) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056403) (lf 8560280120191559106574) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 8523849841) (lf 8191147084731138834454) (lf 1335443)) (node (lf 12416589993) (lf 1135007170581987382) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 9298239977124063477814) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212121) (lf 1022424878559035428) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9887797121270128132100) (lf 3244337) (lf 8560145018799807512602) (lf 9887797121270128132100)) (node (lf 1450157) (lf 119858847760436) (lf 1450157) (lf 1450157)) (node (lf 44535523106831) (lf 981897976518230094) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500738601) (lf 1022435875957178438) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 84023517546404981246148614) (lf 3293529) (lf 8117414165925346115632) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 1144034160576233562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535))) (node (node (lf 15100813457) (lf 12080021511) (lf 7969885257028256448574) (lf 15100813457)) (node (lf 12685058221) (lf 1080958476622889004) (lf 12685058221) (lf 12685058221)) (node (lf 68725987057749) (lf 1022405086275698708) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852433461) (lf 8117288049742616723476) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1171591) (lf 3514795) (lf 8560136009401529499670) (lf 1171591)) (node (lf 1417261) (lf 1144027564110495822) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 963872582892437562) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 1022418282294476848) (lf 1892579) (lf 1892579))) (node (node (lf 1187857) (lf 3391803) (lf 8191147090228696973344) (lf 1187857)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770998018190) (lf 1144031961552699476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1080992018976014504) (lf 5903597691702104670220) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3825410069) (lf 3539301) (lf 8191246178216592326704) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 9372026978707803340900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856913489) (lf 7969687072256372719630) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078338083) (lf 14630821978) (lf 8191327254005001420868) (lf 29140078338083)) (node (lf 12819325111) (lf 1135006070466052148) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001999) (lf 1022407285433204758) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783975) (lf 8560117993903508357140) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646727) (lf 3178773) (lf 8191327228716233981974) (lf 1646727)) (node (lf 103915728511117) (lf 1144037459110920199) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 9372080998813587701818) (lf 13893214411) (lf 13893214411)) (node (lf 130307497435301) (lf 1022424879901212728) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456909) (lf 3211591) (lf 7231871364596804927524) (lf 11879456909)) (node (lf 33538661720085) (lf 139650460008506) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933395) (lf 131949449314388) (lf 5704933395) (lf 5704933395)) (node (lf 1941675) (lf 8560009903114404757516) (lf 1941675) (lf 1941675))) (node (node (lf 6107389979) (lf 3391859) (lf 8191210153817619808312) (lf 6107389979)) (node (lf 12416639129) (lf 16912449656) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 1022401787203895308) (lf 123709622509721) (lf 123709622509721)) (node (lf 974931) (lf 792711605111881742) (lf 974931) (lf 974931))) (node (node (lf 56628540153895) (lf 17046683655) (lf 56628540153895) (lf 56628540153895)) (node (lf 104466222612640) (lf 9298239976024551850036) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862875) (lf 1044959918186889238) (lf 140202833862875) (lf 140202833862875)) (node (lf 1024123) (lf 8191345242015231868948) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 6789140491931134230550) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144013269854748679) (lf 3825541157) (lf 3825541157)) (node (lf 918844288368394372) (lf 981884782378696758) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 1022421579755667488) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13624254603) (lf 3309861) (lf 8560081968405024210970) (lf 13624254603)) (node (lf 855780697633505422) (lf 123156845821996) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 112713566560397) (lf 1080976068808933452) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 1130522266477199422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801122323) (lf 3473749) (lf 8191210143922015158310) (lf 46732801122323)) (node (lf 1499191) (lf 138552290541646) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 9298239994716249522262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175177957) (lf 999876089399083020) (lf 16175177957) (lf 16175177957))) (node (node (lf 4228079639) (lf 3359103) (lf 972880879511273532) (lf 4228079639)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1022408384407977998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1728691) (lf 6051207677487115059220) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 8523751521) (lf 7305739397988488773654) (lf 106501)) (node (lf 1400875) (lf 981886982274367546) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 9372080996614564446262) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095064) (lf 1022439172210409508) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552868493) (lf 3424565) (lf 999883785980477466) (lf 112711552868493)) (node (lf 1974449) (lf 131953475846196) (lf 1974449) (lf 1974449)) (node (lf 100949364644900102929465414) (lf 8855464089352839921742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807751488355205353373736) (lf 124809065988176) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 118209782145171) (lf 3440987) (lf 7305766433879904206896) (lf 118209782145171)) (node (lf 101717107957927) (lf 14362280022) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 9371972933313251541088) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523735119) (lf 7231799294908138962958) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885984291) (lf 12482723845) (lf 990896377800818750) (lf 2885984291)) (node (lf 1135011022429913260) (lf 9372080991117006307372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103322218715) (lf 1022418280415428628) (lf 139103322218715) (lf 139103322218715)) (node (lf 138554908639412) (lf 7231862348601457147924) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 139271) (lf 3227913) (lf 8117423158830949711894) (lf 139271)) (node (lf 26941055082509) (lf 123154228576340) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 981886981401952314) (lf 7047159881) (lf 7047159881)) (node (lf 59930430971941) (lf 1130506872374657072) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435957263) (lf 3522875) (lf 855771895499833376) (lf 5435957263)) (node (lf 12550856883) (lf 139650191573046) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 1026943867054456916) (lf 62128917192781) (lf 62128917192781)) (node (lf 909411) (lf 6936642381429482881036) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3457383) (lf 1044931877553176624) (lf 5973155865)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1080990362460094566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7583965233) (lf 7010483402019495477262) (lf 7583965233) (lf 7583965233))) (node (node (lf 88255274378863047984037892) (lf 15033491552) (lf 8560280150977884684358) (lf 88255274378863047984037892)) (node (lf 12819341497) (lf 9371909858729212428340) (lf 12819341497) (lf 12819341497)) (node (lf 52232909938767) (lf 1022420479572934678) (lf 52232909938767) (lf 52232909938767)) (node (lf 16577781943) (lf 7969840197942238478356) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1646725) (lf 3293461) (lf 7010483408616565243930) (lf 1646725)) (node (lf 130304812884109) (lf 1080990363466727526) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 1080976068271833164) (lf 13893198019) (lf 13893198019)) (node (lf 9003074083391570215076) (lf 1022439173552586808) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3342663) (lf 7010591500505180471332) (lf 1543675923)) (node (lf 101716973740197) (lf 119860458373196) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 139646433427540) (lf 14698602707) (lf 14698602707)) (node (lf 1958059) (lf 6936768482219049484300) (lf 1958059) (lf 1958059))) (node (node (lf 120409073868939) (lf 3539315) (lf 972878680488017976) (lf 120409073868939)) (node (lf 34638710399027) (lf 9371756731943835041836) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311374549144) (lf 1022413881831981068) (lf 119311374549144) (lf 119311374549144)) (node (lf 679987) (lf 7010591488410552565774) (lf 679987) (lf 679987))) (node (node (lf 10847144912192706764806) (lf 819749693805658119) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4765294659) (lf 9372080995515052818484) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1022418280818081818) (lf 122610245099727) (lf 122610245099727)) (node (lf 2072827) (lf 7010456384819777716246) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286725) (lf 8389566557) (lf 8191048005539336503318) (lf 286725)) (node (lf 12282290339) (lf 94566926450732) (lf 12282290339) (lf 12282290339)) (node (lf 13624729795) (lf 918834387595395126) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 1022425977399590938) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1646745) (lf 3293463) (lf 8191075029336124031002) (lf 1646745)) (node (lf 8707709974640019669132) (lf 139646903238776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 981896877006602316) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 124807186874428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3440975) (lf 846766895268331556) (lf 10134659219)) (node (lf 101716973625493) (lf 13691191372) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 9371927891819419615318) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 2214813719) (lf 3449251) (lf 8560289150480558047288) (lf 2214813719)) (node (lf 94905178124558541550600218) (lf 8855355984270085161004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909840411) (lf 1022425976460066828) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007251) (lf 8191210130727875624974) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1138823) (lf 140204310257855) (lf 7969741119849947774998) (lf 1138823)) (node (lf 11342766245) (lf 100064484294710) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 6510321745) (lf 1022439171941974048) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624369291) (lf 3326247) (lf 7010609509406131847194) (lf 13624369291)) (node (lf 1071961176328683662) (lf 139649520484396) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 990904631520952460) (lf 1135020364117213262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 57731273498665) (lf 124807723745348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 810731505810817156) (lf 3473751) (lf 7231952435987167510576) (lf 810731505810817156)) (node (lf 65425170178103) (lf 15301640276) (lf 65425170178103) (lf 65425170178103)) (node (lf 65427317923927) (lf 8855446081551400173658) (lf 65427317923927) (lf 65427317923927)) (node (lf 15906676941) (lf 5682263785514463297550) (lf 15906676941) (lf 15906676941))) (node (node (lf 4228046863) (lf 3506559) (lf 8560262131081817030716) (lf 4228046863)) (node (lf 11658900734477227950124) (lf 9298167914032467279916) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332555817045) (lf 124804099866638) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121131093) (lf 675621313334919188) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1220741) (lf 1729451534465302624) (lf 7010609507207108591638) (lf 1220741)) (node (lf 1417387) (lf 1135009369605242938) (lf 1417387) (lf 1417387)) (node (lf 8486466157489704943750) (lf 8855364999165921312826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709823844512) (lf 1022421580158320678) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 918828891648401540) (lf 3473719) (lf 8560027928508030550048) (lf 918828891648401540)) (node (lf 16174686353) (lf 112162400469046) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 1135020364117508174) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789388489) (lf 1022438076188426328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963870385950048390) (lf 3318163) (lf 8560145030894435418160) (lf 963870385950048390)) (node (lf 135802102669479) (lf 126458467762266) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114718439) (lf 8191029986742780477454) (lf 17114718439) (lf 17114718439))) (node (node (lf 87650737709102135901454371) (lf 13691314252) (lf 8560262132181328658494) (lf 87650737709102135901454371)) (node (lf 8523341879) (lf 9371783757939645825076) (lf 8523341879) (lf 8523341879)) (node (lf 138553297944780) (lf 124804502519828) (lf 138553297944780) (lf 138553297944780)) (node (lf 8121147447) (lf 6936768486617095995412) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 335897) (lf 3195149) (lf 7969885235038023893014) (lf 335897)) (node (lf 90673421238057828838834188) (lf 117656670634070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 9371954898024021098554) (lf 15638012101) (lf 15638012101)) (node (lf 134706081112293) (lf 1022438073504071728) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5436088337) (lf 3490115) (lf 8117459193125526880288) (lf 5436088337)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487312) (lf 1035953265466703956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811051) (lf 8191029985643268849676) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3441003) (lf 7010609525898806263864) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 131956831289446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769429) (lf 1135039055815180400) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507124990128) (lf 8560009904213916385294) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 125906229502117) (lf 16107233392) (lf 1044957166320730192) (lf 125906229502117)) (node (lf 12819243169) (lf 9298167918430513791028) (lf 12819243169) (lf 12819243169)) (node (lf 8523604059) (lf 972859989528608790) (lf 8523604059) (lf 8523604059)) (node (lf 66528440295481) (lf 8191210134026410508308) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 548871) (lf 139104664395965) (lf 7010483406417541988374) (lf 548871)) (node (lf 8486322021408760414342) (lf 1135001672419213319) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042021443) (lf 1080963973643927606) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3244321) (lf 8191102050933888303130) (lf 1006739467)) (node (lf 11879637135) (lf 98967589650476) (lf 11879637135) (lf 11879637135)) (node (lf 51132727140365) (lf 9371954907919625748556) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805324288199) (lf 1022439173821022268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 3211601) (lf 8191210142822503530532) (lf 10403111059)) (node (lf 134702322458773) (lf 117661569302606) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 1008923972329013334) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584194605) (lf 7010609501709550452748) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214780943) (lf 3375485) (lf 7969849227131725791292) (lf 2214780943)) (node (lf 103916399648923) (lf 9371873825534146887724) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 1022439170599796748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023635) (lf 999877188910710798) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 1148555359906676926) (lf 7010555464011580047382) (lf 1204363)) (node (lf 11879653541) (lf 1035927978779656246) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1035927977907241014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887652990688889487364) (lf 3440941) (lf 7969849208440028119066) (lf 9887652990688889487364)) (node (lf 1369155862660481040) (lf 113261777895476) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1062970472097415308) (lf 9298122896727891165262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528037642341) (lf 1022439174357893188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 98966248267908) (lf 3211609) (lf 7305757426680649449520) (lf 98966248267908)) (node (lf 34638307680295) (lf 16912449620) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 1035947769116541018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906480301) (lf 5682272792713718054926) (lf 15906480301) (lf 15906480301))) (node (node (lf 1318945) (lf 11543814188) (lf 8117450202418946539582) (lf 1318945)) (node (lf 103916399665325) (lf 9371972904725949218860) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605909) (lf 1044959917650018318) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566517) (lf 5903651739295679725588) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 188423) (lf 3260675) (lf 7969840199041750106134) (lf 188423)) (node (lf 1400971) (lf 981897977390645326) (lf 1400971) (lf 1400971)) (node (lf 5973286983) (lf 102262635135034) (lf 5973286983) (lf 5973286983)) (node (lf 811075) (lf 1022435873809694758) (lf 811075) (lf 811075))) (node (node (lf 13892722831) (lf 3277113) (lf 7231916398394055458848) (lf 13892722831)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (node (lf 999912930287337614) (lf 1080981565829988436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855486620552901755048) (lf 1044959922884509788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410071) (lf 3424613) (lf 8117450194722365145136) (lf 3825410071)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 9298194966416557129828) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089199) (lf 7010456380421731205134) (lf 2089199) (lf 2089199))) (node (node (lf 12013854883) (lf 1106004) (lf 999906875724660804) (lf 12013854883)) (node (lf 1564855) (lf 1008905279020630068) (lf 1564855) (lf 1564855)) (node (lf 53332690034767) (lf 1044959918052671508) (lf 53332690034767) (lf 53332690034767)) (node (lf 7986798679) (lf 828743700665794580) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1187975) (lf 3326221) (lf 999881586957221910) (lf 1187975)) (node (lf 103915728511141) (lf 1135026961791287386) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 9372026955618059157562) (lf 6107537483) (lf 6107537483)) (node (lf 134705812644005) (lf 1022420481854636088) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715087) (lf 3260741) (lf 8191327234213792120864) (lf 10805715087)) (node (lf 33538930286613) (lf 131953878499386) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 1080990361923141716) (lf 5839167571) (lf 5839167571)) (node (lf 1941731) (lf 6493974566855176880140) (lf 1941731) (lf 1941731))) (node (node (lf 14563942553) (lf 3457393) (lf 8191201146618365050936) (lf 14563942553)) (node (lf 12416639157) (lf 16107110512) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297584074776) (lf 1022395190134030348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 958547) (lf 6936768483318561112078) (lf 958547) (lf 958547))) (node (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12416589985) (lf 8855473082258443518004) (lf 12416589985) (lf 12416589985)) (node (lf 8523604047) (lf 999881587292880918) (lf 8523604047) (lf 8523604047)) (node (lf 8120901689) (lf 972858889278717972) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 286739) (lf 1139548161054572732) (lf 8117288050842128351254) (lf 286739)) (node (lf 3825541159) (lf 1080962875541815348) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 8265123229802647207990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 1022413883174158368) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3178789) (lf 7969786158045244817434) (lf 9597722763)) (node (lf 12819193999) (lf 11543412780) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805189808295) (lf 124807321092158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3342673) (lf 6936804525309719674918) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 126457662455886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045589) (lf 8855473100950141190230) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389501005) (lf 8191210129628363997196) (lf 8389501005) (lf 8389501005))) (node (node (lf 6375612431) (lf 3473789) (lf 8117450201319434911804) (lf 6375612431)) (node (lf 9224227824150619963546) (lf 8265105209906579554348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 1022401787338113038) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 8523849825) (lf 8560081966206000955414) (lf 1597587)) (node (lf 15637815465) (lf 927843786745823290) (lf 15637815465) (lf 15637815465)) (node (lf 118211393151171) (lf 9372026953419035902006) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025212065) (lf 124805576261668) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887797121270329483268) (lf 3309873) (lf 7969876230037792391194) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 123157382692916) (lf 16174686381) (lf 16174686381)) (node (lf 61029271347279) (lf 9371927887421373104206) (lf 61029271347279) (lf 61029271347279)) (node (lf 66528037642281) (lf 1022438074980466758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 100615582834835) (lf 3342681) (lf 8191201142220318539824) (lf 100615582834835)) (node (lf 65425170161703) (lf 125358687682646) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110882003) (lf 8486529217773582450784) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584211023) (lf 6789077437138304417806) (lf 7584211023) (lf 7584211023))) (node (node (lf 123156108083344) (lf 12080701492) (lf 8117459209618201296958) (lf 123156108083344)) (node (lf 16980091061) (lf 9298239971626505338924) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 1022407285298987028) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980549861) (lf 8560009907512451268628) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1237127) (lf 3383707) (lf 7305766419586253045782) (lf 1237127)) (node (lf 26941055131661) (lf 117656670355540) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028805) (lf 9298122885732774887482) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 846773493613166640) (lf 1859779) (lf 1859779))) (node (node (lf 1140973581) (lf 3440955) (lf 8560081971703559094304) (lf 1140973581)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 1008926169741606996) (lf 53331750412365) (lf 53331750412365)) (node (lf 893027) (lf 6051171644292049518604) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3359079) (lf 972874282441506864) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 15033368672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1135032458745413732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7584161873) (lf 8117261024846317568014) (lf 7584161873) (lf 7584161873))) (node (node (lf 55528894308389) (lf 15033171973) (lf 8191345268403510935620) (lf 55528894308389)) (node (lf 140200551866551) (lf 1144013269855010868) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338135) (lf 1022408384944848918) (lf 6510338135) (lf 6510338135)) (node (lf 17114783959) (lf 7010609506107596963860) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1187973) (lf 3195157) (lf 8191345243114743496726) (lf 1187973)) (node (lf 130304007577741) (lf 1080989262411497479) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 8265069198701746569292) (lf 13758980291) (lf 13758980291)) (node (lf 134705543946405) (lf 124806918438968) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879587985) (lf 3227975) (lf 6789194542823244169252) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 113263388508236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 1135039055815114836) (lf 6107619411) (lf 6107619411)) (node (lf 1958115) (lf 6936714439023520940044) (lf 1958115) (lf 1958115))) (node (node (lf 50031738707987) (lf 3424627) (lf 8560145035292481929272) (lf 50031738707987)) (node (lf 12416622761) (lf 17046683768) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687688) (lf 1022405085738827788) (lf 123159866687688) (lf 123159866687688)) (node (lf 974899) (lf 8191147080333092323342) (lf 974899) (lf 974899))) (node (node (lf 10846928731713944436742) (lf 17046757502) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 104466222547104) (lf 9372026952319524274228) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025162959) (lf 1022405086678351898) (lf 123710025162959) (lf 123710025162959)) (node (lf 1040507) (lf 5903651740395191353366) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 8523800671) (lf 6936714444521079078934) (lf 1138821)) (node (lf 7046766629) (lf 1144013270459334708) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 9298140897932261146678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 1022424878290599968) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403045515) (lf 3326245) (lf 6936804518712649908250) (lf 10403045515)) (node (lf 1071961176731369638) (lf 125355869110316) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629957) (lf 9298239989218691383372) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 1130524465500487742) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3490133) (lf 8560145025396877279270) (lf 46732801155093)) (node (lf 34638441930803) (lf 139651802185806) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726246480931749908) (lf 1135024762164019286) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980517101) (lf 1044912086343876620) (lf 16980517101) (lf 16980517101))) (node (node (lf 6375563287) (lf 3383707) (lf 999902477678149692) (lf 6375563287)) (node (lf 33539064504365) (lf 8855419034664868462636) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029609626) (lf 1022413881966198798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9224480056518695862450) (lf 6124994653782087483412) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 8389599345) (lf 828744800177422358) (lf 172037)) (node (lf 3020251171) (lf 1026922978548154426) (lf 3020251171) (lf 3020251171)) (node (lf 7896134315035445444742) (lf 8265060181606887161914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 1044959919126413348) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 774698310208405636) (lf 3473717) (lf 1044919782925271066) (lf 774698310208405636)) (node (lf 11879686289) (lf 12080578612) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644899552838074382) (lf 9298185947122674466894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404901) (lf 124809334456400) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 819738705199775878) (lf 3473755) (lf 855780691592855600) (lf 819738705199775878)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 8855473106447699329120) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194343) (lf 7305586271203111387150) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422855203) (lf 12483338298) (lf 999903577189777470) (lf 3422855203)) (node (lf 1564735) (lf 819754093865517108) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 1022420479438716948) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023543) (lf 738671708118220820) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335879) (lf 3260681) (lf 8191210135125922136086) (lf 335879)) (node (lf 33538393350157) (lf 123151745449991) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 9298140900131284402234) (lf 13490512069) (lf 13490512069)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3309885) (lf 7969849211738563002400) (lf 2214731789)) (node (lf 12282388643) (lf 112162668904506) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192721) (lf 1035951066443415636) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727))) (node (node (lf 10268893333) (lf 3506535) (lf 8191327243009885143088) (lf 10268893333)) (node (lf 31339772813353) (lf 131956697071716) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 9298240003512342544486) (lf 1777753) (lf 1777753)) (node (lf 111225344864161882050265136) (lf 7231844330904412749838) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88255274414891845003001860) (lf 15301910628) (lf 990910671452045392) (lf 88255274414891845003001860)) (node (lf 12819341489) (lf 8855419039062914973748) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451415) (lf 1130506870629826582) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577650871) (lf 8117414150532183326740) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1253521) (lf 3326229) (lf 7231844337501482516506) (lf 1253521)) (node (lf 6936768500368374268044) (lf 126452763656294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 1135019264605585484) (lf 14698537163) (lf 14698537163)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3375437) (lf 7231952429390097743908) (lf 1812111379)) (node (lf 103915996995749) (lf 123158993305676) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1144052852273938516) (lf 14430134467) (lf 14430134467)) (node (lf 1859787) (lf 7231916387398939181068) (lf 1859787) (lf 1859787))) (node (node (lf 102264984453258) (lf 3252619) (lf 999900278654894136) (lf 102264984453258)) (node (lf 34638710399003) (lf 819749698234925100) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 111830139851395718072385586) (lf 8191183109130111352846) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100616656707747) (lf 837764097616855084) (lf 100616656707747) (lf 100616656707747)) (node (lf 97322144410151951708749891) (lf 8264979114614571089974) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 1022420479841370138) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089211) (lf 7231817313704694988822) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 548869) (lf 8389566525) (lf 8559982887014198624278) (lf 548869)) (node (lf 15503515811) (lf 94566053412871) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 8043708257722201391158) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479630) (lf 124804905173018) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1646761) (lf 3326231) (lf 8560009910810986151962) (lf 1646761)) (node (lf 8707709976289488437388) (lf 139647037456504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 8486511192379956658252) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563297027211302) (lf 972880880249536572) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3457359) (lf 8191201135623248773156) (lf 10403094675)) (node (lf 134702591025317) (lf 138552156323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995624981) (lf 8412724221582542372950) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584194661) (lf 6936804511016068513804) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214813711) (lf 3473785) (lf 7231979464182001549372) (lf 2214813711)) (node (lf 94905178115550791936065562) (lf 9298077842039919706156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 124803965648908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007219) (lf 8117450176030667472910) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 8191102048734865047574) (lf 1204359)) (node (lf 11879653543) (lf 963870384741597238) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 9371954895824997842998) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332555735073) (lf 1044959918857977888) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7453250302387237781643) (lf 3162411) (lf 8191201130125690634266) (lf 7453250302387237781643)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 8265105228598277226574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642343) (lf 1022435875822960708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83572884127876) (lf 3490135) (lf 8191183127821809025072) (lf 83572884127876)) (node (lf 31339772698647) (lf 15435874388) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 9371954915616207143002) (lf 52232775720983) (lf 52232775720983)) (node (lf 15906676909) (lf 5903624714399380570126) (lf 15906676909) (lf 15906676909))) (node (node (lf 6375530511) (lf 3539327) (lf 8191345264005464424508) (lf 6375530511)) (node (lf 12685107381) (lf 9371954890327439704108) (lf 12685107381) (lf 12685107381)) (node (lf 53332555817037) (lf 1022435872199081998) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121131061) (lf 7969669061156398088212) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1351813) (lf 1729451534465237088) (lf 7231970436092025864214) (lf 1351813)) (node (lf 12550774955) (lf 1144026463994478597) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 927843785873408058) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 1022424878693253158) (lf 1859683) (lf 1859683))) (node (node (lf 1171471) (lf 3522871) (lf 6789149504627947126816) (lf 1171471)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1008923970718318676) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789388457) (lf 1022439175700070488) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1253401) (lf 3514795) (lf 7305793455477668479024) (lf 1253401)) (node (lf 135802102669463) (lf 131956025983066) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631447) (lf 1144037459111116896) (lf 122609976631447) (lf 122609976631447)) (node (lf 16040911055) (lf 8559964868217642598414) (lf 16040911055) (lf 16040911055))) (node (node (lf 11208532131) (lf 13825515598) (lf 8191345265104976052286) (lf 11208532131)) (node (lf 12819325111) (lf 8265069185507607035956) (lf 12819325111) (lf 12819325111)) (node (lf 138553499295948) (lf 1022435872601735188) (lf 138553499295948) (lf 138553499295948)) (node (lf 8523800679) (lf 6936804515414115024916) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598041) (lf 3244301) (lf 8191246163922941165590) (lf 598041)) (node (lf 97318390292621) (lf 1144031962157006934) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 9371972912422530613306) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 999895880944042032) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219409) (lf 3178821) (lf 990879885126402080) (lf 5436219409)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461298454544) (lf 1080989262411497556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 614443) (lf 693631313797922828) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 3457387) (lf 7231970454783723536440) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 15436021862) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 1144046255204139120) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507124957360) (lf 6789140487533087719438) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6641602578041397330052) (lf 983045) (lf 8191345279398627213400) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 9371954894725486215220) (lf 12685090993) (lf 12685090993)) (node (lf 69825364418639) (lf 1022435872735952918) (lf 69825364418639) (lf 69825364418639)) (node (lf 66528440164409) (lf 8560145015501272629268) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 155659) (lf 139104127525053) (lf 7231844335302459260950) (lf 155659)) (node (lf 1384489) (lf 1135001673158066220) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 100063611879478) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051153) (lf 1044959918455324698) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1812045835) (lf 3277089) (lf 6936768489915630878746) (lf 1812045835)) (node (lf 12819243151) (lf 100067101294636) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162573) (lf 8486529206778466173004) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805324288167) (lf 1044959920737026108) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013723795) (lf 3244369) (lf 7969876235535350530084) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 119860592590926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389501029) (lf 8191201122429109239820) (lf 8389501029) (lf 8389501029))) (node (node (lf 4228128791) (lf 3391869) (lf 8117423179721670639676) (lf 4228128791)) (node (lf 103916399583387) (lf 1080958476085788716) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 1044959917515800588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023603) (lf 8191327224318187470862) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 7231916392896497319958) (lf 1335435)) (node (lf 12416524453) (lf 1080963975053443126) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 9298194941127789690934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510288929) (lf 1022420480512458788) (lf 6510288929) (lf 6510288929))) (node (node (lf 9887797105876965343236) (lf 3457325) (lf 8117423161029972967450) (lf 9887797105876965343236)) (node (lf 1369155862660448272) (lf 12080283700) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1695823) (lf 9371909873022863589454) (lf 1695823) (lf 1695823)) (node (lf 62129454227497) (lf 1044959921273897028) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 3227993) (lf 846773492338098224) (lf 1237015)) (node (lf 34638307680279) (lf 17046683732) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151126) (lf 9298194960918998990938) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1957999) (lf 5903633721598635327502) (lf 1957999) (lf 1957999))) (node (node (lf 1297089471455625232) (lf 11543830572) (lf 8191237178713918963774) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 9298194935630231552044) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 1022399588717477908) (lf 68725718605901) (lf 68725718605901)) (node (lf 7852564565) (lf 7969687075554907602964) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 319495) (lf 3293443) (lf 8117414151631694954518) (lf 319495)) (node (lf 12550758563) (lf 981897977524863054) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 1022438072832983078) (lf 811043) (lf 811043))) (node (node (lf 13892706443) (lf 3309881) (lf 792721500716531744) (lf 13892706443)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 1071970524325265550) (lf 117655797940308) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1049465172316979368) (lf 1044959923018727518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5972893719) (lf 3457381) (lf 8191237171017337569328) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 125359358771296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 9371981942711529554020) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958095) (lf 7231817309306648477710) (lf 1958095) (lf 1958095))) (node (node (lf 12013887651) (lf 14362386518) (lf 1044942872669454404) (lf 12013887651)) (node (lf 17114325175) (lf 1080962874132299828) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701915) (lf 1022401787874983958) (lf 69825498701915) (lf 69825498701915)) (node (lf 7986798647) (lf 7969822183543728963604) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253511) (lf 3162383) (lf 1044917583902015510) (lf 1253511)) (node (lf 97318390243469) (lf 1144034161046044762) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 1135009369001230394) (lf 6107553867) (lf 6107553867)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456911) (lf 3342661) (lf 8191345248612301635616) (lf 11879456911)) (node (lf 31339638464533) (lf 12483231802) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 126451891093588) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 720652911562194956) (lf 2056429) (lf 2056429))) (node (node (lf 14564139161) (lf 3482023) (lf 8560136028093227171896) (lf 14564139161)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (node (lf 103972048137830297449857048) (lf 1022398488668962828) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 958515) (lf 7231916388498450808846) (lf 958515) (lf 958515))) (node (node (lf 8412526040113757855876) (lf 16912539772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855787295642878112) (lf 9298194940028278063156) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025195735) (lf 1022439171270885398) (lf 123710025195735) (lf 123710025195735)) (node (lf 66527500640313) (lf 999880487445594132) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 548883) (lf 1139548160517701820) (lf 8191075027137100775446) (lf 548883)) (node (lf 7046766631) (lf 1144013269854748677) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943860034904068) (lf 8486484158687564480566) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018337) (lf 1022418281220735008) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10403029131) (lf 3195173) (lf 8117360110635189665818) (lf 10403029131)) (node (lf 12819161231) (lf 117659287601196) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939107644646129676) (lf 1035940072535146572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266394310) (lf 972881979761164350) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7010609516003201613862) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 131955220676686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1035945570093285462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389500973) (lf 8191237151226128269324) (lf 8389500973) (lf 8389500973))) (node (node (lf 6375858209) (lf 3506557) (lf 8191237177614407335996) (lf 6375858209)) (node (lf 9224218816401005428890) (lf 8855401020266358947884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1022405085873045518) (lf 122610245066907) (lf 122610245066907)) (node (lf 1859795) (lf 5682272796012252938260) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 8523817073) (lf 6936804516513626652694) (lf 1597603)) (node (lf 15637881001) (lf 102263507550266) (lf 15637881001) (lf 15637881001)) (node (lf 127007486173379) (lf 1135007169977974838) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179297) (lf 1022435873675477028) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112709673787531) (lf 3309875) (lf 972862187813601306) (lf 112709673787531)) (node (lf 1450153) (lf 125356405981236) (lf 1450153) (lf 1450153)) (node (lf 52232238784527) (lf 8855446074954330406990) (lf 52232238784527) (lf 52232238784527)) (node (lf 108807751456828358694338600) (lf 1022439174492110918) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118207768879251) (lf 3359067) (lf 8560136023695180660784) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 126458199326806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 8855464099248444571744) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735143) (lf 6936651389728249266190) (lf 8523735143) (lf 8523735143))) (node (node (lf 1335331) (lf 12214902838) (lf 8191246185913173721150) (lf 1335331)) (node (lf 16980091053) (lf 9372026947921477763116) (lf 16980091053) (lf 16980091053)) (node (lf 12839492374438441812044) (lf 1022408384810631188) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 16980549813) (lf 6493992585651732906004) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1368199) (lf 3178761) (lf 855766397941694486) (lf 1368199)) (node (lf 24741897609229) (lf 119855693643860) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 1022420481317765168) (lf 1859747) (lf 1859747))) (node (node (lf 2214731791) (lf 3473723) (lf 8117396142730743578656) (lf 2214731791)) (node (lf 12148170915) (lf 12214796342) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1080983764853276756) (lf 62127843434573) (lf 62127843434573)) (node (lf 893003) (lf 6936615359831718608908) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3408231) (lf 990888681219424304) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 138553498501216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1144039658134372452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584161841) (lf 8191048001141289992206) (lf 7584161841) (lf 7584161841))) (node (node (lf 55528894341157) (lf 15033475168) (lf 8560280149878373056580) (lf 55528894341157)) (node (lf 17114325179) (lf 8265105214304626065460) (lf 17114325179) (lf 17114325179)) (node (lf 6510338127) (lf 1022413882503069718) (lf 6510338127) (lf 6510338127)) (node (lf 17114783927) (lf 7231970434992514236436) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1253509) (lf 3227925) (lf 8560289131788860375062) (lf 1253509)) (node (lf 103915460010125) (lf 1080989263955099748) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229124) (lf 972878681226281016) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 792721505079378060) (lf 3260743) (lf 6936768495413189017636) (lf 792721505079378060)) (node (lf 93091568025198314593337364) (lf 13690896460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 1144046255204073556) (lf 6107586627) (lf 6107586627)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431))) (node (node (lf 50031738707979) (lf 3473779) (lf 7969876246530466807864) (lf 50031738707979)) (node (lf 833265998702641304) (lf 139654889193596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905540248) (lf 1022407284762116108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 811091) (lf 8560081961807954444302) (lf 811091) (lf 811091))) (node (node (lf 10847144904496058220550) (lf 810742499852582956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 104465954111648) (lf 1135006070466347060) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862871) (lf 1022407285701640218) (lf 140202833862871) (lf 140202833862871)) (node (lf 1007707) (lf 6493947550754970746902) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1204357) (lf 8523604031) (lf 7010501420816051503126) (lf 1204357)) (node (lf 3825606697) (lf 837769595174993974) (lf 3825606697) (lf 3825606697)) (node (lf 1026930679425286276) (lf 8412724203990356328502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 124805307826208) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476787339) (lf 3162407) (lf 7010591495007622332442) (lf 11476787339)) (node (lf 1071953479747289230) (lf 131952938975276) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121509793800333) (lf 1144026463994839116) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243941) (lf 1130525565012131902) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182836929063844724740) (lf 3359063) (lf 8117450189224807006246) (lf 10182836929063844724740)) (node (lf 31339772796951) (lf 14362001492) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400518164) (lf 1144031961552978006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175177933) (lf 8191327223218675843084) (lf 16175177933) (lf 16175177933))) (node (node (lf 4228079631) (lf 3408255) (lf 1044938474622943292) (lf 4228079631)) (node (lf 68723570860085) (lf 981879284820557868) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 1022420479036063758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007157) (lf 6789077440436839301140) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 8389599329) (lf 8117396137233185439766) (lf 303109)) (node (lf 3959791659) (lf 1035930177802911802) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 1022413883576811558) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918813498284261508) (lf 3522869) (lf 8117540254620284813338) (lf 918813498284261508)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 8855473096552094679118) (lf 122609439695047) (lf 122609439695047)) (node (lf 128108608659625) (lf 122052435230800) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 963853893275631750) (lf 3490139) (lf 7969849220534656024624) (lf 963853893275631750)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 9298194964217533874272) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114734831) (lf 675618014800035854) (lf 17114734831) (lf 17114734831))) (node (node (lf 2886000675) (lf 12482723847) (lf 1044939574134571070) (lf 2886000675)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218701) (lf 1022421578950361108) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523817079) (lf 6789149498030877360148) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 204817) (lf 3293449) (lf 8560145016600784257046) (lf 204817)) (node (lf 33538124849165) (lf 131950321729620) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 8486511182484352008250) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280644) (lf 1130511270421233712) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3350935) (lf 8191210140623480274976) (lf 3288473613)) (node (lf 12282388627) (lf 113262180548666) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487368) (lf 1080987063388209236) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 909387) (lf 8191020978444014092300) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3309929) (lf 8191345257408394657840) (lf 10805780631)) (node (lf 66524279136309) (lf 15301804132) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 9372026979807314968678) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507124990184) (lf 720654011073822734) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125905692565667) (lf 15301927012) (lf 999917870841004112) (lf 125905692565667)) (node (lf 12819341473) (lf 9371927873127721943092) (lf 12819341473) (lf 12819341473)) (node (lf 6376087639) (lf 1022424877619511318) (lf 6376087639) (lf 6376087639)) (node (lf 1144050110474928310) (lf 8191201126827155750932) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1384593) (lf 3162391) (lf 720660608143589402) (lf 1384593)) (node (lf 8707709976289488486564) (lf 1144046255204073479) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 8265105227498765598796) (lf 13893197963) (lf 13893197963)) (node (lf 65427989127207) (lf 1022421581634715708) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3422724115) (lf 3457357) (lf 828752496758816804) (lf 3422724115)) (node (lf 103916265447589) (lf 125358016593996) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 1859755) (lf 792710505600253964) (lf 1859755) (lf 1859755))) (node (node (lf 119857170497674) (lf 3375481) (lf 8117540271112959230008) (lf 119857170497674)) (node (lf 34638576115755) (lf 9371765739143089799212) (lf 34638576115755) (lf 34638576115755)) (node (lf 123159866572952) (lf 1022420478901846028) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023669) (lf 8191201123528620867598) (lf 2023669) (lf 2023669))) (node (node (lf 12282306727) (lf 1026915279751708679) (lf 12282306727) (lf 12282306727)) (node (lf 13356277955) (lf 837769594302578742) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1022421579353014298) (lf 140202699612367) (lf 140202699612367)) (node (lf 2056411) (lf 693636811356061718) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 90119) (lf 8389369917) (lf 6493974572352735019030) (lf 90119)) (node (lf 127005875298467) (lf 1135001672419213317) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 8265069186607118663734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621446862) (lf 1022435873004388378) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 7379454317793767374980) (lf 3178785) (lf 7969732114849716273178) (lf 7379454317793767374980)) (node (lf 11879669903) (lf 1144052852743716988) (lf 11879669903) (lf 11879669903)) (node (lf 51132727140421) (lf 8855446073854818779212) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777095) (lf 1022435875286089788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3490127) (lf 8560136017098110894116) (lf 12013707411)) (node (lf 134702591025301) (lf 139651667968076) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 8486511197877514797142) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389533805) (lf 7010591487311040937996) (lf 8389533805) (lf 8389533805))) (node (node (lf 4228128795) (lf 3187075) (lf 7305766440476973973564) (lf 4228128795)) (node (lf 94905178124557991190806554) (lf 9371864818334892130348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 1022435872064864268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7969885230639977381902) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 1148555360443678910) (lf 6789194535126662774806) (lf 1335431)) (node (lf 12416524455) (lf 981884783251111990) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 1026920778652483638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510321697) (lf 1022408385884373028) (lf 6510321697) (lf 6510321697))) (node (node (lf 1155085) (lf 3309867) (lf 7231979445490303877146) (lf 1155085)) (node (lf 1369121227708629008) (lf 102266661453876) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1062970472097464460) (lf 8855401038958056620110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454243881) (lf 1022438074846249028) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 810731505810817156) (lf 3539287) (lf 7010609521500759752752) (lf 810731505810817156)) (node (lf 65424767508519) (lf 16107044948) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1026940569861783642) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484301) (lf 6789068429939049660430) (lf 16980484301) (lf 16980484301))) (node (node (lf 6375858199) (lf 3277185) (lf 8560289152679581302844) (lf 6375858199)) (node (lf 12685107373) (lf 8855464070661142249516) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057755) (lf 1022438071222370318) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566565) (lf 8191029990041315360788) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1613957) (lf 3162371) (lf 7305757412386998288406) (lf 1613957)) (node (lf 1400995) (lf 1144026463994478599) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491))) (node (node (lf 5301739535) (lf 3178809) (lf 8560036935707285307424) (lf 5301739535)) (node (lf 3691421747) (lf 12214501430) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491791) (lf 1026938369496236116) (lf 131406606491791) (lf 131406606491791)) (node (lf 1080992019110461640) (lf 1044959922616074328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1677910037) (lf 3375461) (lf 882802289357127728) (lf 1677910037)) (node (lf 105015642742935) (lf 14630715482) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 9372081019704308629600) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958119) (lf 5903651735997144842254) (lf 1958119) (lf 1958119))) (node (node (lf 11476967587) (lf 13825531982) (lf 8560280146579838173246) (lf 11476967587)) (node (lf 1564859) (lf 8855364995867386429492) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1022438071625023508) (lf 1826911) (lf 1826911)) (node (lf 8523800663) (lf 7010591491709087449108) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598057) (lf 3260685) (lf 972859988790345750) (lf 598057)) (node (lf 95119232770189) (lf 1080983766262743130) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1080966173204283450) (lf 1663051) (lf 1663051)) (node (lf 130307766132901) (lf 1022439173015715888) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 82209907429036952849072140) (lf 3195205) (lf 1044923081460154400) (lf 82209907429036952849072140)) (node (lf 29140480991253) (lf 125356808634426) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461164236816) (lf 125352379449428) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 109412288176133264657432618) (lf 7969687071156861091852) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 3506539) (lf 846777890384609336) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 138553901154406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103971162662587912732344344) (lf 9372081028500401651824) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132506990739632) (lf 6936714440123032567822) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 8412490009117514285188) (lf 1089656) (lf 8560289168072744091736) (lf 8412490009117514285188)) (node (lf 12685090977) (lf 8855464075059188760628) (lf 12685090977) (lf 12685090977)) (node (lf 6376054863) (lf 972859991139221526) (lf 6376054863) (lf 6376054863)) (node (lf 8121032793) (lf 8117450179329202356244) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 286731) (lf 1139548161054703836) (lf 720658409120333846) (lf 286731)) (node (lf 2751782949) (lf 1144008871808172039) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 8265105215404137693238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338141) (lf 1022407286104293408) (lf 6510338141) (lf 6510338141))) (node (node (lf 2885787659) (lf 3326241) (lf 7010555466210603302938) (lf 2885787659)) (node (lf 16040468623) (lf 102266124582956) (lf 16040468623) (lf 16040468623)) (node (lf 51132458639373) (lf 8855464088253328293964) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608413863) (lf 1022424880303865918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3260753) (lf 8117450188125295378468) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 123159127523406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 9371954913417183887446) (lf 64327403610133) (lf 64327403610133)) (node (lf 7315693645) (lf 7231979437793722482700) (lf 7315693645) (lf 7315693645))) (node (node (lf 6375612439) (lf 3416479) (lf 8191210156016643063868) (lf 6375612439)) (node (lf 9224227824150620029098) (lf 94566053740588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350227) (lf 1022398488803180558) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056419) (lf 8191345238716696985614) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597579) (lf 8523849849) (lf 8117360108436166410262) (lf 1597579)) (node (lf 15637749925) (lf 100064484589622) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 9371981917422762115126) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510223393) (lf 1022421580024102948) (lf 6510223393) (lf 6510223393))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 8191210137324945391642) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 117659824472116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784583) (lf 8855419053356566134862) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500738633) (lf 124807857963078) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838921751) (lf 3277145) (lf 7969840213335401267248) (lf 5838921751)) (node (lf 30239992635415) (lf 119861129461846) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584211047) (lf 6051207674188580175886) (lf 7584211047) (lf 7584211047))) (node (node (lf 15100813465) (lf 12080685108) (lf 8560172060188781084734) (lf 15100813465)) (node (lf 139100906021037) (lf 9371981911925203976236) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767885) (lf 1022401787740766228) (lf 53332555767885) (lf 53332555767885)) (node (lf 7852564533) (lf 8191048004439824875540) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 581639) (lf 3416479) (lf 8191201127926667378710) (lf 581639)) (node (lf 12550758539) (lf 113258624122958) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195))) (node (node (lf 927820697673220230) (lf 3359035) (lf 8117360113933724549152) (lf 927820697673220230)) (node (lf 92484965266054652776169490) (lf 125356540198966) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998050958) (lf 1135024762163740756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080992019110232232) (lf 5534662810227242549260) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214797333) (lf 3506533) (lf 891809488611885104) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 126458870415456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9298240002412830916708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1974385) (lf 693632413309550606) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 14362402902) (lf 8117540277710028996676) (lf 1351717)) (node (lf 2089151) (lf 98964100251700) (lf 2089151) (lf 2089151)) (node (lf 6510338139) (lf 1022405086409916438) (lf 6510338139) (lf 6510338139)) (node (lf 7986667575) (lf 8117396136133673811988) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384583) (lf 3408145) (lf 8117540252421261557782) (lf 1384583)) (node (lf 130304007577765) (lf 1144034161180262490) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521035) (lf 1144016568390189114) (lf 6107521035) (lf 6107521035)) (node (lf 134706081079461) (lf 1130507972423172152) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10805715085) (lf 3162439) (lf 6789149506826970382372) (lf 10805715085)) (node (lf 64325255864341) (lf 138550948364346) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933443) (lf 1135033558256894036) (lf 5704933443) (lf 5704933443)) (node (lf 1941707) (lf 8117288045344570212364) (lf 1941707) (lf 1941707))) (node (node (lf 1269787) (lf 3359091) (lf 7969849224932702535736) (lf 1269787)) (node (lf 12416639145) (lf 139654083887216) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509769) (lf 1022399588180606988) (lf 123709622509769) (lf 123709622509769)) (node (lf 974947) (lf 7305703364793423233038) (lf 974947) (lf 974947))) (node (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 104466222612656) (lf 9371981916323250487348) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025195727) (lf 1130525562327777302) (lf 123710025195727) (lf 123710025195727)) (node (lf 113643491687329514818043960) (lf 8191327227616722354196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548899) (lf 9335178535360133824700) (lf 8560009908611962896406) (lf 548899)) (node (lf 3288670245) (lf 1144013270325116980) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 8855419040162426601526) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338129) (lf 1022420480244023328) (lf 6510338129) (lf 6510338129))) (node (node (lf 11476770955) (lf 3260709) (lf 8191147086930162090010) (lf 11476770955)) (node (lf 16040386703) (lf 119858310889516) (lf 16040386703) (lf 16040386703)) (node (lf 121509793849541) (lf 9298194953222417596492) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870068535266394278) (lf 1022435875420307518) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3424597) (lf 7969849215037097885734) (lf 1220629)) (node (lf 9002857885867424645268) (lf 13825409102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1080981566367072342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7315497005) (lf 972854491232206860) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812127759) (lf 3539325) (lf 8117459208518689669180) (lf 1812127759)) (node (lf 9224227823600260169882) (lf 9298122878036193493036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1022407284896333838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1859763) (lf 5903633724897170210836) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 8523817057) (lf 7010591492808599076886) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 963872583764852794) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044291) (lf 1144014369366933558) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961569) (lf 1022438072698765348) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552835723) (lf 3375413) (lf 990876586591518746) (lf 112711552835723)) (node (lf 1450129) (lf 126455917625396) (lf 1450129) (lf 1450129)) (node (lf 52232104501263) (lf 9298167932724164952142) (lf 52232104501263) (lf 52232104501263)) (node (lf 108807751488355205487591464) (lf 1044959921408114758) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118209782161559) (lf 3391835) (lf 7231979457584931782704) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 131955757547606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1026943868396666976) (lf 119311441748119) (lf 119311441748119)) (node (lf 7449927759) (lf 7010438366023221690382) (lf 7449927759) (lf 7449927759))) (node (node (lf 2617548835) (lf 12214919222) (lf 972881979022901310) (lf 2617548835)) (node (lf 139100905971885) (lf 1144008871808794668) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890977997) (lf 1022413882368851988) (lf 123709890977997) (lf 123709890977997)) (node (lf 16443547829) (lf 7010501419716539875348) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1630343) (lf 3211529) (lf 7969849206241004863510) (lf 1630343)) (node (lf 33538393350181) (lf 123151745449989) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 8855419042361449857082) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 846773495223779376) (lf 1876069) (lf 1876069))) (node (node (lf 3288473615) (lf 3506491) (lf 8560118000500578123808) (lf 3288473615)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1135026961187029076) (lf 62128917192783) (lf 62128917192783)) (node (lf 892971) (lf 639588118269378572) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3424615) (lf 999895880608383024) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9372081021903331885156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129454063665) (lf 6493974567954688507918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88253503491431971867082756) (lf 15033171975) (lf 972886377069412422) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 8855401024664405458996) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 828744801452490774) (lf 8523620447) (lf 8523620447)) (node (lf 16577781975) (lf 846758099175309332) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1384581) (lf 3277077) (lf 6493974574551758274586) (lf 1384581)) (node (lf 130303739076749) (lf 125353252028516) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1008918473160163404) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041039229092) (lf 1022435875017654328) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3293511) (lf 8191147092427720228900) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 138546787582036) (lf 6107586579) (lf 6107586579)) (node (lf 1958091) (lf 8191093036038052151308) (lf 1958091) (lf 1958091))) (node (node (lf 120409073868947) (lf 3506547) (lf 8117450199120411656248) (lf 120409073868947)) (node (lf 1531963) (lf 8264952087519248678956) (lf 1531963) (lf 1531963)) (node (lf 123159866687640) (lf 1022408384273760268) (lf 123159866687640) (lf 123159866687640)) (node (lf 811059) (lf 6936804512115580141582) (lf 811059) (lf 811059))) (node (node (lf 88859811120682653817520134) (lf 819749699107340332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103366442483872) (lf 1144013269855305780) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202833862863) (lf 1022408385213284378) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007675) (lf 6936669408524805292054) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335429) (lf 69826975227999) (lf 8191093041535610290198) (lf 1335429)) (node (lf 7046832169) (lf 918834388467810358) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878448541828) (lf 8486511180285328752694) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510321753) (lf 1022435873407041568) (lf 6510321753) (lf 6510321753))) (node (node (lf 13624270987) (lf 3227943) (lf 8117396139432208695322) (lf 13624270987)) (node (lf 1071961176731369614) (lf 11543707692) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130305886822541) (lf 1008919572671791182) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500755045) (lf 1044959920871243838) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182981044251920580612) (lf 3408215) (lf 7969885243834116915238) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 14630469716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 16175177901) (lf 8191345237617185357836) (lf 16175177901) (lf 16175177901))) (node (node (lf 6375563279) (lf 3441023) (lf 8117540273311982485564) (lf 6375563279)) (node (lf 68723570860077) (lf 9371927868729675431980) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 1022424877082640398) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389599349) (lf 6936651393026784149524) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 565253) (lf 8389533793) (lf 8191183113528157863958) (lf 565253)) (node (lf 3959775243) (lf 1080966174076698682) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 8043708259921224646714) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958095008) (lf 1022418281623388198) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7527046280383705464964) (lf 3408183) (lf 8191327230915257237530) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 139650057355316) (lf 132503030833297) (lf 132503030833297)) (node (lf 113813078204559) (lf 9298194954321929224270) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789404873) (lf 124809468690512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026202252887867526) (lf 3539291) (lf 8117423173124600873008) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 123159932829786) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1080987063925211232) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194319) (lf 7969669057857863204878) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422871587) (lf 12483354682) (lf 8117540274411494113342) (lf 3422871587)) (node (lf 69823216705591) (lf 8264979113515059462196) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135155916) (lf 1022424877485293588) (lf 123160135155916) (lf 123160135155916)) (node (lf 8121147495) (lf 7010510426915794632724) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335889) (lf 3326217) (lf 8117450180428713984022) (lf 335889)) (node (lf 59926403915789) (lf 8926462036) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 8855446063959214129210) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280612) (lf 124806381568048) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3547567) (lf 8560145022098342395936) (lf 5435957261)) (node (lf 12550824099) (lf 12482936890) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1135030259721961556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909355) (lf 6936651388628737638412) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3359083) (lf 8560280138883256778800) (lf 12416393367)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1135033558257041510) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367919587504) (lf 8117288046444081840142) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125906229436579) (lf 15436144742) (lf 999920069864292432) (lf 125906229436579)) (node (lf 12819308721) (lf 8486511179185817124916) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451407) (lf 1022425977131155478) (lf 69825364451407) (lf 69825364451407)) (node (lf 8121147497) (lf 8560136008302017871892) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1646737) (lf 3211543) (lf 7969714100451206758426) (lf 1646737)) (node (lf 8707655931444491223180) (lf 138547391594616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 8412697194487219961932) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 1022424880169648188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3490125) (lf 7010609514903689986084) (lf 1812127763)) (node (lf 103916265447573) (lf 126457528238156) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 8855419057754612645974) (lf 14698569923) (lf 14698569923)) (node (lf 1663147) (lf 8117360102938608271372) (lf 1663147) (lf 1663147))) (node (node (lf 119859250946194) (lf 3408249) (lf 8191327247407931654200) (lf 119859250946194)) (node (lf 94905178124558541550665770) (lf 8264979109117012951084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022421578413490188) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 7969849201842958352398) (lf 2056437) (lf 2056437))) (node (node (lf 15503532199) (lf 1035922479140667399) (lf 15503532199) (lf 15503532199)) (node (lf 13624713411) (lf 9371783759039157452854) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 1130507970409906202) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056379) (lf 7969687076654419230742) (lf 2056379) (lf 2056379)))))))
set_option maxRecDepth 524288 in
private def p37210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25344b688baa663010402282b3048609fa997c2611296260c455532d8df21d8a914d2290ef54cae1078e4ea63b4c74034532980d24c7405953278e7a209a94fc73b0d2d255e3a0929e9207255c4c18902a64b25b44a653238e6a1a0242cc97b10b201a2990c4e526074c0c034531f9296260c4c8487d930e21f24b8c98f12e21dea2b6c56d023e49164958873931221ca431c863248a0aba5bfc39d16fd2de65bc839d170115b6228856ca63b4c2c42b531b911606b266fc5a70b5a16ac63b4c89a63632242d48cdea637168c2d28c7aa6330ab41b388c911614c5e028805505394c5618b829a9183260c46053138f5e25ce4c189730ef524b64bd892c90db261c4365311925a25ec445530f8f9614ac9438680a61b242c985c98910c54c260b580f3010d4c1e0b583f68ed716b40b8876aa60b234445f485b80d2216c497530390b225ec486530182da021a97fc2b907e906063fe87ff02ff0604015817e85870b0c1608086a5fb0acc97dc741053d4be627c840508754bde1ab834f0216057c09e52f5842e075a979c7fd0e9211ec416878b0b2d4b863fe859b0b321bdc97052a58ff61d2c95252f18fea0b340b892090b0e4bbe46c88df127d4bb63fd87d10e86209a96cc7cf25b14b1696288269243260c49049618e66135437389610971241e4a28906a5d7237c46c52e985620a6a973c2b1053d25664b68958a5031fdc1df9280a5cb1fdc16683bd06fd4b8e911898aa5c31e2c41652df89e617242c252d58ffe4b52944c64925114b7607680cea5b71bec3ca859ca5b304bc19b52d7884a1a0296ac38f0f0a2042969c71b10214b463ff82d9078a0e5a8f9c463010d05de3ff91f1072a47cc16f82e102ed48763ff8813102a1e1490e52cf90b601a28f8c7ff0dfe093412791f0919325ec464496192c2263c48048cd92862332966c4f30a594b2e34786cca5931c743ae52c78e3a4b0a2abc7ff0e7a155a962c78d071d4b0e3a08762a5830ea4905496592ca1b9a905c7ff102a204c378878524154afe3a0829aa57b16e440987830b2d4a6e3ff879905be0b8494d859e931b1ffc2cc8799072d213e427898c927b1ffc124893ca5770924380447d88fa248249ac99b12694ae603f8083036547fe3ff88110f0a47fa95bc43923d94ad638d92b38e7e1d72958c73d10554abe097905aa55b042c0a145778aba14b22b9c573010615da955c7ff0aaf0f2441545518aae1e2c2a8447d9306267a23cc47d08f200da342c6490d094aa6328874508721f5c34c52a78fa62092952c3d5104d4a8e1eb882692bf08a4111867690a7214c4af86e6a5431b9c4c5899b12bd4a7e15c875e927b0f1c1c9485190a224f294ec98f126d05de240929a8147028c0bb929b88fe00da94cc47708e600da910d221126d4a5e019817ca52b4a344cf52938ca6195401b48fd92da23f2906c5bd24194a4627685a90b094a3e124829ea51b260c4ab51f9a3f21b9a945c3b524654a262128684a50f25644b68922a50b1b9c49d896d12c94a0e15e827ca5030b341bf527f82c204ea93ec4eb0a5549ee49a899b11f545863ac875322c149e627c8558a4ef24d44cd898aa4eb1d1c10552738e8e48da938c36700d2232c42dc96910b549be1fe843c862f011411181c503d10c361868785062d02ee0208271017549b627c8598a4d70424083879aa4d30b4c1c7526782761f6c09e52658132092c380526385a20d42091c04305a20b7409151ed8fb247b2930c5330a761e6a92fc6290eb2139292ec04302ca021a921c68f08be490a348c6510d221c0292dc1c503ce079492cc7b70621495e0e281e6a4ab0c4418687b7045e1b32929c057080611c421d5251844a088c13e44bd897a47ac21f83fd094147ae22d84a0897b12f48f5524f82da1194925524d88e21c02000c01100021434207524380aa490a925c055044e021a924c1050245491e0828165024549164c488aea487082c01a843ea483015c22f8086a1cf1d543ac90e6a47f09d491d523da47602f4395827ca477010405d48959312225200fc055003d48de1119236a4730f841f583e7224d48de02a81c5041523be02a8227003f082c00f8086919f0044003800100d2109c42a876d930e23ba3b5c7f10ed616241c089350eda214c4c588088ed71fc446788d710a621444c5893d0b0e16243b586d5101148d63a583cf104d48ce3fc87210f662042918c3cb07e148be3f987c907862082916d22d1012262c42988cf12de0dfc371877aa45b1b4c36b922b8ef60dfc914c9731306234a913c103025148163fe85ef2409489603d8574a3f713e43fe91fb0b3e11fc21e52239336233a0fdc2db06de07ec1a75221909e26728f7d1ef0b3d487e39483b5050147f632387af0e2247f290ec6f1071d486e39385bea4330b4c18a5217926a13b42068853122a145233ac64f0ce948563ed879aa427073c1528260a4231ff423a859ca41f1ff48fd520d8e4e2052905c3c7071d48260b88386a40f1ff427c85f9240b11ec2cb52038ffa13e42fc847b0b3d48064ce88d1931e23428ffc249071d47f60ea8660a3f711ec27c859ea3f3263c4b051f78fea13b42d58584a3eb1fd40b883829333266c4cc51f38b3a1e641ca51f18b3a47be27f8501006d47b6328874704121a628f5c403088547a63ea882c8d931744234842509711b1e36380850d91) (ReplayFast.packedGroup 6 0xf0446c8382a72b0b241c053938efa48d29c8d26b024d4e3e42b88b305594e3634f925b8e1e496a8c1c7eb0fce460a8f3d1e722fd4af62d492bd12914e2e2de863ea71326749c3d29d12914e1693b8808a70704c443e884aa7031ecc33a537f8e4e203a9bec09b25b94dee04d80cea6f31bbc40753778e9a16f4238920d0e4e133c1da84a7019a032c91d537588e2132215bc2b7056a021a4aec5a508d625729b9c74b254d4dc61e7936f8e9620aa9b6c65d26d7145448d894ea6d30e6449e53678e4e16ec40746c989a61b229b2c7d324694d8e1d49232a6b711ec2dc8596a6971c9c40853298e924a9a8f3c7e923cd4c8e3938814a61f13cc2d692f788d6161297ac4230d014bc62db8596a5bf08ac0f652d789da4b162368584a57b1454951c91712714a46085813a855f215c45982aea4bf17b427c8596a4b7103432e523d8e1a2022916c0f30365482611986cea3f71d2441244cb8dee132a8f7c3fd087d252623589489353013c9ad499b80724ca24b0c46912c1263e3f8922c931319249874987877a4bc24c1d00d25ed26063fe91ee92f7011492d4979808248f24bbc7cb25ad25d63fe92bc92df1fec96244bd80ae12f24b6c45524bd25ae02b91fa92d31fdc90446c98e6e1b224b3c649269525963fd92a292c71924991495d8fea4b7a4a9c03d25e925263fa929080031144000465d8c8e197208ec03b02391a06324868083b300f40ec41db807a076a0ebc03d03ad104601f8410881f00fc2074413807e104a057c039015d02c601c80b0815700e405540ad807202b2059c039016504c60258130824300ec09040c9809203220fac04d03e907de02681f683e701340f94415807e10520fcc04d03f1047e01d811e8853013c214442b809e10aa213c04f084d10b6027842c8d0719243414945931e2522448c99b1121217e4cd885e8387266c0e1491d9336254a487c99b123900664b4801891d725a4475489792d2225a433c96910cd23d64b4890e91e725a447a484992f62122474c97b11d1227e4bd889e90eb25ec43a48df92f623ca462c8df118922f646f88bc87f725141fd4925928a249248dc945123523fe4a288fe929725b44b2494392da25aa499c983130122e64c188b8922f260c48b48ed9306252a46ec8dd11d9244e46e893291f3237448948e791ba23e2167c943059d21764a1885c91c7250c4ae48db9286236a459c943116522864a188a09133250c44c48e1928626a245ac98911cd09064c38240908f261c423489d930e22723bdc9790ef5229e4bb877a914b25d43bd489192de1dea373c9670dcd21be4b186e687f7238c1fd485f91c20fea167c8b5059d0906452824090bb229c12041c39122070a073c86f01cd01a642f806890af2174034485590ae01a2425c85500d100664258018909b213400c4849909200629b0c40d0e1e1eb424a80a70506073c33048d991b2237c4d288208707178c1e0817107021de43f983830dca1dcc36f8821126f26744c789370b190dfe3fb837e870f1fdc1c343818fee0e021c2c7f7070920263f8880890431fcc41045898fea16222c6c7f50b1916163fa85848b0f1fd42c3458b8fea162a32fc6470cbd198632386608807015c201534980a24d2293fc05324fd4c9e3fd9326a5bb014496e529f8ca24a7a9afc71d266d4be602b92f8a5fb090c97e52b18ff64ac2969c7f925a54bce2fe92f2a5571d2c95552a78ff64a9a933c05324cd49d602a9274817703c405d495f8c9e257a937c05724dd4ab602992aca41b1fe4906526d8ffa49b2934c7ff24d1495e1119256a48f010c92352438452490a924c043249148d63fd923484170154105443f80ae10fa221c057088510f602b843c8877015c21d444180ae1102414c7fb1051209e3fd882690571fec41548258ff62092416c7fb105947a63fd91e883cf01140f3459b8ffa166a2ccc7fd0b310e5e3ff83968b3f1ff42cf45978ffa165a2cec7fd0b39204e3fc88128183010406040bd808202f2203c653080d04a60218128824b010c09246998ca21a62913c043244d04f6029813c827f014c09f414380a6050a0a0c0530281033e02880ce817f010405f40c38082030a093c043024d04ee029813a8257010c09546778c9e19da34bc6510d2d1a56328869483cb01140f241ed808a07b20f4c04503d107ae02281ea8837011c20d4419808e106220fc047083d1076023841c8843011c210438f8ffe0e3a1c8c7ff07210e4e3ff8392872b1ffc1ca46798c9e19e240bc7f9102d20563fc881490231fe4408480f8ff2203a013c045004d4cc638f9330a5b71ff496d535d8af21902423c847003149c60729270a6b71124990409f813e1c029acc5f102fd4d5e2c8817e880b10fc32984050f354d563cd8115269d4d4e37e824f049a1e6c9a8c4fb09fa00da9a7c6fd269d15b60a9803f0ad94d3e37d80a525254d368889121064a40a29a5c7350d05100e201843ca693027c06753478bd617a465553458e220754130534180ae154283dd3411609009e037802703d14036029805506ad3d6e7ad900d032e41ea7afd0812026065c7af5343804600940be5341965616a45a4533f82a249c299ec7a70e1a191c3f88947116e262c33082f70a22202299dc8bb115b25b4456533988da47da99bc73f0ec524164b689048adb14342b653358a6a1e6a999c2f3129b)) (q (ReplayFast.packedGroup 6 0xf4ca398be725da260c3968d2903de1f2c944547b9a8650ac65a54298f5250a2a3cc3d504924a943c68396a11734bc300908b0e922f9aa3bc5fb0b8151d62759408a8e70b641e98bcd17cd51c63879444a8df219c43b546d84920e5aa35c46b092951a65f08d3503aa2e829f3c3d527cd508639483af10210d5e1048356a7d74c34057500d821604f2633c2c706692f9e3ea83d3104d2f3637c839697070b643cd49078c521242296c52d27d6241c5f386330b7a2e0c49f92eb16de2f341cc900c979b24ec992923315d650845698c67164e2f342768b0116b62dac387840d275e1f9c32e5451953a0e6c55c543f80f604929fdc72927670ed44084bcd8f622f32806c38315d5344e164823d28a52f9e5b7946716a1241e2d094510b7a241c68994690be64fea483c3a9246624e442889a316de40349fd890728b620443c2943f28d62b4a483c3a90de250bc569922f0db2241c3e487f5058a0b4c4b98bcd27661ebc6724bcd97ce2f32a35c7f5164e4ecc55c542f85b20f141c7500d87522dbc42889a30afe17cc80693538f0a4f32806c3a90ff24034a178ad2a01b0b641e287db201a0e441c7824f26a600740be54698b0a11ac5805451a8c62b4c5b787f50afe16842df872728b65144a33c83716d551963a287d708721a52a31c3a928830b64a1fc3c5273550f623286d0a87307543d7865e97cf1eb45f35435858e25caa19c6e5070d2e0e5c185f327f650faa0fc8d112d1344ea198d12a7d714b4918d43116d9319e1b59230976334fc6b3941f1a811dce3b98820974f0f141b583a507e12e561d393da8a5b518418c857f0b4250e49f4852d170617fc5ca817127f6161a5cac5a1189e13cca1e4b838b4250d2296c3190afe50e449f92eb0a5a0ef41668171070225a41cc823d246648d43be87d310221c9c3948b83172a2e9c5d893bd171914b649c8921063215fca1c93e918ce17fc2fb8c4f025e1f3c27994410a59319e49c8921063215fca1c93e927d617d46248c4f27f61f3ca048c66a7d715fc9b28600a7d30f241d493e927d62042a30cad328bf1f5491a545d8f7e25caa2dc7b507662042a2cc2430501515e121829ea8ab090c380545382e20e12a1ad43502e2312496b8c42a89f0754179541b8e26506aa23c4ed0b0d51162068660a86b161c2c484ed08da3282a10c2cd077a5082a16c8c50ef5422e5a2944f15a651141e1881928721684a169435282205fc2e085c3288e11c4305848321721d34267828d052a425c84580e50422138c156891191662442a28cbe127663372a27d4450fe216845698b2727664f4455c544d8fae1e6a9e9c74527a5512e3db8674a88b51145b754498dc21612a0bc7ab0e2a505aa23d41102fe42baa22d43926e1510e04980369ab31f343e18d58a883317c2b08c66a87f1684a1ed4110b0d50e6a1c8b6ca8771cd4a0a899f245d50e65f59430a86f1eac3d48bcca86b2c54a16d41108da162442889a3285950ce2768b26a8632dbc4178b6aa85f50ac58a542da8562dba9e8c3c727a150ae39c922e97d717042d08ad30bea17dc5f58d2f1a32330409787cf09e611b42c28939118224842988423084a356c3e892ed0e861a641dd83c903de31a4166833697d72fac5a254298e2620225f5cbeb15a5502609793ff8abe14b2966c55f0a292fae2d08beb28521fc4a0493fb1a2624e449093ff18ce3124627812f0abe4b32a14c7cf0f86345a5f5c5a127f60f249768d1327a22faaa13c7132709344e2c2846d16292fae3f8893912422fac16387ab282a2d8a5f5cd13178e2f5c5f59425825e10942984d138f9a1f3c689542382b604eaa10c93f10a24bac4d189690dbe48ba9d9c4ed0f920b1c3d8941d27661612a0fc8371ac54ece36e86e1276648baa0ec7c9127221444b989a30db248baa0dc715170550663eb8696a82f0e8440454158c921f344b94d65906620f46b25413877a31aa69fcd3f107a20bc6a1541182e22baa69fcd65106634fa9e8c24927a1503e11e839f25c94ffe0b882cd27fd50366f193bea817060c0c39056a8131e7c3d48cf0a80f0b3496c5405810a02042be53f3a7e6317aa01d3bf0a5915de2758576a80304bc96653ff930e161c37193b0a7fb1bfc14053fb89e613b466553f9825e1f3c96653f7859a0e029fac16102814fce41e8c66a7e303bc25253ef80fa02040d953ed8d3619da9f5c6e90de225ba9f4c77d0f0a209c37c838ea7cb4f945a853e78e9609244b753e596da4f8e41e8b6aa7c30b4c18853df82ba04ea9eec72308394f6e122838ea7b30b4c3cd5303a60613829ebc24527a14f5604b923aa5e311d497853d3887213229e8c3a524d14f3e3e8874310494f361e3939aa7971ec44b9447d88fa14b29e4d3250cb94f1e0e481e4a78b0ff421d53c3881a145424893c191fa24629dfc925114d4ef63d084f30abe4eba9bfc5bd26fd241e1e3838e8977241c25d53bb879e4bb2907c08309f2483c217856f0a9e15440859266a77311ec9dbc74d09914a16942895ca76b1c843d9880ea76725c44ce53b190a2229a9c0c72127014ebe20692bca75b057c09d53ab89f2167a365c2350d954ea611a86cea74f11b4279895512b64a7448389250b1a12ec0cb8530a74b418c0d191b0a7470a7c150824704154e86279855f23ee4e7e295939d924224e29cdc249071d4e669c28588a72f) (q (ReplayFast.packedGroup 6 0x331aadfd5bf0fce1fa473b55bf9cf61fac76355bd88ca1b32addc64f0ca22d8c34f8b5aab4756e471095a31c3d56e6adc862b0c4a3b0aadccebb0c423ae2ad5d5a72b5556de372858aab6b193c32a822f03d14db6387840d26d956c6ad88e1aab67386c2868e1e857f0afc3b155b18c5e3a8aad7c62f1d8156b63278653083956ae70e86291c3d56a632886530a7210faad3c62d0c5e3ae24d7c9af1366021aad2c3251b9d568e30e8e1cab1b010cac655a19c76372c1768e7aab3f193c328959d96ba2dac34e8b64ab37059409555998c9e19445938b250d3a2c8aac8d5911559565e105829aab2b3b043ac8e68994b17ac6525593845a07a2ac8ce151c1e0bb46d8558f9d6a3b142938decab1b041404a9292ab171e044075589927e4bac1c048178f66205a965c45f2595216e42d8566ab0f1ba4378829eab0b112c1fc850d085615a4479892eab071c9433a558190e60482abfc1612afb1504abdc45d0af14b2e11492caaaf30ff420e557791d624ba2a6c6930415151e2a3854d0f3555d6444957390e60472ab8c227041507160e281e4aadf03c491d452b89e614aaab6c2df049a0e3aab5c679045e19d2a86c7a12a1955a638e80ef094d559e38e84cd2a0a129a94dc7992535093e37f824d049e2602ab2c4f30b1954a62069528a84f1cf4aae530fa61e16b4a13476785861d963b386e90ec925de3248976aac7057409e45958f32163c2ca91f1072d55863a984b8aabf0b1c3e78890aabb0f24413555b8fa620a2aacc15f02814a6e2cf84812535555e27c854eaaab10e43eb854eaaa716540bb531b90b24c6aaa8c7250501553e1d4942e97071ffc5c1554d87620c3aaa5c5ed24d9552623d84c8aa8f542c32f55458bda4bc2153c0dd054e550e055930b115d550616b926b062954fe16c838eaa7b1aec39d875c89c7138c3f7553b8ae21902a9cc73d254d54de0ea88a5264a197aa9ac7e70a2954ce2fa93ceaa63252c452552f8bee4f3aa96d325127554aea938494aa531974248952791fe253aa92c5f11049548e2318420aa430b1c448510da21e142c886551f8766204aa8ec4630835546e2128988aa330b443cd5517847a0dfaa8ac72728b5544e20484a8aa231e34187550f85a64864187816502495436355865caa1725144bf4135806200ac09a948ea8ef49aca795253887e10ec9299476aa1304fca83c10f021a1e6aa82c09301d248ec05e949d2a0711c43a694ceaa030364056886511be12c421354ff848e0814a7ec747053553ee018815d040604eaa7cc50d01f20482255c4ab0dde128aa7bc2df049a0e52a7ac11d06c6233443c54cd888e0fe408f94cd081d53ce0b18124a9e319fc0fa54ef82be089c1a08374914719fc0fa842d11ce228a926c41d08321c8c92654ed913a07caa75c03901be212aa74c687098a10f2a73c68b0a7e10faa72c0db0072012c07c94e390aa21cc08f54e18de21bfc25354df82d203ac8f94001800202b2a6ec1d3082552fe231871d297d536e36794d98e321b32a6bc7230e3a530a268c50d07f2103a265c4cb09a14196027804b20c953563a1882c8af702042bd54d388be1102a68c6e90dee129aa67c72b28a9533646e887aa99705ac2bd54c9889a2162a63c7d90e8e082434b54c58dde1bfc13e43558e521ed440b434d86aa1e341a654c3846a50f2a60c15301f2149c09854bf8cca106aa5ec2dd05ae0dd2a5dc2d505b60dd2a5cc1110f3552de07c811ea96b07240f4430b845e00c4935830b296719ac0f454ad8cda1b42059c06100ce111420e84190cae120c0ec94ad016552c608e800d015552be082812486770d1419d879aa95b226443454ab8cda1072a54c0fb023d529e04a80bca94b51bc05654a385da047443b8867112e02b400781daa94301b403a80810486092c0f282d7006d032604580c8a93f19a420e549d812603a4067549b8f2e1e241a95499845607a2a4bc22d03cd07de0db81db03ee195c33d86cca3e7011c8f94015a59e01a444088e702620054213549589f2154a295c7c10ac2172429544e3912225f226ec4dd00c2138aa49c4551d810cfe19f8140a923149475f548fa6a2154aa46c78d29171e642a951ef88b647baa44c1b703ad50de13681e69737372c1788e3a8a5b14b42c894371735521e3ff82d9242952160b3812aa8ff09141c95437875224f2a0dc16b0aea4b6603f81b299430ea49fd82450f0a0e525cdc52d0b222e6c96c85b70bde17b45b78b6d0fe6168449e8399074a0e9ca1b941b1012262c4cc83c7049251f41cb8ad3058a1f24a15922f194e328436c84eb112151ee1708394a5b32db45cd947b0c0e521429685910b4220cc684893d074a0e9c5f08ba1282e26444c588c113320f1c124874d072e4b44162878d15a60f0c91792d90e6a07bc69d82a309861a62a3dd4850a5a16445cd85a10bf252241d283a7290e35045f08ba1282e262c4cc947b28fd522629685911279521e4198b6ca90b2e6c5b7548381de030aa40c15d028151fe569947d84924b42a3bc7450e01422e04d817c9a5303a4061485d90ba2132296c52d16892fae0cb8f58875b1ed41d682d310222f6e378839497374fa4296908b0be218cc2fa85f7195e34bc2d083c917d60b645d38d29172a2f6c4aa8b9b109e505a845d08b0b2251e2a39c21b259d422e2969477211534a667f82d90faa) (ReplayFast.packedGroup 6 0x5a6e241963f81de02f21a3c1031f86018c10680f7006200cc10982190442444487a913504161a3c89594ab22520d1c041816102ba44bc864850d299a120cb4d4347844244d4106803104264444105868f225600cc10c90f51caa396434695072c7e52ac89483f905c619ec0818fc300ce018c07b8347225e143409088710eda10acac0c51f02810d1e019821921ea088489a94ab225211941a38578aae758fca834347841a147c1a3912127d756041ba434782063f0c0338063041a03dc0188e551cb2084c10c8221222243d489a820b0d1e1a3433d912b2a0e0fe4b1f842b05c655cc4784133841a040cac0830d0062043418887b703ce094401996ad226a52ac8949121042644441718fc3021642340998347224e4fac0c390c8a7d7084c88892cb22560834b528025003a021c368964b01d61d3c77c8f6b225a12c49f55581ad5a44d4b51820d1caa3964ac083410fb24444b4f820f21e956060af96a3021e395472c95812222083cb5390f4ab03042c846958121925a5c0c39685ad0a3daaac0c20d02be040cb5691352d461a3c895867b05c63f0c033806301ee00ac012801d24725aa407580cf29be050492784ad2252147c897842d0a1a560447856a982165aa484656af81de48eab56d6a3021e395472c821b042a088487a911122420d040af96a785f21f5c0a056a3841a00c4b519135042a0884888960922415a8e17181031f86019c031820d01ee00ac72a8e592d4e541c3db96a30d995aae0678f6aad4f0b8c0818fc302164234086820d004a00743be831102be5a9404396a7219203ac91c96a9833a3daab53c15f03120cfc2a59132ad4b019c03180f700565a8e03f845f08ca118c895912d225e44a4286812110ee23ac268848309125a8605e8ef8ad3f043c018950705f252cab4ec20b22215a6e0a980332d2a03dc08f88731112017cb4cc62d03595a5e0c581852052042c84656958a1a5a4e20c9128ad230ff422d8418ad1f517c3a592ed2ae20a6ab46c0df091202b2b45c48b01595a2604680ac8bff1f4c2ff9328ad0f11242135685852a449ab41d50702790cfe0c1818720520cfc8935681911206b2b3fce551cb2062cb3ed5051ed559ee243840eacf3024c07480bcacef040c09e5675845e4902b39c23507ed59c60c4818f2052593c846566f802202b2b36c213041e448418190f4acd702544bc5633820a58caa64c04f299159a600e8025010d599e935812485f30c1417c879aaccb112425784dea9634c2ca585663891e02b2b30c07b00fe15f2b2fc97112aa1a12b2ec49d0831596e17c81e8acb308d436654a9829e52a2923c2ff248d595e29e964eacab00ec0d68889111621cc42c8009023d52ae23194aa838b088c0e254e38076538ab29c03b02a61154a71565187f219fc21440af8116122405742bf8e3e0afab27c16120195936074923aac9701040778086a7d7113c06c848901164fac2705649916a23c2994c749105941ee2ff932886ab0edc1aa44018802107a262d07b097e13142d98af8898b2c7c25fc5ab0b5a2bd2147c4bf098a1c02143c287051e1c02b23c0fb0a225332b22c0fb05da0472b21c45f0d1e100aa56c46329594c469888566ac8318cc0d9563f8cd60c5ab1ec1610a7a04f2b1dc0fb02a6142cb1cc11f248a159a2a2c545021e04f2b1bc10b24fd58d610c832106c558ce0b38124ac63130c21d522580fe4892b17c20f036e076ab16c235045a19dab15c4c326f558a647992cf000a109ab13c71d0951589622d84c32789588e183959aac431ed43d981e8a7671ca43c093b2ac3f09f414180f1017958762938df0ac3725144aa5251a4a20a241a8820aac33026c94956179c0e18ac70255fb8dfa57eab0ac05300aa526ab09c62b1ced58466d98e2b1cd60bc46dc560f81aa368aafdc28329320a02676c50d2b3133ae6d881531c3d338e3528ce299330bac0a8811c992719446498ced081a326464ac69d1929324e355869f1926103467555f7abee3ab42278ec0a65757ec9958e3aac1b0bc4a44560b82ae053c6e256098682082ab03c04500820a0aaffc6fd0f2e193c32a8781050209f4ac695feac0b023405554998c9e1954a4c560382ce15f2b00c0e501ae368aaffc31103d157f60ad810302492eee1928bba9b6757f46dd82e91b6557f617582ed1c5957ee10d82151c4d57e601f803d1c6157de22b84531d4557d606d80e31b0952c643994b095ff2bfc34f8afc999b127420f4cc7998e3332af1c03b007e36fa6e4c6f30df61324af18dc8abe709f4af8c3032ba957be760862b1d8d57b602680491b3157ae3ab82ae9c7b38f473482111c9d38f610f82151c7956a622e95a8abd3185470f8e230c22387230ad5e91d72185475f55e98c56186476255e79b8a18ac6e155e582da11742be55e38ca2372c6e18db71b6a1d5c6e084af0cfe32f2af0c0fb0ad91b2e3a786caabbf252c46a8384ab3f193c328959eabbb14346e455db9b7a14347474cf182c604aa676c64f0ca233c4673869d19d956ee0828128ab3f567cadd95d98d4a1aac5ac55d781a64b3aaeac64f0caa564aae9d5d11a661aac69d55d18d3e1a9469a55cfa44622daae6ce731ce212246bd55cb805602f2ae4cdf91bea0bb46d755c78cb6386aae2c8eb1101570e07082aeab83013c0258dde99932c9434f8b22998f193c3288cc90d3e)))) (q (q (ReplayFast.packedGroup 6 0x14343598cca802344d410d90f500620cfc2a68691041a0854888820b0fae49d48958133205219c40088461225a1d8489785270fce1d4c68b4d0baaea06b2008c33f00621534348820d226a0854888820b043643d40f881e324d619c43eb867b06063f0c171912b026640a4033806300be03dc0198579083259a489784830a4e342c86480112bc9342e89a81b10fce48cc4ab8d0b1a2e20fc68d40118a4e4c44215811d00225292935c031067e15341069135042a4444105867b03e204cc10d90f506063f0c171912b2052019c031805f01ee00cc041807b02da106489784830a4e1a4c77c811d10e221dc3b688672cde10aa349c02b247507c619f820d006200cc72a8e590d2607c489a821b042a43d488881e503d2560c93a872504860dd414087010106126420c41f18d261534895833f026640a4033820d006200cca50912f0a4e49ac32b94dd0416444410790f5295644a41fc95771f86143420988e50eda21f421581f1298155de0b28374aae755dc2b354dd826640a4895820d067e5284897852700ce018c02f802b0cf60dd403d816921924c4421684ad2d2e5aaa988c76d2d3149ae0999029041a00c40198e551cb207a487a820f2222082c33d868d24d63f0c9889622a94305b41ba531187f2019c293842b11e221cc45a94dc8d271534895833f026640a4033806300be083401880330efa1a441ba808302da05940b4912f1f86432429394b321ea083c888820b0cf61a4c20e93108d27195c334912907f21434215964908251a461069135042a4444339c20b24ea1a52331c68f04151536339854d1f860cfc0999029041a007433190c902d248e4a5e86912222085489a924101d6068c7b54691826640a410680311caa396410586932ae5153619f820d0062395472c816524d60dd4b36854d2221198e3398663225e0cfc106802b004a007401880331caa3964b5893512d725aec888820b0d1e1f5c89a879b043652f416b90f503ca07a4ac194a10e4a106414084990d215aee331912f2d62147c033806300be00cc10a820f226a43d4a559311a2521434316931103595ae6106845f086244d4105821522215ac619f81332052018c02f820d2d6206b444488732d72020c22d837522520b8ca7c56b18c5644b2339c663067e04cc10687830f0a19cc1ba808300f605940b4811521925ac4b5cc13320520d0c01996b7ac625aceb4b8f6aad631e0c3be81330aa65a5cb158f6aad33221cb4c55e5acfe3be2339c7830efa395472c82f90f6e43d4107821b22224b2c89a4663826640a41068025003a05b422e95e5010e15e40d8853921920d0e0c79132867f00ac012801d006200cc72a8e5905ba0cfc87a820f0436444489a83430ce61a3c22f843d0cde4d443cd92cb2752198c99b4673a2560cfc87a820f22220d0c10d913505ba0c64099902900ce018c10680f70056009400e80310066395472c867308ca0db428f935102621e6c440949f11e644a41fc842b0cf6536c96186ce8ce744ac339912eaa83019c1fc8427081e134c896467381ee04cc814831900c6149c098887f116a21cc19f90f5041e444419e91270686086c89a82dd2a825ac489483f90ce65376033806329f21434a6e56b1826640a40198e551cb2118c20e86692ae55ab624e96891df1550619f90f5041e44441a1821b226a04cc81480630066395472c82e32a821edc1838fc329f2588e89486a988c6107219fc319026640a403180f700660cfc3ec83430fb6444410a913506da44bc337912b0a4e04c443f8873116a1aa417183031f8653e49f5d4ab22511aa6033820d006207a432b866d22520fe4209850d0ce7566c7e1466f88be10fa19fc2dd063204cc8148063041a03dc0188e551cb20cfc89a821522220cf489393eb05f21e6c0f4866f2c42195c33991292d5a147c098888111e6588c35481a722651aa628f913500ce14e489583f908561aa435383f30c6a48d44ab8d3f1ac5588e44289130a3e396472a879b00ce018c8979623226214243f38568ad5b396472a82dd067e4fac3cd8031041a0be40f486732252195c89a821522220cf48938319026640a4033806301ee00acb56912f2d6244acb5981310a4a06340d1913321923dac07596b58986033ab59c031041a07a433991290cae5884033887f116a588c8988509082a121c8965623910a244c43f88b5026640a403380632c463f0c08a850d082a120c2e185c50b22182c89985250acd5ac61fc8527026221fc45a84130a1a588c7e156ada24e05b42b9857908ba44b489583f92d5a21fc45a8411090e44c431b83f2ad5b04c4294818d2d5344cc31a90c8ad4f10442418489294e3be29f5d135042a444419e912702664fac814558383ca560c0f456a58ea6139a1a3c49d01790cfe16e8133205208340188e551cb20d1c0f4833f0cd655ce3cd93eb82260664846436d82da0dc21a3ce551cb20c2c7e1831900660b8c17c836d09fa044ca55908d22520d1c897837188ca15e21a3c1332052018c07b803329f221c443e81312982149489581972266117cb188f6a867f395472c82dd041a00c40f4866b0f3613f4089908d06e248e419f90c88267083472a8e59068e04cc8908341068a444410a820f226a5a7c87a4133868e04cc72a8e5904260864110911121ea44d41a59572868f08341a3912102be4faab51c40f1df2) (ReplayFast.packedGroup 6 0xc4abf85792256147c2a1853d009e541cb4f9133109652cc92a84af0eda19ec216413384ee031c89440af84ee44a405780c7889e44b2057c0c7225609dc894845f1f86051c025803b0022009401880330266539c19f807b01a22164432830b04ce4324b2580eb1df244b47b580af04a207940f382d724b10c2e0158025003a00c472a8e5906160db418c935105f20dd219fc01d24820c160b590c904cf117c019818f226614e4b5b4133818e44ac13b91291f8600c4897850d060a0cfc0f28133224219ac33386570a1a117c0a380f7005600cc72a8e5906b6105447288b511ba21f4495887b29f2516413380bd24a6147c098835d0ad10d6e0158483017a0d6a335c50d028e012c00880f701a2538a099c1470096004407b813329c5104e03d964b06b73be4244912c867f0c1433586571f86031c8958277225214340a3804b00760044015801d05c60b5c0f194f9062221dc47592cf082a03442419241017e05a477c80db21910c16063912b04ee44a422f8fc3028e012c096803b002200c40f482e305ae53e44388877113a4b3c09992550cf61a3c888934d03f104ce00e80d1248205a419f40c79f8600cc1828133225e031c9f5434981be44b2063c527028e012c01d8011005600c41fc850d069253e417181e90cae104c47288b50eda031c42a43498a4e012c008802b10e221dc3b692cf018f109c06884ad018e5aaa099c30502663f0c232827722520d240968025003a0344043816d02d644849a690c906420354b42434987f211940a3804b00760044018884b10b21db444583492cd215f430581b1035a43221a4c319025a05b4890934d0642082c893867b052a10a47b584b122590c162238277225104ce7e18147009600ec0088133225e119413b912907f20d6c338852922660d2403488dd060a195c209851122621a363188572860b00c418281e88693009400e83488ce30c2c232804b002203dc012801d0262220496780d1260e021a1adc4650096004407b8025003a147c0988881259e0d26068808702d60cfe86480e322590c2e232804b002203dc0b6966906da034428f9382860b0b5c7e18133225e11940188e551cb2079c18292550da21c7c39d8762860b0b5c232802b004a0074018836d060a1b349a8944c84ef00cca554133806200cc9f594c110fe21cc0a3867129f2195c17181e8802300c41068067026640a400891210432088487a9135067e117c2328463225644bc894830b1f8609dc171835b03d2195c338430b826640a40089121044244d419f845f22561194897852708c644a41fc807f043243d4109911100ce018c10680f7005600c472a8e5906161a341058319069204c48938881034623cc7b5842706bf12b4067433f802244841109135043243d41099111026640a410680311caa396419f810506164234346820b06920664893433f802244841109135043243d41099111041a00c419f81e90cce0d7c0f887630d9d1a260cb8f6a8ce314341fc94c12b8a104a1afc0330022448410c90f5044244d4a5591291f86084c88881332052018c33d868f225619c489782770a4e0d7cac246718022448410c90f5044244d410991110062083419f868d296604cc8148e551cb219c42bc816b21921a443cd81130d111a46099902902221a260c1908c8ce300448908221226a086487a8031041a07a433394b303ca04cc814802b004a007472a8e5926a2090c3cd8281022242340c190c90a9b05acb25433f8022448410c90f5044244d41099111041a0b5c188925512f61edc34486d106071c7c3b141f18d121d043674011826640a410680331caa39642a6912b03e20b8c16b801106063f0c19f8315295644a413b912f02da0db423292610afa59a489981b1031e432219fc67106063f0c00881f105c61534895833f026640a4106803100660c143db90f50d52083c894911104ee49d48978763298519c6181801103e20b5c2a6912b067e04cc814820d006200cc33890f5062a083c3be878322221a4433d820a8ce30c0c7e1801103e20b8c2a6912b026640a410680310066199c33881e68d231bbc7e182e300ce018c02f8e551cb21e6c3db87b50d5244a41fc8277225e05b41b6846529ae147c2be8d170856182c864876d110e06b2338c71f0e56530c20f912f04ee44a2181c01103e20b5c19f820d0062395472c8109060e59b43cd91110d1a082a13bc52700ce018ca7c850d10e221dc43d876d11d6244caa08566802307c4171854d22560cfc0999029041a00c401991350d22086c10a878b21ea4444181820b24ea3f0c33d87d70022079c13b912f2aea1c7c3958671262155d60999029067e00c489a821b21ea083410a911124ea00440f382431caa396414094dd2cfe4322988c41f225109de121806700c6017c72a8e5902da15e42b984610c1644b489483f904ee0a0498881ad219253761f0950528ad4c4672a8e59110e1db421484b12cf909de305825100c6017c377872b04ee1ca477c8d17219249ae0d694b11111345e31a86370b2e1314898401180620cfc2a68691041a44d410a911104161f5c33d81f105ae04cc3c5821b21ea0c0c08a8fc30efa44ac814806700c6017c015865703c60044894867507f21c8c38c8671225e05b42bc857300fe182c89680bf2d4e3be445a84891112242c0d696652d5119c603185272b0a)) (q (ReplayFast.packedGroup 6 0x4482270c04b09a2116401d801101ee00aca64884b29c621943b6850b085a44c425684e12d5518be8888575a69a0cc491c454d8cf619fcb4e44e1811606940cb80ad2266423424186330b2216fa268c4590076004407b803300fe034407780eb2992538c77c8f6b10ca104eb4a808b090602b2208c7e70ad50d6e72a8e590687037c1ad430bac6244b406c8f6a81930324864830b22561174019834308761044b5943438a8214e41a19028882343242619133031e40a42a09670861744b47e180af0192432400a913501c600ec00894c91116032486480e3015e18bc0d640c9815e005489a8011004a00740b5912d08ae0c2c814804b082244ac20991330c6a1344b2580871df2034407594eb1ed621b425880c889a305ac96c4429811a5a32209c41122560c2c814804b002a44d4896845702d602bc7e1803b0022395472c8529095e104c230912907f2109c3b68415909653ac1adc0d906b5104e012801d010e03ac0d28f6a88230c2c814816b004a007422e808701d63dac20881a52265104622e816b0a7218d42ba430b82d6009400e810b211a0c2c895845d0a82021c07585751ed618d40cf91328617042c8468015226a44b40b580af1f8600ec0088025003a00cc0fb912908c2592c0438ef901a20234a648865015a120c20c41f7809e042c8468457007600440fb8ef9060b023406f931d2d1907de085908d02d600ac077969b2c8e44c40fac637036502be00a91351f8600c40a28065029e051c0a98151219240a489791210216043c84680af1df202340fb91292afa44ac1fc81f5225907de0198e551cb211844439507083a15e43db813906e907d672a8e5909125a3443288e90822103c32b865b0a2243d489881e90c6e0be42a18572815f3f0c0a3902902a244840a9912f029e432402e8065028a005489a802b004a00c4077964b08ba11848959129225a04ccb4d80af0eda24243a984e0815f0fe4b288429222219ecb0440159f86009400a80af029e054c864827b225d02be00a80af21ea3f0c012801d03ea44bc232827b219207dc04380e92d6507de012827b2192119400880f702c205b4814912105da0474438887710f2227444b88cd2c6a449c0fb82952d6507de888934d03ed07d600a8fc3002203dc01980c7023e21c443b889d11d60c142418413225211442688415081e44ac32b801708be4b2c36691110cf607d2182cfc30616005401980c72b96004407b8304882703dc01980c7023e21ec489830b0022009424e9131225a594c22a80d90c3a03440718f6b0ace47cc864851f02ba40a429285272266589489540c78a1a142c894913108c65972048c2ed06d100567e1830b1df200542a680c7225e03dc008834901210c160688090818f0c2c00880f7004a00740198465293e44a42099029028e0c1404380d1018e538a182c147002205ac18290c92256111ca72441388ca0c2c00880f7004a00740b0808701a2104ca7184472afe44aa209c10b211a023400e8465004a05840438065029e05448649121082603ac1b6912d1ed6147c2a0912b07f254022a6cfc31caa39642a6814702a60544814912f224219aca83454d9df20d247e18ef9002a1534241830b01ee0044a7184450066031cb49454d861603dc00894e3088a047c43b88670066395472c80ad011a423408981110f36153489794e70ce1153607b80110123594c8964015861602bc87a8fc30076004407b80250066395c7298e551cb2005489781530a1a143c281912908c6107420c8669090644b406f8455259e215442c899b10ee4c2c486825f04aa047405682ed05ce02340458091224242347b581130222537c3cd90c90f7618aca9884e70e66137a185c04b061640a200ac0af21ea3f0c01984650a9a44c42889129293e107420c86570906119405790f51f86004407b8e551cb223948148147002a05ac0b690c92242036ca5140159f86396472a846511ca40a40a38483015e43d40158025003a00c4b34857901a24d4489680150f360444a5e908d22420234a529644802b147c7e19029028e012c057803b002200c43c6853f0fae14ec3ed83152256082c89994a108924d34257801491cb058446ed507110f150c2bc454d88ca1534814810b02c242342bc82850a7a43240c491328d2321e446683688a9b051c232803b01ee0a1486480db0d220474176912102da1532348c04b08ca004443b92cf0a9a0c14338d12b089244b22a6c285219215f43188342850b18dc0b5857c84f711942a642778a1a5a5424e912884cf09ec3788284826712b425896aa815f3f0c057902904ce4324099815d006652ac894850d0a2244bc89884650c6e15f2099cfc3015e40a4338830b04ce43240ae8133002203dc015801d04ee538c89480d1248244ac89694cd01be120cb5046719caa39640a98151225e4484b4f866b8a860db2185c0310066013c026830b2256444409c845f0d1e10fa133c03327d6099c896435bacfa3be2185c04f009a44ac331911084cf0c2c09980af2052042c8468fc301c60d6c897816108ca099a1adc0e3029e004407b802b0a1a538c0278049031244ac19fcf6b2d6a44ca185cfc3015e40a4085908d029e04cc00880f7006601fc03d80d1225a099c897850d29c6013c024818922563dac89985492c61099e7e1814f015e40a472a8e59026604347e1803b0022) (q (ReplayFast.packedGroup 6 0x41c0cf8f6a820f033c25688a28017001404080850016147c083814d0685041e005851f000a02040428107068715e48974113822652e2083c00b0a3e012c0028085002200cc2938525225644cc21d83292c6212b47b5912d08aa041c84681051f8600ec42c8865121a0014040807d2d2e104c864430b891600560458014820f002c29291330a4e44ac0198005010a147cb188688802b034c056400b86164324896800b028e052c7e19121020a42340cc92388017002c7e18105211a0054002807d0056065cb55401586b600cc0058fc3020e042405784ad020a423418590c9009604b4002807d002203dc0158197002a06647b5912b224e58a414a8881069204c219fc3f92d0d002e19f800b01be036477c949d1ed5002e19f803b061643240258005010201f400880f70056002c2088227044608a4067912121ea44d47b582ed08ae0694967913310ee590409091310a164fbc31a912e8017220401d801100164b3c1a191288823444418590c9025a03dc2ba813086870014042803308ae112489a912b087a1af4354433f8076012c002801100660cfc44b835b00164b3c8948457226a08a41178235222243d489081b705da076c32b86a8867f395472c8881068603dc09884ad00760cfc84681130222104219fc04b000a01f4008802b032e00547b5912b089219ac19f441181ee04c4256811700760c2c864804b025a0014040807d002200cc08a80af10b2212c432890d0eda10447b581a52266104eb20913108263be4245808b0159104e03e94a727de120c30584de882312b418590c9025a001419f912b098644cc0d39127052a0d2691c934c867f04b4216867b067e44449a6867f046a44d219fc319010201f404288ef052a19a2185c04b025a001403e801101ee00ac0198149030642340898111020a3f0c01d912d01c602bc967884b11021db4098818f031a5a5c89991271ed60a54067962b22224d34256912b046a10b433f9134801700fc22792ce800b002c0828103211a40a4002818321910746256843a8193117404340af888a115c22491352256395472c844f08aa44a4064912e800b002c0b18005015e59a2064d49f29ce1e6a057c105211a040c81480eb0d110016002912f00fe002c0b181032052041484681b30c6a066c899400580fe002c0819029020a42340158005225600560cd8197067d0016005810320520534222807f225a041484680f7005600c429380c92252118c89a8015000a02bc3b6887d0262065c18c8f6b0a9a033c256842c815f040c814814d088a02ba00ac00b225a03248948463226a040c8148527029a111403f804b002200ac00a892929d63be41a391310c3a1042064c1032052149c222807f00560fe4064876d0266109a064c03f020640a40a680af8096004472a8e59082900560058103205203dc018876d10fa10ac09883190a99002e896830b08260574064912f1f86002c2869129002a013c024912b1ed6116c0759668802b3f0c185810b211a104c064912f00160d2400a913508b202bc01d80110066215498581d100fe03bcb4a8ef909065a220e8cfc301ee00ac185810b211a104c064912f00161434894850b226202bc00a913508b200441a4803b259e21dc08e82e310aa4c2c425889d02ba009400e8031010e0d1c22d8ef922560234055825103ca43d417681d1224253c4a77911080170c2c209815d0692005489a80c9225e11640578fc3002203dc0158025003a538c08f804f0092001c005887722563dac43388eb01d6021c22d91292d1a5a8a209c3490616005489a80c9225e11640578fc300224324896862b082644a428696548827042c8468459002203dc20994e3009e01240c4912b1ed644cc2a49624882718ac01d80110056104c03f845b225604cc3a989a88827142c898862b0216423422c803b002200ccb4a827709063be404680ad10ca21aca6488f92256137c25681890876152489943499caa39641a1912c863b143428591292262116c13b83491df10c2e00a9135019244bc22c80af1f86004407b902900960c2c894850d29c60c742928527226644ac194d12d01be036477c8f6b0986527218ec4590fce1382185d029002a44d4064912f08b202bc7e1830b063a432422c804b0076004489680e30c564c6a185c04b0076004407b80330a3e149429391332256116c21d830b095a2164a71912d121a1574b4a848309bd0c7600a9135019244bc22c80af1f8603dc015802509a244ac22d831d1df203bc1a3964b226205a428591210fda138218ec4d12256116c814804b002a44d4064912f08b202bc7e1803b002203dc019831d224205a4b3480d101d62154a718f6b2616104a18ed12b08b6116401d801101ee00cc72b8e530fda13842878503083a195c896804b01be53ac42b887d11c604c435a86b9063a0c94194872f2cbd138608f92450ad11346814804b002a44d4064912f08b202bc7e1801101ee00ac26884e1298221fc43e8873023e142c89883471df253ac89644e19f86005489a80af019244bc814804b08b200ec0088031063215342708ef90c5e3dac89684b101b210b4335c8e700d118be814862f06323f0c00a9135015e032489790290096134401580311caa396493a8295224e0c8489094dd247513860188015226a0c642a69029019244bc0578fc306921382334d1270642) (ReplayFast.packedGroup 6 0x14f480d8ddb1bb25344a7084112af20a8400584750806590c35e9021036e02ca2a6c2d5006d02ce8268455209614e4827860d088a55e418e8edf08ae414429e901b07fa015c02380b304b240a4984900903263cd407692410ae202bc59f44dd91f2137229ec3fd2092115ca5590508a271cfc238871d0e010cde1668337260a0dfa287c44f0a12121c207d573081d141e3e9932689c31ffc9ec44b98dca1b7c482895909721d4c34044db88d212421e2c3c5195a178468143c58bce177465942a1878a106214cc2a10df20a62268c6490e5e214a25ecc090bee308a251c8130f6a2aea18ec721102d0286050831d164110ae1e58350878b5384926435b906a3502099c2b107dd028618e80a116a5041e16c83c51729028618e810716aa0d6c0578b3f0266028420ac83b16a10286598855f01ce1684050923503ef20bc5ab40a1aad206cc0ae871d16621ff43c587890b3a165c0fb8b0f0c0e1cf441187d10e022d3c25e80a0820f0c745aa85a106b602bc59f8327020e2d5a209d3dd094d104625184a70e4655e21adc0af167e2d5423a80e6826705ac0d9941b015e168459f8b55064e039c5ab956902650ca69e88aee863b0c742d8832916ea16c441b8b708687194c327808308390ca62d0831d0b6202bc5a485af160a11d413b832728362cec2ae85d3079e4bcc58c83290faa4c9c5b684d723ba46dc1a19067034606647c490b5069303ac9bd434382ba1514806859c865316c459d85d30aba13ac56b87cf025e15dc48f892506522bbca408fa51bc6379c289897127a20b1c55e43298fee0ef41668e951fc2144c453431d863a2caa193c4f90bf6165a18ec83d16510bbe15c92fa85270dac931427782c60494a5781090b3908de017803309fe05ec2ce41f78e3a1cfcab384a107fa47ac21f953d2af102860508425019e4e947c341d181de06fe04a923a815f02bc2d185a7165504ce4188b50823f1c7411991f30941041e4178b5281cf2c842d98afa818f1cec34a40b1884a1a7c4c440af96aa16ac5904011828e52da007d2cf125e15aa005d3c507fa4932002c005010a0204007851f0686003c28f8107001640a40818fc30076042c8468005010a004401980af01625a54285855d225a120c89882771df2037cb44886510d6216447c804f09be074489540b1801e041c005902902063f0c0028081002203dc08f8879119a560418c836f22420d9ca7a87e705da44d411790f4801f041c005902902063f0c00280f7001e44ac05780e7226a08bc11a80b121ea448489782ed018e048443d89130fd615a2063c00501ce44d41149111009a003c89580b1225e02bc083800b2052040c7e1803b02164234042801100660c74063969510aa3be4241930b2d11039e007912b015e041c005902902063f0c01d810b211a0014042801101ee00cc073912f026644a40df822d0446448488887ed009a138418e96950a162154241913126165ab20dfc1332252039c897800f225602bc083800b2052040c7e1803b021642340028085002200cc87a81bf063a5a5428584832262127477c968910ca21d442c9645009a44841139110837f039c897800f225602bc083800b2052040c7e1803b000a004407b811f09c221dc43d87ed122644842b38227222201349678329226618448964133801640a4073912f02063f0c28680af020e03dc27080e70fce44ba073c00f016244aa057c00b205204340878033015e44b2058c00b2afe40a2007c00b2052001404080850066395472c800f0896111c226912f225244d4a4f88dc801f002c81481031f86041c002800f2222088c87a82272242042c846964500fa00ac099800b2052040c7e18011020e21dc43c88cd112e21c43b68005001e44441139121044643d41768229226a10b4213801703b61a7c1b4400f809e041c005902902063f0c01d8005010201f400880f700560d247b580cf095a104c890800f225a02c487a822f226a19fc21688f111ee1db443988a111c624a4425811d03f20d7418c86b70282136c29e856b225d02c61a48f6b009e001403e802b019e44b42099121095a041c005902902063f0c00880f705da047443b835b2c51003e2099121020e002c81481031f86042c8468005001e08bc87a9645000a003c11790f5001640a40818fc30826448417683491ed601f401580cf0e9a12b42118085006621c443b876d112e109cb1783f90cae44a49ba841a801f44cc209912106923dac002807d0056013c067874d095a07bc083800b2052040c7e1803b002203dc0189135046e19fc451842d001e06fc47888f70eda4c2c43988a111c6212c0fc831f064e449c1498411023a0b8c177835d0d6a195c058825103d502c68648107001640a40818fc3000a021407b80331cae394c72a8e59023e493489485070a1a10344b8912f016207dc073441386923dac015800500fa033c2568011045a08d487a9135036e228a208c00b2052042c0c4908c8693001403e802b069204ce099912c8693013c083800b2052040c7e1803b021642340028011082210b433f9135045e08d487a912106924b3c43b96448823002c814804f020e040c7e1803b00221db4425834981b244b2083c00b2052040c7e1810b211a0014040807d010a0044015806502a605448979121044e55f41168235222244ac87a9135036e15e428f853d2266))))) (q (q (q (ReplayFast.packedGroup 6 0x176496b54b388d2252aa56c1971f1d52ae3e7898ea94b015402b8698a947178496b51e989da47a2a4fc72f0d4a1efc3415497a6f60a7aa44c03b007e146a9adc17126b54fae32493eaa8eb11ec2f7859a80cb092c032546b89aa136aa2cc11302f51d4620687ad0c8e11ac2d48709264a23f44a5925b0ea21242a26d527286d229e28a891b114d512e32487371295088e111830ca87713e43cd54378b5251aaa1ac2dd006d4b3627592cc91331e8c44c542b8e9a11ec38048a3881a228aa0ec02b024915d62ba8fcea813234c2c586e112e54ffe95e8fcea7d71f2c4b953dd91da21ba44cc6490f7e44aa426c89910994f663a187d10d2d4f1611c894aa57b1fdc49c893f12e64bac8bac6e3070d106623084189f9f16a495e4c09884a302444d4fcda2ea3f347e751e988da162a1ebc74b07ae47a28fac171169119ae27681710b5211ac33591f4a75f00bc019817aa74f1f049ff53a588e2129a9d0c7c328694e6686890770336401a9cbc717129545d67e7850b0a2245d27e6cfc90a123f329c1c165295d0eae12282d307560e529adc4ed0bc211b42c6534d8bc2252298ec1931e614a6e127929b0729358e6b193119a9e1a7c6ad53078d56357a982c78b0b3d4c061ea946ca5e722fc19a52bd89da4af296cd32511fa4d8295ec46b0b154a5e93280bca4eb587c04a8282a4b316a492c526f9122251a931c0f10185498637486f709410ffe1ff841ea4b31eb438286ab09da1034235865d2a5a162a896d127225a106292bc02f252d433e0c190cea4ab015c21b803688230a6c2088298a4a7058409e524d841253f21abc7d906ad45f63528d4c9f9f45f47e7850d22ed4916140967905314866276858aa41f0c44afe9262a3d75a4433a845f225d26364c686ff0b35479e06793a287171e641c5859ca3070a6c96e82a2a26b0b7c72b8396a263080c14c512faad61b3c33a512da24e021423181e50ced44ae3fa84ed12e1345e127929b072d24963e78649084a345c4538331124a14c2893c6792ad60792342c9590d090eb63da93fb075a395c8935129812a0302893c2d3224e041490c94970621449e169950f03ce020411681250621444615e8302a1931df4a88508d849249a2833c2cd02e213cc91493f6a09b17d49b950498e1a1e9c32f50478e7e17bc26750458e3e40a6122827ca013395ca7b4f898fee577a5c6c71b0e522e321e9cbe70df20f4a7c3c2430e3e1c027b5d1ed298e3be622f843a9cb313e4aa24e57805a00c40be4e5388d616b49cc4de7902a204c374877d104d25d640a86ef12e9378e394824525a9376e164839b2a2d35963d788d511a64c9445c865f0fd20bca671c6ab19c5345e324965e881f11442074cb38dd657fa656c15129e930262f093a693531f049d0497b8f9e50224bbc7f3283925be3f9943a880b015c20249618e1225824b6c7232a7904d603a813492cf163caa949658f9e51d24b1c5e3272d257e27692bc92571eb49d74909a306479a111c22312f519c61668670920b0544b2241f1845207c211bc47f046d23de107960c91e71194a6d452d8b8e14b242fc5ef241d193641f8d648c97192c42f41c38c9a070a478c4610af10fee32583fa91df03944b648e5845a596a471c15b2ced237611794ac8cc708a433148cd841e5222451c7052a19228637595fa91371cdc4bb48878e3254f2440c22b286d21ee2f7935a90db17aca1548578f8a259a411c7c512c5205e049964c8d7b058ca5746b988b655e235bc4612b591ad63e894d48d13116c9e2468788b649ba340c04524ad19c611e83bf06fd0f4e1e9953e8a9b0b5c2a6466b91ae21442c5466982a658e2317c2b328b1181eb4886948aef0f244b74575a5de0e1229ec7d512c914e63ec86988a1f11942be44dd84624c0224fc22b03c9126e11986d08933187428744978e9a5272208c74d26f50a860f2944b03cd076610a865b036e076204fc24b052e027a0e6c6ef099d06d607881be8017002c822844f209102d60b581b28017002c8238449209102ce37486f904f9019e0578b3f163e16c45a44065848e00da005d69107fa111482484552096115c828949f29ce376c6ec800b01663e7a005c4452af2195c005849f09060ff482484552096115c828949f0a7a406c02b806700ca40240b5827b12be58b435e8233204240d42be843d205206dc176860b095a076c44d875909b9019622295792092115482583fd00165974826849f0932115c828949f29ce14f480d8057008e376c6ec8625054214d429c879b00ca0bb481a962d02da52eca5e9241016a00da032d04f0cae412422b905100ca019c2228ddb1bb2073421e84972c5e076c81081b512be082c3a682dd0822133a24bc065088a376c6ec889710ee04740c980f708223cd20e6c0571bb63764347868720424994380962f039a225c01b887701ee0472150c4452af2195c22b905108aa412c29e901b00ca01841b691ef206a1a3c17690212c5e2254b40400b87fa111482484552096115c828949f29ce14f480d80470016125c24d82a11f3e15d49e2836d23de40d4186857305da16f455d952f157a20bc55f457588aa412c222845720a2539c6ed8dd90a6a14e43cd904f050a40240c98f350822044c0c48ff68823015ca748701039a027401b42a188aa412c6ed8dd90167059cb33400b87fa1114824845720a2) (ReplayFast.packedGroup 6 0x774aef946315c90b6e38886e683bb0f2c1aa81dd0afe576c5ab9521243e577c0ee857f09da0d5459895db16ae0b6c55982c913ae274c3d1874f06c225b45a683ed2c6a0ed454c496d8afe16fc27687f512da2d3c9f58939296e5114587521fabbe07742bf84ed06aa576c5ab82db15661e8c2d0952106c3275c4e9874f2c3e4ed41cc83b5169a0d8454c435585b62acc16489d713a61f6c0ee84ed2bbe1e8c91a8b5706aa2d341f68399076a2a64388962906c10fb616d8ab30592077427687a30fea1ef43238973127215fcaef83ed25ae2c3ca9089d713a61d3cb0f96350b7e2a6415e935e87db577c2d0961f2a410d563d195df03ba13b43ed82db15660b2491a8b570f7a1fd41f6962507320ed454c823d070a234c46b835512e62144370858a87db05c40ee43558b424ed216dc2db079a577c3da83b325a62d4441a8b5685b7577c1d982d10f6a0dac18895fd061e07742bf834d05b6195c340835504860ac42df921f07da02e48ebc16303650b6e8eb95df07661ed4969883505b6577a8ebd5df07660b443da836b062257f414987d516ad0b6e9198d3483bb077441a82db079a2d5a16dd51123ae0b6c5ab8b310faa4ca441492ed09d6157c4138b0f0b8e2d3c39680b0aa23077441a82db16ae1f6c1e69510ac7f0254b1f51eb87524f328ebc1dd23ae517cb2351d783ba20d4aef87210f660b6c0ee874f16ae0f343ea91fb26ce544c9768b0f15f615cc5988b4f23d61354212855f23ad591e41a8d38a5770ecc919494d83aa50e44a682f685b70774a2f92ba83bb0b6cb248b3f03ba577c5a8964707522b92b23d2d30f0a4f3457248d98e36591a0eec8d903ba2d42b23c5bb10290776aef83b50e524b4ca2d877d0f06077246ccb512bbe1c6ca2d96472c3e203c1cc878311b1573e164823d03aa0e14ae782f6a88b0ae49af48d98f7a1fcc32387a313a6275c54c8ab32c6a08f438881d5059213ac5989207161e1ce446c846708ea214c57d8947288923669038b0f0e7216742cb816f0b8e0f0446c8384ac8f577c2dd871b28b61e8c57d8a9915661c3c0ea94452967251c911912d8782376a16dd6472c92594c16d8b5090171ecc9b342dbabbe0ea457295df07660ed41d483992caa16ec4058b4d2bbe1c6c3de87f30ff21e8c54c8ab305920b6c59884eb078244b46ed86d9245144b61e085e929f2181e4ce882085b72a6411e8afb0e2e2acc32787f30fb613e4303879b169e0b6c3248735225a4ebc1e092031bb62c3ca5988d4acab577c9da8b4caca7577c69196518e36593615c92c2ac935924a2f8d42ac9350ac5ab548789f2521ab23d625169959164a3925aac731ca440a563587360d82b18c7112c594a8e4b989390b09145e28b92a30b0958be387944524b6073c34d80b30ebd58b6164839b1bb607546b25535881a54d492d56298f7a1fcc32386ab2a6d589691995de86c30b2411e87bd0fe6191c38881d5114a1dec99288ad117a50e49a2826305e61ac435780dd06c24e3ab11c7b51025587e38d8814a64722444a388a32646322ab06c681069958261c295ffa446251aafdc2d106d60d3aaefd5df16a9579635d875ea4573a5491555df905e517c5ab55db8faa209c41487490c0157162e08067237d1be637c8280ab0b1c7c13f55818d3e215aabec71f050149de1588281293a515a65ac69f2871088e149834f2bfa088a5d0cd2317c232d45d0933924ee505a193c475064d3a163d184eb0abe1f047428972aaf310944d4557784860ac492655758e0a252aab9c0fb195955ae9119452aad303ac06754358f02193c340830e9a43348ca4f8d20a8571f541e6932685bb0b6ca1a41dda7661ca43fe824328561d041599455262e09f414081dd062e527414e41dda7661ca43fe87b303ba1e6c16e9568876f1ed439483b7102155a637f847f0902581c01b55418dee5502ab3d2630ec5554e38d880eaa8b0b344b284eb29f2247aaa0c4f90bf6167aa9fc3270dee4a9a9e2c04500860c52994c5fd2651181e39d8606a6c323f499286470e1e4f149b053bd8bb64ef2303c6bb0c0e19d2a9ec70f081a1c6c3fc8741056651541218467298a0a040e780a72a5651123efc5e919f9197632388d511a64c944b987df0cb9549e2dd9322aa4320d45a852d78bbe4b5aa8bd29d289153e63fb88d129f14a7e3ec929e994b17a46525221a4424b1295dc8351a493e1e3a092ba89f71d047c340658aa615443c8879509fa13ec02b8064aa271f4ca88c5fb105147ee2fe91faaa1f1ed49b3550d8f022042953c5fb254d54061c68700a9f3535c4b8406580ca1c029d2c71d274953d69779446a9e311c425254ef82e23f3a9f6c1cf0f664fb2a75c0a72a2553a63e195208b97168c2e546958e861a52a2ac72927665152a73c46108414ffe27693fe8cf3011c0228678a9cb1e8c206936b1145172e2e592d6925713b4495420389d64e9a051d1830406028aa71c5b3160d517635d94c6a4271924a2e4677a42619da2a3c05726a2151c08a54e180fa1b32a6fc6fb0f3552ae16687a92955537622c800ea9b71ea43f884eb27d5535e371877706fd52ae27594aaa9ab05c45a548b5916a242aa66c72309490e2e124839707260b7c170838b0dee120423f918300aa00da90cc5ab2431530e2d58b4aa97b1e0c2ce54bb881a136aa5cd5db1d2d5056a0a8b68a96f)) (q (ReplayFast.packedGroup 6 0x2e245d6891d08f6132434f92f4847f1e8c1fb83591a7a2e14b2687650c821c6434d855b1752496ca8587ee8373191c3d189a1133e2674992897311a2496ca3884f109de0e1c35881b903ae08fc4264d33877e0b3411e8b6d1a8205bc1c388d525d64c944d28d329a873c2c12c90fe9a67396418c8b0510da34cc58c921f266e1c645af4d418bda13e469c859e97bf2c14b2687650c821bbc38c88f327a62d7c58c864717bd34f638f964c9a771cd439c8bac9a731bbcb264927905e2d22462c3bf059a1f0c09783791a72249c1ac88c49a730ae41fb48a78c8e10344534d3396ce0c6c58c4bad975a0c6c5c44d23877e376c55e4d21848a554265dcd4b063632ea633c35d18cd347eaa092a69a0b322c2ee9387123d317e3d1864718bd33f61d987b528b6486c40948c5918a0cd20eeccfd03ba0f3c5ab4cfdaa4259445a64c5d98ba203a65bc7a32a69322e3e1855f0bba5002642c2cd0fea05c41aa9409271931f62fe847b260a47ea62ac10d0285313638f875e978b2f141bf4c1f933e4fac4b84bdf8e7221b499489a097ab0e7ca078bc5a5c620225d0c73b2bc92a661aa935a8bff1774373441591720bca0eed5c503ba2f149f48b55178a17fc0ee8557082917fe0ee8ba1178a4fa460f80670b8e0e9c1d2883b0bfe2a644c8892117a92a665ef8a98983f2f142fe81dd04921d2c60f92a50f1a0e5c41d8b5104922e4c15c829f26f61d9403f94e0983f4bb45e24c138e964b9a5d0c1dd27ce2f122ffc5ff0a0e2e825efd41715652f564b28b30978b2d5c0ee81f7075220d45a8871b23fd101e219840686b758a41ad8d4697271c64b264b4d905e2d52271c16903650776ae28c1f15ca1fdc0ee82cd169a1ecc39084e30afe2e4c97693b527f6516c2d085bf17aa2cc45e28649169d2f162af84ed0f861e8c895889112e625fc48a89390a2a52dc204912f224e19d403f802d0d3648ec3f784a506ba11c45e24bd59726138c57287c30f46322a271cb3f03ba2b945a68b930e42516c5ea92ed059a1f0c3fb87a32c8e2cc45a78ab309d6157c32486a506ba138a5ead513167d2e4e62a8b56969b2b9416687c318aa307c3d18b4d182615cc5c98d391a6a3414976855f0d8e34ccae88899238625544bf8bd5293d2e4e6098b4d09da2b9416687c318aa307c3fb81dd0f46191c8958973112225544bf8939128e2d5c97686c7189a1c9ca2d8c7d07320ed45a887050d562e4c598855f0fde0d7418f949f17bd31f66f388110b421df441485c702e2161a626c6c70ae61f0c3d18c4d0d56228c63e8c850abe527c5ea91c299171f4c4148c878b8e1b9a609cc5526ca2d5a5a6cae5059a1f0c62a8c1f0fee1e8c6438cb70ae62d346928d1f182633f497686470d5625c42af86c712aa25fc8e18d2117ab0c7c3f74b4d969a07745ea85bb0b4232dc6438ae518aa1aac64592ed077a307c36385732386157c5984c8b9a1e322c275855f29c92f565a681dd1a460ecc1da8399196e321c5728c55183e1c143558b5725da1b1c1de8b938ae60b343e18bd52386157cb168b929a4732dc6438ae5059a1f0c62a87f703ba1e8c6f38d391a1e191c2759322996f2cfc62a951316ad321e62a8c1f15ca350c69192ed2a261b1c69d85731a1257442af83bd2385317e93788a298bb1e0c2cb4c55983e5482626cd35190e487c69d4c418d3e3086388953697ab15cc3fb87a317aa2ddc275855f047a48aa60fd65103b9307615e962e982713b42758cfc980f1c3cb1649d3806205ea4bec3c317f51a160b0850e86f317a44b2431b89f217e44e9920283bb077465b831b0d0a25f460e8c23180e07743d192b125da141c1bc8c1e981f11b4abc4379981e171c60985ab09da18040b88587057224e49af94db18020de49874c1d996e0ef418d49899322262c4b9893528911a160ee868512fa0ef46118c0f09d6157c4c48c07907630824c4d2b125da171c2fe8c1f180e1cdc21280b11312307434d8c3b8e32255a492c737124925f60ee9655077e2d5a342c1dd0d0a0ef46114685aa2607741de95da863732dc0ee87a318c22fec3e18d3d0d0a31542768c410e7a4ac4a8885070b8e0cb418d8c4d274e157c48f890f253a25f44a487ef18761a6c9644c4198be3182342c7f12a26313462f84eb03ba2fec3e187a325624bb42e385fd18ba310439b8425124a25ec1958685124534f6adb8c609a0f13e42cf964924d932de0ee939715ca07dc566951325da341c3fb87a30f860b34b2d8d0d1a7a13ac4b889551d2a35049b886a50bfa226c65b565b9076591ea898b512562171cb235655abb6308ab29d67904fd07de0fb8b54ac9311d42e256478ae61fdc1b08b30ac6b0a6411493a2abcb1c64af25629907634fab12c5fd26e1577e91b829aabb720bc612539796aa20bc5ab883b16a2141c2b99397166157160ee8accab6f20bc631551198c24bb462e8899123e544462fc83b18bd54462768507256231342e3897aa7d71b644104e958a0e4ac4686857327d5341e2b986491d2a157c68353eb8b8e0d829cbc55f2b894e36adb8386a56b1a6c95a53298fee08f495ec469272d487e3d1938c93a71f5c21c95552c6e15624b6c5e30dcf0ef416687f709da05c41aa858d07db1b94370922912d10d86166855f09d61f0c3d183bd12f63a549df4355877a0b340b892bc84bf095412f894a83bb) (q (ReplayFast.packedGroup 6 0xde61da837899bb17b423d93d289b7134c26d4cbb877a321264bc5f52a712a662768a98983f2a8c1db8abe983b45d44b84c0796c2317c5834a078fae281a5cbc3fd08352506468929d172d23ae4758940972f50cc2c64b8d8e7644424b6c47b0bde167a20ac7a1059a0d740ea8ddb0736105446948f38fee08f4385894a90bf16bc5804379a5a61e043fc837909f519c69c488208cd70e042ef92208cbf19041fb93370eca1bbc9e9865d846a23ca1bcc6f7222106e61bc882f03722d243e1865d16550c6e3d0870f0cbd06e61bc882f106e0c6c1bb857f03722caa32ec7a312d9162694e8588886317cc31c437986360de43da92d3106a2c9c1bc831b106e20d43da8b9725a61e8c41a87c308610de641b8a0b106a5944593831b106a0de4b2894510e5220542dc87c30f4610c21bcc31b06f219ac3da945b27f64b4c3938703063648cc41a8a9d106a2c9c3388835059a1fdc3d18b4516b62c04276865c8cd720dc505866b106a217c5c6964d164d2f8615e8ba98166444242fc85f063648343358379106a0efc1bb8ba927ee5944a088b4497531e941bc831b246620d446a88d3264a245c5f08b4516b62ea45804be18f860c6c919871b12da2d0457c8c1d152d217e556831b241a19ac1bc9233106a1e8c55a8ab915622aa454585a92a7919ae18d9233106e0b343388c1f0ce20de418d9233059a48345f0885f16460b341df867110be08f457e866b16812f86556867111a6245c46a9325156a2ac45548ba989da16a465b4379906e0de4505c1dd16410de618d8837106a2e5c3da8a0b0f0616e443d961f102a1ca41bc8b8c972f204c2dc81dd192d282e33892eb134a234c45c8251063648cc41b83bf059a282c1ae87a510be0bcc60385b912ea587c2f783791751282e41a88370f86282c0ee8be1172e587a505c5b912ea587c2f785ed1415325e9698cdc983f301c42f8bcb83ba2f2a603c1dd19b125d62dc897497bf16e4b0f4bd7a5d6269446b885109e6176c41086dd0b192f263a0829c971320bc595431b905e0c6c5c48b2a978f1a9444d4bad8e364cda5d4c83503aa33925cbc5b917952e26b28883506362c9a505cbd7109a2f1a504c8a50fce4f2232ec40d0cb9281e21c855890bf07543888d6486370c6c41b81dc8c0f1cfc96444ef8e36255a18dc31b09de20bc42f431b89de0c6c1cc87a3105e0efc3e182cd0fee181c5a48aa109da19c446989732426191c493cb67110e2d7a303c399057a1c7c5a4933709da2c64a7c87390bbe181a277c31b0f461f0cb288835086325b45a243818e72177c410431b905e0c6c3d18399077e1f0c16687f70b720ed41d993b509de0de443d947509d205bc1c0883511a625cc3238b5a86f316e49da83bf06f2396441a8b0115722a746038b5a86f316e43d183bf0f860b343fb837927ee19c494094d702de1b7c21888c58b32166c3c1937889df0ddc2dc83b507321c6c407877d09de17b4aa5925f0dee12040bd8031003a0094085948f0ade15c4161876289df16e438d880f0f0621ec3d183bf0f860b343fb837927ee19c494094d702de1b7c2cc84318b8e20844cf897309d62a521bcd2eb134a0de44368b0a86f3234c490837886370c6c2778430909b1ce42f2882089df0ae43e183990f460c6c46283b109de0efc18c892708f617bc39f93370eca1324378924305360f74320957f1099231618d87a307320efc3e182cd118a281c38f9337124e53e42758b3a940f0ddc1dc4927933a247c3e1934710421ce41bc8caa918b0ddc15e83b889df0efc16688d129f219c42758b9686370c6c42f83770e8244441dc431b90be1e8c1cc83bf059a0c641d884ef07d20c6a277c85f05721e8c42f84ef076239642f683f506e62f7c55044ef87620e641df82cd06320f6c18dc74106362c645508671240221b218dce590bda12b423d9203266e0c6c3b284c902de1c6434d84230702235499289591046325c92d8cba837320bc0dc423786c20fda0dcc92703ba06e4462843105720c6450581af1412282c67883bf059a1f0c3a084ef1a46281c97585c70bde18cc31a8763134a08dc3b294bf10423f3439c835d1791231646282b910bd23160dc89270632077446281af10be282442f81b11cb21e8c69e80c3059a2af4550835d0736348c782912111a6096420a4b85906a2fc2462c1dd124e06e44624a0dacf20a72462c31907ee217c4628a0986ea08d43b248c58bda54ea1b0c07d00f60dd20dcc92703720d8242fc83516d90d860ee8361057210c641a843086c30b3441a843106c213bc69e88c5172d13be3f987c306321e8ca408d3d172e13ac2af84ef06f204bc31a940c86c320d421887f31412282c1f08b3b10be171c31a83609417231459d4a0984a220d4218874107ee06c450385ef0c661d8c3b286ef0de21c6413b830d0d0208bc14e81e7005a033a503c3f710bf0c64a40884d859a13bc59d46b18e3a5932277c7f30f861e8c27583790bd204bc48f8deb12e110c61df82cd0fe61f0c3d18d190bd213ac1bc891f1242307a0dcc92703ba20d40dc423f8fae10c42a741b983720ae45b641b99cb217b43e18d3316da08fc0d781b11a8234f40b786bd141a28240dc830d06e60f84043885f2c9a4decac341b9863234ec72c8b85140e282c3a085ed05c60efc16687f30f861e8c0e78b93175206e4a38886d128e) (ReplayFast.packedGroup 6 0x2524a968a98a26b117421f512f857a55f281ec02b02793f3627c887a9f0f09c40da4f0b82c64922742c19b207939d617083969bc72394206944c9a831d04964495d8fea257427993b09a4713cc2ec92c49a231d0412182b31a21283650682809a23594c14e46778e322e8435d867699cb1c743b14cb588d6252a643c7111969317e3cb9434983b1ffc7c34c07849a44d209ac06d026921363e3884c97330f2cabb4a998f5a51c2504c71d29e125463fc945491cb1eb492d485f8e2250e2373c3af1bc519d638d945a83930724472450786e63c2a1bcc7112872075499943278d3e354217ac3cf2561078e19381e305ea20f4283432785ea06e4193837929c61e8c5ea8d3d15450de617a81b910762dba17ac67517260bd40f186750e7a4a9c1bc83270f461f0c16687f7160a2d7c59d8647077a13ac5cc88910fd2591233ac37905ea078c19386e70cea17c42fe81dd0b8a15cc420856310be476c64d84d319811b9e4a882f48ceb4dc417a45079a8e07721bcc67524660ed41cc83790e36516c17a81e30e7a4a9c19a81dd0ac61e8c3e182cd15320d7449988d30a0e08f4972467583c60bd419a83790e7a4a9c2b9871b28b607742b183270f860b3450486e715320d7460383bd0ce9301e6728b3295334bd42e98aae8dcf1c6ca2d87f707320e6cb0f8ab515522abc2d086e694130bd40f183790e7a4a9c19a81dd064e1f0c16687f714120e641da85078a0e2a52504c73d254e587c2d0911115362a443738a9492a31f4c4a846e789d61b9a4a8d23505e9136e38784da917b4e4c9fd437983c60bd419a81dd10820c9c42f85630f461f0c166837924661c841cc83b507662a7455c823d06ba25421bcc32716020bd43e182cd0fee2d6c37384eb26ca2cda17ac1b905ea2dd445e83790e36516c0ee85630f4606e43e182cd157e0d74551823d07362a644a8d2e511a624ce45c893305e64fb43f748bd83ba210420ac1b916dd0bd60dc8b7503c616e469982f52c3e0ed40f185b9276a06e454c8abe85eb078c2dc8d33082a078c2dc93b5064e1e8c0dc87c3059a1fdc5838b6f16c22afc6038709081a228c1ae84e9129e254443d88ff117a2c6c17a850528d510560f185b9276a34cc19381b90f860b343fb839912ea20542f6872928a20ef420a84eb180d141e2e9912e866b17c42dc8335101e31743be86f72a490cd62f886e90dde54943c5859683c70cd441e81dd1a221e8c193883b100213146438b45192e1f0c16687f715f22cbc1de8bd509d652ac54b86e707320e745f08b4103c62ac219acc871a220c9c5a48a09168a1c6c19a84eb165e325c28385bf0776554c3da8c1d15610cd63fb82cd0f860c9c6888c87169228245a28c5f07321c6c3d1945b15620d741de94f9183a22fc2df8335192e04bc5974c5f8e362be49198815168216842df86e7192e13ac5974a09990e2d241938af91a221f0c16687f7108207748268b2f09d6157c62f8b4124664ed41cc83b50766168454b8ab106ba0ef45044c879a221e8c3e18c8726e134460dc8b4b0f461f0c2768d110b5232ea688c32703722c1a640d23316c12f662d585b319012e6616687f709d604bc7e64415837234445cc841517b11b9e3d186e694131e8ca7c8ddb12fe234c3f789170d36145420493808dcf191c453840d0e1e2822193c6e7064e20f46a081dc8da713b42d5898910121b4c36a8973127247da193c6b1064d30769da881516820ed420a8a968ceb13ac1cd823d0f461fdc6ed922b11a625cc74283d91ce90c9e60e867503ba21045b681dd10821b9c5a283272436549c59b85c7073244ba33acc1d0dce47fc3738675241a16f49bf83b5276a1e0c6f583bd152e10545a04c1d8f8613b43d19221183a1b9e90081b916ea1b9c0dc8d230b762d2a691c7270cea4ed440a83b5153306e469146e783722dd43e187a303721b9c54c85c70b9e2c6c9bb81dc88e7129c25594d108e61aa49644675a3f620f40ee8d4123f620ec33a81b90d622fca8fdc675157a19d48fd92e715620c9ca93921b0732171c97ad12f155d4b9e8fd867503722fe45ee921b2a4e171c1cc912f17b239640ee88412ca22fca8fdc7a30f8613b48fd9221a44207728fdc67525ce30768fd8c1d24694b9e0dc8abea43711d439385bb18b930763be937e92f708f4a984675a5ce486c60e81dd107a21043d187c3059a1fdca8a8b4916da1cf438e92a7167613ac4bd891f12e2191c3248b5f16ce1edc35d8674a5cf30740ee87a30f864b8e27692218b4632ea90dcc1d03ba20f40dc951516e9307660e921b1a8335046a3883b0d622d1290dcc1d240306e441d91758d622dba6a0c7a30f86340627685ab197530766a0917523f6413460e84e909d637ac6804c1d9a8245d48fd904d0f461f0c16687f72402171c2f88d01077a47d460e5201a6e245d28ffcd47169147ee3d187c323f61e8c3e1907b15322c628fdc5ff167545d66a081b916e91b8e49c893f12e64bac3718384823f1c743ae811f0ec544be1de87a30f8655127e6d42d06693c2e117830c97ab1c545ea4e95955216a45584deb8be24bc260ec965123e234460e4695877a46da33ac7d10d2a19d48fd86889acb08ac1fb4d478be24dc26a0c7b526fd34ee9e0849492f7174c4bd4d338f6a547a33cc7210cf10c9e2dd832689b7103426d4d2396c22a8c672c3bd0829)))) (q (q (ReplayFast.packedGroup 6 0x33845a94d5fa6222dac41f91fb1abd4c4641e884126212fbe5fb8be90d3e2fba9a3cb7316c21a7c5b4532996e64c6641d8b74a5eb2fe441d8bf6a5d320bc9944cf7a79233da326d2e90c9a2d4a978c83706b54ba667096291082359a326c64d1ad12d3641b8b4c99c30774670529583ba2d4a2e6c5cd288d073637481cca42b20dc0ee8a5885bb0b7490a47438e861f44a52528988ba13227ecc5f726dd346602296749a133f64575929525122dbc68485e91a3134262e38d09254f0ea44ba528996de4a242f58b6d09f221ec58a52959fb250c2946c05300ae1562944c5d716a134262f485d71a11488608194228193015c064519f85a648821bfc3c106fd136e2d784daa327087498c4fdba3263f6c286919ea43f17dc9b84bd78f8e2f5a8ffc3b5241947662fa8828a3930ef4a03519186c20fd28bbd48107e945d64198b52a23b176c2798bd712820e1c4ce86df104130c63e58c30a21f1ff4a6f859ea0bf0e641cd84a28a731f144104207840e14e2823c4ed27953f9e32395749fb3171c9b84f918ca2193c3664f8593264c9442f4ea9879a0edc3ea80fd07660dacafd830f24661a026adc70f0f4e35162d6880885b7191c3fb823d05b534e63e385e91041240612189009a5f08d41ba4cdd845e079a126c2df049a0e5a660d2650175314e3c292d298631cdc9444953825256eca3d45778e7a15da480c74b25d1208e04a80368f6f1ff4a1d47b5876a58e23bfc3c127811a1639b84250c9221bc8fc928d1202558444d45658d0635142ae8d1c892b03f4022804306250c063408699254e1a5a149cfd90a224642058c737016106ee61881e318d104ce27981710b1903f69c98293165a4bd424a81bb0b660c0441e81dd026603f41498b1b0f3a4bd48ff8495037616cc1808133107a07741498783240a2d2c276922b26da171c2ad8638892b0a4c24a86b1160d125697a81bb10760a4c5b74133852615940998b0685670e7c5514133860247fc3ce81bb0e1a4b9c1cc93d10b424bd441d8293026612541598af10447078c1cf8b7c82670dac1e58133044518be22f843c8acb4bd40dd883b052645d228ec71f0c5d140e23a85b709410c069c4830089e31bbc37b875c86034bd4149869b23fe1aac67a869f1aba531c180449598660c1e0f18c6a860330cc0f193d118d506ee14987b516e903f63ce91ff25ea03f43b887e126d903f68ff840d0f6e120c3c1870f11ca253c47f94bb0d0a548c7548469092a037c99289851236251c25692f50c8e0b8c3ce87810efe1df4183936d0a3615943f5917706020be48c9910f04ba224407e811d10ee219c44b81bb0156254c044808b22964b747c243078c164bd43db82e30f3a13ac27883070a3a1fbc8e78151023a21c4439887d111206b4870863523a612bc8e4957f2596417c88e832502610c1e97a87eb0a0645dc1838fe68d0b12b48ea86b9083e10848ec802f00fe12c40678f9086530f349764293a5ea20bc3da92f5065217ac14988231a5e11ec3424823906a3302342c3290b8e1d3426487830652171c6978293252a17ac2f493eb25ea47fc3da84230d0a20d46ad4685a43e586c411429385264f4494a92f527d60ca42eb81dd0bd634bc2e391ff0f6e1ed43c187411a72167c58c8685208e1324065842305724cdc3b286f125961a6c20888e50796251c66e891d10450a4e9e893eb065234bc3c192f50bae07742f487b5268e314c23d896d0372304441a8d19208e026c0bd810b0efa0f2c14952958f6a0ca42e38d2f0f064bd49f585d703ba4bc45824d5b9a3233043428d5a99bb4a5457448238d3e208a342d4652aaa33743428a06a7ef06bc3204d2f8652178c9fb832925ea1ed44178835103a4f446978c5b07961ac48fa817f098a170c85653f7a5ea1ed49e8882f18b606e460d53798e7e1322130c26301ba098294ac1b918591a0e2b181dc86534de43da8683065148ae4a4892b12761f9c99288e48d074bd441783c125ea06e497a87bd23fe1ed43be8ad7079648acafd8b6703de1a7c39a8683252a20829f6c47b208d0ace206870f0e3e1e043bf84fb0566090c23394c50502073c053952b15314fae97a882f0f6a2caa9e4c83519e54de641792f4a6ef17849bb52f5a6f24bd29e0c5eb10414e363a082b319c94d86235873925ae4d8449d52f5a5ea2ca2999c6bf0ec94bd69c6899326662a7c69e92f4a74f05fca53824505014e062cf86330b394cce99991ff0e1a1e749c0930510114e5e2e18638a71b2c0c8ff92f5264a23949c4c69b05721d928fbc6e523ed4e1e3589305a60a2ca29c0d333073e4f4457653798d624bd29bbd3390b564e122ffc7cf0bfd4d6e36687648ee713ac3b9494b89da10342d4851a8ee7157428a437f8fe61ce4234894b11aa26843b9837ea6671ed45b85281881a513454c52298fe60b34914928084471e143be836b0796088a97ac7b516e24bd4994c83116d54c8e275855d0fee0b3409787cf280530263e58c08a60b16cc58152f5a7262dca973c5b311ca4c7c40451ff8f6e47fc5ae52b1879e4c9a953c45f045e1b4292dc4750b3d0d5e1ab957f23d948ae1e5877d041257ea910c3a5072147fe8ff87b70efa48d45b051ff905e47fa900c5b7242147fe3da87b716bd353e41a8d4ea3f71a9434e8d52a3ef095424a4907929224ec47e846b081a1c3c483892aa3b7) (q (ReplayFast.packedGroup 6 0xaec1dc94310de61bac3af8ce52b6a0c9c688467f8dd61a6c67d46458d8e3a7a1bdc2cd047a2f120f0c15b07660784111864f276619540f58e2b28722afa0f0c15b07522afc1ae93b303c21a6c5518af10c9e53845b043278ca21954159c2290415078632786eb12ae31bc6aa8bb7064e53820adc7810dd635440f08e7d10220dec11182bb0f2e1e041598dd902b64884188415b82b60acc6ec82bb1786283472a867f01c2035c06e8e171b3a35f40ae9481293a04ec0858dfb2406191233fc2231cd6056c1598dd9141a395410e8bc30cfe22c497a82ac8cff088c7358a0d1caa087415d92211b76054450c8a150c9e232443a867f10b20da4746844503c63e44090808101ee04ea506c64f17d20ae49c4953717e519fe50a8be90d422162159c15b044639ac15d87970c9e194432a8781064a3904105923704520c3c5f78e8c82b7088c15d86510caa0b8c0ad8e4104160a5491b80811b3a58441598dd9032e49246fd42b3820604ea0adc2231cd60d7417182bb0c9e19541928dd9056604ec040815b03d236ca159c2e3044639ac32786510caa194c081810b1b6637ecada81e91d1a021433f8e81087a10fc9018d3102e231ba0f0c1e10f2e511c9e682b3157d19160b88bdc85672dd41ce8af083c3088c3cb8781061e35643cb81e1279a2bc20f0c1e105661e04375881116e9078615d86510f02088c3cb830f246e0c443c486f30f2a1bf4322864f0dd64ecc0f082b1050232cc1ca829d141a024c07480cf244237345788b7516c22cb43d381711696480c8879201167a171c9918b569b9b37dc6e683251bf1356615d8651246e1bcc37e864f0caa01bc02881e705620a726abd5a51c2135463288b6899eb39b474f87eb2782119474b4b799cd63a343f593c108ca3a1a111d3211aae508c746822307be1e5c37e838f0f021bac40882b12a15088e9908d5728463a343c086eb1022088c2ad835905761bcc37e864f0ca21d7c7348b7906e633d413e81cf2b2a35446b38b6b0f4e41244a2897f186635643f74cf58c9e19540f38e3b04ae33d45da4b799aae508c9908e8d0f021bac40886fd0f2e193caea8e3b04fa4f345bc54239aae1bac67dc957064d33d65db883b1771283637986fd0dd60ac4506422384464c841bdc7972799088e6ab953d064e0aec37582231d5a56b4041808506ea516ca18430798662dac1838cf48447355ca9e83271d8e1bac11195d52be2516c6e5850d19f6508c67a42239aae54f41938ec70dfa1bac9908e8d2a220594111827d07be52bc74f8e0d06f62bc2111c22326430aeca9586f30dfa0f9499042238f02355ca9e832705761bac4088e8d29f2088c5dc553d9aae535aa9bc69d1d19524e32786530f024dfc20f517daa6e3aba193d17d0c9e19445b583271ab9115ea49845908ae3ae2a49d4931d8d54de760867f1c9154d622984591d4954ae32886552ae154865968b750b622d5aa8fc527001d544e6c08d870a1a35b2a88ce8d0f2e1e0418a8b9b1b9614345e9550dab6636c2a3ac2ff2b3525764ae8e24a5cf1eb4973532187b20a6a111cbb71702088c5c84d578ca2193c363823505761b340418d5706ea19d4232845f088a1d3ca3a865504161bcc37e87970dd644443b18cdd07d60f7cad5838f2642542e55194f9a9f22bc2990d5f91c2e3a1c7418e2d1c823a040ab80e3009a083c034932111f212c42738d9d102e51eaa7cc39f16e953c62dc817ea9c3217caff8ddaa9bf11949e0c2331f212eae327865127822eaaa6bc6eb0de61d72a68c64f0caa5032a62ce331aea122471854b79b02122c75154ab8dd659326abc6f30dd60f943b14b7996f2355c5fc4b79a9562de2941c6fd0dd64a0aa55c3a1073e2f0aa3ac64f0ca208d4a3a547b9afa39fc2448e82a8eb118c36652e78e1a4b9aa38c1e705fa0a02a35cdcd1b26062c6f954559c1e38541748e16a89b11947c8544980fe01f47c842bb85760ae415d943b8de61bac3b14dbd9c5e39b41768dbca5ff0f2c97f542d8ca2194c2a0843ea813389c32d8e44a7832edc34f8bae950f1e243cb83510512526a4aed5c71c1d10ae3e5895c85772dbc8be943b0f121e5c327865505760b8c9c49431276607ac21542bba7120aec54383b3157d317e40b829e950f0aeca1686f30dfa193c5fc83b117722a1c73483cb05360a7c34088171c7609646c64a87a8761e243cb878107b609ac1a895fd06250aeea1d9615285a1e5c3c09447150e2fe4188830f18be07849e094090576056c04388e31ad219342b795bea78350b437e942f18e23a34a1d9615196638341bd83cb1d3d317ea1d87970f12317c9e054478dd65432a1dd42d16de193c37586510f020dac363917d28762fe440883e52b2950ee5b7917d0ca2193c363836b285a50ec9d98b74a877575471d864f28732a8c0ea8b609aaf355c0ea8bb8a86b0bb4656543385da38d2a18d32916dd50b65b7883b16e510aead092270855508e41d8cf8a8233abc75084891b0518be32886530c5d45f6328917d0d561a746b0517d8c9e19448be8d54a8131e2437e87970dd6194432a9408869f1e243cb828d05160d3a135c64f0caa09aca06c22b03cd5026928949aa80f0b243d7823d03aa4d1499d82f2a8071bec32786eb0ca64fae253841ea4e3087493853cbab7e2daa9e4c10b2c314f061e5834ea713193c32886c699c3) (ReplayFast.packedGroup 6 0x37740a38369007621644588289055a396a1b3d52b067a3a3c1a08ddd06ce220c459887f1cb60a2c350487f844e193c3288655042e087c7188ead03ce1b1c128874f05550d9ea95833d1d1e0d046ee83190de61bf41448e5b053e069c0c68199042e087c7558e1b1c0238c475680eb2c560114750924f29823a920f9c03b0de61bf443f81f32a560d0419e828906320da46ee86cb1d1e396c14f814701f2069c0c6819902623aac70d8e010a3e03acb158ea31d420394a6088551d4a087c1b68eac83e739140f98ddd028e0d9c01d804d0d96215475180e501c60d8c72d46cb888a193c32888c683e707cc74786cb07be396a365c1f31d1e1b2c0708a148d97391410881f31d1e0134457803b0d96286c42a46cb8c9e19442228b790d963ab250dc14f142b0f8470d48c7acb257da44ec3df1d1d0ab60728759055907ce0f986f30dfa0eec14d46cb8d960ab20f9c88907d6386c0a78ea301c607ca1b3c05f04220d9c72d484b8a3e194432985250a523a9489a8ea0851308c4328865504160a241a0828b1d1e3774350c1a31b3d1916026821510a90da6026804b1c8a0d046ee4367911207cc1b1c3eb1c3507ce0d595b10359052e18c8a0d1c8a000e1b1884b0c8a052c0018e1b01e6058c350400386c6212c0a5864506d2084c026864f0caa0d9c46388cb113a07cc00181b7259e38c406d88811b01052e0aa814b1c36377408194f290970d8c18c832524423772350cea306b21e5c32786550f02212c1718a1501be03646c08d9f11021254187436986b207bc32786510c8a286c6ee949b064a0da47568c270d4230aa1b4c44527810d8e1ac8a1906c60c946ee8369143711145bc93c11d590da61ac8a1906c60c7c7478a1b1c362f146df8e3105da0544af18213009a4b3c465864506d12f1606a828d1b3d2eae34f8eac96f31114a9a844d150750b47504a1b86b228641b1831f07c63a3a50cc7970f0209ac188949886c736fc0a882131c6206dc17681f3113a231c1b1484b8426526471881b703e62274463884b1c36286450d8dbf02a20d8a50dd4991c62212c70d8a19042606dc0f9889d118e489c6ee814b0c8a0d92425cea301c6055471881b72bf2084c02681f3113a231c42595f7142e0d9a50cc2e3293238c417483e91cfd19163228a17a78211943f58ea4942b3a8c109804d06ca231c465889d03e6000c0db92cf1c6257dc224804504564904750467f812655ba322c7e91d59125604980ba85830b045b588371a690b0641a88391a6d0aee9748d4f1aa5088e34f869d16d507865e28183030a36420adc15b07760aec614864f02b6078424a8645142e0eec11182bb0de61bf43758651077a2f0c5748a1905820ac413f94572cf252745bc86070d3a31aa160c2bb02b60eec50b849503c20ef450c8bc30c9e191411182c1170119161de8c64892b285c0f0815b0776088c37e87970c9e19541c783a703d6191424a8be90cfe2de2322c15b07760aec614449582b6078437e879707760e5c1c783a7142e088c15d86f30c9e19445d58321142a125450d8bef0c8a37c450693c9053d28560f0815b063e0c8437e879707760e5c32a8a170c9e0e3c1d381eb05760d745418a85176e07546e88e2724424f245068a149757195450b864f03d6088c3288e2b1cf62fbc0ea8baa94331bcc37e8651246e526414d4a1782b60eec11182bb0de61bf43cb86510f02286414d923706260aec379815b07761bf414d832703c2088c33f8e7b0642285a50cca19057250c250cc6eb28b6286432a93b30c9e07ac0f0815b0776088c15d867f18522de673d95a10642489c6f84a1983c22de450c8bf703c62f4a614c6f30dfa193c328832705362ef615c86c696f31e0437583a9102128663c086eb10224ecc0f0815b04460aec327865518ca2e041d981eb17860b060ea867f0581191673d831f1c9d0b067158e3b063e0c9c71341e18576193c61481e127662df43888a1905820a9437587811022516c1cc83a90c8a2ef45ff885f047a4cba0f0c2bb18720b0415c81e094330aec3288c2f0c9e30a434f8c368583088c0ad83bb05760fbc37986fd0dd6194433f829b246e0c9c3af8e3b03c2191461c415b85820aec0ad86f30dd61e0450c881118721d8c0f04a198576056c61b8b7903c2286461c4b79858250ea322c2bb0c9e19146144a198576193c0ad8c2927660ecc1d48b7d177a58c45ff4645a7660ecc5be81d517790b060ad822305760b041ed8a19186d0b0615d87810dd6204461c8651185e193c61482230f2e195461b869f16f2078415e82c116fa079c1d0830f1779078615d8c37107630ca0adc64f0ca2056c0f083db057219fc3224a199cda1fa467a4a17a44237c2506c6510caa089410548c99aae385224ac495142d078637e86f303c20aec37588c9053a0c9c67d48c9857628340ad81e1119234441e38d3118de1bf4379931703c2056c11182bb0f2e193c3c083b9062648840828a1915e22d8455194d50f4e2f542d092da9a63056c4648d309a233444698c3b1157d3446379864f0dd6195466e8cfb8ebe50c2637c1e116e92f166e781971b2923265e288c9078e2bc25e2c2bb141b19fc5064a19820a37f414a8dcc820b010c32a86530136041401b4a1584460aec37986fd0ca20a7491b83270cfe5682506c6f30dfa0a6c1938e9e9193056c1bb82e303c2))) (q (ReplayFast.packedGroup 6 0x1b1c9e08762942f193c329841e815f02bc75f84b11d692856ac78a150a4214946ef4a159d6214a46f246a382ba40322c0c0530216208a222d2b92b590d9637d86f3018a1334024864f0dd6194c31986352b5a107c3548071088a500c241875d1046042c6d68df11bbe37846f2803b02a61d4c25880d906c90d9e32786530d510a2614495ac86cb193c3288cb9197a1a8c981428988c6076e7128e1f1c3a1bcc3758a0a820b56b40418124815f12d425b8eae800728540578e01000658cc6df40af820a367c50a80af03b618d40c28e1a83b70d94082ca15015e0d9c6ee81051d5618d40ed410585123a9c02880031b7e041470085810dd61bec25087950b3a59e4a5b8af886cf3a8c02880031b7e28541448ea7015e182c021810306ce4a4c755808901263604a5b80df015a21ac47c96651d421174a1641db83b6386a50ac289142a190c0574a1585121bac37d84a11d4e000c6df878104ee203c2624289800636fcafe8a151c0202bc1448e1b0c663aac0cd8ddc942b0a2470d80030d7a36fa505c75d13631f9c3a98b6a918f1e243ca805300ae15520f9c0cd053d075e0289442815f000c6df82891c36058c0eb80af118e164470081b301de03ac0f98d9f032e3772463c0031b7e0a2470d80af0df609da144c0031b7e57f414448b195d231442128c44851337740edc0031b7e060c0c58e01064e367a057c289015e000c6df86eb0f02203c0ed95b116a521f63148b5285130a2437d86eb0b823a9c250887c815f02bc37986eb1162231c756875d115d231e3c486f3104e193c37586510d8e231c75287eb1ce20f7c3b148c7800626c46df48b1800636fc4588ead118e3a944d8c4652c05231e3148ea2916302bc3c486f3104e000c6df864f0dd6194434d87e91ce2191498883df0ebd22be32786512ba502be057815b113b20dc505488382064a4a43eccdf1911212e327865115fd1b2ea0e923a815f2d4c05780031b7e076cad846a1857a205a057c2890dd61e04753880f015d1916375878128ea20421b3c1032c790a261448ea70b821bac3c0881127660ecc1b3460d81de48ec254c02b29e50a26144806686d31bacac54367952e193c5a08655156207ac0ea8e3085131bac2d0958a83af1bec3ca8eab03ae3a9c2cb82891c0216043078b3e86cb3aac0cf8d9e85131bec3ca81d70b2e000c6df82891b024d0cac64289800636fc19380a70df61bac0eb84a91b3e3a9c75586f31d46133ca5b860d096a31ca0ebceab000636fc0eb82892c660d92144c7970f021e243ca910f03ae3aac0018dbf0512186c70d43658c263a92193c0510209075e0eb8eab000636fc3c487952bfa37742a9884b1661075e0018dbf0f121e543cb87812c66443c0eb8e1b051333c42e095150b7d075e0018dbf2c6638040c181d683e7058c021805302064d3c07581b283b71bec37594f30b8216fc01593b3094a4fc491d41d7abfa37720a5c5670d0615aa009c7590fd62daa001c00303e639c408b821d0432396c50c8e3080073a8c0f98e7102a2000c6ee80f9029636040eb811d10ee004c44b80e506ce396c7228a871419075e0f98e710c9e195417182ed05d638c473f827503d5052e0018ddd01f2012c75181f31ce2054408b803b0c9e195406f8013023a0b8c1768e31143256d40f58e5b1d5a57dc350401381f2012c75181f31ce2054401d86510ca621c443b887d259e1114afb84491d4210fc28f813106320c941938e4480073a8c0f98e7102a2045c01d87970ca21e0402983690512232c43b80030c8a367c0248855112a1b2c718831305da241408e8e0101ee004c0eb81db1046360412c8e5b156e052c1b28a171755208e32a86530082208a365cea3000600ec1b481f31ce205443228d9f00922154985828910ee014c08b86f30dfa193c32a8653008a286436582e3023a03dc00680fb006e380404a8d8101560944340829c8d9707cc08b8a191cb6012473881510076193c32a95b503d63ab4350c2512bd519167518003051221dc1b4805303e639c40a8803b0c9e19543508e5b0d9638c402293c91c0203ec08e82e305d60c5cada81eb1cfe3914756825104ea19146c0930b06c51b2e14488770d42396c751800306d2014c0f98e7102a200ec1768905023a380400480132792215402088951b0209640eb46a180a607cc7388151022e286471882ed120a047470080f7279201d41a7813a800707cc73880e501b2000a144cea3112e1a8407280d906ce396c1448d9e8d4300ec751836903e639c40a892cf009a391400481f31ce2193c35083171c620bb44d846a1822e1e5c328878105c60c4c6568319246d0da6222845508922a0c7524363811a037405540039cb6367c0018289851639120f9c1f3112a00ec1448e45009a0d9c1b18e5b04220da470d814f1d461d64365938e86d30d8c14483e10de61bf414d436386c60da46cf819111390da60f98895051239141b3887300a21a8471883eb1c36053c1b4804101264a4c07b84951cfe21fe178811c86d30a2472281f3112a0d9c3508e311b020da41f28e7e8d43014411881f32616193c32a80452baa079c44082e304a23604a589605028e38049e48ddc86d3097447b43679d46193c32a80e501b2037c72d8d9f1b021254440867f1cfe38c412888f685131b2c751828901ca036472d828b1b3d0a261b3952b0682) (q (ReplayFast.packedGroup 6 0x378428f80532792133430046a19756000a334c0130006036cb0b866917563aba334c08d0072193c32994c910ca0d6c05641038026036c01c8c650006193c32995ad083e1ae40418483295e585c04680ad10ca040ca648eb10c563aba081c1030442584a1b3c23523e50d0e6ba95f11af502ee001864f0ca61bac05d86fb27d5040e110821b1ce657c471940bb8026000c3cb864f0caa1e0408180e301c230bc75d8eb91cbe024c44080bb1c663a0c1b383431b860c5428582f115590d0e40b93b305163aec37d87950c9e1944193859d0d7245f435041038026000cadc864f0ca231cc22b8103142e120cad686b900e20d0c7638ecb1d823adc6e5850b164a19a45e284250b02137c706890d10ea52a2334c50b0cd258ec07b88231c1931465a385ab16e11a865b38b250b562d0a1a1cc730d39041658e8b25084a2c22081c343295e1bac08295f118e6115c00995b90de6040c3b08cb90d4257f463746a18de61bac3b095f10026314465e932b0d42365c6448d98997b08c432886550516082c1a081831b2132e67068e071bea055c01e821b191237dc1458d9300924c6a644c03d1911040e63981032b3e3832644c04d2635040e639959f0205220e02988828207000c02386550ca63224029810318a200dc0498daa820b000c6398013008e19543298cbd020a32e4acf80530206383401b8093030a36aa082c0030de61e5c32786eb0caa1e043b08881061e02ec0158104997b0d0c0954cb9ab3e32265f7801286870d0c0014c7386ce000a4a6c7af129931be0ab81491bc931ae027804d1c8d31960ab81551ced31460c28012985f038cb074c2b99b61a7c66c4bef9c1a060c6f84bd38f121e5c328865504160a541a84bc59d8e587475b4871959206e4570435b8906107a144ce191c1e0a2c70881b701ee36c43ca87971b9e04541988f8729da385c438887e8027004c001835b051126c671286f30c9e1bac32a81e729a208b4709875f1c2a1d544d849c7846a49724d8c7e916d521f63a9959486b7000c35b800306ce000c1ad86f30dd61d744d889c710fa524c319959f1d962f14adf83eb07ce5654746880716d92f1658b8b710bee2f4a43ec0eb0dd61bcc3ae959f09c63b0476395bf10f9271e4d886eb0de61d741ad87890df620940ad89c7178a13249748bef25e2330a5f7c6eb0de61d743c0881107d22c54acf9594915f22bc5a94bc581d61e243ca865123de154c0ae81b2938f1e24379882502b61bec32789c70d7213224e3d49306b62c5c4178b188d0f2dac4188d1a86b71adc4e38a1b0d0e1bcc375875d2b3e0d6a4e3c68725710d6e37586f30eba1e243c08ec11d8e18a45a995bf07ce48d4408835a8d0f194425686870f121bcc37d86eb292656b4231875d2b3e36ac7608eb7095e3b343198ecb293a129c6c692350916056c4dbd2e9160926c66d586eb0de61d746d289b11b4516c63f38b6a8027004c0018651095a1a1c329864f0d5216c434ed4d72b3d18763c486f307c6209a302c21104b60a9a2d8cec109623ada224c9e9037226da009c0130006193c32986a9018a1bcc37d8bab099a3adc379864f0dd619442244013818a000c37986fb0c9e1bac328842300260d9c2668ec108932c4c30e8b10888b193c329850b083e3aec241849d002a361220dc3412a55004e37d84230de6031426680130006193c32986a90ca22c4c3278b110b623892009c0130df6108c37980c5099a000c3c4841b01de11141a184490c0a06ccaae85f102fe2b7458681711c1118160ad86f30dd61e041b3880f0eba4ba458c45218bea06ca224c6b71d92108c3c487951d86153c2908b0a888b03bc3c486f3093a0d9c57980c327662c642228633104a056c4178b16888b2c3ca6b84d91629106e00180130df6108c37980c5099a1e24222841b0d6e1124319859126ae557430244498f121e542a786a3142a2c2a20dc6511626193c58886f30df61bac32984a70836118c30e8eca888b000c21186fb0de6031426689c7008e4d3c2228789018a1e543c089c70f2e011c3c7935502ba56b435b8b0900fe500cb20854f161611242af8b168893381c0cf8ec4888b108c3c487950d6e040c2aa8b0b142a111476185271bd10d961cf880883b71bf43cb86eb0f02228414083eb0621004e21184490006004c0ed85a10df6108c37980c5099a000c32786eb0ca2194c5888b1306ca129c20d8af308c6122c6c6861d8d3a1d7458a436580061bec21186f3018a13341b286511626193c58886530d5238342d8c69f162d0d9607786fb08461bcc06284cd138e000c3c4879503a21604ac694a727662c6430e83670aaa2c2458585b1142a2c3c1b292c90a4e567c763461d8d6e000a0edc6fb0de603142668df303b6271cac686b71b62387c2858b0883b7168406c86fb0c9e1bac32984a71ae6106c045848b015a11844358e1f11f2187426f40138b421e5437d816f0b3a108c37980c5099a1bf43cb819d00260e641ca8add02e22c32009c6fb0de603142668bc50d6e1bcc32786eb0ca2004c5f78e1907b6076c614c7630d8d2fbe3c486f30dd60fa41ee88270ec62f4e974815a80271bcc3758e171cfa3a1c1f083e31cd61d8c0098e54978b16843758781101e2c62144c6b70511111631984449757193c35c4b7982d604d257fc0031507193c3298ccc94371bcc32786eb0ca2) (ReplayFast.packedGroup 6 0x1bac3c083e90c3a20440ad87eb22ea30d2098c06101ba037c0088e1d1cbe0fac106845d00c2037c06e8e5f01a6368c1458e491bc21bcc32786eb1ce62a1c19293c11d8204c43ae87e90446309a106c06101be004470e80dd1cbe0faca6f806101ba037c72f80d31b460a2c8be813180c2037c06e8e5f01a6368c1458e491bc219447398a87064a2b42081c0610206037406f80110f121bcc70e8e5f0c6a3afc412815b103a0f8c749410380c2037c008800308121e2437986fb0f2a193c3758781020615542a985f50be6056c31784a51c3a3b04319880f0435040e081806101a6037c008800308121bcc37d86eb094a38746f08eaf1b463ae4293820d0c663afc2648130841b3ae40018ebb091e142463a413181a2066c9bd8e048207018406980df00061944329866f088637846d18eb91d82130c75f8525033638141938dc30a1a331a030cd8501b235ac6b780611b06040c09880111ae6000c20487890de61bec32786eb0f0212946c280e51af2083422e8637104a203c0ad93c11b1a086e3ae8c930575083600184091b1635bc3c487950ca2194c6c385530a4a19bc6c6819b1ae20c9ca898cc6826303446c280d91ad658ac0988d70820701846c181031b1600446b986510ca64ae421e84c3067904c60cc81971afe35ac6c280e5051a35e2081c0611b0600446b980d10f121e542e38103016a154a081c7890f2e1e3c328878125721012030cd6f020635b407c820d043601840d28d6a80c314a400183f9002235cc02e806101a24dec2568427034e239c6bf8885052a04c46bb832507c235ea10dc19b1ae10836081800307f235bc0088d7300ba10246c5821b1ad636140728d79051635dc1a1820d0c1618cc31a8d892a26361c2438527081d0d0e6b68d6f000610243cb878102d205ac50c8d7b150e544c6ba831305da2eea106c0111ae603440d941039ade00446b9820d0a52149c6c58d870c6a040c19ecd6b043703646c241038a3e00446b980d10df61e541938d85020603942ce8d790c3a180a106c00307f235bc20486fb0dd612946c280d91ad60c9c6b8820d0336362a106c0d91ad603946bc828b1aee00446b98d6f00ba034400181031b1212642438d870c6a0fac6bd8a870c460c94600410382c65902008d5f50022038c617849500a20a2c7418e4902060834702828d030e3a4a106c6550c9e2204719958d1b8623dc12881b48207038c32a80110c9e22047198c2f051639240db80510082024c94980f7092a017402f8893112e21dc0818de129da02ec1928e9307be39ca081ce830082220c43f8dc28177017c19894ec80c70ac40da40158f920b3488e401181c2038c72f400380061adc001864f0ca61aa43278655002a08340088ec70206087c730888106b5004600180bb0c9e194c66680108027193c32a8e3d11024caa008c015068e08541a180110026086c724862b00c5086e00a834704360044106821f06be106c19e435f8dfa193c37586551c5251c4aea433daa560cf4009835b1c5e06346e8435b8c9e19540f3826b0a3a567a031c0631c7a374c0c5818d1b320a34721406380c6017c106864f0caa106c6da8d77265657540f382e304a249aa1a3c343002a018c02f820d0022004c32786552bde372c1a395d503ce0b8c128856924d636321a3c013265654ac19e83411d3e06346f84343802a004400995f102ca4caca57952b06822fbcaf8932b2a560d0410d8dd1030637d2081cec7043638d200ac011000602ec22b80130c9e194c00a8eb91d8e038c0818343199a059420f8d87295e120c7039689088a21aa1a1c0150d423ac408180131d72038c763960b1b8a00eca64849c8207569c0094015802606acad580030c9e194c1ad80030176004c1a380bb08ae00441af86a1002a1804009815706b2185457f834309be2154034930b11f25a240818dc12706380a081c66902ca5a940814669895a370c6d784e709621d5c6c7937d1b6d137e300801302ae0d641a1806911f2137a30ac45700221a84300801302ae00ec42c849d9116127226fd6a51b0912760d68012802b1804009815706b2000c023864f0ca656b420f8071093a57d41a1885500d24c2c47c84df1d5e3614b448e05015a00544678da30a4e4f246f04343807600f401c83431ad91806635841b2b810d1e0688c2f2bea024c1a3435f8006193c35c801300063b0407195ef02ae115c32786531d6e013c2b48d8d00722154034930b11f256b420f807f090602b400a84df01120d7c6d5456980062a0c05d4011800602ec32786530ad2004434e8ccd1b1915a63c486fd0f2e193c37586510caa08342b4821f0442086c10a8e511c5638fc0f3826b143257f49284569841a194432a8e7b043a084c10c8e691c9e38ec1058a192bfa2a1a008c0110026319422b869d0026036c01c80030c9e1ae475b804f2635111647c96a48207370ca578e048023004c632800308ae193caf781032bce004473b84450d723ac2222c2210026036c01c8003009e5324432803910aa21cc32786550ca656b420f8085090602b44cd800d04a204740f394328023004c00180bb2bde040caf386150c16036c01c878918ca115c02387950ca218ac73987ed044219a42c886a11d5e013ca64885500d2219443989130022157422295ad1b4601c404293c917a615548be8d1480231bcc37d80110ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c224cc5c718fa29a42d1898688b7109493e445788ae078c51d80e91485115e51480e91461100e4f7947913de100c1ea82490e9601d4039807700f24bb4415801f054601cc00e801b211617f406744038e962f9a184d5872c9909e63d6936c817f10f42ac40098012021c05f82790bd62712147c7db01fa0b443db40bf8012021c2e383d7051e02fc4f7428f8012021c2e383d713de17a44e640bf817e0024043828f09f221ec4f58009010e0aa641789e6854f10348fe428f84f2175c4ea40bf8012021c05f85e304f3171c1eb89ee81d31ecc33c40bf8b8e0f5c53685eb149602fc534883514ce0ae45d6405b876a016a05fc3d714da29ac4178a68813f03f416893c480b7090c39496068013171c1eb805100ae016c00484cb14a100262e383d700b60022049c05500a21bfc37b82a280b7016c04985e90bd62922049c05700a6171c3ed855909f2178c2f58a4c80b7171c02cc05700a2132a004c05700a6171c2f085e714de29943ed9278800f01247a180071dc603a40494007800e09441478059063201247a1804d204a0a2c818800900b6096480f81c505c60bf4184903f195a3e9a049c00704a201247a180932475001e147809f00923d0c0038ee301d2024c13c8403017d001e0248f43009a40941459031000e016c153428f809a40940248f43051640c4003805b209e0a3c154804d204a01247a1828b20620a3cb3c8403809a40940248f43051640c404f872b0e3a41ac3ac8a00851f027c0248f43009a4094128825704b6407c77186810e4634a202cc0491e860134812828b013e1bc4147923700b2100c13380e9012625e2201c05904a2013481280491e860a2c818809f000e016c13c82a9854e3b8a02cc04d204a0a3c91b901f00923d0c145903100b2096440b8ee280b3016414780491e860134812829520b6027c374906513fe27e450083c3141e20b43e98a0524861a9483a4059809a40941479237203e01247a1828b2062027c377800700b2016c6f78ded0e9e13ec38e8d291dc60964aa182a8851f013481280491e860a2c818809f0dde41946f78ded0d1e41d414784fb0e3a1c643408d29203e3b8c12c89fd0cb64184148c45b172d0a3e832804d204a1a3c83a80491e860a5435a905b051640c43aa8456813f01247a1804d204a41946f78ded013e01fc076906b05220a5414b80cb20b61c04b21840320ea1d84a6386b5051e115e56983c314f9111612c901e851f11143ab9030813f01247a1804d204a41946f78ded0522027c14780ce888b01247a1804d05164092213c0390092575a20fd48501fa599a207c35f169a20cc5b8435fa52a2c821adc1b915ad0d1e4198af086870bb47ef42898efa0a2410d433d90762baa144caed051220bc5774327879a4762144caed0efa59445758835043748d457840d18e1e54a2030c5c524b6170202ec05d00c2034410d8d91102e0a246ea80e51bc10a263278651057a1b1a10dc05d01b23782068c0d100ba01846f080d901ca36446ea8817276637c43278651057a06de6af88ae81af1bac3c080d681a3017406880610022373c10d81b71be2000c20486f30df61bac6f080d91b2259e425086371416379210dc00308121bec37593b3018616f425041b7802201746e7800308121bec3ca86eb036e18dc31a8de90942165c26241b7802201746e78061000610243c486f30df61e5437586510ca6378406c8d912cf2128431985530cde1324a4e40d7901e028205dc3b1025501961d8812680bf398c06b8da680bb017403080d100be02ec03281b7000610243ca86fd0f2e1bac0819679022a138c1f083e70a0608361c7817e8177034400184090df61e5437584a1290659e4a5393b30b3a131475d80d91b4d019602e806101a21bec3ca80652906529c9d985c52702170a032c05f00ba01843c486f30f2e193c32a878100ca220418980bb0b7a18dc319882502b60fa4b0881d707c604d20ebcbcf105e2f4209ac7890de620940ad8003081252e440e95dd1d8902ee02e80d1036601945438a0d00c2017c02e86f30dfa02ec33f83e3054502ee0b5806d01061e5c3c080410f121e543c78651276602dc2e09293022a16445bc84050c3a0af450a8a1b02b656fc343406580be0174030804101a21e2437986fb0f2a1e5c3c786510f0202ec0288103102e04549d9949d00ca17040d992b90b2205ac09a84050991019600184090f121bcc37d86eb0ca2194c28186370c6605fc03284c9087e02141d38cb280bf017403080d10f2e1e0402f81d7005648ec678954d00c2017402f81d701a200ac37586fb0006102405e84a102c61e2437987950c9e194432a8881036618dc3198ce50aa61b1cadf8b6b167221f4a488eb883af058c3cb864f0caa1e040818127017622041f4830e80bf0174030805f020606de1f580bbac02366c06c8e5e80bf57c402e806101a21bf401583e707d625e202ec06100221e543cb864f0caa017470e80d901ca3654709828b0206205c4408495022a094405d959b150e51544648aa480bb004470e80610022017402f864f0caa03640728d951c26040c1938881051a0a22098c509165502ee0088e0f051638440db87970f020b8c18788cd112602ec1ef8e188207010432a865303ad0186098810300c2037406980df002238746f08da31cbe0a2c72483eb1ce62a1c1928e731d72) (ReplayFast.packedGroup 6 0x52224fcc2f72676098a441c73f2221002600488828193002406442dd80120b724fbc0091a2d1d9e004876693eb002494d45478012151a1c5c009071527be00492548a9b00242a644dd80121372127c009049d1656004859492cf00244b349eb8012523a4f3c00926a10ade00482b693c300248f842c380120b0a0bbc00902ed11e6004847893b7002494c49d580124a4a4c0c00913012746004924a939b00249204037801200da043c009010d0d0e4e6834322aa12248a54343891e0d0a4e6ceff1dfa121c77d49c984b6095c76949c58f4e48f227fc4ff09f2110a4e0d62110211b4e3f886d28cbf17cc32f487781fa21da1d6d2bb075926fe3fa9046808f1c5402349bba5d233da4dac7c7223926ae38794ba93371ea49bb49898dae47da483c5a3120d260ea618b74929b1ea4680494b8e2225324a0cced00051136027844c883f1e4420f43278fa60c9a489c39b280d0d9638a83648eff1ce43bf49018f464b3247bc7ad1295239e39b8c08919f1c3c6f148cd8e1e4a02435c39b10d51ade0a386b6919303ec64c449d87a2127200ec5fb003922be3e991d8914f0b447544899879e24023bdc3cf0ef5225e07e93e089c303f4270430f81fa0c3a18ac0fd06290c4607e83108f7303f43dc40078096001a449c2bd074e4112445c7ad114d2216121927690ff090c922487785a2483a1d6c3b3075911ce38e847290eb1fd44c443798f5e0de2435c7af2b9d20b63d294e88fdb1e949d047518fea1d423dbcc9300051dee1218c128d730024232823326111ade07c811c8d430d049d6469d87422afa343cb8328b1028e00481790dee11ec051467f830a3d0233cc83516a519ae37486ef0999160e0c881a3201d158e3be87830aa9112622489be8a9720dc4ec4545832206347a144c7929254b447244c1898e1304380431381fa0c4a19dc15f0a8a0cec09d81410a96541a1b1c25b06c511362268562870f13b43e48731077e44ac3bd9531133a4bac4108583070d19a65b8862b960616b45a34623889e00fc071815510a914ae212852a8c2b00240d782c28c0746cc7c084b12371180606d9688883f059c20f45878562515c14c9273016515a6163835d09bd101e004878d0f324a3420380368ac700f4a39452982a6038c3158d0a8a4f092414d41e98e52099c14081c703d114968dc8f11091246aa28ec7a90b564e1490c45038d7e1d7225bc4b7229d13ee41f93e289df06440d1900689bf1ebca2742a9855245b41788fd089871c6c3b1437b8e7e17bcaa443438916451a173c2f105da3c12154c2e9068503a63d384c2813f0b1c24c40798b561ea438993851291006e20685b3003501de0bd859e80eb13b43354073a9c21d5446a88ad2689016e12483d12499011e1df839f06f5006ea0b931f23f9002600d82a90011010e3e49228801300240214045878e4b52021c9e70036270441a86b113c100264f5809f13ce016c039840d001201d40218045008e01dc03c89f703c627ec9e883a906ea27d41ae8fc921f60bc48b24079801226d4039801b03c601e49e88675106a28fa03cc07303c61034004801b00ea01dc1ba807914220f1c1d4939b0f0a4b4c27d4079808a011c1ae8078813f27ac07489da80f3075487d40738012297c511801b037228d41d493cd106a1e149698a5c8013272403b807500e601e400480e900361fcc26f809f13ce1ef43d1807500e601dc03c89db13a226bc323840d09da25242d491db1272245c4b982e70a35137e03b807500e601e4074850313b6103426f809f135d137e07489db13ce01dc03c801b106a2784998871b079613bc4d5880f0d9a07543c2835709bd140e2dc89e7242a006a04fc3b3013d13ee41a8a1289bf010c0228047221a3ee2261c5db261d1276a3e82d9256e08243ec89828933191c989445789e64efc9fc443f8e26394a201c19f032e4052195cf6103363cb209fc6311049010683c8beb2015007eac48586803727bc201801b003d00763e994948037007400d817a803f100c00f8a350082296403a80790afa517c51183bd027e4d94529413fa8be01d400e813b1446297c2b0812f079e415a020d45f14460b3452f87c300ea007403c904d027e15e452983bd025e351c52a84f302e217747ff89410fd64bca010c4f3077a1f0c3fb879f190a201c833401fa8be007c0108a41145e2d4c8268a630f9e010453f87a91a02351c534404181d20cd453b8a690f5a17fa010c01f28be01d4021804700f2077482685791376078c512855f0042115c5188335144e05c42ee892b21663eb450f85110b7a42f2010d45f0e9601cc00d8077107628b41e7921f05724bb48f3401fa8be01d403c860b0afa008400f8041087e078c510832b277628aa195c5d109d6158c195443f89d6158ca2f8a330ba20f3c9768a3d065702c441e8456808301049b28a368083517c0f193651449007e010945f20f6007c51281e3146d007e63e80210ac6010451c85c928be28743e08075003a41ec09f807300ee01e41e792ed003e28f4a00812f123e415c811832b1131010663e856328be01d40398041008a01dc03c81e3144e0f3c976801f120205c44fb8ee7210e09644209093057228b2010ca4128be28bc03a8073003a008403b8079079e4dc491a92ed0fa6007c53d843f027e298c48084eb0aba280c11e8499149e109488f90630662)) (q (ReplayFast.packedGroup 6 0x37c06c8ed081a73bb40698f5c81ab036c07180d51dad3266842875320f9160e2c190d8861706440c590591dc20c2c82a4c938316063c7b94c73a19a1d4c8694c539d9e3cf4b458f40951331cc6298f20889b3cbc7a2844d1e752a167ab9007034a4342277c4ef031640aa540ca85150220d45444c89907620fc5a94a858e9e4ba441d8a8481eb032c07a4c859e463eac0c58f9499031b3c3a1808698fb3d3c0c58ffc98eb072c91b831498e7062c0c88fa098a70634794462390e6188a61ac7591e3519365a984fb186911f63a7864d08fa19e2136c3eb061e2204136802d2d5d2fee3c8878702ba05ac2a94305889e0c12252c6eb0df6129210ac215044243125e9d0c70426435a52fc2eb05e243e2344d26324761c8c932447d8c1620e4326409184320242201c83916a50e1e3e3847c865747b47b58689006a449a18dcff920f2062c7a54301860206740c381991e590c06020818503063cda17dc2d50806060c0c48f4285ab0b54201832a85ab3d1c7f981a521050b16288848f15e9086e2d18a5e839f086c1688bfb039e0b1456981b916d50b161db81cf05f6086c3fb82d1058a1e1441a8ad5107220449198703153e2d745a9823d0c8e2f4c5948b470f5a0e1a0e7c3b705a22fec16a8ad905f6086c3fb8a8d047a2b545698a8d0e16073c3c68785269620449198ac30dd22b3c18088250c8e1aac568831b0e5e251c429846908d62b142fe8aca85ab314c5b98bfb05f60b54171878d0f0a0edc251934b102248cc54f8cdd0d02079c58186e916ba4f6403e822b104a2d9406185c7044631cc2dc8b29098e2d1a639cb6b16a6136478d919d04b64562629cbfb0f261e343cb879905f20bec0e7821b05aa1e140f18c530dd21c0c39387210e520c040f3822b102631cc9f783f698e71fdc2dc8b27163e2bd45918a9319c62c94235823d063613444a34c5385f61e144084bfb85f6314a10dc2d30f1a086c1698bfb15de319433a8aea98cb20d45764bfb85a62fec578882f15d92fee1e78bfa985f20d45784c2590822c9a609c7372a35302659c8c0190822cda5ffc841168d2fee3c68beb8e96209a5f3c4f3273e348a5edc3a924392f4e2dc962297a31f3c27985ad19751f6607e86510fb2546200ac17100291c96121864f0e4a1c021fcc3f92cf52f3e37d86f30999271e02b845f138d2eeea839562880706142014bab9e9241dc0c58ff4972f0754a598a9897071cc43e3896296f316e49da48c58b7223125a6c4eb0f9e509257fc7ad0f622ad2541c6490f9615742758a7f884a25c448f927c897312e43424a7d8bb625220e5c1cb041529ee0968f5f0306062c7a94a778eb24e3a222c445206129be8508faf05da4222536c9fd134129ae0cc901494d32b940b88b3e8fbf28cc3ef8d0f0bba3492533cedd1e120bb477b4a6580a601541a64a6382e215d231ec5b90c79297e2e7817129ea514a52ec0550452021a52cca9916590a4614884c894ab0b341c34a538f5a485c7e74a418f5a1ec45f447df8bc61f7a50bcfe3231e442c50b8a4094a3178c2f58b0c949f176c2ef8b0a949b13642698b1494972d4457d84d5161d25a6166823d12d1292666d8c9f198a239c6694a2f945e2bc2518c3c1146128be1e18a2e94872d2c57183bf159529061788a8a947f2a6c1cd8ab4947b097432d8a9a94770f04a6a4a39834e3fda51bca370eb21d5485d4a37a1221d4c84c49c993923d9c12c8ed4946b1d548ab4a3194623092519c5d70ba6173c6814a31877a318a517cad317fe20e45fd4a2d838a07b415a829a855f085c1574a298bae3292513d00303163d52511d0dd20b6060c8574a01877a2b623b9c3bb07e51b9e2d58a928bf343fc8b182ed1fa5172e16a81e68b7f0f2445744db8b72204a0bcc17914450dce0f383731ac905e61d4923302f110067ee82ed220905e60bc83c70dcd05e60bc93e9169610049f48b608803136c38881d50c8e1dcc3fa92c102f24fa420084ed144e3384514868306ba1f0c3f68a0112721a6c35585cb0b7e17e45b74a2b89da11ac2068a9923b6181c4a7861111fe1242514d3e916e5289e9f48a0b16e60754323882d128e2a645834773a7d2518c56c4607881a4dac54c45f98c0e2c6a26dd3e91545101e40988150f0a2f6a0bcc3a9241605e4200d3e9165905e60bc93e9075232020bcc3a926a616ec9f48b07081a1c3c2dc8b570cae288c3d885a107524b4c5b784d928422a8c8fe894f11fe246c26d84910ee62c6c2338b3d240617e40bc93cd0f1a0b7c1708401080d28962dc8d3294474fa49e88abe8e8f0ea4a9343d18e8e09241e8820928fa1274510d18301360a8a50fc22f046a0c4a4b0c83f17e51266164849890af1a6c0f7885681f703eca1a46dd81f2326236cc649084a2582051c6dd0db24a8a049c24928fa0f4404980a2943b0b441874a179e2609748854a1387662ae2508ca9f1576376c576404584921c6c02245398e6a14e2507c64705e20b94937866088030a4420094e70a9d282e1d4920c940b1fe439d871b0e01080610086c1253d280e161876294031e84aa387ee93fb1fd465a40c18182030c015943e93f700e401f85a908d61c2469d89fa88fb17a4097847d13f927fe3f884ed27624ce2197c92109d6536c19785308c2b1c642f992b3266e1b0c30a953b058527f62f4922e8c7b17b431e49fb89da) (q (ReplayFast.packedGroup 6 0x113622691df1e3e12248e94449889227ca0f3c275247e01f40f343c5878a293c58685e5165d0c2e526830a889b113478a84871e311136245848f2395110637486f10535073e18681cf06211066238866b0941104e115834287a700ec99f43718e0a1c2c54d412382460d421a1c5cb03d906461a181910312063c8004343a102404c0cd90ec863708b4a50430b992a3242182d5cb29e50036006937085bf52841fa42c5905220ac3c68bcc846332fc2368d2c831b2a14649931d206104760c481851f2502ee6619398801b0034b1980ba81f703ec67b400d801a02ec08e8d15037d04762b986350be202ec006809502fe05f4088811d1f0e0f249ed411d87920e9c1f940d3a8be082a006c00d01764d642b9400d8e9e15cc31a83c901a617dc97684410c6217c430580bb2cae395c16f800c81a74bb423292091a61003606983c9058a2a2418d814f060a06b4444888d261621cc185818d07a60fc411894a105c61adc08e800d18a506360a783a5074e0f9424f8bd3089a063435b82ed1ed10c6e3ac875519990c1616284ef19490b7e976937b26fa01f4a2f874b0492565a162ccb30ea6160a134c2df006d02ee1e780ba842b20ec59540bb817615cc2fb86350c6209a468a8d11293a08540204295a5da517c6714215ac7a05849fa96690faa118410a42698ae618c431a85f7017612ac23084131a2a15e40678161079e01020f0c0b713aa078210ad261104d078639582690e0105263d486d281f7345c7e082e91f6903860f0946a81b71cac14040d5908231b2060cc8918461d3c10a40bb817615cc31880c1079e379a060c5730c6217c406a84c5079e1d3c97686cf1a7603043a98d3681ab18d4a0d40bb81f6059c05d85730bee18d4471812500564b7453d40c188ee437c80b8199193102ee07d81670ae6182c31a863106e2238c0b3857908c2035405d80c081ab0c1451b80d501b64c2c44481ad02920f6407040db81b6023465a96630c020d0c68787552399036e06d8755186903ee34680fa842b210432640fb8e9e0a542b98d111a2a17dc31a8215276a50f416292dd26920a34145802d00561d2c4a892ed24a6079c52583e501f50b163a785730c6a0a546888d49042a4ed4a1e94e70cfe34ec18d8c7d058a31cc7728cad030a3b5a10ac5730c6a17dc2f882950e9e3524262867f25ba0a34145802f00564bb420c913524a61b3c1f2821508ee1d4c353467f8ae618d469d867e94f70f6c02042958ae617c431a8c81276a1d3c688943d0ae618d469d830502922eac53d829527b1320668a8d110e9e131465a84651902058465c4a7b946e292c0c18a7b0eb240ca0a4c149060934c697693a907e905260a4875508ed34a66448b7110822d52687c759068532d66988d2898fb3d6c65a818503063ce2639c511090e2bd25d5cbab1a6a31cc6878c7c9a9309c49314d3ba8be4fd2698c7591a6132e665c8d378d4e439253dca7b146d34d63ac8baa9a631d4c8af4d29a2aa1d548f04d0f830a060c3ac8f3c98e71d646394bab9756343c0c281831e61343e7ab8197200d32e63ac902f219e4252639d00f1eba065c83e4a7b830641b233fcd0f14f619fc7af487dab2a21f43aa8e5e860b439c6394191a182060c83940fb88ee064407d42159972085418246a7a16e060c83444778d4e42c40c1905c882712ac01784770825072e91b81cb0625349667a80ce896f12dc7b84d1b8dd61bec25045cb8622172c18649d58f2e1e544ea4d1799ee0bc417590f29a2302146884d1580fe01ec2bc46cf88ca1b3c688c0810af1343e53d90009987330c0c78183212d0c167d88eef21aa439484090e121c6054402783048af702142bd4bcf96e22bb41ce8aba8d4f061c0c69004850756a45e742738dd61bf414140fb9f661a9c86180fb21ad099613282730e01342e37586fd0501340e37793fc991b01f49bd46f98dd21be2526c6ab0d4a3232525c74f1a05064686f8191202d135e3a78a4b149a135c5794d03abb25672220c45d08811ad635a874b07ae577a680c23d1f1133ee32386491a99071e0e381ea99ef43d489082ed1f8533d6016809d2b2d338e3a593a299bf40d48b1833122253366ae481871b7903ee07d9084998f33646638fd705da440a66cccc705d60ba47dd42a98552441a669d1fb260e352a663d0fd1f960bc48b34cb9807600fc01c8eda8eaf560ca5a8cb886730ce40e540d581aa334a0a4c149030e060c8154149a11e06347fa40e1998e05240aa90270eae410206ac0e101a9334e06a80e501ba3bb251ec00304ce35e472a8e69147a38a2659cf631966405a666d06d031a46f2659c1a321bd06461908331218901060c880408d4f1d3c3638cb30d4e435a663c14902aa40ea4eac11513a932d67a6818b1ff50c060c98f2a81c700fc0718cb4808301041808f4703463fca661cff5031240c265ec183031a063c8574cb98caa1e6a65ac44f263532ce10c822121853216642901905e240d2642c2eb05da406a5e9cf79031a3cca359c4f31975091e378824704860a8218dc31b19091ab67ff818d2155085610a8bd28d4f1acc35686a71a9132b677687531de10c6e18d818503063c8218dcf97032e3c920c8c301063606440c68f2a994b3dc43a98f7481b73c0c3a98efc81ab035406d80e31df9035677580df2199034e06a8ca501a5160e2c18f5c994b) (ReplayFast.packedGroup 6 0x335eb058cea999f000c204950c9947335c6518cef11ce333a6cbcd9707710a0eb3c82829b4738e440e8e2e815f02bc2f58da8829b387c0a68dce9b3f01340258dd29b3b39241078e329b2f0f641cb4c2b96a607746154025804a365a6cdc36b14393666038806f1f21365e03681249757561c5d54d938e7a35d26c8c07f0d99363e15c847c9adf0ad46b74d8ba97e1d926c3c0fd0f1a0b44a8440c181822b4a626c6f325060af4ada8c4c9b0b1d8c181871d225108de0da8237037d360e170946c8b631d542d84d819afe1fac8b64d7f8fd21f9c8b44d7d810602141ba4d7ba97a203a6bcc14f2b8535de3f387eb22e535d63b294d90ec535c6b3080b49adf034c1514a0981e6475a266ca0908e247bc2664d6d8af652826b5c3bd178107a691981e88da308d4368808306e935963a08a0299bf4e2c8944403906a100a349c69319be410c1929114860f2dac18392e90375358e884913f04b23c426afc6f12659073639f81cd0ec51a4e66f8321063e4082094c12b025201ec3494d59a5fa4f5497d4d579f3a3ef41988fc694b71ffca8049eb8aa2015c4f54a578efa1e0c2a9485b96a6077452b8a5b10b514fe29f933499ff12d42578f6e99e733cc5ca4a5f94be3edc1748fc699e707248144caf845e07920ddc1bb19e52f2e5e58b5290b7115442d4bf983aa1c44131445b8f96116a5fbc83502f121d627985c910e92fd65fb8833106e2fd25fbcbf9107a2fda4b0c96117f1329e65785df0bb6329a657ccaf0bca33fa6aad4a71aa734543204b85970a2fd2669c7cf013d12e621284b8894f1c742534c058e62334a3b4ccb103c63012371c7690dc5334e3e385db0ce124b616883128eef334c6b1429187fe0a423bac92d0ad518ae417862a8dc71dd43b787770dc6162a654c82f1951249627582c70f6224926a8c4f30f82176421292c517ce24ec4ac87e71135353e4cf899d2a2e26fa6a6c6ab10bd26d616489b48dc71fdc3714d4b8fce1fa48b74c31857230c444d81ef0d3611044ab4d3f80c2166244cc1ef1131314e62987629a7707fca7e4401880245aa69bc4752c4d345e77984892201343e8b8905b064a446263ad1a70fd245aa5e6d1bb0eb24502535c397077101960158064944729ac511460596fe41e40d38ff28b2b089c63a83748117022c30244a58006102425243438b2a167217cc34305f207b2464c79729a20c52173ced905ce3bca459c8b31f0241640cb90ac91672f347a981991e811ab6356907f21b6066480848699a2e21a482b81971efd21a60cc819d1e7d1c966878cf903323d0a1b1d1572172466c78c8fed119245ea155c72504864c5212dc0dd06c6096c43488b3055534d606e821d10c51b0e36286c3010d34c68a991991e2e42d47f588c922f12d565aa90be9a2f3d4485581a31ffd343e0ce8cf890c7096c431836296ab456c78e8fef234245fc464c8c928de0d8a535cb5514d533e67c190af032e416a33fd0c120e6066433f4c63a38241c40cc90be97c7463412d8f1097470b441884b5596aa32f480181951ff12dfe0cd81a120152d560c3818320b51ab6a0586ac83173e0c82d818b21b928c61e192ae85270a4c7ed497d946225f463141f783ee2d4a073c0e716a92dde5bb8ba307422dfa5bbcbe3177e0e7c5bb4ba397460e6c6304293852614242858fd499ef2bb45788ce3906a2baa668ca9f153a20d45514ccd94a62dd2535ca6b2105330e41a8b02997f2bbc55e839b154132e65758b6d073e2a7265ac3c307822b02659d45115d532b65518835153d32665d88c988d3b2dd434e8aa2994b2ae45b6839d15d53266a098ad297630f0c569462d81fa546223ec47d17610bbe12483c705dd189e1cf86008c370e7c1d08aa686b72bbc1ad8b708acb191c3fb82c924de47f224cc7f7093115762b28cd10ac2157467c460f8c1e18b4309861b21d1183e30786268c5b479431690ec926f11b449b83808c4f187c31390ea992b3f8c8b882ed2215324e5b5883716dd32067b081a32029308e6118b72899b1cfc266935e98ef2dac575841515a531ce59485a3168d0d6e1ad8b7498a71cec2294c2398462cb261acc35107a20dc5ba4c3596e220cc5b9445388a64d6a611caf103c62b62247c003091e121c6c24bef8de61bac50d875c97a741cca5690c0979b06740d1900097571d04b1a875e8ec311943b0445388ca1d92223c00308a6111c75b417d804a008c028805302fa0382266c2870999145e276851696af014c0288023004a05ec0204a898dde1bdc3b14a858e6a1f143384a7b82e22d12529cb2d15462afc583801b16c1274e01689d2949f4b9c54d4a4d97de389251ad349050d1a5e34b80be823b04747064a278206038250fcb5303ba31da180cb1b162e2b740dc8ac485f711e49db42d585f60b54513818f0601281668385c08c9b19344b4c84112a320e45b9493389f248422eac5d5161e178459f45d58b9e1754586488991122d5c2f18b3e9113173c2eb8b4a85f705bc17d4015877e0052048c151012121ce2d48a5290570ef44b446d3991234fa182c0ef06090a0e14184ce8d9f1944502441f8f16107a353c72112651a363f993608a8f00c42a3467fa0b242b40cd91c48cf30e241fa466b907e31c22a6c0870a9a287a326c67919c1180654f8a8f03722a322c1c4ed04f1133e37d86f3099d13be8b08a3523c5)))) (q (q (ReplayFast.packedGroup 6 0xf941ed8c9b19b21d5a004c0092bfa02ba004c009015e1af40048633009a02bc02e87950f12154c379882502b61bf43cb86510ca60e5405b80a529a20f8c1f58351061e040c5e788712b7e19bc50a41038de61e24412812902b502963798789104a056c32786eb0ca21d8c29686c72be20f8451e887d014a368c9748257176502de02e82b11a1502be02686f300121e24319882502b601740ed80af119253441f183eb026a58440eb40af8de61e24412815b0dd61d8c29683e10229013600487970c9e02bc0268103244e183413680b682071bf40578797009a16041ca8795001205743c486330006102437586510caa194c08196af102e00ac267813d0a9e10f4317808505420bfa0a6c64f1b5a0aea094ce8b103a39f2081c6fd0f2e16041ca86f30f1220940ad810322220f8c08ac1351375040e37986fd0c9e1bac32887630a5a09f436395d510fa03661b58306809b02bc00486fd0f2e0134b1f85b7041a0f841f1852c809b002431980af009a183415880b78dfa1bacaf9852c815f002402ec3e707d214b2026c7950f12154c379882502b61e5c3288653022a040c2678443142a02bc6548caa8013017405b804d01b248840049227025253446cd40098c82017402680b701b2488468582732be20024083935681b3190425286fd0f2e193c32880f70b8616442f6839501b253445de82fe81b31e5c450831106d6556202ec0b7094a190413f805c814b129400184090c9e1944a3d8dad1d1a0c2c647405d829a017405b804d19d6182c00184090dfa1e5c32786510caa0e540c180d9014a07645438a0d1b3e084c363874f05fa337410784292b9a0864a6242fd8ca2193c10986c70de64442109c6f30dd61d74acf8a4c83b31bf43cb8395030602943c486f30dd657c413983df104e056c17e875d19720596974883516e1029637986fd0c9e1bac328876305021b1c05240d98dfa01343cb83950c9e1bac32880f72c9a0ac436394d105fd02de02680b70c9e195406c9227244204a44408d9a8253489c1b5852c81b302dcac6804d19d6182c3c486f30f2e1e3c32786eb0ca219543c0805d029a03644408165150e0c3c5068d9f04261d74adf812b0252020c12881d90a3e1014acf8bc48427286c041812a82cb013405b958d01b21bcc37581650eba193c32a8881000610243c486f30ca20f7c413815b25d20aec3bb847712b9059602680b72b1a036407881650c9e1bcc32886c722221b2a06cc6fd0dd614b4af8827d102e038205bc04d0c1602dc37e87970b020e5466b8ceb0c9e194432a80f711020c5417f8a1b0d8e08cc22f874f04260364b08875719362af455d8011090620bc10780d302b5036650d80830466106c06c42ff8f2e0c5437986eb05fd0366078864f0caa220437986eb0ca21b1c4e6874f189a084c40b95670906083c0088e1d01b23652107cdb3041e06b444688f509ce367207bc0030de6193c37586510ec61b1cacf887d1d8e372c2868b26816f013405b882301ee1e5c32786550c8216441a78881036a0c5429489412c2256fc55d4941836a1e5c1ef8b9502fd14a63cb83150c9e194462686c6869f1bcc37587630a5a0d3caea82e32b3e194432786f30dd61d8c3638ec71c4a3b042948dca869f025437e8797062a25e41b0942f02fd02de02686fd0f2e0e544ea86f30f2e193c3758655016e220418a82fd05ff1d744a0959f194a2f3c5cd883b15790bf6328864f29561b1a05bc6f30c9e1bac328876305461b1c4a080b7014b21f465c404d8c82013425280a504ff16442e140a5809a0bf413f83e5094a190400480a517de01fc04185c3024a17bc01580cf01c1029632082fd094a0bfc2e140098df61bf40049221069e029217fc6510c9e1b1c25285f102b657f452687b7057509fe37e87970dd614b4af882ff248e09fc6cb42fd894a190430580030de61bac2e185f10b22056c17e875d1b52567c7638dcb1c1a20d4af042fd894a0a8c379864f0ca21b1c88882fc85471bcc32786eb0ca21d8c3638c78809b1bcc37e804d28ea57f42968495150e28341ed82a28a5b1bcc32786eb0ca21d8c363887d2795013632086f30c9e1bac3288db1009a3e1c3b186c710fa14b49ab404d8dfa1e5c026826b04e20f941898cce85fb09ac3cb83e506263682026c48319ae33ac305800308121bcc32786eb0ca21d8c363887d16d656fc17e8a270836004c44a804d14e6502472748958ca2193c37986eb0ec61b1c43e88951b67000c01f806911f2139c98d8e1c944f1e543cb8115144d36c632086f30dfa193c37586511a9259e42e187630b221b1c43e8b6b2b7e038420d829c9b5f18dc05a4d739ae6000a6d6c0031c5a196c7464c9b8006193c55a8aad081a2aa263cc87d1b512f6663c8bd9193536a6001864f164e2d6c2068b009b4b053c0aa8db89b431bf43cb8ccf87720f6c1cb42139b420a2c63542118426084472847578f2e0c4c667959085fb000c20487890f2a1e3c3278781045a0bf43ab46219d9618847634d738a1214446e245498a920502637c00308121bac32a822d054122560088e1d01ca384a0ecc003007e4cac42a800f112a38d472581d91d8d10a6001803f10aa4c6c9858e1d1be610a46b941839c2e37ec0c18dd8841f383c1078e1092833a1c74689411b750536637814c9b43013c0248da099d7000c22784511d71) (q (ReplayFast.packedGroup 6 0x2a04a92934301c101364638d9900ae014c327865114c229d453c822317890026031805d009a00243758781102202fa031c0f707ca0174041804d00121e2437988252b7e056c5a9883905722daa02ec08301ee017402680090dd61e049e0845f00c6204404a8a092bd102563c487950a9e1bcc412815b16a6238c50a882f1a19018e37d80f7009a1bcc9e0845f09921e2404187950a9e20940ad800907d20f94af48b531452018a041c05d009a00243c487950ae6580c22e95fd0ab1017604186eb0f02204402e83e90129020e04a805d009a00243c486f30f2e0fac50c8313104a0fa4b088bf501710176375878100ba2044052405d812a013400480030f121bcc32786eb0caa02949d9882502b601743af945b07ba07ac6d180830cb60b0204ac6eb0f0202544088009009a1bcc3c48825081e056a04ac0f70012013406c810307b60ae43798789104a02540ad4103800610243c486f30df61e5432894df278257a4252845f16a6077466d8a1f0a9e1324a088cc5084a327a05fc6f30dd602fa06cc009009a03dc06c81030de61bac3ae959f1d9a3894760861906bd02fe3ae80be82071e2437986eb0f02537caf48825102207da06cc0f7009a00243c486f30f2a1e5c37587811f0e09c440b910f099e040c3ae8009009a03dc13887970f021e543c48f87221e205c26780d902071e243ca86510d36537c31795e90a9e2d4c0ee8a4881ef013400486f30c9e1bac32887630d8e21f432a80bf2766193c375945b03d619443798789104a2d8c5b586c702b60b0441b822328d238ea05fc6f30f12209423e40b98f2e28641889611179501363758781017e204402681032932002405c83eb017e03dc50496108207013405c800907d602fc3cb86eb061e534430e82bd28b611f207bcab301e32af441e8aba81c71f9c59440b9817e1bac3c08811001202e437986eb0eba34a4acf8b512b5e389205fc04d07d201341f2826b001202e400186f30dd61d74acf8e251d8238ec73d95af02aa086405f40d9800612547c3826b2b3e0f946e58e251d82383471d8dab1cf6241402482190c4502e6026800927824ae402694df001256ac1af404d814a013400486eb0f02017405c8810817f275c07140b98f121bcc375875f2b3e02e4712816307ba3a7c1f3945b1cf6521491395bf1be2048c1908ad481731bac379875f2b3e21f4ad78b50814b0024a1d80be809b1bac3c080a50172013440887890de61bac1ee882702b603649d9864f0dd6194432a86c72b3e0f9ca2d81eb2b422ae4027c8351575013605c8009014a1bcc375804d0ec21d7ca028f90809b4eccad4864f0dd6194432a86c72b3e111c6e58e691c4a3adc0a7804f28b607ac71d82172b5e013206cc761050902fe32786510d8e02fa05cc0b9001202fe37986eb1a521d7c9f240b9814a11947c880092809029600486f30dd601743af800306be567c7638dcb0a1a309459440639d8a1fac73c4013906a2ca2004c0130f121bcc004813f02b6193c37586510f02018ca6f875d014a204405780b7a5d21dda057c6f30dd61d7425280031d82363424489b6814b1bcca6f8789027e18c437986eb0eba056c1ed8095ab3e020e766881d1d3d018e00984a50545004e00480830026059cb199485024a00ac03182b12add018e37e8797072a1bac3c088110f121bcc09f86370c9e19443b186c710fa03641fb401380121bac3c0808310221e24379813f02b61e5c327865500262204a6f83150eba018cb0892e91709018e00487890de604fc375801329be1d7407886310df613742b7928900c61e243ca87970f02443cacf83c51d99004e04180090c6e1e24379813f0dd61d8c1fb86510c9e1b1c43e87811022056c37e8797002631bc18a814d194a0e54a1782368027002404186370f121bcc09f86eb0ec60fdc0b686510c9e1b1c43e86310dfa195413e95d5045a0dacab880950b02208c6cf80a50ca2193c37986eb0ec61b1c009825110fa000c20495f70f1204fc0ad86310c6e00fc37d85b7017259a4064856f251237246538e231af2399a052c5810f121bcc3ca86532cf2529c6aa84cf00fe1a5a04ac6fd0f2e0e5463b4083801218c43c487950ca2194c04181672bfa52141d888170d96133c03f80bf1a29020e37e8797010609ac6a48f8704e20f6c1f283130b7a29aa041c0090f121bcc09f815b0c6218dc3cb864f0dd619543b1805d10fa020c1fa80a5015e337c04a838903ce0c4c1dc40af801218c43c486f3027e056c375876300ba21f404186370c1602bc2de8da8815f1e5c3c087950f12443c43e80a5102e000c20495f70c9e170c24180af0d0226c400995ed1b4a2252057c0030812193c32892e905761ddc08e895c814b193c32893b304ea0ec497487772b422fc2041c6f30dfa0f6462f83a701060f6437986fd053e59e42db817e81071e5c3c08795001218c43c4910f074e4ecc0b6805d10fa000c20495f70de61bac3b1813f02b618dc30586fb0f1e0c1c2e1836f0906078405c80c9010e106c2648c6b0ade004c6e48895194e053c711405d8de6193c375865118510136001803f00224c6a004c6eb0f020024026805d1021013600486eb009a1914041945b2b75020eafe852d0dd61e0440883b30256020c9e08212809b00242dc85bd009a1bac3c08811075205fa026c6eb0f02204407b826b0766) (ReplayFast.packedGroup 6 0x2d9a138c2750c8217d42fb85c700ae168413882a30f520a0ca2f83cf246a4bb43dd829f15c22534564429fa67224e4490846d09da1ea414f89a90a6204bc56a4283a8be0a0a151cb09163a2ca456f84f30f821e7c6a88cbb164a0ca4563429f884a2ba42ff8ad085072b7458585ff158907de0fb8b2c84ff2a8ca0b8abe84eb015c358815484e7505c54f42718b6e055e32085f70792517c603815684230024943889a82af0f24a3c821127a2055a09cc13913d509b66a7922e84d7517c56b425790762ce211bc83b162d085e56181b91605084e3de87c915a908461e492ed0e960924107cd6f251d00d6017803508fe2602106d64d0eca1c64a9141bb83762daa0abd37d23224dea0a7c3a5112d015e02b86410be2170a02bc5c302ae170c0a780570c8107de4178b2880af07dc2d085c70b22163c2f78057160a2cec58c8739165613ac3e38b710abe0e1c56b947d15de1dfc4cf89171242240422d840d124d015e417814d16062ca458b87a900ae2bb43bf899d109e0d940f0cd3d153d015e02b947d15a9015e59c886d133e2674490884f001250a45b2873b2222015c0f041f7967a19045838b750ffa16842e385910b1e2dcc3e08b2d0abe1fc427581f715e2308c5c98b61111609e416493470fb22afa0fbc1f728fa2b620fbc965123e213c9b49428836f06dc5a341f5905e2c0a0f3c7150e262a420f0ca9f07422aea0eec61b151e0e7454541db949e2e3a02bc001174e0e948cf84e105a653dc3ee8395110e015a0ecd61b190d075e6bb8d4b2385071e6bf8d812345015e02b8d5f07be0c3a0dbc5db167106b64ce846b0b1106263e584b8830b0b1ca0a418382fa2cf42ee8b4a82fb178c2f48b2e81db00040768a3482cb2bb41df8ad482b7302c20a8c4881c3288c0708605197a3fe20abc5ed0c81053e2e1814f02ab48c40b29328829f17c4320414d8f7a1f1c59c413f832a181209ac36b174504a62f585e91615048e5008af0823b1cc439c8b14822b117c97c404d889e0132081c16f0e4903de1a1898c81cf1ebc2b240e38c16157202cc05905f501762d1805c81c306245bf40d981ca29da06bc7cf08ad02fe3d286a6816f1ebc50740af8f9e0cba052c5a90d19028e67a93a28107071c51640638db6028a02fc7a913fd01763d68a2a80af0dcc0f54049888221fa008c5d917cd00262f38b4c80071eb430340018012000c00080d70021000e00480031d96000437986eb06d21d743278651036d000e0008057000500fe06e8862800701240048011000600fc765805d060a018a02ec0091d86000c6e3850d01c63b2a01fc00900020044a24803f23ae371a01fc009007e3624001805f00123b0c001850d15e900fe328864f007e1b1a000c0490001013624480df2d1a4c3427340498012000c2048d1a80030004008800900061e2437986fb0f2a193c3758651009218d40528597104a0da43ae866902b626dc2438ec1105e1dda024c00906d2002400080110f121bcc37d804d098a4b6ca9282772c7e056c6b9848f105e31ea000c009000610240008ecb00ba346c024405d802200243c486f30dd618d441283690eba01740ad40498006002402480639b12020c02fc4891d7501260088305007e018a000c009000610240528d1b0ca2193c363874f0c16004400480031d86114401f8d891d76122406f84e7121a242c474930b00025a346e3808d0d7a382201fc00300123b0c00886fd0f2e0c14b1f8dc725b63824286803f07320e5458f817115bd00fe00496791b4e01247618011060a371c0a9800329060944228874f007e3a246a482751cc6017c1578e368023002400184091a36004202bd4052899004602b80b70022193c3288c2b010616bc0578b28802302dc0088057280a51347128ec10006121c3128a1e816f00240088003081202dc68d80570ca2193c0049405289a3b2c6158ebb000602fc425840d09a6122458882831b1102fe001864f01732c0c2068b5c816f0044594805700125014a268ecb015f193c3288cc88107212c58140118012015c328864f0022568c61540118022002402b8e250c420d7a008c0090006102468d800900ae568c008808301cd004602b80092b46287c67586510c9e1b1c3a786531c423b0c75d801102ae02bc337845f2596147c9e096591c9a084442d40af8012000c02b8b5303ba388476181571d6612246c487890f2a02bc66285670aaa24a42c0876d1c120cfc0c284ad293a369a057c05716a607740048e211d86055c75980110ca2336c21284e511f2223c0d6405780120da402b408380120da202bc0090c7e02e437986eb00ae1d7405b80090006102468d80af01063b042438bd9136e056c2fa800c815f015c05c80b70012000c2048d1b0df617c496d925f02b6345402694a7015e123c42540b9814a015a05bc057014a1e2437986eb0eba017491a815a814b1bcc32786eb0ca2537c6144095890e139a041c64f0ca21ddcacc87b70b6616ac63f40638ca2193c363800900063b0c7658ced1b8d0176328864f0d8e002405b8eca80af0024321404da60a2dc2004c00900d601b402681f500ad0136004806d00e201342be80578012231c6cc805700a6193c32889cf13d227744ef869f17890136004804d0b7205f2026c009009a1e543c4928d00da01c49ae404d801201c43188bef009a014402987890de6))) (q (ReplayFast.packedGroup 6 0xc649f49235079e4dc49b2877d0a5214fc26b841f246a1df4b28854726fe487c5808b0315e6153635288e68a8f5944593852d1651135eb288547163e0cd49b385fd16022c0c57d84d7001a158434a4547965e4d9c57b453fa6ca4dc4252823d0fee594429f85470a9a3024b2884a50a522c9cb2887f726e24d942a3854d0b8e1b642aa85fd17fd15564208b168a9b171c5a88b31167e1b642fe8b0e8a8f4dc42e393652ca20cd490f8b2f168a1b64586453f8e2e0f3c11e86492ca214fc2a389fd11aa20aa2a3c7370e5e2c547ec8b508a7f11ac9b286490fee594429f8b6b16721cbc942453fa6e2171c9b296511802169427989868a534dc42e392350efa4d941e787cd06321fdcb2893e903c6107c5b5853f16061b6458b8fd90bfa0d7c67e8b470a522aea29fc1e326ce54549bf8b47157614a41af44a5aca24fa45768aeb094a14b6420835e894b4fa42968adf05120cd49bf8ae315b616a490f904d094a107a296d3e9051259445758aed07ae14f4374880f10820d7c31881578c66055a294c7b125c5144e5b28ad103c62c9210dc2c90736086a286cc6d106e31c20a6c14d167a1f045b9437582e22f5a0eec1dd197d0b7e2b78571058503d607a92ff0572593410487650cba0a7a07ac29f03b615c42b782c3151218c440082df09f2167cb1982c3151213e42cf92910ffa357c3b387412c9a34f41ba8d850e32106c4e987b901ea14343eb82b31aea323414e450d8ab2044c21e866313de026c14e40f58586197c9f680f5077203342a644f7a9aa2bc2270c1612afe15e49bc846509e1076e0ed84e107ae13d6318829e84130ae4b2683cb04121102273c74d26e91386270829f03b60ae497f836d0ec9076e14f81db0c624dc4270c80102a90dd612493d1078e0adc070840f06c30dd41b08227082113763b2836d07ed076e0ed82df90021ac42e141db853e34440ed82b927a20f1c16f41db8b6e0a7c2d081db0c624dc461141db905e0ae4b268d3d0eca1c6434d836d07ee0e6458181db09ba30346258ce70f4e2f5226ed2e716b904fe418950a81c3288c09f80e080232d2c58d8b69167a109400844d3a442556418844cf881a039a02cc4fd040a0162266ccd518ae2dac0f18c16840f1d149e995550872081c27e847889831f0c63344b982e21ea4164839d101214744c586e52ad51296576842988522ba210bc21715b51256602883502c9123e56f8ac703722ca205fca7d0abe02fc49c44778e121c5c54e445180262c9a0adc15b16d50a7e00485b908a2123c0ab829f15c62c7c5a381e328562b2a14fc48f001211442de8477001211442478157192e168414f849529de24e449f92eb0cea50ac2524495963a19d4a1584f3155a2b1c59487a50f8632ea14fcadf15c250ac2ee8ac115da25249ce896482af16e40ab8ae3053e2c7a0abc5bd02ae11de56d8af51606078ca2f8ac282af168424a815729de24e449f92eb08ee517c252c4ed0fea12943d181e3154a0b2490993bb15a1129645e84a488ef11dc5b581e3114e2b4a23bd45f29de24fc97583b7094a078c23b92bb159d129654f882b15a9055e57589b9137a2bb43d1847715ce4aec553945f15820b1c3e1921f15ba4d3426a815727762ba223bc6ab08ee131a24ac46b164e2b7c3848171092a2ab4164939327f62a4c1cd86e31a021cbc3998b252a5e2c2224acb29114e4aec5638b230f861e8465d84f326ca2c72247c00927d21146004965108a111de2e3864088b72a7c1538b5c808b0ea40224457875e40243948245194249d44e0807d04564e9a228c0090b7a16e42288457091e115c22d85e308ed11462de85b902f24d8c247817908ee05e42288b6b164e2d6c249c5e3245511460bc85e308a1123e5818489906a2c0222dc45b08ef2d1c22ec8351689116e22d8b6b164e2bac1e081710f7a1e8c9ff922b05922d6c509923288b720d4398846b15da2ca41e094ef0ce224ec3b787c5042623cc5b28b99153d115e5838b7316962dbc5968af102e253bc92c893f16c24bac91992bb07320ed455f8d13154511460bc84511292004a228c1790e6224ec42889a3106a2ca45ae922f0ea22b5411c954e888f20d456944299aa22b7219ec33d15dd107e59c8ac9163a078c57042c587920b1220dd3af0069093e12792d0882b20c455c440f8cf20fda202d0bf0fd64282000c00109990fd60008d8687bf000452d43db800214fa1ecc00127210be600082f884cb000413243cd800218b21dfc0012d050dce000929686d30004344436580022eea19dc00106750d3e00084c086870004343433f8002107a147c001051d0cbe0008cc0850f000414342dd80020b72194c00118390c2e0009486860b00042a342ff8002540a17ec0010a250bee00084e08583000493241138002044a15ec0012ccd0aee0009506855f0004a8242a3800251da141c001299d094e0008700837b00043cd41578d4a1cbc324870908d61fd449d893911fa25644a189fd12e6124ca4f875b011e094c0de84f709ea217202bc24512a5002602b85b700122d2458f828302ae2b8c14fc29f28be2b2a14fc1e3168d0a0e2db8275969609c64178b468013015c2db827504e22cac2d086410b8e17dc2fa8b191676528c49c8921001205fc5b8855f1916080c56b812d079a1ab2004c6410bea2cec2fb8b190792517c9768ad70012) (q (ReplayFast.packedGroup 6 0xb2434f894b081a475428280e68b470c9c5b7854b0b7202fc5a245679076159c5b38157106a2da22b3c54b1076159c32487bf0b5e39640f187f70f4620d42d181570b7a54545a593b50f6a2afc2768b6115460b249378d4c8b5f1cbc324854b1076159c0f1855b106a161c2d1870902ae16bc5a58a250bda13e42dc926d0b2e2afc4ba87b502de119c16483991a022a8a2d7c1570e121cbc3df86490fee1e8c27685a908d653945b092bb0f662afc9fd82c912f62a8a2d1cad7064e2dd22c3cb050b03055c583456795de055c617454b9652152c5968c97164e055c10a454b96522e2459485710ade20d459387410e36107a102c4390409135e1cb839107d2357a155c2b92c9a1d9442b844082230f1c9e882b10b0e0abc155402380460442258c0230acd11e601184d681eb008c07a44498046359216fc02305bd106e011841a883f008c501424f8046093a01ac0230069107601186c281ef008c07b43678046185216ec02306cd0b0e01186b8856f008c16e427b804627da134c0230ecd047e011811e84a7008c4fa41cf8046592a0bbc02304f503ee01191f28117008c4f3408780460ada038c02313c101be01182c280db008c0bb406b8046276a02ac023130100de011803680a7008c043400184ca0002028c1a3200501060c78f5880531cf412940278e1e1602012c4b122a1008e020826913da055c01183a907961122011c02304d227b420f89e902ae27cc014805100a601c4919920d1396277420e89c3081a20d463e89e317be4d0a011c26913da107c020806d00d60154011802900a201bc03883dd07c60f84919920d139600944ee841d017a270c20681cf03d226bc01389ad01f627240ea8ef52202022c878441f84d227b40ab89f313b220dc4f44041883e01045ab441f808209a44f681570892299402a805107d60a62020c05100a6107c020847913c64d0c13489ed02f20e1c4f485b90a95107e13489ed00da01ac0d98bdb013e18cc31b841e88f309a44f68179106a27a2134c26913e620bc4f4426984d2278ca15873d0e86014403782b9079e4e8a134c83b13d10446088826902f508162d18205140e05842879464840b13f495487d70e8a5294264820508f1168ea328465255208a43eb8745294a15c404380cb0995081e20f820689633dcc25891568b371aec9ec458f8b4e21d22c6cc6917e20e6c5d945898be2166c2cc86f70f1654922c0c4ed08d64f0a00fc17109e60b341de848f100a007a143c47b27da0a1c99b44f58c6613d21a7c7fb0e960f3c3bd8243056222141a786b504f915f60d0819b208515ce84d819b2069159e2b8856f0ecd159685783dd2105150e07591d684db1ec427687c9058e09b215dd3df29021f4c15d447388e6150c9fa455d8dc25592085c10b27bd04ee0ae922102760b5c188455994a22d2c2f08b1a8aab0bac34886dc8557099c37c8d030555151e3008aa28a7f08d44e643f9889e0fe2294d17f05d63fba26bc1b1035e021a269c5b3285111c64a48939122e476c17888f68583345c88142658e3a11c439f935f05820994ab744a58012190a24ac12f0981123e3e786b288e70aec93f446399124fca22dc3af241a115a223c29f0c75107e0299340875b16a4235875104724b621c3c3a92c3d09b6031826c866b49ec4d5432f82860434269421b847a086a0dbd37f0b7a33943d9847324c21d9439d86a908c600bc366807d2475035e38d87f926fe48342de8ce50f660cbc23940bf8782178c542409fa8c6055c0a680bf075205e450593630fe606e406b8ac716522c745568af5164606dc58f84f30bb620d404f8b271272587c2d092f6836f2ca40bc83a90b72587c41a8b2681af4d8c50581790752035c56a8ac915862b3c9de8acb0b72587c22340d7a6c62bfc0bc87f31416055c0a680d716722aec5818b5d09d60b1c3238cd3112224e44a38a7d08b62d1c2dc87b481af4d8c57f81790fe6282c1d48157029a035c5578af716660b1c0db85b92c3e20d459b41b78c8e055c0a68b2f0b5213b44df88911272251c97b88a311ca0f1495a8b3681af035c0db41b9944a0eb20dbc55f09d64d8c505817907522ad44d98aa9277a2ac495389670b7221ecb0f811d070d035e2af87a302f21fcc9b18a0b058e4b042d085b9036e2bf457c86470bb6035a0dbc55f09d61e8c3f9888b1682176c4bb8a7c817f06dc0ab814d1846107c1448aed15822b7c9bf8adb017e2b9c9de8ae30b72554c41a8c76817f0a249bf8adb15da48cc95d93b507322a9c2dc82c706ba02fc57141b782ae0ddc0db965118ed06de1bb841f02ae308c2478731036e16e451287b5037106de398837702ae053441a8b47036e059424a8821042e2674a8a920d11a20ed450841b986ee18041e08d39133a23445088ddb03722a920abd3bb26ca135c252815716261d2429e851282af4dc426b965116c600345b2833516862cd44208b4f0a522d642ec846d09e61f0425293e902ae05c4699858d156e126449c452989ae12949da829f0a2618cc1eb433596c60cd44208b4e89af594426b946126ca151c26b852928be2b14420921f159914a6294870b0e5e151c252823d09ae19243fb945f15922f1c4aa91f908da14fa2a3c4d728be2b52294c4d7117a14a229fcacb066a14b2294d45f1519135e25284d7246a1df49fd8a9f03c62a4a26bc4a5047a) (ReplayFast.packedGroup 6 0x11ac20685a90e1e233c26388e504f203444a3894f08aa184449a891b1f9e23dc0a9808d02320d5c5388019125e17740a54357957e23944a7891b11ee04644678947126a3f3c046840d0b5213b4263827908d61ebc068861108aa156c2e3870f0c8e1fd42bf89f10032269c9cb8801108908ee49a934c8033037c01c88f510ce139405584b3095e214c1fd823b0031054e27685a9081a23dc0a9851484db13b411e82c910d60e1446a88d7264a21448fe85110b15004e0bc8075002605e41d48357252a48349b1838703722aec1b88d27192216a41369441184d0dc61c383a906ae4a54906845700ea2d1c323936306e205e439883bf0b5210342f1894923b624ec42888fd13fa268c11c8989245e553c5bd43bf875248340bc83c727a251045ed8abb18061684136438797ee01d21abc179107201d603a8a0b06be05e4022946680eb05e49b1804516d601d4593426d8bc609b21a7c3c7049234ea1a2c5a50b522c82062c157018a2bb41a2835726e217c42fe834e868b0e1c1ab8801018a589462283cf26e24bb42f88ae916a60d142314387900220f40628d4715c903161ab945f070e0efc1e68c5b187e11a42f3883b18ae0ae41e792ed018a2ba21a7c34f18c10f365778357077e0e1c2d692350fa210a21dfc38706ae147ca2f8bfd18da316462287cf0b5a13cc2ec8d23127224840978531277622c21c3caed070e487c5724387907a2bba1abd36515c1031639b842518622eac4ad80c509750d3e62383cf10824bb46348ae9068b30c448186c8864f1c6c5d692b304664ed421881ff2b790c0e8ff840305c90bee27586490f9629fa172d1ff19c221045b942d39986161a15fc751123223da142c5f30a9d009e4838613004d09a629491a0840f0b4407e88e3077e0d1418842058fb60f320f0c1db0c8503d603c873b083d01e639d850280df1c7c1a7405f8be607fc1034047808e02fc02f85bf02a9017e0f080bf008e1ffc2b8856f192e01bc02f8b1b0be60d9c39f935f15120c0c26487b9199a0b4c1ed405f8d6215c42b782690a96078464b80f5169613b405f85c3160e11a45ba94e316e61e8c2b8856f00de011c2ad869b040a09e45b08ba10d8a2da423c86490c7e171c29d853300f2145c02f82fb05ca2afa07ac1e1192e2c1c05f8b750ae215bc03780470a9612c42f684072c660a1415f86c508f203d431f42bf8d362dd45b086cd2cb24b9c117814f11261a72142c4f9096215c42b7806f192e078405f80470fae1cec5d086c105f6014c15f8ccc840b1dc43df827916d22e845b041e1840a20bc19385710ade01bc10287bd0a961e8c023855b070e0d5c25885ed09f21a6c3f78359080e103c14281e0880f13e42f68a890b3d0d5e193854b017e156c5a484070bc624ac1ab4387864e02fc2a5897f253a0e1c5a485e31292101e3588b04870f26149928327017e152c2588e590d362c14472835797262d7a193c819017e0552102c0bf040a1ac440c8154840b02fc40c82051726055215bc5e3168d0816581854b017e2dc43d488190ab61ee45ae840d02aa08145a385e312bd08162b8856f00de02fc5b880470a9612c4185869b15aa4b9c4728399128e26644368b170cbe0a1490340bf808e152c2ad817914160ea49b18205070e101c40a816f0dde497c05f8b5d160621cc5a34205808e4d8c1d481b9141605e42a585710ade156c2d086370b72116c15b820500de1c6c134967318a50ade55d8a9f16ba2c0c5a381d509da000a102c5b90a9602fe41a807596b62d142498b00808f15c42b780bf040a011a039d63116b5011e15b80bf03fe54cc023854b18ee308c1808213106a059403a87b500e6180203ac5a10b7201d45a3407395da08f469993b520be2aec508807316b90ade05f9533008e0552102c08723da0f2c1ab924d0a6a10dc3c2879304960ada0ffc5f30409011e2b8856f00de02fc39d8ce5192e152c0ff805308920afc38d82091846085c300835b0f5216cc2828aed008e2b520ffc73b0d8207fca0c40bf8ae215bc1938c9700de02fc3a08d750ace308c282c741098614122b3c3cb0e8207f422087628a0b20bc1ad41e19512165a05fc3270ae215bc0378c9716ca2bb45b986490e6a1ac458180bf0bda07845d686750b7225d44628b1715764ed43da839902de11a41648b5d153e1c3c68041e18d622c0c5b89305017e12c434d8aed0a9615c42b781e1179e4b9c5ae8719089107862a587a9192e2dcc1478ad5008e078205fcc9716e61ac45818aed0a9602fc5a343278a960c9c5b58aed0a0a39645a384ed0ace4d940aa45678fee2d9432481570b7a54549bf8b73276a1ed455d879d0f8a2d745258a9f05923082282c32715da1fdc5b58b650e5e19242a58b030e1214142b385a10b524ed43da8b4716ba292c54f85ed09f2165c472823d08ce4f722b3c54b0ab6159c55d87b105922d940ab8b730f8a1cbc32485a3168e3f342dc8b17276a11a426a8b5d149603422d1c7f709da11ac44588a511e62d742c1d28b153d159e6998a25257616845a38b5d1496160a282cb6b16e220c49b28b72864f152c2b38aeb03c62b4c19381550ace2bac3fb8b630f7e19242a587a30a0a39642de9515168a4ed43da8ab909da2d6c54e82c9188114162b3854b15d6078c5698b630f7e15bc58085a31a664ed43da8ab908421b1c5ad8a9d1966))))) (q (q (q (ReplayFast.packedGroup 6 0xee0a3803b0096112ca8f413399f20346068819f03363cda068cf4b034a3fe2056c74f01a202b40aa411b8bd6179c59e40ad81a202b424185c501bf13d49b840ad815a2ca408d883f015a2d4c9b285b301be04cc0d78b3928be2b540a0812f20d104ce00681e0823702b40688b70815b034469480d1015a08549b885f510762d2459d8d0504d502b6068821501a234a405680d1107617c4a9f8b3b279e0f5c5b38ad70d4a0842068c1570023004405680df01a22dcc2018b2902360c745ae8b73081a04cc5a3831d16ba205425189750dde1ca42f68a9f029a2ce427580e702322bb2099c5a9066a4b5a08dcb730b4216e45a38b2924664b5c19a8b5c81a3004405680df106a034208cc01324be027a068c4690e661c249198b61165a1e8435580d10b42204cb1187b502f2046c14440bf82ae25a2008c15700221ecc07e80ad08d21ccc38480bf07520ed40998288817f00443d980fd015a11a439983a9076a0462008c0ad0e66037c38481530b42004405f85b909ea2d1c594815716e6177c96b8ebd127627f41d483b515da08f454f40bf80220d7c0ab8950802314b40a985b909ea004414f815701be0f9c2ac917b0fd64772008c0ad02a6168440685b902ae156c23487330e120ed41d980bf029a20d41d48af11846046c195801082a702b4234873302ae0ea41da83b3276a046461784690e661c24099c83502371fdc5518abf16c208f432393dd1a9904665768a9f15762dcc5ae87f7047a3f9c46a912c815b2c5c056823702ae2c6206fc4d5046e135458b84d5163220d40ab8b1a815b20d458d40ab96c2000c5a5406d84a613d403640a99f3a0ba47cc4069807234f4034808f907a0d7a034d42b0e7a2a7c5a98ad5047a1f3c034808f168e174c1de92e5025e2354469833712b224840f780a916ca1f4434c859b08462d74297861f138902a69b883cf186217f458b408fa8562b542e484f30b4e261a034c98b2446503a01cc069166200e459c4069811e2cdc0348b3b00ba2cf457080a900ba2cf40478b370e7a01a459d8ae1073e444454a40a9a8562b241de9371243e1ac42e385f1161634f457b8b2f08da079c3b5408f80d2095c59d406980ba055c59e405d80ba2cdcb288b3b105e2ce202ec835167100e641b883d167a055c59d4003802e1ac4001401ba90a33c425240178afe005c009801b15e1005e00d8af10006005c39586570071005e5ba8017157e2cb4034816f011e01745c5408f82de1c341d0851d08da2c6a034c01716362cb45ba870d26d2266a02ec5ab23d221444ca827e802f1ffc00182ff157e195c5968a4100ba023c24e9319176e35a400b8068811f13b432387f5011e2edc6b48c3703aa0e842d582c7267a052caaf869b002e519468e408f89da191c3fa86ab011e20b44a3883b10be2ee2047cb7d187201a62d5814a80bb13b432387f5176a359c5b585ab282e052c34f89911aba1fb424e8c32807b25845f24039878e0e9c1588cf307dd009e2d584b8803705c400d8abf15462dbc164839b047a0e1446a93251a9a2dca00dcb2d00062afc5b78705060615fc5ba89830971000e0018b2c802f088c6b0400380362bc458385a9081a11ac2768003157e1ebc1228017127624e44289325122e265454c851b05e2356c01c8b74802f2c1c00b8027129100e61d7872925b1009e34d86570afe15640c19465268d006e583801b122a23ec00b80270cb62afc0e98659007a0b2400182510f5e11ac59684ed0b5250dc47b81530a2a124406f82f108b227c442a930b2c0a02ac0478574804f006c4a38a59160d006e583893529de2cb2001c017157e1ebc32387f500362cb42768003148e29145c38c3d0e220754164839b047a00e4034934504c2098c10f805d004e02b408d886505ee21ac44f88bb116e05cc9929223112219846ed840b1092070c19980a880d30e6c16481d509da1ebc45588b909320bcc3f18c9c80bb08f41cd82c903aa1c4427687af10b2219402e806904c622ac45488b90932488c1798ddb0fc60c8c1e940a98cfa07e2034c0270159017611e839b0592075438887af10d627e40ba80ac80731abc64e402787360234237826c8007006c5968017157e009c305805d007227c40014039843e08844898af080070a9c4a7891b0f5e054c387846b0b52103447f849109da07540018459119a02a401c894723b601a447c823b09ca1aac2ee94dc80bb006c5c08017165a2edc34d869f03c62ebca638b7c804f1ebc013870f03aa01746704027868a2e445d280270c2e241a00dc6570afe004c6664017802e2c1a00cc5dd0265005e59684c70bba1fd455f8019165a13b446785a904f21ebc23580d101be11544728947126a3f3c4a7891b11ee103408c808d09aa27ec382801b06ae5814432886111be53bc16580170c9610b412084d085970dc416589f1108d0dc63d786470fc222421abcabf0cae09441ab839b016e33321abcb2d0b5213b455f88e504f2006400d86830ab6131c2e389470fea15fc1ab87af0c8e0de43f2889086af0b2431c85c3016f05e4578401b8fea13b446784c70b5209e43d7846b01a2037c26c845511ca251c49a8fcf129e246c47b8153003615ac49888e11085006e2068705003620ec9739605016e2194291877483ff17cc0ff955480332cb400c8b0682973e14a0b401989da2afc3d786470fea) (ReplayFast.packedGroup 6 0x2ad2078d04d06be055c07841a3836a068c55e41b58b2211d40ab8abf106e0d7c3da84a7036a06da0d1c783105e2afc6f5808e830320cc1af4175960a02b45b6415b835e06c4005841d0ec9054647688b910be1fa426f413faa461d92096c7fd050d0256227809482570edc0f441218ff60aea07dc2b5069d03e63a3801281db1e4c1fa40d587de002c1f840c98fea2952060c181068502a6015830480170ae40054099907a2b52048c3470a19002e04c800b0122517c0ab80c08123026401ec35f0c9a324a005c00b02c604aa005c3e907c602441f5814f0016026401e817505724f9c064847d157622740bc403d81220fa41f183eb0152002c0a780ed04920e4c01e80c904560ac49e3403d87c60fa418c80d507d61a4c01e9037013203cc55d80f9016a075a07ccabb01f2051c1f1809907d60b0c8b78683024221e446d83e907c655b41bb809907d60ae415893e7093e074436990f91e0e09741d1403d85d62aec3f487eb007a0c9482b82c320b903b61f493cd0121035608580ec81230ae404c83e32572024406a920925da11f206ac3e92466126a048c0f3013206cc0ae80b505620ad4005831907d20fac1f181d701aa48cc07d831101221e345f580c515d903ee1f483eb07c62aec0ee80c902ea1a4a06ac4130b9603ea01ec7e90fd6446c16191168017002c18c83e907d60f8c01e83bd01aa40d40859481127a04fa06ac12d03461a4c1458f7681230fa418c83eb07c604ec0ad8692807b0ac415c82b5063202641f483eb07c600f418888970b961e3495d8beb077a25f40a88c98807b002c05483c3007a0bc4158831907d20fac1de8091246605e409f948125be321419881a321de0a2c7b2409185620ae404c83e908fa4f9c5bb84fb01aa163201ec3c307d20ae404c8091007a2f941de93e7177d02465f993e71ad500f64208aba801702a404c83e907d60ae400582eb0122053c9f383c302f200f2048c3eb07d202a400582eb0572026404892350f1a0c4455d83bd177e21045e0409187d60fa4054800b05d60ac415c82b5063202644be8c990122172c95d83bd02a320e4335409187860ef45e1400b86320fa4005810b290224f41de813e80170fa415880a902a20c8418c83eb07c61a4c005828b02b63cd40ba901b0432070c0e88edf084e232c04887e90fd64144161904a838706747fb413f81320ae49b28a2e815302a40ae812b813248b2054c1c706320fac1f1812b02b605d41f4813f03863e740548fa515760b0c3f48fa883870c641f583e30256072c0e141c786320fac1f1812b0386071c04c862906bd072e19081a305163c9a0e3cfcb06423e8a0e1c3e907d60f8c7e3815b02ea032455d87e90fd63f941618fe082eb0ac40e2415b844a02641f483eb07c60c340e582b10d024bb495d8d8e827f3f147e983211f3d04ae6ab812b1f7e0c947d0412b86420c7c7cd4125858618e2082d2a7002503ee0648aba81db0e4417093de8193297c2fc40c586b6189ca85409987d606bc04382b1020a0ad41f48125018a056c04c812b07c6423415c81550ff63f644578beb26e2517c2f89481219205fc26288b303be08cc0ba80ec818b0ac40d78087020a0ad41f583e9024a056c04c948302560f8c84682b901e632e40e180c515de2c14056921f2a160f0407d84c50bde4ee4064863881f746e4292875301f6471a062c39f15b6031409f41c395422a44056921f027d02663918417094212ac04c96ae82b70f8c09582b9044504ae08282b1056a06bc1f483eb24660492082c2b105720ad40d783e907c60414919920d03da520c095815b038616e427a801326de32cc0e3801716c1071e63283c1142e20d415b41c382b60fa408282b1241a0ae41f18de7243a204c3c18cb3038621ec400801105a5070e4099233051228fc00b883520be2a7a00bc0171695056e0d783e9020a04ac15882b5246607b404380f307d60f8c0ad856f1b5e18d41618de7243a20544ba82370dd21bbc63a92890789056e1f481af020a04ac15882b5246607b415c80f307d60f8c0e18de7243a08dc0e380fb139a1b1c14991ed165a20d40ad423795762dcc2fc83c115d9070e1f481af020a04ac15a82b1246607b415c83eb07c616e427a801326de05fc0e181c715762dcc200881d0bf1070e07989cd0d8e47b411d948127be1f5c27e854e820b33c411b80f3056a06bc0e189cd01f60b0c34d82b105720fa41f181550ff63f64457874b26e24bb42f884f50d8e0a4c1b48ca3163e12ac25f8105232d08ee11d904f214a06648c7423b8afa28e4851423785620ae41f4823683870ac415c83e9038608de0ee93e702a9070e15c83e303860fa415882b907d60f8c0e38b6b157608ec78582412ada08da120cf0b13a608de24f823684770ac41f4893d03ba08ca11bccc70ea60aa2119c2b907c608cc0e1c635038508ce15c83e307d60fa411181af02aa22bc2c4945f028208cc145869315a62b5441d8ad6846722cc4348d8118a22ca2111c4f503874dbc0aa41258b960494018940d038508863e78336843f2444156416782ce23c210ac7870f22154a0fcc46514b9078607591d71fb212a4067412782c6467c6c1812683a70cec07e877d0682089c35085491a5e00c4339406b80d653320e1c2d7061d05d613781738cce33720a9c29f06bd03ee11980fa80973f8c7d781991f4d)) (q (ReplayFast.packedGroup 6 0x6e04a83e700360084a3083bd27ce2baa010cb6f002e2ec200dc0c3012a05a431a84f507c206c41f3800b1abe1d940ad8235139a11e435f80290bee10c499b837b08820ce41c78039003632d45218b7319f62bc40108ad8803718d427a80290016357c1f383e102d21d9411a84790d7e17dc99b844106720e3c0d882dd1106030c0e8836b03ba07dc00d8292805305a40058765046a11e435f81b1139a0b746af80c307c218d427a81d107ce04c401485211a7a59341848741257e1bb49bd80cf02be0e4c051856306d61f6c1ec81dd052607da014c16900161d9411a84790d7e13d40d882dd1512047c6af83e107ce182c3049327285615dc014877d0242071c22084c5116607842ca413182d2002c3b2823508f21afc0d882dd1512030c1f0863509ea07441f385f104ee07dc1498d3d06121d0406780a328820dac0ee40c389ea07440b481b1001604c45b687651512056c061869b046a0b7408f8b5f08f22c1435f84c5165623945b385ef0bda251c58c8b3b123a226a098c4f503a20f843a781311fb222bc97685f116322cec5b38b4911ce1a945b84131812a13d40e8801716ea0f0c56b40c382d218d427a85c70362002c3b28a8902b62dc434d82dd023e2d7c5828b2b081a131c8e78b490abe17b459d409589ea07440b4863507c206c4005860b012a030c8dc913f03821d645b640c3818644ec0988765237a1d545b64131a36e0b7409891a88187030c3ac8753227a450c11a82dd139a44dc89c84870a120fe447585b483a30f841f38de72c3e02ca061cb6d0eca2a2416e811f160a122c2438f0f1d220abc6ac409589ea0f841f388010186074440380950eb248e20e8c3e707c213d40b480c3100218d40d8800b237e44fc3ac81c1040e074416e8202840f14fc101c5b1238d074627a8e9b03a212ac157860308322c520e8c4f5231a3a6c5808525055e02f4a5386030056025c1c988b3162a32949d685f3040d070600584f507c244fc0b481b107ce357c3b28a8905ba047c0e08be30a4a44bc54841c180163a6c15792fa812b0f9c1f084f502d2030c31a81b10016182c4039239231603940e08765046a0b744e69185230e14241fc88b5012907061f3863507c2462c91c81550b623f6445792ed0be22c5459b8b6311ce2d12061d189100e46e2059c3e102aa02cc67b8bdb09ea0412059c3e702aa48cc906801707c2002c1bb8c77184620d410b83c108a22d74056840d016634cc512945b09ea05fc5a386e9052205c485340b39afa1b4421091af0eaa44da00bc3e103620f9c005816906d60dbc0aa920d2466030c67b80b307822dbc5b08b07002e02b42f78974818706c40e840b386ee055491987f906b2138c90680c30b72080c0e0812b0e5202f41b9802d2b2602ca101c37702fe48e48c490a30eb229ea061c37702aa48cc02787b50186070c66881ed0382350a0e9c33d15d9057e0af81d281a303440d381a903423caa0f4c7db29160d420efcf53034a400206cc45501b1075e14c8497053507460829641243907265b58d09121105de48484ef16d50126083804901de091406d83e128fe4f5c18d966a81b70f1c06a4057845e05da024c0db00ae012206dc0490756072435e83f68093099c69082450392225c18b80db078e01220e4c2671a4207249e641cb8ae645aa0e3d35906bd070eb0f93b502ae204c1448cd112262d6c5ae883516c107060278cb3073632b208fd261023d00a63fd8028836f0ea4a7841b5842e2c1a0d1d257088504e656b8b1904222d9a080d4e316e903c614f864281af00ac01887db0271031e41e8a9e816309949d2408f986a0d7a03ac83d168d013e556800180022afc03c8ab1011e2aac2ef84ed08da013c2c28851134601d45538abb0f7a1dfa027c04f157202c403c8ab10b563a5455e874101ad023e058808f2ca203c2047c08f018e01e42e1408f818e000455f85bd157a1ac420a407580f2013c04780751579031e06380f19572013e000804f157d031e39f80791562000455f80f106be023c55e832701ae4ed455d8aaf15522ab49de8ab480f3000455f8abb105e000455f8abb00f22af4058887b0b721e0caa981b48163000455f889d157501e655d8001157e22740478abd03462aa40568ab90e362aac0008abf0b72554c3be879d0f662ab455a840d036e11fc1ff80792a9617b4add85eb1fd2474c285804723a101e6206870f0c8e000455f87bd015a2ae455584690e721fcc55785e509d6157c0588ab700f210ec063869b11ca251c4a78999121e214c448891b109a080c1be832d02020704167851910f21ada0dbc1a31552023c55e85b9015a2ae4aa987b3156a1c3c3238aad2c3e0e6438d8aab00022afc92f8d7b18ba2abc2e384eb0abe02c455b873b0d9e0f7c11c837f154d068e0008abf1576068c0dac8351571068e0478abd157616ec23a87272aa6486c0d18d7a81e32aec0008837157d023e0008abf105e2aea000c0011572055c55e883b157500060ab8abd1576023c55d942b154a000455885f10aae2a9c0f18aac800303c455787fb036a2aac0db942b154a00045548157157a2aec3cf8bd1107a2a9c1af85f70aad000638e8000836f1cf40db853d154906de0da8aab2a5e0d7c3e880f1155e055ca138abd15762a9c2d3879f091d06d60788aaf157606d49dd8ab6836b239c34d869f1876) (q (ReplayFast.packedGroup 6 0x441d995150372006c10b801387960352008c00300860004b2880110b7a1222008c0030022004c9608ada802703e4144937e8023000402187b5276a013cb2883c10051000eb288001103200f400980110f66000c5ad8b27081a1c3c32380fd009e1e143c180010fe621ec2dc811d162a1ed42348a9d23fa251c429823d23d60a22009c0110f66000c5ad8647164e010c07e804f0f3a00043de87f300262d14022828908d613b42d483b50e520b24452824325b100460089363002201745bc809680bb010c000889d00221c8402180012c9a017c22e804300224aec02782c90f4a4ed42d0800124660e6430587bd00e6054c023805d0bb613cc031896280e713d400081ab036e178c1e081710ac9017e40c8cf68023017c04f809d27f6594400088190022120c08e8b1516b62bac0398a9d0bbe11a416d885112922c9a04ec097013e000440c805f00221fcc0218a250b724fec027955308ee32cc54e811d162a2d6c575823d08d2191c164809c813f0ea400984db012d02760a8886e80bf000440c804300be0ecc33a809d0372006c06a8835079631da02fc0010086017c44e409780862274000405f808600049fd805f101e20d404b9651164d025e2dc805f009e025cb268b5a812f5934022c0451539017e021804f00021ef4377871b00062d6c5938a9d081a01142dc887b023213a40738aea808b00040098b4501662baa001c043106a00060bc800102ae000c022801115e2013c596809706be017c59e814d09d6028c9fd809f15461c842678b6081471e0c3d9887b0155027e0ab809706be2cb40bc8af10006013c164800127f620444078aa3073216e411e8b4b09ee15d202fc157012e0d7c596817918462bc40218003009e0b243d287f7008a00040088fcd00be02ac5a58b690f6611ac27686490f7e1cbc9fd88a511e62a8a04bc0bf008b055cb288b6e8007055c33a8b6f000619d40ab803c80070ecc1718157000205e45129233183e308c5a58af1165a2d8411e80c3026900060ab8581000600042de93b516c100060018b61000602dc9458045012e4aec1af8b2d1546086c000409786be011454d951519d2086c5f440459696202c5b040038006055c05b400382ae01142c0867500061c6c0278b4b059223642dd847507320ed46bd8aa302de08f41c288d5264a22b48fe8bf90812029c69b40459002161c5b78045012e54540014045808a0b94551404588ea16eca8787f700861e84323804f05923534022894702de167449984e9029a224204bc04306062e7ca8a8bdd29aa01161648d4d047a0e6cb044043808601149068096808b027c02180f92a2a2aec1cc83b502ae2bb45a38b7302e22a7c576823d05922d1c594838511ae21440228b5318e61732022caed153e2ca4393937f0b7a1ecc5ae804508ce09b204fc04301f2545455d87272a4e4d9c2dd847507320ed43c187b3242205bc022c289153e2d7411e82c9070a235499288ad23fa53ac5fc4043808601145768105013e17b4009404580862bb40ab80450079010e0518043153e2d1c3da85b9012f025c5a940a38086055c5a380a30cea289401e40a382ae2dcc5948b031576028c5cb8b5c81472aec1cd815716e6010c5a38b030e2e08f43d993b50b722d4c1e085d7225a235497588ad134a20e429c8b6b0cee2d92021c04301462c0c11e92bb15760b24919839914c62ca2051c58300872ca402184ed0fee055c5818b5d153e2dcc32387ad076a0edc39480a515762c5c164888316d60eb449d88a510362522021cb2909da028c11e815716062d745b986470f5a010c56a80b315760ecc33a813516d6030e08b82be8167191c206846b0e1e08f427687f7054e0754073894723b6207c42940a396ba2ca41cc86470f5a028c11e839b0e222aec0ab8b030cea2dcc5b580c9057e2b5408b81348147028c55d83b7153d028e0ab8b0316e6178c2384097aca202fc5b5407395f202b45a24021ac1a24b200dc01b004203f4699881126961ba4377871b00e60a7c023816d1a6613d4abd84c9103206e41b58c77015a085a039c02101fa204438d809c80432274039871b2c3e008400d829f05be0db44ab407380420a94027923300360d6404e860b241a20d42288b5b160201cc023863d02a6004c3da81c280e720d440c8b37013e4ef467b8b45122616e43da8a9c80432274919801b00421c6cb0f829f0eca08d462940218036008491980f100e6011c04f8ce280e7006c3b9804f0053206441a807319a10086014801b0e52099c13e8815012e2ea404e860b0041027640c803c805348cc00d822d03da564c394812b005a205441b802186be054c90680bd008e345200dc89d1032005e010836f06d60f840d883e7001605a400d80171abe1d94544942f139a34f43a092fb257e4de4261937b0682077411d4021804200a404accb5024500a61f0800b0052110404a800b07c200a414c81b1019e027495f80b2812b4cdc0594029803606c40b4822713a200a49d681410062043c023823f041500a60b481b113a2089c00d83e107ce002c0148297012a028cab480b30b2a1d9454489c726f102560059333016500a6113802100360f8400581692b0e04cc4e9820b01ea02ca010c3e107ce002c0b480b31abe49a41b083928037006c3a780b30186006c41d874f012a13d40e883e728be4f9c0e983bd15a9) (ReplayFast.packedGroup 6 0x1bc54640ad905e308a055c7a90fe20bd42e385f702921da417d93bb182902961a4864280270e64009405983fe4aa421c85f300b1028600180a0812f174454140898c9210aa040c6490e6a27f203bc4f30f8219249df852a806b1f5426640338c7e2a2409284f0803f13d405292c7014a1d94019801f0d7e1b0423c829f008e34542bc8161031a4dec05d401f803e009600185c2803f037c0198055014a2a242dc801f004a00d42cf8349053e011c68a937a803f1d9422f801f09fe10f4002804712d600bc3ed84470182056c3dc405581562c5a01ac0df014a1d9427c8055172600d202ac01706da0a7a012c0af004900d606f803300ee02cc055850109f21e2c3cc87830b721ff40528d5f0eca1d3c3059679006a1b3403f80cf023602248ab804d1e0100d634d8081045208bc68882bd2b0a0c4c2238ccd2ac620bc1a98b2b02722cea019c0a51abe2a243b281cd26f21cfc5d6933708be170c37687190f724b2c02a8033006a25ac3374033812e00cc089866f0fb6001204bc09b02f60f1c14d4055814a2eb499b87190f721bb43b28a8926f2117c0e693d30d821a2c04b847900aa0a7c1b680ac816702e459440ad8136103c0bd4097814a1d9454493d326f2117c3608479053e138405d4055806200ac02a4077814a2a243b28097015a01dc9bc93372d221c64059845f2cb21b3489180810fd602dc8a440b3814a1d94544937908be4f4c3608479053e432c270818f205901de0568097014a037c6af8a890eca02ac0599691228e397425a8f6d017e030c03b876508be1a3c11481f11ae9030e22f803300623be421e88870d9e1f5c3dc85c300ab044c02a4077814a025c05680b32d22037c3b28a891abe02ac8a384b51eda02fc3a0829b0ec61c6c2e18115078e01da05fc45f005e026c77c843d0d9e4eac2e140b7808e55ea059c0df015608348a384af228902be67f84b6815b02943b2914d027e199496140ab963620bc053c0031631025e0528a89014e453404b96912cf24de40128b16814f029c59c80df16e60294544881d01562c5c9bc8bad2d22170c89b83cb000902ae2f58b72812f037c5b987f316062ca40528d5f15121d947329157229a3c0409f96910cda1994246848526f2561487b8763162e2a7c12e872d04aa097c04b893b16e225242dc8b46814f029406f8a890eca029c8a6813f2d221aec9bc915116ca109458b40a78bd22dca052c00301be055200fd4d30ec9007600681d3168a2db40048ad2801b02ac0538c89003e1fec0069371079e517c3a5921f0b8e17c497680a5003a32c462c8c191a5610941de812f015a1b94233846919060a0c5ce839f281e088446980af163d02b600680a71912007c9b885f1079e4bb400e8d2b28be30640528c59243e32c42e380ab0e0e1fc43428189047a230c5ce889923910296055851f003e0f3c97680a71912487c9b885f1001a4f4455d945f0b8e1fc400e8cb1183234ac212812f014a249458f401d814e003400f92350f760f3c97693710b8e322490f945f01562d9456a8b17025e0072055c01f001a4d9459c40a7801a010e0218b70814b007c1e492ed001a010c9b89479255a34a482985f10345028e0b889b4813b0a3c00240978fe211a495084d2803f0034021801e80270dac0094073858e1e943fa87c3025e13cc26088bf253a15744b8400180022dd2006c00d106a000400fc74f02a90036296904d0a5a003441a80011076007c0f18073079e4bb46774073a6e214b4006801f03c617dc2f88835000220ec33d86a51945007e41a800110760272006c83500021d3c00683c903a50036420883b106a000429680970e9e074c7ec8835000220ec3a7800d0be205d4414878b1bd50036457800d25da3f6418c8835000220ec9b893d127ce51e412485c702de4ab472b9257003e2c6459d844300e502764208097a6e24d941e7945f0be212f460892ed185a153460d4073825e01cc2128d2d04622fb43fa84f32aca0d7449c8dd70fd901ce83187eb2071007e1e783e52d1d007623684f30e0e1fc42128189124614c2004c5dd0f9e1fc400f880300e5001602385ed014a002404b801d000a154404e8447001606c40d783dd18ee1d9422f8a5d1abe1042002c5ed008e029404b8a5709b6011c2f68551000a556c004809d088e035400581b1035e14fc3b28306800b029402385ed088e025c051897500120294023809d0bda396422380972c7e1af400581b1035e0f842a8948d2d220c441838d5f0eca34f43a0845f14ba34640ee829d013605ec0028547009e06d41738259058102960048047013a17b427c926d0b3e16e414f86ef0dee347c0058763060d027e00b80d48013011c2f68105013e49b413d825307ba002204fc0a5008e027a052c5ed020a16fc1bb8047013a002404b800b036206bc2a88017014a117c52e80a707120e3420840a7808e17b404b948d279902963b281c88147007431b953e813b02743a78047003a027c2dc8154813f17b431c409d813a16e427c85ed012e25b468f8e590e9e02b40ba8831160d02762f6954b021658dc31d4097821658dc2234073859a0ef427983ed003213cc1aa4051820604cc0288f5480c7066c0cf8f4080bf3dec0cb903e80bb427c7429180808b238c09a832e805314dc102401ba3ca18a48ef4011812e1702001c0430002227400180010086)))) (q (q (ReplayFast.packedGroup 6 0x4dbc01ec01306be09ec519867e803700f41ee80a1003500d601e83dd014200d400dd55b003500d603d803d014200d40a0813d07ae026201ac0eb014200d43c5806100c500d601a83a70025006e0a4926d06be222400d403581d601ec1ee8829007a028401a813d0133043c0308121013100d61ee8829007a028401a80bf04f6004404cc7df00360d7a01ac3dd105200f48cf835f10d204cc01a80e2812705240498010812f094c1ee827a8127004c1e3827a812342a484790ab213a02262548085843a55a4256821f11dd02062a186bd29e600ac084896d2ad101963b2817680930044307403d800635c201ac3c1012100b6a0d80038006011c0094003808e002c01a81b1005a05ac01e83dd00060b64024834d0d46135c091404983f21d940914003810200f41ee80030016012401a81b10c6a18dc016816b00ca0e3404280b3030611ecabd93b6810b520404280ab082102163b284ef15a62dbc5188b3680cb52040a7804f006a002c05b824d030619fc0328085038a07ac657815b09de2b4c5b783c31a1d021664a8a6f14ce06642224081807a0f740058049006a1ffc0d88637037e0abc9ea80b725a2060ca40863500a100f606d802d805a0f840048016805b02140b5922d0eca00f41f38081000605ac916808507c24bb4a2f8beb0f1a532c2bd8d6d0b2a118414a802d062902069b2808502d648b4040402d8882091c14d81d705021d34150802d2ad102160b5850e81031d9401e407f81e603ac0e6407d81260ca203cc00509f24fb409692030fb6026c38c80b9018101261d380488083010495240398eca05cc3b14013802600e2037d03d019d01a60348f5303423e02034c1a9033e42b2031cbd300c6077a02ad5fb05a20dac1a888772bfa0ec4340892c8033106c33793b8802701a40918d3d0025005606a801707e5004e034808f002a01a40098139000201d459684eb00322dcc1e586b1160e040426989931322262c9928959122e24d465b94ef16c22d2c38c945d025a2da46188b1a803301a4091401580d2308c009c069011e01a409180130f8e01d43fb86b100aa1ce400a80f5018a08f438b84690032268495e944b0c8e032444380ba80331dfc03a40158e721fdc41781e7153e2c0c1cf823d002a264c2698b28802b11a495e944b0c8e2d944438b5c802701a403a806f01ea08f403c80f7002604a415c873f0ec6339438180c508d6005449d8018802b020410480c8802701bc03c80f700ea030c1e0801501462e0c0788013009d01e603785ef00d2106c09180690a3e0dec15c87650cde0824094406f80d2147c03a882f00f217bc59492e906f60ae43b2841b00de08243374079906220bc03a8079023a2d141c183c106e901e603a94452c9a1c6454f8b4716062d741cf80e880d3003403a806900ef030ca15804301e2078c0564069879e00241af851f09f60f3c004835f00ea01a469e839f018d01d6576807506be037c417803315e101d6576883d01bd019654b86e701e9015e0808b2c806b0f540044033879e00265f5803326de17c42e3945f25da22bc7ec800d00ae2dac5698131006a00245748c43189e303c624400983c6002202bc0570572019202bc2b900ad0196a2f874b25da3f6403f80851a4a0a5202bc74b25da1d8c6c9876504521102004c009199501061e4803380663f643e8878d0e96092498092ab0be2010404d937b230601f460380d2808300cc95585f1180e09243a587d1041d00ce9b8835f001a00cc27d80c28067171c1af83c900661f443dd8057008217f40978065014e010c06484250ac214bc9438c3080cb4f4403c82c70bfa00cc3e887f1107a1eac58b8b65012e2ca2020c35f008201d407b804180ae4f441af804100860d7c9e8805700821fd401987d10ff603e400880c90f4a0b1c0448077018a02c4053404180661e3402087bb107a169c55d82c70f56163c139405786be1f5404c87d501e101061e48b9480671f443c683c90e960924980803326e23f642f88e570082034c510404180fa0ad4a4b403386be00cc3e9883d167100ce3e980e68007000c0d892248007475c31b8167000612ac19f8635001a0104019859700ae060c2268b0703ea031202bd1d70c6a4dc2020c4ab166e2c0422685dd0bce2d149028b148007475c19f81670c6e18d435e8599001a01040918b3707ae0b140014041801618dc31a816300661d9408f805729062f84a4180ef02c6019405e401d834a0102001c0030039023e001808e8203000c08041498006281209fc003186904e6001950a8123000c0484131800606ea095c00302e904a6001835a824b000c34e412380060552090c0031a7d04760018cb88237000c33440618006018208cc0032a41019e0018066822f000c9cb41158006260a089c0031a0d041600191f48207000c26240f980062af207bc003169103d60018aa081e3000c56b40e780062cea06fc00315dd03260018b66818b000c58240c380062db205fc003077102ee0018b5e8173000c3dc40b780e2093407b839708fe12041708036816704a408d8b1a815f346426440ad80062caa055c16b03f101be03782cd15a901be006806f16d62b540018c2302ca1ea427585e912de144c0558b8d018902ae3e387a909d64e1c4c7406f905e308c41e835f1a8e078c0068ad3015a20f41af81e30abe1f040558399073e) (q (ReplayFast.packedGroup 6 0x13405e802f2a3a4652003c01b07c2002c008802b004a007c02f80a1043a1fac0ac80070c16279400780d920d5003e10e8159032e3e2c22a80e5001e04bc938401f80360f84005802500520abc00f8f09224a003412d401f8036002c008802b006a1fac00f8043100e457201ac025043a00d4006803e806b00a4157801b00563b8c3f5821d02b2155476e80891e3100ae012802900360044001800b22b600ac631907107c20f740cb917f23423e3400682af1a6a3c72015c01b00560f84008801b0006002c8ad917f043a57f47f7802500560f748d08269006a013c18c81128057004400d8003004a00248e08031004e01d40098095051e28ea012c01b0022000c0248025005651f4013836b03d2004a015c02b0092009402880110036049c004800b0006005c04a80908057028c00880490012006c001802b001a156401cc15b022d00ae02480250096400c0a3800d0036002c84b80290092009402882af1dd2037480190af002200240018017214210141909192804b0094024801b001600340aa4025805257f405180110092006c0018031004e03f40128045026a00ac9ef40258036012401880270022000c0128638806351f4124810a804b004400d83e700520abcafe80a30092002c0d7803127be499cafd892d00aa0094a7d815300d6036c51b4031802200c407e801b005257f40518003005700ac08680a92ad2139c08b403181fa04cc00d83e7005257f4024800b002206c40d780ed2902558c1b2806f06260d2c018874d00720a6c51b86ff015d028e024827b0022009c04e80128093012400680a30f1a006c1ee83e1062257f4864800b002206c40d78003027a02ac1ca8d190aa2004a051c01b07ba0f840058011036206bc014804901fa0034055813105460c4418685070f3203e417c40298ffa1fec3c887ff003600440098017000600a40518559016237fc01b809481631ffc03a87fd034205c474c8e6f0fd62d1a051c011003600a43ff80750ffa1fec74e8e0b00cf0f0427b40298ffe004c5fd800b004e1fec3c887870dea1bb400b800303620f7410a854f0276287468c80b08037006c08480108037006c0138249005201261e3802680530384051839680374f4400940118022006c05f80488023004401380d1021e00a4009404980920d7a008c041003602fc0088067111243b48608187078e4712058c00d0161044e1f083dd0275043e3fd87ff017e043c705813f14d1043e3fd80bf1111034605f801b0022019c0c840bf803602fc07083c701a2167c27c801281a3006c05f80e105aa0a34006811e817f02fc0878120817f02fc0688027051e004a068c24f017f044c0a1401d817e007479b8193201501460688050826f04dc0c5410b821639d49ef401582820052099c3b1026504de2a28c80805303f4014847282670e9c01341078712004a05fc01d032a06a47964027819603540838275020e01d4027802701aa02fc1e08b2c817f01d40b8804f020e0e743d580d5001a4e54975899702ae02fc094882f02662c0a094c0f3160d02fe02781070f5601d41ce8171272a4bac4cb815701aa032c0bf800d017e428c07983cb0369041e06a800d008604a40a083cb020e0d7c00a80f9017d041e41b800081ab003400987d3020d032e006801301960354009808f0bda0426023844681af035c00940d5801a004c06a80d78bda106c00287db0bda002c02381b1035e555c03c80ab139a117c084843c81ab0034009808f019717ec06a40878d3602aa01bc74d01ae1f6c1428553085e10cc09b8087019600dc12581f28197021c89881fb0196014a0adc141018604020abc7131a8900ce5e4803280f301e4019407d80fa00ca03fc07f006500e601c803282ab0c24019415382b600ca095c74f025505466a08032829b0aac019412d825a00ca0a4d2bf0065024e0498032828b362c0194141857200ca09ecd5f006504ce9c6803282631074019412385de00ca08fca89006504762298032822b0d9c019411186f600ca084c2010065041e95880328203339401940f99a7a00ca079c6b1006503beb26803281d72e8401940e9a7da00ca071d1110065037e17e803281b71d3c46e40d5aa7200ca069c6c10065033e35f8032818f1d0401940c38e7e00ca060c73b006502f638e8032816b1c6401940b18ebe00ca055c7650065028e16c8c54814340c484b81971ee502662ef8936803b069c00e40938572137203dca53000101a613f800080672dac019883d018500ce034803306bd009e0b88027073a0b2436b86d5070a4bbc90c40638ffe018a034cb6b018620bc5b74063820e0e9c0884061822a2cb202ec0e7025e03c201ecb39168e4c3c581403585d655ca016d55922ed006e050803502ba06cc075801b012601a48e28f8f033a430200dc03502ba4ae49f781cf2bfa006c00583e1007a00b41af86170c2634c2016c03d006a05740d980eb005a15040a4926d0996175201ec3e1001600d4afe801b25724fbc0ae81cf06c60d7c6b8862916a900d601a8011029201ea01ac03507c2006c050800b00c601740758543036602d41af8145007a184c85e819b20dd00f68d2915d20e63fc48f2821d0fd6155201ac0a1012600d41af92e10cfe173c9b985d3165d00d604980a1007a19fc9368888803702841ee80350366057400d8061002201ee04b801280c3) (ReplayFast.packedGroup 5 0x6c4003937b02450076010802706be007413840279066008601080d5008200860478021001a00a45b48b73028203ac5b0802f1546009c9e8804f024a01a44c888b90ad2016c56c4027801a00a45b4802f0056009a017c0c101c50086006802916d203040108b4b028216b40808b0680530084030808f004a2a8c0148b610cf64d1c0a5804f005700345b9879f00422d2c09493d100ea004c09c801129aa156421f4029801a02d40774025801a03e2010c021003e023a010c021004700740474021811e008c5b9879f00262cf43f880170166005c58d8005001a2dcc0318141165a13ac2af8021001e4f4400d804f00d201ec00c899101d6061456c4021801a0504010402396e62cf400681410232005c58d80b3165a015c275855f00430544080869b0182304c5b4401f89ea0012008c5f3002100762f68004803713d43218047002600340a0840f0c860db4055401980e24b42007c00f000a18cc06b80b707ba01b2007c017000a17b41a486bd0d4605040d781b102a602ac09e800f0032274c013801f026a0dac1ee81330041001600d8017000a000c1a481b1035e00340a080ab027a003c9e889d3003a007e1598032803b00140018017069200340a083cb02a9006e00680050006009c00cc01700130d240914005801a0024002809d004e0c2c05c80b500f9002600480170006354c9bd40098012005c31f85b703b604aa004c0190012006416a8447020e024a00cc0032c9e111a00bc00d0017044400b85ef025a01e437880b50036111c03f801d001602ac965800f08220f1c00c401d8bde4fdc00dc079022217bc00d957b02d618fa00dc0170b2603a404d81110ffa04b403c80b51a2202e40a080ab023a1a2c21a80230379005e2f78002802305fc001400f81a6033c0294009803a04da001c011001a006c001809701ad000e003800326e21562001c00d003600440018038800f00241e38009000e57f400d802707ba04d4089400980220024012800f004e01d40098171013a09d407b400f800e00c400d4007804a007c0cc802b0ab6001c00880090036005c01a80510052012c81f802f001e08ec099814f009e0bb4124901f038a00340a44035802607a404a402980220024012801b0102049c0338074803f00bc012800700520144157801f00220024015801b0c16416c8a080ff01ba005c8b8821d0fd600d40258081024e01d40b88b46806b15b401d91ad236a0ff45e6814501dd00be005801a803f3b8c0cc8f12801f006c00380110732002404f400780560094014801b00220f841ee80070396413c0cb8f7d055e3c34046800d001644cc2ad860b00ca466c0a980ef010a))) (q (ReplayFast.packedGroup 4 0x79405d81d52039005600380130ffe003406f80c501ee00440b780030be6039c279800f0002178c4ce929d02064bda008c00d000e003c00087bd01ee178c00987ff002208e436f80df018a19c40564011801a00540a080c30026048c1e38527019a301c0458011008e17cc02c80ab006e0aca00ac015009e001c007800101ee178c073807301e2001c007800101ee178c00987ff004a03d400681410492016c06f80c9018a192439a85390e2e29b200ad3d10027001c0078001004a03d403a8013019605fc021823d020a03dc00187bd002a029c2f9808e802b0f041c08099133a1de4a0f4011800e003c44e8000801f003c0208074801f001c0068076800f00840c08007002600441d2804f0f560e64006802101e620bc0038021001e05f401e4011801a001c010801310320f1c00a400f8042060400b800d000a007c0038013078e003c00d838a800f00840c08007003a15fc0108819002215640bf800309ea008403a83c102e200342bf881901e6009c1e58213060206d43bf85ad0359009e31590ac800f00340a0802110660d7c00380c3022a17cc055811f09924b2c1e38526800f0034010883306be018c4178a9f008e00742bf8141000e031c9e880ef02460f1c07980b5102e0294041811b28fa358c1e18ad4800f178c006829f09ea) (q (ReplayFast.packedGroup 3 0x267c460801300da00641d280f1092a013a00ac003001e008a008c00f011d002e001800f001a002c0474003800e010c0018007001e000407b80a70f7a00441c089a1264a004c003802501ea00340a093d101de013c05a80bb010e217a008c013000e003c000800d07760f0c0788141024603bc0638249053651f402d937b015602d40fe8d908007004c003800f0002009407a800d00060eec1e180f102824f4402d804f019205340778955015602d44a2869b10be02ea001c00f011e004c1248007001a00440b780030be6003c00080f70bc6004c01280f5002a14e4064814127a20f1c96880fb005a03aca7f804f00ba) (ReplayFast.packedGroup 2 0x34003802501ea003c0008013000600141dd83c301e2010c0a0824927a205241e8807d009e07bc06480b501760764ac040058006004c006800b0022001400a8009003500560018011003e001c00a80e7001e000402187bd0016029c2f587391042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37210 : (runProg 6 (evenMask 217) (s37210,get4 s37210 0) p37210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,Z7184,(R u1 Z4 1)⟩,⟨Z952,Z4175,Z952,Z952⟩,⟨(R u65 Z1694 65),Z5447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u79 79),Z6262,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u68 Z171 68),Z3427,Z7303,(R u68 Z171 68)⟩,⟨Z1126,(R Z4724 u124 124),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z5683,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,Z6542,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z401 1),Z3682,Z7523,(R u1 Z401 1)⟩,⟨Z1327,(R (R Z4845 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2752 117),Z6826,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3860,Z7727,(R (R Z649 u78 78) u79 79)⟩,⟨Z1470,Z5114,Z1470,Z1470⟩,⟨Z2299,Z5998,Z2299,Z2299⟩,⟨(R u121 Z2932 121),Z7005,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3237,Z7217,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z4326,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1764 u106 106),Z5490,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2467,Z6334,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z218 65),Z3505,Z7350,(R u65 Z218 65)⟩,⟨(R u87 Z1180 87),(R (R Z4766 u14 14) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1971 u104 104),(R Z5713 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2669,Z6602,Z2669,Z2669⟩⟩,⟨⟨Z464,Z3719,Z7633,Z464⟩,⟨Z1347,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1347,Z1347⟩,⟨Z2194,Z5818,Z2194,Z2194⟩,⟨(R u117 Z2784 117),Z6884,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z721 15),Z3884,Z7760,(R u15 Z721 15)⟩,⟨Z1518,Z5174,Z1518,Z1518⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨(R u57 Z2948 57),Z7044,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3281 64),Z7246,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1044 u23 23),(R Z4410 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1816,Z5535,Z1816,Z1816⟩,⟨(R (R Z2505 u104 104) u128 128),Z6410,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3575,Z7392,(R Z279 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z4799 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2018,Z5748,Z2018,Z2018⟩,⟨Z2699,(R Z6666 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R Z544 u79 79),Z3746,Z7657,(R Z544 u79 79)⟩,⟨Z1375,(R (R Z4877 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2224,Z5848,Z2224,Z2224⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6913,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4002 u14 14) u78 78),Z7788,(R u1 Z828 1)⟩,⟨(R u15 Z1569 15),Z5336,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6142,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 Z3002 57),Z7107,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3372,Z7269,(R u4 Z154 4)⟩,⟨Z1098,Z4608,Z1098,Z1098⟩,⟨(R u68 Z1859 68),Z5570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z351 4),Z3621,Z7464,(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z4817 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z5773 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2731 53),Z6755,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3803,Z7685,(R u68 Z581 68)⟩,⟨Z1410,(R (R Z4893 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2248,(R Z5867 u124 124),Z2248,Z2248⟩,⟨(R Z2908 u104 104),Z6943,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z901,(R (R Z4034 u14 14) u78 78),(R Z7838 u104 104),Z901⟩,⟨(R u96 Z1638 96),Z5399,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2416 15),(R Z6210 u104 104),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3058 64),Z7140,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3183,Z7192,(R u1 Z9 1)⟩,⟨(R u87 Z961 87),Z4182,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R Z2453 u79 79),Z6278,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z175,Z3470,Z7317,Z175⟩,⟨(R u87 Z1160 87),Z4732,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨Z2646,Z6554,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3689,Z7535,(R u65 Z422 65)⟩,⟨Z1331,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1331,Z1331⟩,⟨Z2147,Z5798,Z2147,Z2147⟩,⟨(R u53 Z2756 53),Z6836,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z709 15),Z3868,(R Z7735 u104 104),(R u15 Z709 15)⟩,⟨Z1476,Z5146,Z1476,Z1476⟩,⟨Z2319,Z6014,Z2319,Z2319⟩,⟨(R u121 Z2936 121),(R Z7022 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3260 u128 128),Z7228,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z4346,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨(R u64 Z2471 64),Z6354,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z244,Z3527,(R Z7364 u104 104),Z244⟩,⟨(R Z1205 u23 23),(R (R Z4787 u14 14) u78 78),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1975,(R Z5722 u124 124),Z1975,Z1975⟩,⟨Z2675,Z6615,Z2675,Z2675⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3725,Z7644,(R (R Z491 u78 78) u106 106)⟩,⟨Z1351,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z1351,Z1351⟩,⟨Z2207,Z5828,Z2207,Z2207⟩,⟨(R u117 Z2788 117),Z6892,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z725 15),Z3891,(R Z7770 u104 104),(R u15 Z725 15)⟩,⟨(R u96 Z1530 96),Z5181,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2353,Z6090,Z2353,Z2353⟩,⟨(R u57 Z2952 57),Z7051,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3321,(R Z7251 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4520,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1825 4),(R Z5547 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6426 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z304 u23 23),Z3583,Z7424,(R Z304 u23 23)⟩,⟨(R u57 Z1242 57),(R (R Z4804 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2024 u104 104),(R Z5756 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2714 u124 124),Z6690,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3776,Z7662,(R u4 Z551 4)⟩,⟨Z1385,(R (R Z4881 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2233,(R Z5854 u124 124),Z2233,Z2233⟩,⟨(R u117 Z2846 117),Z6920,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7799,(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),Z5371,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2402,Z6158,Z2402,Z2402⟩,⟨(R u57 Z3012 57),Z7120,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3378,(R Z7279 u104 104),(R u4 Z158 4)⟩,⟨Z1110,(R Z4638 u124 124),Z1110,Z1110⟩,⟨(R u53 Z1874 53),Z5582,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2600,Z6486,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z361 68),Z3635,Z7479,(R u68 Z361 68)⟩,⟨Z1299,(R (R Z4821 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2083,(R Z5778 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2737 117),Z6776,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3823,Z7692,(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z4897 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,(R Z5872 u124 124),Z2266,Z2266⟩,⟨(R u57 Z2916 57),Z6950,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z914,(R (R (R Z4040 u14 14) u78 78) u124 124),Z914,Z914⟩,⟨(R u96 Z1646 96),Z5407,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2420 15),Z6218,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3070 64),Z7149,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3206 u128 128),Z7197,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4258,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨Z2459,Z6298,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z182 1),Z3477,(R Z7337 u104 104),(R u1 Z182 1)⟩,⟨(R u87 Z1167 87),(R (R Z4756 u14 14) u78 78),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1945,(R Z5695 u124 124),Z1945,Z1945⟩,⟨Z2658,Z6572,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3694,Z7568,(R u65 Z430 65)⟩,⟨Z1337,(R (R Z4853 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2154,Z5806,Z2154,Z2154⟩,⟨(R u53 Z2760 53),Z6852,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z713 15),Z3876,Z7743,(R u15 Z713 15)⟩,⟨Z1496,(R Z5156 u106 106),Z1496,Z1496⟩,⟨Z2325,Z6034,Z2325,Z2325⟩,⟨(R u121 Z2940 121),Z7032,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3266 64),Z7235,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4362,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1799,Z5504,Z1799,Z1799⟩,⟨Z2481,Z6370,Z2481,Z2481⟩⟩,⟨⟨(R Z253 u14 14),Z3547,Z7368,(R Z253 u14 14)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z4791 u14 14) u78 78),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z1984,(R Z5729 u124 124),Z1984,Z1984⟩,⟨Z2681,Z6634,Z2681,Z2681⟩⟩,⟨⟨Z517,Z3730,Z7648,Z517⟩,⟨Z1358,(R (R Z4869 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2215,(R Z5836 u124 124),Z2215,Z2215⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z3987 u14 14) u78 78),Z7777,(R u96 Z804 96)⟩,⟨(R u96 Z1537 96),(R Z5187 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2360,Z6110,Z2360,Z2360⟩,⟨(R u57 Z2956 57),Z7078,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3337,Z7255,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z4552,Z1076,Z1076⟩,⟨(R u4 Z1833 4),(R Z5556 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6450,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z334,Z3591,Z7431,Z334⟩,⟨(R u121 Z1265 121),(R (R Z4808 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2028 u104 104),(R Z5760 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2718 u124 124),Z6716,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3783,Z7670,(R u4 Z560 4)⟩,⟨Z1390,(R (R Z4885 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2237,Z5859,Z2237,Z2237⟩,⟨Z2865,Z6927,Z2865,Z2865⟩⟩,⟨⟨Z869,(R (R Z4018 u14 14) u78 78),Z7809,Z869⟩,⟨(R u87 Z1590 87),(R Z5380 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2406,Z6178,Z2406,Z2406⟩,⟨(R u121 Z3036 121),Z7126,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3412,Z7284,(R u68 Z163 68)⟩,⟨Z1116,Z4671,Z1116,Z1116⟩,⟨(R u117 Z1900 117),Z5586,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2605,Z6502,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z372 68),Z3644,Z7493,(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4825 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u57 Z2093 57),(R (R Z5783 u106 106) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2741 117),Z6791,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3835,Z7702,(R u15 Z615 15)⟩,⟨(R u96 Z1426 96),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2275,Z5966,Z2275,Z2275⟩,⟨(R u57 Z2921 57),(R Z6976 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z926,(R (R Z4047 u14 14) u78 78),Z926,Z926⟩,⟨(R (R u96 Z1655 96) u128 128),Z5413,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2430,Z6226,Z2430,Z2430⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7167,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,Z7204,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4311,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1760 u106 106),(R Z5485 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,Z6314,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z208 65),Z3495,Z7341,(R u65 Z208 65)⟩,⟨(R u87 Z1176 87),(R (R Z4761 u14 14) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1957,(R Z5702 u124 124),Z1957,Z1957⟩,⟨Z2665,Z6584,Z2665,Z2665⟩⟩,⟨⟨Z450,Z3712,Z7602,Z450⟩,⟨Z1341,(R (R Z4857 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2160,Z5812,Z2160,Z2160⟩,⟨(R u117 Z2780 117),(R Z6871 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z717 15),Z3880,(R Z7754 u104 104),(R u15 Z717 15)⟩,⟨Z1500,Z5164,Z1500,Z1500⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u121 Z2944 121),Z7039,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3272 64),Z7241,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4390,Z1023,Z1023⟩,⟨Z1808,Z5508,Z1808,Z1808⟩,⟨(R (R Z2501 u104 104) u128 128),Z6390,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨Z270,Z3566,(R Z7385 u104 104),Z270⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z4795 u14 14) u78 78),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z1998,Z5739,Z1998,Z1998⟩,⟨Z2692,(R Z6654 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z535,Z3737,Z7653,Z535⟩,⟨Z1369,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1369,Z1369⟩,⟨Z2220,Z5842,Z2220,Z2220⟩,⟨(R u53 Z2820 53),Z6909,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z3993 u14 14) u78 78),(R Z7783 u104 104),(R u1 Z817 1)⟩,⟨(R Z1551 u78 78),Z5192,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2377,Z6126,Z2377,Z2377⟩,⟨(R (R Z2998 u106 106) u124 124),Z7087,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3353,Z7261,(R u4 Z144 4)⟩,⟨Z1088,(R Z4562 u106 106),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R Z5563 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2573,Z6456,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z341 4),Z3596,(R Z7455 u104 104),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),(R (R Z4812 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z5768 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2726 53),Z6738,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3789,(R Z7676 u104 104),(R u4 Z566 4)⟩,⟨Z1394,(R (R Z4889 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2241,(R Z5863 u124 124),Z2241,Z2241⟩,⟨(R u64 Z2879 64),Z6937,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z887,(R (R Z4024 u14 14) u78 78),Z7828,Z887⟩,⟨(R u96 Z1633 96),Z5389,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2412,Z6194,Z2412,Z2412⟩,⟨(R u121 Z3040 121),Z7132,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3418,Z7298,(R u68 Z167 68)⟩,⟨Z1122,Z4696,Z1122,Z1122⟩,⟨(R u117 Z1909 117),(R Z5668 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2611,Z6522,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3651,Z7513,(R u1 Z389 1)⟩,⟨Z1316,(R (R Z4841 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u121 Z2121 121),(R (R Z5787 u106 106) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2745 117),Z6819,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z645,Z3841,(R Z7718 u104 104),Z645⟩,⟨Z1448,Z5087,Z1448,Z1448⟩,⟨(R (R Z2292 u106 106) u124 124),Z5982,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2928 57),Z6983,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z942 u23 23),Z4131,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6250,Z2438,Z2438⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7179,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3170 64),Z7185,(R u1 Z6 1)⟩,⟨(R u87 Z954 87),(R Z4178 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1698 65),(R Z5451 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2450 u79 79),Z6266,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3428,Z7304,(R u68 Z172 68)⟩,⟨Z1127,(R Z4726 u124 124),Z1127,Z1127⟩,⟨Z1924,(R Z5684 u124 124),Z1924,Z1924⟩,⟨Z2635,(R Z6546 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3683,(R Z7525 u104 104),(R u65 Z415 65)⟩,⟨Z1328,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1328,Z1328⟩,⟨Z2140,Z5795,Z2140,Z2140⟩,⟨Z2753,Z6827,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z706 15),Z3861,Z7730,(R u15 Z706 15)⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨(R u121 Z2933 121),Z7006,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3256,Z7222,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4330 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u64 Z2468 64),Z6338,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3506,Z7353,(R u65 Z219 65)⟩,⟨(R u87 Z1181 87),(R (R Z4767 u14 14) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1972 u104 104),(R Z5715 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2670,(R Z6606 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z487 u78 78),Z3721,Z7635,(R Z487 u78 78)⟩,⟨Z1348,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1348,Z1348⟩,⟨Z2195,Z5819,Z2195,Z2195⟩,⟨(R u117 Z2785 117),Z6885,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z722 15),Z3885,Z7761,(R u15 Z722 15)⟩,⟨(R Z1522 u32 32),Z5176,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2349,(R Z6078 u104 104),Z2349,Z2349⟩,⟨(R u57 Z2949 57),(R Z7047 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R Z3287 u32 32) 64),Z7248,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4414,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1817,Z5538,Z1817,Z1817⟩,⟨(R (R Z2506 u104 104) u128 128),Z6414,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3577,Z7409,(R Z280 u78 78)⟩,⟨(R u96 Z1228 96),(R (R Z4801 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2021,(R Z5750 u124 124),Z2021,Z2021⟩,⟨Z2704,Z6674,Z2704,Z2704⟩⟩,⟨⟨(R Z545 u79 79),Z3756,Z7658,(R Z545 u79 79)⟩,⟨Z1376,(R (R Z4878 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2225,Z5849,Z2225,Z2225⟩,⟨(R u117 Z2843 117),Z6914,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z833,(R (R Z4004 u14 14) u78 78),Z7789,Z833⟩,⟨(R u15 Z1572 15),Z5339,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6146 u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 Z3003 57),Z7108,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3373,Z7273,(R u4 Z155 4)⟩,⟨Z1101,(R Z4610 u124 124),Z1101,Z1101⟩,⟨(R u68 Z1860 68),Z5571,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2597,Z6478,Z2597,Z2597⟩⟩,⟨⟨(R u4 Z352 4),Z3629,Z7470,(R u4 Z352 4)⟩,⟨Z1288,(R (R Z4818 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2054,(R Z5774 u106 106),Z2054,Z2054⟩,⟨(R u53 Z2732 53),Z6761,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3805,Z7688,(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R Z4894 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2254,(R Z5869 u124 124),Z2254,Z2254⟩,⟨(R (R Z2909 u104 104) u128 128),Z6944,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z908,(R (R Z4036 u14 14) u78 78),(R Z7840 u104 104),Z908⟩,⟨(R u96 Z1640 96),Z5401,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2417 15),Z6213,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3061,Z7142,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3203,Z7193,(R u1 Z11 1)⟩,⟨Z967,Z4183,Z967,Z967⟩,⟨Z1720,(R Z5469 u106 106),Z1720,Z1720⟩,⟨Z2454,Z6284,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z176 1),Z3471,Z7329,(R u1 Z176 1)⟩,⟨(R u87 Z1161 87),(R (R Z4752 u14 14) u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1939,Z5692,Z1939,Z1939⟩,⟨Z2647,Z6558,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z3690,Z7536,(R u65 Z424 65)⟩,⟨Z1334,(R (R Z4850 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2149,(R Z5799 u124 124),Z2149,Z2149⟩,⟨(R u53 Z2757 53),Z6839,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z710 15),Z3873,Z7736,(R u15 Z710 15)⟩,⟨Z1479,Z5147,Z1479,Z1479⟩,⟨Z2320,Z6018,Z2320,Z2320⟩,⟨(R u121 Z2937 121),(R Z7024 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3261 u128 128),Z7229,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4350,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,(R Z5500 u124 124),Z1789,Z1789⟩,⟨Z2472,Z6358,Z2472,Z2472⟩⟩,⟨⟨(R Z249 u14 14),Z3530,Z7365,(R Z249 u14 14)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z4788 u14 14) u78 78),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R Z1976 u104 104),Z5723,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2677,Z6618,Z2677,Z2677⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3726,Z7645,(R (R Z492 u78 78) u106 106)⟩,⟨Z1352,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1352,Z1352⟩,⟨Z2210,(R Z5829 u124 124),Z2210,Z2210⟩,⟨(R u117 Z2789 117),Z6901,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z758,(R (R Z3978 u14 14) u78 78),Z7772,Z758⟩,⟨Z1531,Z5182,Z1531,Z1531⟩,⟨Z2354,Z6094,Z2354,Z2354⟩,⟨(R u57 Z2953 57),Z7053,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3323,Z7252,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4522,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1827 4),(R (R Z5548 u106 106) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6430,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u87 Z317 87),Z3585,Z7426,(R u87 Z317 87)⟩,⟨(R u57 Z1244 57),(R (R Z4805 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2025 u104 104),(R Z5757 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2715,Z6694,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z554 4),Z3778,Z7663,(R u4 Z554 4)⟩,⟨Z1387,(R (R Z4882 u14 14) u78 78),Z1387,Z1387⟩,⟨Z2234,Z5855,Z2234,Z2234⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6923,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z7805 u104 104),(R u65 Z851 65)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5375 u106 106),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2403,Z6162,Z2403,Z2403⟩,⟨(R u57 Z3013 57),(R Z7122 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3380,(R Z7280 u104 104),(R u68 Z160 68)⟩,⟨Z1113,Z4642,Z1113,Z1113⟩,⟨(R u53 Z1879 53),Z5583,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2601,Z6494,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z365 68),Z3637,Z7480,(R u68 Z365 68)⟩,⟨Z1300,(R (R Z4822 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u57 Z2086 57),(R Z5779 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2738 117),Z6781,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3829,Z7694,(R u68 Z590 68)⟩,⟨(R u96 Z1421 96),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2267,Z5954,Z2267,Z2267⟩,⟨(R u57 Z2917 57),Z6972,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z915,(R (R Z4042 u14 14) u78 78),Z915,Z915⟩,⟨(R u96 Z1649 96),Z5408,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2421 15),Z6221,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3071 64),(R Z7158 u104 104),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3207 u128 128),Z7198,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z4298,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1736,Z5481,Z1736,Z1736⟩,⟨(R u64 Z2460 64),Z6302,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3488,Z7338,(R u65 Z202 65)⟩,⟨(R u87 Z1169 87),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨Z2659,(R Z6578 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3696,Z7578,(R u65 Z431 65)⟩,⟨Z1338,(R (R Z4854 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2155,Z5807,Z2155,Z2155⟩,⟨(R u53 Z2761 53),Z6853,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z714 15),Z3877,Z7744,(R u15 Z714 15)⟩,⟨Z1497,Z5158,Z1497,Z1497⟩,⟨Z2328,Z6038,Z2328,Z2328⟩,⟨(R u121 Z2941 121),Z7034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3267 64),Z7236,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4378,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1802,Z5505,Z1802,Z1802⟩,⟨Z2484,(R Z6378 u104 104),Z2484,Z2484⟩⟩,⟨⟨(R Z254 u14 14),Z3550,Z7372,(R Z254 u14 14)⟩,⟨(R u87 Z1212 87),(R (R Z4792 u14 14) u78 78),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1985,Z5731,Z1985,Z1985⟩,⟨Z2684,Z6638,Z2684,Z2684⟩⟩,⟨⟨Z522,Z3732,Z7649,Z522⟩,⟨Z1359,(R (R Z4870 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2216,Z5838,Z2216,Z2216⟩,⟨(R u53 Z2809 53),Z6906,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z3988 u14 14) u78 78),Z7778,(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),Z5188,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2365,Z6114,Z2365,Z2365⟩,⟨(R u121 Z2977 121),Z7080,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3341,Z7258,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z4554 u106 106),Z1079,Z1079⟩,⟨(R u4 Z1834 4),Z5557,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6453,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3593,Z7432,(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z4809 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,(R Z5761 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2722 53),Z6717,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3784,(R Z7673 u104 104),(R u4 Z561 4)⟩,⟨Z1391,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1391,Z1391⟩,⟨Z2238,(R Z5860 u124 124),Z2238,Z2238⟩,⟨(R u64 Z2876 64),Z6928,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z879,(R (R Z4021 u14 14) u78 78),Z7812,Z879⟩,⟨Z1592,(R Z5381 u106 106),Z1592,Z1592⟩,⟨(R u15 Z2408 15),Z6182,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3037 121),Z7128,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3413,Z7287,(R u68 Z164 68)⟩,⟨Z1118,Z4679,Z1118,Z1118⟩,⟨(R u117 Z1903 117),Z5656,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2606,(R Z6510 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z377 68),Z3645,Z7501,(R u68 Z377 68)⟩,⟨Z1310,(R (R Z4838 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R Z5784 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2742 117),Z6796,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z618,Z3837,Z7703,Z618⟩,⟨(R u96 Z1431 96),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5970,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2922 57),Z6979,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z4048 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5414,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2432,Z6234,Z2432,Z2432⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7173,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3217 64),Z7205,(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z4312,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z5486,Z1761,Z1761⟩,⟨(R u64 Z2464 64),Z6318,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3496,Z7343,(R u65 Z212 65)⟩,⟨(R u87 Z1177 87),(R (R Z4762 u14 14) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1967,Z5703,Z1967,Z1967⟩,⟨Z2666,Z6588,Z2666,Z2666⟩⟩,⟨⟨Z456,Z3713,Z7603,Z456⟩,⟨Z1342,(R (R Z4858 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2161,(R Z5814 u124 124),Z2161,Z2161⟩,⟨(R u117 Z2781 117),(R Z6872 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z718 15),Z3881,(R Z7756 u104 104),(R u15 Z718 15)⟩,⟨Z1505,Z5168,Z1505,Z1505⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨(R u121 Z2945 121),Z7040,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3275 64),(R Z7242 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),Z4398,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1813,Z5525,Z1813,Z1813⟩,⟨(R Z2502 u104 104),Z6394,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R Z275 u78 78),Z3568,(R Z7386 u104 104),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2003,Z5741,Z2003,Z2003⟩,⟨Z2693,(R Z6658 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R Z540 u79 79),Z3738,(R Z7654 u104 104),(R Z540 u79 79)⟩,⟨Z1370,(R (R Z4874 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2221,Z5843,Z2221,Z2221⟩,⟨(R u117 Z2833 117),Z6910,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z3994 u14 14) u78 78),(R Z7784 u104 104),(R u1 Z819 1)⟩,⟨Z1553,(R Z5317 u106 106),Z1553,Z1553⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,⟨Z2999,(R Z7089 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3355,Z7262,(R u4 Z146 4)⟩,⟨Z1090,(R Z4563 u106 106),Z1090,Z1090⟩,⟨(R u68 Z1848 68),Z5564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2576,Z6462,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z345 4),Z3603,Z7456,(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R (R Z4814 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2050,(R Z5769 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2727 53),Z6740,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3791,Z7679,(R u68 Z574 68)⟩,⟨Z1396,(R (R Z4890 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨Z2882,Z6938,Z2882,Z2882⟩⟩,⟨⟨Z888,(R (R Z4026 u14 14) u78 78),(R Z7833 u104 104),Z888⟩,⟨(R u96 Z1634 96),Z5393,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2413,Z6196,Z2413,Z2413⟩,⟨(R u121 Z3041 121),Z7133,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3420,Z7299,(R u68 Z168 68)⟩,⟨Z1123,(R Z4698 u124 124),Z1123,Z1123⟩,⟨(R u117 Z1911 117),(R Z5670 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3671,Z7514,(R u1 Z392 1)⟩,⟨Z1319,(R (R Z4842 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u121 Z2123 121),(R Z5788 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2747 117),Z6821,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3854,(R Z7720 u104 104),(R (R Z646 u78 78) u79 79)⟩,⟨Z1450,(R Z5099 u124 124),Z1450,Z1450⟩,⟨(R Z2293 u124 124),Z5986,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z2929 57),Z6989,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z945,Z4134,Z945,Z945⟩,⟨Z1680,Z5424,Z1680,Z1680⟩,⟨Z2439,Z6254,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7180,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3171 64),Z7186,(R u1 Z7 1)⟩,⟨(R u87 Z956 87),(R Z4179 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1700 65),Z5456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u79 79),(R Z6270 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u68 Z173 68),Z3430,Z7305,(R u68 Z173 68)⟩,⟨Z1128,(R Z4728 u124 124),Z1128,Z1128⟩,⟨Z1928,Z5688,Z1928,Z1928⟩,⟨Z2639,Z6549,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3684,Z7528,(R u65 Z418 65)⟩,⟨Z1329,(R (R Z4847 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2143,Z5796,Z2143,Z2143⟩,⟨(R u53 Z2754 53),Z6829,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z707 15),Z3862,Z7733,(R u15 Z707 15)⟩,⟨Z1472,Z5136,Z1472,Z1472⟩,⟨Z2316,(R Z6006 u104 104),Z2316,Z2316⟩,⟨(R u121 Z2934 121),Z7012,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),Z7224,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z4334,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,Z5493,Z1782,Z1782⟩,⟨Z2469,Z6342,Z2469,Z2469⟩⟩,⟨⟨Z225,Z3517,Z7359,Z225⟩,⟨Z1182,(R (R Z4784 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z1973 u104 104),Z5718,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2671,Z6610,Z2671,Z2671⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3722,Z7640,(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1349,Z1349⟩,⟨Z2196,Z5822,Z2196,Z2196⟩,⟨(R u117 Z2786 117),Z6886,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z723 15),Z3886,Z7763,(R u15 Z723 15)⟩,⟨(R u96 Z1527 96),Z5177,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2350,Z6082,Z2350,Z2350⟩,⟨(R u57 Z2950 57),Z7048,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R Z3288 u32 32) 64),Z7249,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z4509,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R Z5539 u124 124),Z1818,Z1818⟩,⟨Z2507,Z6418,Z2507,Z2507⟩⟩,⟨⟨Z281,Z3579,Z7412,Z281⟩,⟨Z1235,(R (R Z4802 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2022,(R Z5754 u106 106),Z2022,Z2022⟩,⟨Z2705,Z6678,Z2705,Z2705⟩⟩,⟨⟨Z546,Z3763,Z7660,Z546⟩,⟨Z1377,(R (R Z4879 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2228,(R Z5851 u124 124),Z2228,Z2228⟩,⟨(R u117 Z2844 117),Z6915,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4006 u14 14) u78 78),Z7791,(R u65 Z840 65)⟩,⟨(R u96 Z1580 96),Z5366,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6150,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 Z3010 57),Z7118,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3375,Z7275,(R u4 Z156 4)⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨(R u68 Z1864 68),Z5576,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,Z6481,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z353 4),Z3632,(R Z7475 u104 104),(R u4 Z353 4)⟩,⟨Z1294,(R (R Z4819 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2055,(R Z5775 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2735 53),(R Z6773 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3806,Z7689,(R u68 Z586 68)⟩,⟨Z1418,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1418,Z1418⟩,⟨Z2258,(R Z5870 u124 124),Z2258,Z2258⟩,⟨(R (R Z2910 u104 104) u128 128),Z6948,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z911,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7843,Z911⟩,⟨(R u96 Z1643 96),Z5402,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2418,Z6214,Z2418,Z2418⟩,⟨Z3062,Z7143,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3204,Z7194,(R u1 Z12 1)⟩,⟨Z970,Z4184,Z970,Z970⟩,⟨Z1729,(R (R Z5470 u106 106) u124 124),Z1729,Z1729⟩,⟨Z2456,Z6286,Z2456,Z2456⟩⟩,⟨⟨(R u1 Z180 1),Z3472,Z7333,(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R (R Z4753 u14 14) u78 78),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1940,Z5693,Z1940,Z1940⟩,⟨Z2648,Z6562,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z427 65),Z3691,Z7541,(R u65 Z427 65)⟩,⟨Z1335,(R (R Z4851 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨(R u53 Z2758 53),Z6845,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z711 15),Z3874,Z7737,(R u15 Z711 15)⟩,⟨Z1481,(R Z5153 u106 106),Z1481,Z1481⟩,⟨Z2321,Z6022,Z2321,Z2321⟩,⟨(R u121 Z2938 121),Z7028,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3263,Z7230,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4354,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,Z5501,Z1790,Z1790⟩,⟨(R u64 Z2473 64),Z6362,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z250 u14 14),Z3531,Z7366,(R Z250 u14 14)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R (R Z4789 u14 14) u78 78) u106 106),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨Z2679,Z6622,Z2679,Z2679⟩⟩,⟨⟨Z493,Z3727,(R Z7646 u104 104),Z493⟩,⟨Z1353,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1353,Z1353⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z3980 u14 14) u78 78),Z7773,(R (R Z784 u14 14) u32 32)⟩,⟨Z1533,Z5185,Z1533,Z1533⟩,⟨Z2356,Z6102,Z2356,Z2356⟩,⟨(R u57 Z2954 57),Z7063,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3325,Z7253,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4524,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6434,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u87 Z323 87),Z3586,(R Z7428 u104 104),(R u87 Z323 87)⟩,⟨(R u57 Z1248 57),(R (R Z4806 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2026 u104 104),(R (R Z5758 u106 106) u124 124),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2716 u124 124),Z6702,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3780,Z7664,(R u4 Z555 4)⟩,⟨Z1388,(R (R Z4883 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6924,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4014 u14 14) u78 78),(R Z7806 u104 104),(R u65 Z854 65)⟩,⟨(R u96 Z1586 96),(R Z5378 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2404,Z6170,Z2404,Z2404⟩,⟨(R u57 Z3014 57),Z7123,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3382,(R Z7281 u104 104),(R u68 Z161 68)⟩,⟨Z1114,Z4646,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R Z5584 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2602,Z6498,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z366 68),Z3641,Z7483,(R u68 Z366 68)⟩,⟨Z1302,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R (R Z5780 u106 106) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2739 117),(R Z6787 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3830,Z7695,(R u68 Z592 68)⟩,⟨Z1423,(R (R Z4899 u14 14) u78 78),Z1423,Z1423⟩,⟨Z2268,Z5958,Z2268,Z2268⟩,⟨(R u57 Z2918 57),Z6974,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z916,(R (R Z4044 u14 14) u78 78),Z916,Z916⟩,⟨(R u96 Z1653 96),Z5410,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2428,Z6222,Z2428,Z2428⟩,⟨Z3072,(R Z7160 u104 104),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3208 u128 128),Z7199,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z4309,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1738,Z5483,Z1738,Z1738⟩,⟨Z2461,Z6306,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z206 65),Z3489,Z7339,(R u65 Z206 65)⟩,⟨(R u87 Z1172 87),(R (R Z4759 u14 14) u78 78),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1949,(R Z5699 u124 124),Z1949,Z1949⟩,⟨Z2660,Z6581,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3707,Z7588,Z436⟩,⟨Z1339,(R (R Z4855 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2157,(R Z5808 u124 124),Z2157,Z2157⟩,⟨(R u53 Z2762 53),Z6860,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z715 15),Z3878,Z7745,(R u15 Z715 15)⟩,⟨Z1498,Z5161,Z1498,Z1498⟩,⟨Z2334,Z6042,Z2334,Z2334⟩,⟨(R u121 Z2942 121),Z7037,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3269 64),Z7238,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z4382 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1803,(R Z5506 u124 124),Z1803,Z1803⟩,⟨Z2487,Z6382,Z2487,Z2487⟩⟩,⟨⟨Z258,Z3560,(R Z7383 u104 104),Z258⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z4793 u14 14) u78 78),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z1986,Z5734,Z1986,Z1986⟩,⟨Z2690,Z6642,Z2690,Z2690⟩⟩,⟨⟨Z523,Z3733,Z7650,Z523⟩,⟨Z1364,(R (R Z4871 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2217,Z5839,Z2217,Z2217⟩,⟨(R u53 Z2817 53),Z6907,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z811,(R (R Z3990 u14 14) u78 78),Z7779,Z811⟩,⟨(R u96 Z1541 96),Z5189,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2374 u14 14),Z6118,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨(R u121 Z2979 121),Z7083,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3351,(R Z7259 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z4558 u106 106),Z1082,Z1082⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6454,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3594,Z7440,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4810 u14 14) u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,(R Z5764 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2724 53),Z6721,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3786,(R Z7674 u104 104),(R u4 Z563 4)⟩,⟨Z1392,(R (R Z4887 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2239,(R Z5861 u124 124),Z2239,Z2239⟩,⟨(R u64 Z2877 64),Z6929,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z882,(R (R Z4022 u14 14) u78 78),Z7813,Z882⟩,⟨(R u87 Z1594 87),Z5383,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u15 Z2410 15),Z6186,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 Z3038 121),Z7129,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3415,Z7290,(R u68 Z165 68)⟩,⟨Z1119,Z4680,Z1119,Z1119⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2607,Z6513,Z2607,Z2607⟩⟩,⟨⟨(R Z384 u104 104),Z3647,Z7502,(R Z384 u104 104)⟩,⟨Z1311,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1311,Z1311⟩,⟨(R u57 Z2100 57),(R Z5785 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2743 117),Z6798,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z619,Z3839,Z7707,Z619⟩,⟨(R Z1444 u124 124),(R (R Z4903 u14 14) u78 78),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2290 u106 106),Z5974,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2926 57),Z6980,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z940 u23 23),Z4126,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5415 u124 124),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2433,Z6238,Z2433,Z2433⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7176,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3221 64),Z7206,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z4314,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1762 u106 106),Z5488,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2465,(R Z6326 u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z213 65),Z3498,Z7344,(R u65 Z213 65)⟩,⟨(R u87 Z1178 87),(R (R Z4764 u14 14) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1968,(R Z5706 u124 124),Z1968,Z1968⟩,⟨Z2667,Z6592,Z2667,Z2667⟩⟩,⟨⟨(R Z461 u14 14),Z3716,Z7608,(R Z461 u14 14)⟩,⟨Z1344,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1344,Z1344⟩,⟨Z2162,(R Z5815 u124 124),Z2162,Z2162⟩,⟨(R u117 Z2782 117),Z6875,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z719 15),Z3882,(R Z7757 u104 104),(R u15 Z719 15)⟩,⟨Z1507,(R Z5169 u124 124),Z1507,Z1507⟩,⟨Z2346,Z6062,Z2346,Z2346⟩,⟨Z2946,Z7042,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3276 64),Z7244,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z4402,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R Z2503 u128 128),Z6402,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3570,Z7388,(R Z276 u78 78)⟩,⟨(R u96 Z1223 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2014,Z5743,Z2014,Z2014⟩,⟨Z2696,(R Z6661 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R Z541 u79 79),Z3739,Z7655,(R Z541 u79 79)⟩,⟨Z1372,(R (R Z4875 u14 14) u78 78),Z1372,Z1372⟩,⟨Z2222,Z5845,Z2222,Z2222⟩,⟨(R u117 Z2834 117),(R Z6911 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z3995 u14 14) u78 78),(R Z7785 u104 104),(R u1 Z823 1)⟩,⟨(R u15 Z1565 15),Z5326,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2388,Z6134,Z2388,Z2388⟩,⟨(R u57 Z3000 57),Z7096,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3357,Z7263,(R u4 Z152 4)⟩,⟨Z1093,(R Z4574 u106 106),Z1093,Z1093⟩,⟨(R u68 Z1853 68),Z5567,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2581,Z6464,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3613,Z7458,(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),(R (R Z4815 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2051,(R Z5770 u106 106),Z2051,Z2051⟩,⟨(R u53 Z2728 53),Z6745,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3799,Z7682,(R u68 Z577 68)⟩,⟨Z1398,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1398,Z1398⟩,⟨Z2243,Z5865,Z2243,Z2243⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6940 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z897,(R (R Z4028 u14 14) u78 78),(R Z7834 u104 104),Z897⟩,⟨(R u96 Z1635 96),Z5396,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u15 Z2414 15),Z6202,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3050 u124 124),Z7134,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3422,(R Z7301 u104 104),(R u68 Z169 68)⟩,⟨Z1124,Z4719,Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z5673,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2622,Z6534,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z395 1),Z3675,(R Z7516 u104 104),(R u1 Z395 1)⟩,⟨Z1325,(R (R Z4843 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z5789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2748 117),(R Z6823 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3858,Z7723,(R (R Z647 u78 78) u79 79)⟩,⟨Z1458,Z5101,Z1458,Z1458⟩,⟨(R (R Z2294 u106 106) u124 124),Z5990,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2930 121),Z6998,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u87 Z948 87),Z4167,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u65 Z1689 65),(R Z5428 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6258,Z2441,Z2441⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7182 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3174 64),Z7190,(R u1 Z8 1)⟩,⟨Z958,Z4181,Z958,Z958⟩,⟨Z1706,Z5457,Z1706,Z1706⟩,⟨(R Z2452 u79 79),Z6274,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3469,Z7315,(R u68 Z174 68)⟩,⟨(R u87 Z1158 87),Z4730,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1935,Z5689,Z1935,Z1935⟩,⟨Z2645,Z6550,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3686,Z7529,(R u65 Z421 65)⟩,⟨Z1330,(R (R Z4848 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2145,Z5797,Z2145,Z2145⟩,⟨(R u53 Z2755 53),Z6830,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z708 15),Z3866,Z7734,(R u15 Z708 15)⟩,⟨Z1473,Z5137,Z1473,Z1473⟩,⟨Z2318,Z6010,Z2318,Z2318⟩,⟨(R u121 Z2935 121),Z7017,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3259 u128 128),Z7227,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z4338,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R Z5496 u124 124),Z1787,Z1787⟩,⟨(R u64 Z2470 64),Z6350,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z228,Z3524,Z7362,Z228⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z4785 u14 14) u78 78),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R Z1974 u104 104),Z5721,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2673,Z6614,Z2673,Z2673⟩⟩,⟨⟨(R Z490 u106 106),Z3724,Z7643,(R Z490 u106 106)⟩,⟨Z1350,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1350,Z1350⟩,⟨Z2198,(R Z5825 u124 124),Z2198,Z2198⟩,⟨(R u117 Z2787 117),Z6890,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z724 15),Z3890,Z7766,(R u15 Z724 15)⟩,⟨(R u96 Z1528 96),Z5179,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2351,Z6086,Z2351,Z2351⟩,⟨(R u57 Z2951 57),Z7050,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3317,Z7250,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4511,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u15 Z290 15),Z3581,Z7421,(R u15 Z290 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z4803 u14 14) u78 78) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2023,(R Z5755 u106 106),Z2023,Z2023⟩,⟨(R Z2713 u124 124),Z6682,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3775,(R Z7661 u104 104),(R u4 Z548 4)⟩,⟨Z1384,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1384,Z1384⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6917,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4008 u14 14) u78 78),Z7792,(R u65 Z843 65)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5369,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2401,Z6154,Z2401,Z2401⟩,⟨(R u57 Z3011 57),Z7119,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3376,(R Z7278 u104 104),(R u4 Z157 4)⟩,⟨Z1108,Z4634,Z1108,Z1108⟩,⟨Z1871,(R Z5581 u124 124),Z1871,Z1871⟩,⟨Z2599,Z6482,Z2599,Z2599⟩⟩,⟨⟨Z358,Z3633,(R Z7477 u104 104),Z358⟩,⟨Z1296,(R (R Z4820 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2056,(R (R Z5776 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u53 Z2736 53),Z6774,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3808,(R Z7691 u104 104),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R (R Z4896 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2264,Z5871,Z2264,Z2264⟩,⟨(R (R Z2911 u104 104) u128 128),Z6949,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z913,(R (R (R Z4038 u14 14) u78 78) u124 124),Z7846,Z913⟩,⟨(R u96 Z1644 96),Z5404,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2419 15),Z6215,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3069 64),Z7148,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3205 u128 128),(R Z7196 u104 104),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4187,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,Z5474,Z1734,Z1734⟩,⟨(R u64 Z2457 64),Z6294,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3475,Z7334,(R u1 Z181 1)⟩,⟨(R u87 Z1165 87),(R (R Z4754 u14 14) u78 78),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1942,Z5694,Z1942,Z1942⟩,⟨Z2649,Z6570,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z428 65),Z3692,Z7542,(R u65 Z428 65)⟩,⟨Z1336,(R (R Z4852 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2152,Z5801,Z2152,Z2152⟩,⟨(R u53 Z2759 53),Z6848,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z712 15),Z3875,Z7738,(R u15 Z712 15)⟩,⟨Z1495,(R (R Z5154 u106 106) u124 124),Z1495,Z1495⟩,⟨Z2322,Z6030,Z2322,Z2322⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3265 64),Z7234,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z4358 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,Z5502,Z1796,Z1796⟩,⟨(R u64 Z2474 64),Z6366,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z251,Z3546,Z7367,Z251⟩,⟨(R Z1208 u32 32),(R (R Z4790 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1982,Z5728,Z1982,Z1982⟩,⟨Z2680,(R Z6630 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z512 15),Z3729,Z7647,(R u15 Z512 15)⟩,⟨Z1355,(R (R Z4868 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2214,Z5833,Z2214,Z2214⟩,⟨(R u53 Z2807 53),Z6903,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z3986 u14 14) u78 78),Z7774,(R u96 Z803 96)⟩,⟨Z1535,Z5186,Z1535,Z1535⟩,⟨Z2359,Z6106,Z2359,Z2359⟩,⟨(R u57 Z2955 57),Z7065,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3331,Z7254,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4542 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z329 u79 79),Z3589,Z7430,(R Z329 u79 79)⟩,⟨Z1256,(R (R Z4807 u14 14) u78 78),Z1256,Z1256⟩,⟨(R Z2027 u104 104),(R Z5759 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2717 u124 124),Z6714,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3782,(R Z7667 u104 104),(R u4 Z557 4)⟩,⟨Z1389,(R (R Z4884 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2236,Z5858,Z2236,Z2236⟩,⟨Z2859,(R Z6926 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z864,(R (R Z4016 u14 14) u78 78),Z7808,Z864⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5379 u106 106) u124 124),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u15 Z2405 15),Z6174,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 Z3015 57),Z7124,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3393,Z7283,(R u68 Z162 68)⟩,⟨Z1115,Z4648,Z1115,Z1115⟩,⟨(R u53 Z1891 53),(R Z5585 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2604,Z6500,Z2604,Z2604⟩⟩,⟨⟨(R u68 Z371 68),Z3642,Z7490,(R u68 Z371 68)⟩,⟨Z1304,(R (R Z4824 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u57 Z2091 57),(R Z5781 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2740 117),Z6789,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z599,Z3833,Z7700,Z599⟩,⟨(R u96 Z1425 96),(R (R Z4900 u14 14) u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2273,Z5962,Z2273,Z2273⟩,⟨(R u57 Z2920 57),Z6975,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z917,(R (R Z4046 u14 14) u78 78),Z917,Z917⟩,⟨(R (R u96 Z1654 96) u128 128),Z5411,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2429,Z6224,Z2429,Z2429⟩,⟨Z3076,Z7164,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3209,Z7200,(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z4310,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z5484,Z1750,Z1750⟩,⟨(R u64 Z2462 64),Z6310,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3493,Z7340,(R u65 Z207 65)⟩,⟨(R u87 Z1174 87),(R (R Z4760 u14 14) u78 78),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨Z2661,Z6582,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3710,Z7600,Z440⟩,⟨Z1340,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1340,Z1340⟩,⟨Z2159,(R Z5811 u124 124),Z2159,Z2159⟩,⟨(R u53 Z2763 53),(R Z6869 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z716 15),Z3879,Z7750,(R u15 Z716 15)⟩,⟨Z1499,Z5163,Z1499,Z1499⟩,⟨Z2342,Z6046,Z2342,Z2342⟩,⟨(R u121 Z2943 121),Z7038,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3270 64),Z7239,(R u65 Z34 65)⟩,⟨Z1018,Z4386,Z1018,Z1018⟩,⟨Z1805,(R Z5507 u124 124),Z1805,Z1805⟩,⟨Z2493,Z6386,Z2493,Z2493⟩⟩,⟨⟨Z264,Z3563,(R Z7384 u104 104),Z264⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z4794 u14 14) u78 78),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z1995,Z5736,Z1995,Z1995⟩,⟨Z2691,Z6646,Z2691,Z2691⟩⟩,⟨⟨Z529,Z3735,Z7652,Z529⟩,⟨Z1367,(R (R Z4872 u14 14) u78 78),Z1367,Z1367⟩,⟨Z2219,(R Z5840 u124 124),Z2219,Z2219⟩,⟨(R u53 Z2818 53),Z6908,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z3992 u14 14) u78 78),(R Z7782 u104 104),(R u1 Z814 1)⟩,⟨Z1544,(R Z5191 u124 124),Z1544,Z1544⟩,⟨Z2376,Z6122,Z2376,Z2376⟩,⟨(R u121 Z2981 121),Z7086,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3352,Z7260,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4561 u106 106),Z1087,Z1087⟩,⟨(R u4 Z1837 4),Z5562,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6455,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z340 4),Z3595,Z7442,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z4811 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,(R Z5766 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2725 53),(R Z6725 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3787,(R Z7675 u104 104),(R u4 Z564 4)⟩,⟨Z1393,(R (R Z4888 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨Z885,(R (R Z4023 u14 14) u78 78),(R Z7818 u104 104),Z885⟩,⟨(R u87 Z1597 87),Z5386,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u15 Z2411 15),Z6189,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 Z3039 121),(R Z7131 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3417,Z7295,(R u68 Z166 68)⟩,⟨Z1121,(R Z4682 u124 124),Z1121,Z1121⟩,⟨(R u117 Z1907 117),(R Z5665 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2608,Z6514,Z2608,Z2608⟩⟩,⟨⟨Z387,Z3649,Z7509,Z387⟩,⟨Z1313,(R (R Z4840 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u57 Z2102 57),(R (R Z5786 u106 106) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2744 117),Z6803,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z644,Z3840,Z7708,Z644⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨(R (R Z2291 u106 106) u124 124),Z5978,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2927 57),Z6982,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z941,Z4130,Z941,Z941⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5416 u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2435,Z6242,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7178,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3228,Z7212,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),Z4322,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1763 u106 106),Z5489,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2466 64),Z6330,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3501,Z7349,(R u65 Z214 65)⟩,⟨(R u87 Z1179 87),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1969,(R Z5710 u106 106),Z1969,Z1969⟩,⟨Z2668,Z6594,Z2668,Z2668⟩⟩,⟨⟨(R Z462 u14 14),Z3718,Z7613,(R Z462 u14 14)⟩,⟨Z1346,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1346,Z1346⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨(R u117 Z2783 117),Z6878,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z720 15),Z3883,Z7759,(R u15 Z720 15)⟩,⟨Z1509,Z5171,Z1509,Z1509⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u57 Z2947 57),Z7043,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3278 64),Z7245,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z4406,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,Z5534,Z1815,Z1815⟩,⟨(R (R Z2504 u104 104) u128 128),Z6406,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z277,Z3574,Z7389,Z277⟩,⟨Z1224,(R (R Z4798 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨Z2698,(R Z6662 u104 104),Z2698,Z2698⟩⟩,⟨⟨Z543,Z3741,Z7656,Z543⟩,⟨Z1373,(R (R Z4876 u14 14) u78 78),Z1373,Z1373⟩,⟨Z2223,(R Z5847 u124 124),Z2223,Z2223⟩,⟨(R u117 Z2835 117),Z6912,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z3996 u14 14) u78 78),Z7787,(R u1 Z825 1)⟩,⟨Z1566,Z5333,Z1566,Z1566⟩,⟨(R (R Z2396 u78 78) u106 106),Z6138,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 Z3001 57),Z7098,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3359,Z7268,(R u4 Z153 4)⟩,⟨Z1095,(R (R Z4578 u106 106) u124 124),Z1095,Z1095⟩,⟨(R u68 Z1854 68),Z5568,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2582,(R Z6470 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3620,Z7459,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,(R Z5772 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2729 53),Z6754,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3801,Z7683,(R u68 Z580 68)⟩,⟨Z1409,(R (R Z4892 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2245,(R Z5866 u124 124),Z2245,Z2245⟩,⟨(R Z2907 u128 128),Z6942,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z899,(R (R Z4032 u14 14) u78 78),(R Z7837 u104 104),Z899⟩,⟨(R u96 Z1637 96),Z5398,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨(R u64 Z3057 64),Z7135,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3424,Z7302,(R u68 Z170 68)⟩,⟨Z1125,(R Z4722 u124 124),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z5681,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,Z6538,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3677,Z7522,(R u1 Z398 1)⟩,⟨Z1326,(R (R Z4844 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z5792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2751 117),Z6825,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3859,Z7724,(R (R Z648 u78 78) u79 79)⟩,⟨Z1469,Z5108,Z1469,Z1469⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨(R u121 Z2931 121),Z7004,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u87 Z950 87),Z4171,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u65 Z1692 65),Z5430,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,Z6260,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7183,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37210 ok37210)
