import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s13908 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015861212676192) (lf 155653) (lf 155653)) (lf 12416606373) (lf 53332287299617) (lf 139647037456412)) (node (node (lf 9664831620) (lf 6936669407425293664276) (lf 9664831620) (lf 9664831620)) (lf 8523341871) (lf 8121131109) (lf 95665833492508)) (node (lf 14563877013) (lf 15638077641) (lf 3227913) (lf 8264961095818015064110)) (node (lf 88859811084653856798556166) (lf 103972048137830297584074776) (lf 3375437) (lf 1144027563506122828))) (node (node (node (lf 172037) (lf 846761398985261082) (lf 172037) (lf 172037)) (lf 34638441930775) (lf 108203214782563847118798918) (lf 95666572329006)) (node (node (lf 5436219409) (lf 8117504222524730900500) (lf 5436219409) (lf 5436219409)) (lf 4228358177) (lf 16712130775) (lf 113258019799068)) (node (lf 51129237069845) (lf 43435743043599) (lf 3211543) (lf 1008901982364893230)) (node (lf 7046766629) (lf 14832853147) (lf 3440987) (lf 8265123242996786741326))) (node (node (node (lf 204805) (lf 6936642381429482881036) (lf 204805) (lf 204805)) (lf 136901614297241) (lf 909387) (lf 119855828140122)) (node (node (lf 10403094675) (lf 8117504225823265783834) (lf 10403094675) (lf 10403094675)) (lf 97926681079912863791333380) (lf 136904835801273) (lf 1144037459110920220)) (node (lf 10805797015) (lf 6107619411) (lf 3211559) (lf 9371927874227233570870)) (node (lf 3020251147) (lf 53332555702301) (lf 3359083) (lf 1117015860944044116))) (node (node (node (lf 1384601) (lf 8117360102938608271372) (lf 1384601) (lf 1384601)) (lf 4094124061) (lf 958547) (lf 139646433460229)) (node (node (lf 1677910037) (lf 8117540257918819696672) (lf 1677910037) (lf 1677910037)) (lf 5436416071) (lf 1040509) (lf 1144027563506122796)) (node (lf 1318945) (lf 16577667287) (lf 3440955) (lf 9371909862027747311674)) (node (lf 104465417232526) (lf 1843407) (lf 3416479) (lf 9372062999808240975958)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347764326500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16443220153) (lf 15101272273) (lf 117656670355500)) (node (node (lf 11745239183) (lf 6493974571253223391252) (lf 11745239183) (lf 11745239183)) (lf 69823216672815) (lf 7852564565) (lf 1144014369366392860)) (node (lf 1269787) (lf 6107537483) (lf 3178765) (lf 837765196524503086)) (node (lf 127005875364007) (lf 1008925627905540248) (lf 3457359) (lf 139646433132620))) (node (node (node (lf 1220741) (lf 846773493613166640) (lf 1220741) (lf 1220741)) (lf 105015777091735) (lf 135255501365414) (lf 100064618840118)) (node (node (lf 14026940559) (lf 6789122479731647971354) (lf 14026940559) (lf 14026940559)) (lf 4228259873) (lf 17114783927) (lf 8322187292)) (node (lf 18143888187405) (lf 114912858267791) (lf 3326231) (lf 1144009971320455214)) (node (lf 11342766245) (lf 68725987057755) (lf 3318163) (lf 1008919574550937678))) (node (node (node (lf 598041) (lf 5903651734897633214476) (lf 598041) (lf 598041)) (lf 94905178124558541550665770) (lf 614443) (lf 123154363023456)) (node (node (lf 14161207443) (lf 8117360113933724549152) (lf 14161207443) (lf 14161207443)) (lf 1630279) (lf 9187586568371679461560) (lf 136347764326428)) (node (lf 1319063) (lf 51133264076821) (lf 3326247) (lf 1144014369366769718)) (node (lf 11068316686594672508940) (lf 68725718556701) (lf 3506539) (lf 136347764326484))) (node (node (node (lf 1138699) (lf 7010609501709550452748) (lf 1138699) (lf 1138699)) (lf 68723570860061) (lf 974899) (lf 102258474057756)) (node (node (lf 2214797333) (lf 7010591507102250238000) (lf 2214797333) (lf 2214797333)) (lf 7047028805) (lf 1024097) (lf 119855089664044)) (node (lf 123156108083344) (lf 135804250415255) (lf 3350935) (lf 8486511182484352008250)) (node (lf 3288719405) (lf 1794255) (lf 3539325) (lf 1008926171620704346)))) (node (node (node (node (lf 1204363) (lf 1144040757646032998) (lf 1204363) (lf 1204363)) (lf 12684927125) (lf 123709890896033) (lf 139646903238700)) (node (node (lf 2214731791) (lf 7969714097152671875092) (lf 2214731791) (lf 2214731791)) (lf 12819325103) (lf 8121147447) (lf 113254932774940)) (node (lf 12550627467) (lf 51132727140365) (lf 3244303) (lf 1008901980485746734)) (node (lf 8486322024707362447494) (lf 1117015867454455960) (lf 3490133) (lf 123153624596556))) (node (node (node (lf 188423) (lf 891816086956720188) (lf 188423) (lf 188423)) (lf 135801968320663) (lf 13282128667113555558440) (lf 139646903238732)) (node (node (lf 11879587985) (lf 7969714100451206758426) (lf 11879587985) (lf 11879587985)) (lf 466993) (lf 66528306077785) (lf 1144031961552699420)) (node (lf 51129505521677) (lf 53331750412365) (lf 3178785) (lf 927841587118587958)) (node (lf 11879653541) (lf 51133398294557) (lf 3457381) (lf 9372062995410194464846))) (node (node (node (lf 1253511) (lf 8117261023746805940236) (lf 1253511) (lf 1253511)) (lf 94905178124557991190806554) (lf 7449927727) (lf 139646903238756)) (node (node (lf 83572884127876) (lf 7674692299359418548256) (lf 83572884127876) (lf 83572884127876)) (lf 98531217821732469624815622) (lf 1040507) (lf 1144009971319816236)) (node (lf 1269911) (lf 102762974726246480931749908) (lf 3359023) (lf 102262903504954)) (node (lf 26941189316623) (lf 15034196186) (lf 3359091) (lf 981902374833176662))) (node (node (node (lf 9597722763) (lf 8117450174931155845132) (lf 9597722763) (lf 9597722763)) (lf 68723570745373) (lf 111830139851395718072385586) (lf 837765192095219740)) (node (node (lf 5972959257) (lf 8117423177522647384120) (lf 5972959257) (lf 5972959257)) (lf 13490512069) (lf 3260675) (lf 123153624596524)) (node (lf 97867676287139) (lf 16577650839) (lf 3227973) (lf 1144016568390025274)) (node (lf 3959873587) (lf 2089167) (lf 3441023) (lf 9371981937213971415130)))) (node (node (node (node (lf 1597587) (lf 846753702403866636) (lf 1597587) (lf 1597587)) (lf 1098979476094877844) (lf 811075) (lf 981880385204600878)) (node (node (lf 3288473613) (lf 7674692292762348781588) (lf 3288473613) (lf 3288473613)) (lf 140200551833775) (lf 7986798679) (lf 6711509020)) (node (lf 33537319477275) (lf 12249052438445024641036) (lf 3195157) (lf 8265123225404600696878)) (node (lf 3825541159) (lf 12765696388745191309338) (lf 3277145) (lf 1008919572671791182))) (node (node (node (lf 1237127) (lf 1044938474623098940) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 16712016103) (lf 136348368306260)) (node (node (lf 1543675923) (lf 7010609509406131847194) (lf 1543675923) (lf 1543675923)) (lf 13356277955) (lf 66527500640313) (lf 123152013983772)) (node (lf 51131384569877) (lf 14027448465) (lf 3178789) (lf 8486466144289054965814)) (node (lf 15637815465) (lf 53332555767885) (lf 3457383) (lf 1008926169741606996))) (node (node (node (lf 1646725) (lf 7010483400919983849484) (lf 1646725) (lf 1646725)) (lf 103366643826842) (lf 1712305) (lf 136347764326405)) (node (node (lf 10256777044238889312262) (lf 7674728328156437577760) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8486466154191170060422) (lf 2089087) (lf 1008908577555300396)) (node (lf 1237135) (lf 12618104419557713788950) (lf 3522871) (lf 1008908577555513402)) (node (lf 91277957943849737030778894) (lf 15101288663) (lf 3449251) (lf 1008923972597448790))) (node (node (node (lf 80999653353768227677749252) (lf 8117360104038119899150) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4228341807) (lf 2023603) (lf 981880382318559260)) (node (node (lf 12416393367) (lf 8560280146579838173246) (lf 12416393367) (lf 12416393367)) (lf 14027399365) (lf 3547567) (lf 136347764326444)) (node (lf 92370051022980) (lf 53332287348821) (lf 3211591) (lf 9372062984415078187066)) (node (lf 1532083) (lf 53332555800609) (lf 123154362794012) (lf 1117015860944076896))))) (node (node (node (node (node (lf 155659) (lf 9372063005305799114848) (lf 155659) (lf 155659)) (lf 12416606357) (lf 6510288929) (lf 95666437472300)) (node (node (lf 1171471) (lf 7010456383720266088468) (lf 1171471) (lf 1171471)) (lf 34638576148527) (lf 8121131093) (lf 1144009971319816220)) (node (lf 12416458905) (lf 15638143177) (lf 3260681) (lf 819750798014988334)) (node (lf 88859811120682653817520134) (lf 136904298930377) (lf 3440973) (lf 119852807913548))) (node (node (node (lf 303109) (lf 846764697520144416) (lf 303109) (lf 303109)) (lf 31339772698647) (lf 108203214782563297027211302) (lf 1144009971790233646)) (node (node (lf 9731956877) (lf 8117288050842128351254) (lf 9731956877) (lf 9731956877)) (lf 4228325425) (lf 16712130743) (lf 1144027563506122780)) (node (lf 33537051025421) (lf 12322920481182758551622) (lf 3227927) (lf 9371954891426951331886)) (node (lf 3825606697) (lf 120960977617050) (lf 3473755) (lf 981897976786665550))) (node (node (node (lf 204817) (lf 7010429357724455305228) (lf 204817) (lf 204817)) (lf 16711622825) (lf 909355) (lf 1144034161046044762)) (node (node (lf 12013707411) (lf 8117315077937450762272) (lf 12013707411) (lf 12013707411)) (lf 97926681115941660810297348) (lf 1121531563521933528) (lf 8322318364)) (node (lf 1319067) (lf 14430134467) (lf 3227943) (lf 9150593966940080570422)) (node (lf 3959808043) (lf 68725987057693) (lf 3391851) (lf 123153624596564))) (node (node (node (lf 1646745) (lf 7010591487311040937996) (lf 1646745) (lf 1646745)) (lf 8389107771) (lf 958515) (lf 139646903238780)) (node (node (lf 2214797335) (lf 8117423166527531106340) (lf 2214797335) (lf 2214797335)) (lf 5973286983) (lf 1040505) (lf 117656066375724)) (node (lf 2214830105) (lf 14564384919) (lf 3473723) (lf 8265123232001670463546)) (node (lf 104465350049934) (lf 2089185) (lf 3441021) (lf 1144031961553010774)))) (node (node (node (node (lf 1138821) (lf 1144050653250650212) (lf 1138821) (lf 1138821)) (lf 12416491669) (lf 15101272225) (lf 126452763508780)) (node (node (lf 7600842263877932630150) (lf 6936696429023057936404) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 105015911309487) (lf 2040053) (lf 1008908577555300380)) (node (lf 50031738724379) (lf 6107553867) (lf 3244301) (lf 9371783754641110941742)) (node (lf 6715398561535624495238) (lf 1117015867454570648) (lf 3244369) (lf 1008926169741606988))) (node (node (node (lf 1351813) (lf 846777891659677752) (lf 1351813) (lf 1351813)) (lf 101717107859607) (lf 135255433986214) (lf 1008908580038639674)) (node (node (lf 10805715085) (lf 6936696432321592819738) (lf 10805715085) (lf 10805715085)) (lf 516145) (lf 16577781943) (lf 139646433132572)) (node (lf 33537319477269) (lf 13893165199) (lf 3277083) (lf 8264979114614571089974)) (node (lf 11879653543) (lf 53332555816989) (lf 3514795) (lf 9371954909019137376334))) (node (node (node (lf 598057) (lf 6493947545257412608012) (lf 598057) (lf 598057)) (lf 94905178124558541550665754) (lf 13355992208999971373098) (lf 1144037459580928096)) (node (node (lf 10182728842672787832836) (lf 7010591498306157215776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 56630687948871) (lf 1121531562716496056) (lf 1144050653250650140)) (node (lf 1319055) (lf 48933972254741) (lf 3375405) (lf 1035927978175676470)) (node (lf 11068316684945203691532) (lf 68725718491165) (lf 3539307) (lf 1144050653250650196))) (node (node (node (lf 1006739467) (lf 7231970430594467725324) (lf 1006739467) (lf 1006739467)) (lf 4094009373) (lf 811091) (lf 8321859612)) (node (node (lf 3825410069) (lf 8117414165925346115632) (lf 3825410069) (lf 3825410069)) (lf 5973352521) (lf 991329) (lf 1144034160575987756)) (node (lf 2617548835) (lf 14430134423) (lf 3547567) (lf 9150593969139103825978)) (node (lf 11879702697) (lf 2089179) (lf 3359103) (lf 9371954915616207143002)))) (node (node (node (node (lf 1335435) (lf 1144050653250683000) (lf 1335435) (lf 1335435)) (lf 846777896962130068) (lf 123709622460577) (lf 819750798618968110)) (node (node (lf 3288473615) (lf 8117288049742616723476) (lf 3288473615) (lf 3288473615)) (lf 140200551866543) (lf 8523800679) (lf 5637767196)) (node (lf 14698373275) (lf 51132458639373) (lf 3293455) (lf 1144009971320127534)) (node (lf 1384489) (lf 1794139) (lf 3424599) (lf 1144037459110920268))) (node (node (node (lf 319495) (lf 936852083230507068) (lf 319495) (lf 319495)) (lf 9076653869361651925158) (lf 108807751456828358694338600) (lf 113258624155726)) (node (node (lf 14027071633) (lf 8117288053041151606810) (lf 14027071633) (lf 14027071633)) (lf 466977) (lf 8121032793) (lf 1008926169741606940)) (node (lf 51131384602653) (lf 44535523155985) (lf 3211553) (lf 9371873831031705026614)) (node (lf 12416524453) (lf 68725718605901) (lf 3506533) (lf 1144027563506499662))) (node (node (node (lf 1187973) (lf 6493974566855176880140) (lf 1187973) (lf 1187973)) (lf 105016045559963) (lf 8523735119) (lf 139647037456484)) (node (node (lf 1237015) (lf 7969840204539308245024) (lf 1237015) (lf 1237015)) (lf 98531217821735768226848774) (lf 1007707) (lf 1008906378532012076)) (node (lf 12819062927) (lf 1761367) (lf 3408175) (lf 8265069188806141919290)) (node (lf 34637904994319) (lf 15034196186) (lf 3391859) (lf 9371927891819419615318))) (node (node (node (lf 10403029131) (lf 8117504218126684389388) (lf 10403029131) (lf 10403029131)) (lf 1548474) (lf 2023669) (lf 927837185984806940)) (node (node (lf 5973155865) (lf 8117423179721670639676) (lf 5973155865) (lf 5973155865)) (lf 14027399367) (lf 3293443) (lf 1144037459110920236)) (node (lf 55528357437477) (lf 135804116066455) (lf 3293509) (lf 1035930177198932026)) (node (lf 3691405347) (lf 1144037465285902542) (lf 3473791) (lf 1117012562677792858)))) (node (node (node (node (lf 1597603) (lf 846754801915494414) (lf 1597603) (lf 1597603)) (lf 1098981675118133396) (lf 811043) (lf 95666437914670)) (node (node (lf 5435957261) (lf 8117414150532183326740) (lf 5435957261) (lf 5435957261)) (lf 17114325175) (lf 7986667575) (lf 8322121756)) (node (lf 51129505521691) (lf 12249052440094493409292) (lf 3277077) (lf 981880384600621102)) (node (lf 7046766631) (lf 104576584816600607743361050) (lf 3342681) (lf 1144027563506171982))) (node (node (node (lf 1368199) (lf 6936615359831718608908) (lf 1368199) (lf 1368199)) (lf 3825655849) (lf 136904835915977) (lf 8926494804)) (node (node (lf 1812111379) (lf 7674692296060883664922) (lf 1812111379) (lf 1812111379)) (lf 14161600707) (lf 136905775456473) (lf 1035951066443415580)) (node (lf 51131384569869) (lf 1008921229322158224) (lf 3195173) (lf 963870384137617462)) (node (lf 15637881001) (lf 68725987057749) (lf 3539303) (lf 119855089664084))) (node (node (node (lf 1253521) (lf 7231844329804901122060) (lf 1253521) (lf 1253521)) (lf 104466155454618) (lf 15638077617) (lf 136348368339064)) (node (node (lf 12282175639) (lf 8117450185926272122912) (lf 12282175639) (lf 12282175639)) (lf 8486466157489772093574) (lf 14093884496544902529086) (lf 102262903357484)) (node (lf 1564823) (lf 12618104419007622332438) (lf 3309881) (lf 102262903570490)) (node (lf 105015240155303) (lf 17114603739) (lf 3187075) (lf 9371954913417183887446))) (node (node (node (lf 81000833945388945089052676) (lf 8117423154432903200782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 8523341883) (lf 135256306499762) (lf 1008901980485435420)) (node (node (lf 14563877015) (lf 8117540284307098763344) (lf 14563877015) (lf 14563877015)) (lf 14564270277) (lf 3383707) (lf 1144050653250650156)) (node (lf 1368103) (lf 66526426882133) (lf 3227975) (lf 1144016568390221882)) (node (lf 1466531) (lf 6510321745) (lf 8926494748) (lf 123153624629344))))) (node (node (node (node (node (lf 286731) (lf 1144037459111149664) (lf 286731) (lf 286731)) (lf 12685090981) (lf 6510223393) (lf 100064484048940)) (node (node (lf 9961448974183116652550) (lf 7674539170375017906196) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 69823216705591) (lf 8389566565) (lf 1008906378532012060)) (node (lf 14563942553) (lf 5302231115) (lf 3293449) (lf 9371765740242601426990)) (node (lf 88859811120685952352403462) (lf 136904298930329) (lf 3457357) (lf 123151745450060))) (node (node (node (lf 565253) (lf 846766896543399972) (lf 565253) (lf 565253)) (lf 34638307581975) (lf 128108608413863) (lf 1008906381015384118)) (node (node (lf 10805715087) (lf 8117423158830949711894) (lf 10805715087) (lf 10805715087)) (lf 4228325409) (lf 17114783975) (lf 119852807913500)) (node (lf 51129237069837) (lf 12322920480632667160590) (lf 3277079) (lf 1116988373421981742)) (node (lf 7046832169) (lf 53332555817045) (lf 3490139) (lf 9371927887421373104206))) (node (node (node (lf 598033) (lf 7674512144379207122956) (lf 598033) (lf 598033)) (lf 16711622809) (lf 811083) (lf 1144034161180262490)) (node (node (lf 14161191059) (lf 6789194540624220913696) (lf 14161191059) (lf 14161191059)) (lf 109964384813188) (lf 1121531563521933496) (lf 139646433263644)) (node (lf 10805764239) (lf 14430134419) (lf 3260711) (lf 1008906380411404342)) (node (lf 24741897609229) (lf 68725718556749) (lf 3441003) (lf 1144037459110920276))) (node (node (node (lf 1646761) (lf 7231952416195958210572) (lf 1646761) (lf 1646761)) (lf 33539064438813) (lf 974947) (lf 139646433460231)) (node (node (lf 3825410071) (lf 8117360117232259432486) (lf 3825410071) (lf 3825410071)) (lf 5436416069) (lf 1040481) (lf 1144031961552699436)) (node (lf 6509830173) (lf 135804250415303) (lf 3506491) (lf 981886981670387770)) (node (lf 1450033) (lf 14698602703) (lf 3473789) (lf 8486511200076538052698)))) (node (node (node (node (lf 1335429) (lf 139646433460324) (lf 1335429) (lf 1335429)) (lf 16443187365) (lf 123709890961617) (lf 136348368306220)) (node (node (lf 1187857) (lf 7010483405318030360596) (lf 1187857) (lf 1187857)) (lf 12819325111) (lf 8523817079) (lf 102262903357468)) (node (lf 10404224881745549475850) (lf 51132727140421) (lf 3162383) (lf 927837189072076846)) (node (lf 8486285992611741450374) (lf 1117012018962432152) (lf 3424597) (lf 119855089664076))) (node (node (node (lf 1613957) (lf 855787289937690684) (lf 1613957) (lf 1613957)) (lf 135802102669479) (lf 1908841) (lf 102263642095674)) (node (node (lf 11879456909) (lf 7010483408616565243930) (lf 11879456909) (lf 11879456909)) (lf 516129) (lf 16577650871) (lf 1008923970718318620)) (node (lf 51129505521685) (lf 114363102445710) (lf 3375389) (lf 837769594571014198)) (node (lf 12416524455) (lf 51133398294605) (lf 3375461) (lf 1035941172315209806))) (node (node (node (lf 79791760605869320014184452) (lf 6789095450437302304780) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 94905178124558541550600218) (lf 8523735143) (lf 1144037459715145824)) (node (node (lf 83418980732527781374738436) (lf 8117396142730743578656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 98530627489893313900199942) (lf 1121530463204868280) (lf 139646433460252)) (node (lf 1564833) (lf 51132995510293) (lf 3457325) (lf 1116992771468492854)) (node (lf 1433647) (lf 15034196186) (lf 3285391) (lf 139646433460308))) (node (node (node (lf 1812045835) (lf 8117414146134136815628) (lf 1812045835) (lf 1812045835)) (lf 8389107757) (lf 811059) (lf 139646432804892)) (node (node (lf 5972893717) (lf 8117423173124600873008) (lf 5972893717) (lf 5972893717)) (lf 7047094345) (lf 3162371) (lf 123152013983788)) (node (lf 11208532131) (lf 118211661586583) (lf 3178821) (lf 1008908579434659898)) (node (lf 11879702673) (lf 1761487) (lf 3383707) (lf 1144034160576069722)))) (node (node (node (node (lf 1597579) (lf 792710506875322380) (lf 1597579) (lf 1597579)) (lf 1098981675520901284) (lf 827491) (lf 837765197128482862)) (node (node (lf 5435957263) (lf 8117360107336654782484) (lf 5435957263) (lf 5435957263)) (lf 17114325179) (lf 8523800663) (lf 119852807847964)) (node (lf 18143888236565) (lf 12249052440094493458500) (lf 3326223) (lf 963865986091106350)) (node (lf 2751782949) (lf 12765696388745191374922) (lf 3178841) (lf 136347764326476))) (node (node (node (lf 581639) (lf 972880880249536572) (lf 581639) (lf 581639)) (lf 9076653869361651925142) (lf 13282196222757367775272) (lf 113258758373454)) (node (node (lf 14027202705) (lf 8117360110635189665818) (lf 14027202705) (lf 14027202705)) (lf 401441) (lf 8121032761) (lf 119855089664028)) (node (lf 33537050976269) (lf 12396644407632502259728) (lf 3244321) (lf 1008906378532257846)) (node (lf 15637749925) (lf 51133398229021) (lf 3408231) (lf 117656066375764))) (node (node (node (lf 1253509) (lf 6789122472035066576908) (lf 1253509) (lf 1253509)) (lf 104466222637234) (lf 8523735087) (lf 126452763689062)) (node (node (lf 10256632912558071889926) (lf 8117414157129253093408) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 7896134315035445444742) (lf 1007675) (lf 100063880069164)) (node (lf 1269903) (lf 48934106488855) (lf 3457327) (lf 927843786141843514)) (node (lf 34637770711055) (lf 1810650) (lf 3424627) (lf 8486511197877514797142))) (node (node (node (lf 42334217707533) (lf 8117288046444081840142) (lf 42334217707533) (lf 42334217707533)) (lf 1564735) (lf 2007219) (lf 95663149137948)) (node (node (lf 10268893333) (lf 7969930291925018607676) (lf 10268893333) (lf 10268893333)) (lf 14564270279) (lf 3416479) (lf 8322318380)) (node (lf 88255274378863047984037892) (lf 9076770979996205891734) (lf 3342661) (lf 9371981919621785370682)) (node (lf 3691405331) (lf 1843297) (lf 3506559) (lf 9372063002007264231514)))) (node (node (node (node (lf 7158066364012550996100) (lf 846758100450377748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098981675520786580) (lf 13134604255219359170628) (lf 1116988374025961518)) (node (node (lf 3288604689) (lf 8117423157731438084116) (lf 3288604689) (lf 3288604689)) (lf 17114325167) (lf 17114800375) (lf 139646433067036)) (node (lf 15944730714125) (lf 1695823) (lf 3326229) (lf 9371927869829187059758)) (node (lf 3288670245) (lf 12765696388194831515674) (lf 3359067) (lf 963883578277150798))) (node (node (node (lf 1630343) (lf 5682263784414951669772) (lf 1630343) (lf 1630343)) (lf 11511308765289750265880) (lf 16712016073) (lf 139646903238740)) (node (node (lf 1812127763) (lf 8117414153830718210074) (lf 1812127763) (lf 1812127763)) (lf 55530505150531) (lf 136905775325369) (lf 1117015860944044060)) (node (lf 85837127663781805736280076) (lf 5839167571) (lf 3309861) (lf 8265123229802647207990)) (node (lf 3154485291) (lf 53332555767837) (lf 3309929) (lf 1144034160575987796))) (node (node (node (lf 1384593) (lf 7674566187574735667212) (lf 1384593) (lf 1384593)) (lf 1548349) (lf 15570960560) (lf 136347764326407)) (node (node (lf 7896026202252887867526) (lf 7969930276531855818784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1646665) (lf 17114783935) (lf 1008919572671741996)) (node (lf 1564815) (lf 14564384979) (lf 3359035) (lf 8265105217603160948794)) (node (lf 97318524477583) (lf 1843419) (lf 3219847) (lf 1144031961552814166))) (node (node (node (lf 79174300680324) (lf 5903651739295679725588) (lf 79174300680324) (lf 79174300680324)) (lf 4228309039) (lf 2007157) (lf 95664222879772)) (node (lf 10805780629) (lf 15638012101) (lf 3178761) (lf 139646433460268)) (node (lf 56628540203047) (lf 66526963769429) (lf 3260743) (lf 981897974504865868)) (node (lf 12550856883) (lf 6510321697) (lf 9060712476) (lf 9150621011627589025888))))) (node (node (node (node (node (lf 286739) (lf 1144040757645852772) (lf 286739) (lf 286739)) (lf 12685090965) (lf 15101305041) (lf 113258623778860)) (node (node (lf 9961593089371192508422) (lf 8117261028144852451348) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 69823216705583) (lf 8389566549) (lf 100063880069148)) (node (lf 14564139161) (lf 5167996995) (lf 3326217) (lf 8264979110216524578862)) (node (lf 127005338443943) (lf 1117015867454570696) (lf 3490125) (lf 8322187340))) (node (node (node (lf 1155205) (lf 846767996055027750) (lf 1155205) (lf 1155205)) (lf 93696104730989123407855654) (lf 135255501365446) (lf 100064484622390)) (node (node (lf 11879456911) (lf 6493974574551758274586) (lf 11879456911) (lf 11879456911)) (lf 516153) (lf 17114783959) (lf 123151745450012)) (node (lf 51131384569883) (lf 14027448519) (lf 3293463) (lf 9372062977818008420398)) (node (lf 7046897705) (lf 53332555817037) (lf 3539291) (lf 9150593980134220103758))) (node (node (node (lf 335897) (lf 8117234002149041668108) (lf 335897) (lf 335897)) (lf 1116994424628641944) (lf 811051) (lf 1035951068523839584)) (node (node (lf 12013723795) (lf 7010555469509138186272) (lf 12013723795) (lf 12013723795)) (lf 13423386756) (lf 1121531563521802424) (lf 126452159528988)) (node (lf 12819112087) (lf 51133264076869) (lf 3309863) (lf 9371954895824997842998)) (node (lf 26941055082509) (lf 51132995575837) (lf 3457387) (lf 8322318420))) (node (node (node (lf 7379454317793767374980) (lf 8117396131735627300876) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 68723570860077) (lf 974931) (lf 139647037456508)) (node (node (lf 5972893719) (lf 8117423167627042734118) (lf 5972893719) (lf 5972893719)) (lf 5973286981) (lf 1024121) (lf 1008926169741606956)) (node (lf 10625756950164750401552) (lf 119311441649815) (lf 3522875) (lf 9371927876426256826426)) (node (lf 26941189365801) (lf 1794263) (lf 3506557) (lf 9150593986731289870426)))) (node (node (node (node (lf 1138823) (lf 1117019159747559526) (lf 1138823) (lf 1138823)) (lf 16443187349) (lf 123709890961569) (lf 8926494764)) (node (node (lf 1140973581) (lf 7674566191972782178324) (lf 1140973581) (lf 1140973581)) (lf 140200551866551) (lf 8121147479) (lf 1144016568389681180)) (node (lf 12550627475) (lf 44535388872717) (lf 3211535) (lf 9371873826633658515502)) (node (lf 8486322021408760414342) (lf 9150593986187843141784) (lf 3473749) (lf 1144034160575987788))) (node (node (node (lf 122887) (lf 882808887701962812) (lf 122887) (lf 122887)) (lf 105015642742935) (lf 66527500755045) (lf 8926494796)) (node (node (lf 14026940557) (lf 7674566195271317061658) (lf 14026940557) (lf 14026940557)) (lf 4094107697) (lf 2039929) (lf 117656066375708)) (node (lf 33537319477261) (lf 1712209) (lf 3522845) (lf 9371783759039157452854)) (node (lf 15637749927) (lf 68725718605909) (lf 3424613) (lf 1117005965608026190))) (node (node (node (lf 1187975) (lf 6936669403027247153164) (lf 1187975) (lf 1187975)) (lf 94905178115550791936065562) (lf 7449927759) (lf 8926494820)) (node (node (lf 10182981044251920580612) (lf 7010609512704666730528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 98531217785703672605851654) (lf 1024123) (lf 1008901980485435436)) (node (lf 10403111055) (lf 102762974726248130400632900) (lf 3522861) (lf 1144014369366966326)) (node (lf 34637904994343) (lf 15034196186) (lf 3482023) (lf 8265123247394833252438))) (node (node (node (lf 1812062219) (lf 8117423153333391573004) (lf 1812062219) (lf 1812062219)) (lf 8389107741) (lf 679987) (lf 819750793317302300)) (node (node (lf 3825475609) (lf 8117414170323392626744) (lf 3825475609) (lf 3825475609)) (lf 7047159881) (lf 3195139) (lf 1117015860944044076)) (node (lf 12013854883) (lf 14430036119) (lf 3195205) (lf 9371954898024021098554)) (node (lf 97318457376912) (lf 2089175) (lf 3408255) (lf 1035947769384976474)))) (node (node (node (node (lf 1335443) (lf 792710508485935116) (lf 1335443) (lf 1335443)) (lf 1098981675520901268) (lf 843875) (lf 963865986695086126)) (node (node (lf 2214731789) (lf 7010609506107596963860) (lf 2214731789) (lf 2214731789)) (lf 12819292335) (lf 8523800631) (lf 123151745384476)) (node (lf 18143888236557) (lf 12249052440094493458444) (lf 3178773) (lf 9371909855430677545006)) (node (lf 3288670247) (lf 12765696388745191374874) (lf 3227993) (lf 139646433460300))) (node (node (node (lf 1171591) (lf 990895278759051324) (lf 1171591) (lf 1171591)) (lf 9076626847213796245654) (lf 13282196222757233557544) (lf 123154228576340)) (node (node (lf 1204243) (lf 8117396139432208695322) (lf 1204243) (lf 1204243)) (lf 4765294659) (lf 8120901689) (lf 1144034160575987740)) (node (lf 51129237020685) (lf 15101206735) (lf 3277089) (lf 8265105215404137693238)) (node (lf 12416589993) (lf 68725718605853) (lf 3424615) (lf 1144031961552699476))) (node (node (node (lf 1384581) (lf 6936696424625011425292) (lf 1384581) (lf 1384581)) (lf 855787295844221082) (lf 7449731119) (lf 126452897906790)) (node (node (lf 10256777027746147745798) (lf 8117423164328507850784) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8486430125394151096454) (lf 14020088513050675216444) (lf 1144014369366392876)) (node (lf 1564827) (lf 12618104419557713788998) (lf 3522863) (lf 9371873833230728282170)) (node (lf 91277957943850287122169894) (lf 1835229) (lf 3252619) (lf 9150593984532266614870))) (node (node (node (lf 42334217805837) (lf 8117315068041846112270) (lf 42334217805837) (lf 42334217805837)) (lf 4228341815) (lf 2023635) (lf 963865983540641820)) (node (node (lf 10805780631) (lf 8117540274411494113342) (lf 10805780631) (lf 10805780631)) (lf 15638012103) (lf 3514795) (lf 139646433263660)) (node (lf 10773348921001831055364) (lf 1777753) (lf 3162439) (lf 1116994970491748410)) (node (lf 1499315) (lf 6510321753) (lf 3539327) (lf 1144034160576266330)))) (node (node (node (node (lf 106501) (lf 846759199962005526) (lf 106501) (lf 106501)) (lf 1499191) (lf 13134604253569890156580) (lf 95666438111278)) (node (node (lf 5436088337) (lf 7969930269934786052116) (lf 5436088337) (lf 5436088337)) (lf 1144019321196298414) (lf 16712130791) (lf 1008919572671741980)) (node (lf 33537051025429) (lf 44535523106831) (lf 3162391) (lf 9150593962542034059310)) (node (lf 3825541157) (lf 14832853203) (lf 3391835) (lf 9371909873022863589454))) (node (node (node (lf 204807) (lf 5903624713299868942348) (lf 204807) (lf 204807)) (lf 16711622839) (lf 16712016041) (lf 117656804884566)) (node (node (lf 10134659219) (lf 7969930273233320935450) (lf 10134659219) (lf 10134659219)) (lf 55531042086981) (lf 136905641107641) (lf 123153624596508)) (node (lf 85837127663780156267462668) (lf 6107603027) (lf 3162407) (lf 981884782647132214)) (node (lf 3959791659) (lf 68725987057741) (lf 3342697) (lf 123152013983828))) (node (node (node (lf 1646737) (lf 8117288045344570212364) (lf 1646737) (lf 1646737)) (lf 4094124077) (lf 958563) (lf 1144050653720461432)) (node (node (lf 1253401) (lf 8117504229121800667168) (lf 1253401) (lf 1253401)) (lf 4899528773) (lf 17114775742) (lf 113258019799084)) (node (lf 855771900466610318) (lf 119311441748119) (lf 3391803) (lf 963872583160873018)) (node (lf 96768768655502) (lf 1843415) (lf 3375485) (lf 1117010363654537302))) (node (node (node (lf 9463480452) (lf 6493947549655459119124) (lf 9463480452) (lf 9463480452)) (lf 8523341879) (lf 8389599349) (lf 1116988373152940060)) (node (lf 12416393365) (lf 14564335817) (lf 3211529) (lf 6863008546213539004462)) (node (lf 88858040197222780681601030) (lf 103971162662587912732344344) (lf 3342663) (lf 113258019799116)) (node (lf 12550824083) (lf 6510288977) (lf 139646903238684) (lf 1035951067919859808))))))
set_option maxRecDepth 524288 in
private def p13908 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7e412b45cb88ae172a215c17b0855092e0f8824a835b15741254191835a064248ec1f908f5162e2b5858a88770ae416a437b89020d041bd85ce87070e0c21d84c2923316dc1ca45cf857e173a2ecc3050bb1244e1ab85930b41173e1d685cf059d242e2f785b7059d23d649484d68f7713bc287441d8916085a1d3c3a706121072191c331064517762c485a28bb70d041d983090729176626781c304d224e22ebc33f0ba30c2c1ca45cf869e16342d04175857e05d22e6c1c304a1172e0de859c859f0c2416745c589aa25122e0c4d3125516fe26785d08b7b0c2448945a589aa1692210c49908410abe22a82ae8647113c19145af825a1eea2d5c12b12d915f6018895883b700ec0ed450389a225c220ec4d30b810b3e2698502849b13541264175882a1072065c0210195008e011817482ef008c0bb42c1804a0b02161c025058501e600f807880f7007c03d40d78062035a06cc03101b1035601880d4819f00840674085805e0212043c02f010d06060198180830700cc0c1417f806605fa0c2c0330309033601080cc806b00d416742d1806a0b42166c03505990b4e01a82d28013173400445458b9a15122bdc5cd0af915c62eb85708a87175c2a145238bae148a2b5c5d70af515662b585588a9f15ac2a7452f8ad614ba2c8c5ab0b21161e2d585868b3b173c2ce458d8bb216322bac5d90b5d15a62b485748b5315a42df459b8ad2166a2bfc5690afd15be2d485bc8a8f16a42a3453d8b5214f2277c5dd09dd14fe2ee856e8687176c1a145078bb614fa225c5cb089514162e2844a809b141c02644ff8a0a013227ec4ff009913c627e804c801313c400444f389e60022277c4ef00111786143845509a2042c0e1890a8acf159c2b585f709b5167e2f785e10b3e0e72124c4d50491094626a825084971354125424f89aa093a26bc4cf09ad136e26884da8733134c1cc439d89a60e721cac4d307290e5e26983968737134c1cd441f882a107a276c1a912390d160d78918831700ec0c5418d807606320c7c03b031d0b6601e82d885af00f416b42d5807a0b5216dc03d05b5064601d819082f300ac0bc407f804e01fa068c02901a1022e01b808a81bb00e406e4081804e0202162c02d05890b1e01682c6868713b4004401d86860d1400e48d391ea23441ff88d291eb101420188f4899b0a2c0f044cb899611cc266489d90de227409488d692f304140b449618706258211ac2350d361e1c1d8878c8f770454094885084832164446813711ad08d611a83c7076a1eea11ac6a9075a1ad206dc4a30482036c11a4977893a137a2a6c5cf0a992406185890092eb070c49d49738872127c214428f851e137a4b8c341072d16262e7858892df25b442b811d115525b608a8129109d25ae0df825f127525a6268844d09b525960f489648bdb122c2f6490f8aaa158a238c90f08e117b6014802b03ee25a22a8c5ed0aa125a611f82188c670fc4319496780a6015c0f74965837a075a325c4e90c9516c62e785b08a03175c280804c92970cd44a5804c92c703e403341db83b606322cac5950a3f176c28f4961870a019a4afc5b90b45174e2f085d308e114662ee85188c9b1384274864c92b70ea44ad495d8f720f143c5495b87660ebc3c249598172035a4abc95712b21e441d687c292b30e941d3878692af1fa43c683b90f75255613b874e8bab17642ea847092a714c4286c5db0a19165e0b385358b2e175c29a495184f609fc396494f820a02c4033494d8166019a4a5c5010bae162a4a4c6510ca6019a4a3c10700cd169624a8341072e16942d585650bea093422184da928b09341ce89438ace15ac2d34941894a137a2c9c5d90b2524fe05a80669227135408583b5122524f62b585668b73173c2dc492f889624bc2b1492d89aa0a14496493b89aa09dc4964933882e24ca210c2cb0841171e17e80668b830d041ca421d843a01322adc5a90ab516762e3844a871717b42ce4387870e018c1c54423882e108a14cc29909bd13ee27d85c10895170e22581d70b8617842a9493989ae112c2ef85ed0b8113de27b85a4926f0a4412d45b78bc2167a27ac4f50b3d16162db85f08aaf173c2c24503867e0eb41ca44f989f2155a157c4d10a05089e15782268b6f17642db49358386075a499c2cb0845140e0de828103d2136c28181d69263112c2d1892f8b9e171a485c90b09b524b60f8824892570e5418b859d0bda1602494c59d0bda177a2aac5cf0aa9140e2aa85cf0be508762e685028427084c23a821c924f02c40b44925807606ac0ed818a924714642ee853281870314061847a924307e412a48fd83ee08d21b0c4ab11f90d761ae836108f5247e01480ff00cd246621282f7123124760b681789237041c181891a923300ec48c491b807606b40334919831e006c16c4917807a0bdc033407d804e01f229dc5dd0a7524560d4803b02da063a2bbc5db0aed1576267855d0aca13ec27b85df0b4a0e5c23084d69227093c237839a92230c0403345d189ae177c27d855d0ba209242238470921f17542ec8560921b016c1c445c98b0e112c27b85c889eb13d42f7490b920a0932484c1f90435241e29185d70a2124162f7855f8bc2157a0e5c0770395240e22585ef0bc2170a480c4d3067e0ebc1ca45eb8bda17aa47fc26b00ee04f247ec18908550c8e18282cb0645) (ReplayFast.packedGroup 6 0x286c3908293113a1afc0a1807300ee217c156886e94370c24269827d03d206f42e187ff052a25022e1c41708a205f42e1449189ce1e42128ca0f13d2139c3a287e90eda09442484a1984de09843b644918d0a1afc34584910d65285e089893684a30984241833f02160942248c4830921174e26a855f0ba5285627a85d0941f138c273880484bf098c12f86f084a30ec4128498b84ea137a2e2c10b0b89174e50785d289230cfc1d7898a84a31354248827703e209444fc4135826a21224e6c9cd13390d6606983588a9f153c2d34a13852609521d2c3a50bad267e17d82c68b9317244cf45cf867e173a28cc1150a31262e1318277131528460de81e9039127f60f8848713f9283e223846d049127f619e89fc941b128c245823f0991282e0fc825a94130ebc4ac49c7875e271a503c11d10bd281615f899e83fb044c0fe4a0383f224da500c49f084d176622b85d893ff115c2ce49fd893616fa2a2c10b13ed05fe0bf85450a49262e248898a93ef0cfc4fb495392a6059a28cc0bb01d214624b5c3dd0fe911c626a81f112d6126c23849fb8216093613c81c3049927e613b824a8b0f161c2b04943928609322b0c3ad12f91116224824c84a309442b0839b088a1752128c4d50b42169c2ea893d088e09424fbc30b073527d6130825f0cd5072603b81c893e7018402d81ee93e3226c436812911a927be09a813711a927b607f899693bf0c2c1ce49cd80ba016c123489d8526096a433c8b7119a045c433489586120e6a43fc0ad0101210e44a887f025a210a444c2911241210e43f8121114d090644e8241025a04c4421487f90fe046c44448959192225408a88b4847312ac11c49c7867e0e6a2dec2470431108e2dc842283fb07f4146825a88970c24225859d127a168c2de4919923217ba039c07300fd232e27384e10f9507960f2845c83130d840c482f705a9033607480cc869303c41a4423d81ca08f22e0c3090b8106b61db81ac8b9f12242e7428583e20a1207bc03901ed1e0e04a89cc87f302543c1438381ce0fe217ec2fd11950d96181836486d3127c1c140fb81f60da24e0c2f713bd256e204895a930306bc4e3467188262702119c23f0465108622784208afb0f244c044bf81c215f20edc1ab03b510a625f8670835306a421449eb81fa265a4d8c0a3136110ee178843a89db00ac2764285837e0a1412449e989520a6c26f49e789ce1f024f2c4f509b5278e1818390928f06dc4a3436986d20372107c0ff041e030a4f0c2eb014213c20b5c0af0101008e0b5802293bf109416b49dd935a03424edc0b302d103361a680cc93b302bc4c94911837224424ebc0af00f92536054833a81ef03dc4a649d5894e137a4e9c29d09bd267e18283148d53017c4cf452781fa03444cb80c507450ea629383a507560ea435447858f0a1a9c1e286968f0b0f2c1e487848a4f149c35f83af0d4d149e1db83b10f8508f611e852701a92746030805d02d1273e17a8066939b01bc3c14537843a14dc0b349cb820a0e424e4c3a107a1271e212818e8a3314640b349c5820e091a4e1c3a107a926f6055807c858b041c260830307190ae615c82f10589245e036807a8ab706ec03345278ab6149a352c4a909bd11ee035808f010d0d7617a82d480e301c4352420d836a245a060c0c11379003e24581f906b9002e005800f00cd030e06180d084030834100847a93830bfc059833a937f128424f82d892bb080c107847a92b70bfc07d83630711255e0ea80848f070c7c04346a5814601f2349c29b053a062a29ac53512ae25741dd83bf0f0514d64ad8956846b08d429a869307920f1434a46938a6a1a941e587828a6b0edc1d783b30d250fe61aa80d686930fe4096834902ce14d41bf49bd82020342486c05f1219248e0ca816b02ed03360968167124603324ddc2f1065610ea488c0b5122126e603780848b5716ac41e8119108126de07080b901a926d607a80bf01a126ce07e8168936301c404549af81ae16541bf49ad802201f24d5c0e301ad26a62b784fe860f02bc19d42bd857a0c1c18c437387d61f9a1b3c0fb06ce0bd41c6436d86da0dcc23d45198a661464065468382ae0962340c6810d0512fe340868307c60a5433d8977097d176e2ed83b311e91a0627086808843105c21049a789660d3a33fc5b10b45161e2c385b28aff19f42448674897f13ac33f44bd83ee11ea214c16d03150326251823f11f9031e07c84c1097e12f4214822b01ba0324063847a8a2b15fc28a49a5869602e406749a381fa03424d0c57f0a511cbe140827904fa1cba4cfc05b071d001e06a800702fd26760818168933702ac4bc423383ee08ca0c4c4ab031210a24ccc40d07110d9625d83650719265e06080d0932b02ec08e80cc932701cc03e499182ee263e0c185070a712636111816b0305232e15c82c4918f232c15888c68467128c11945c7805a171a4c5c1f10b7d262605e80d4886f13fc2b7843686b70b241ad4987815602024c2c45509b5260e229849509b52606138897f890e135a4bec309063114b61c5852c92db128c4b64239831208e220ec23f083925ee254828e92db122c4b6497180b60342234c46909b510760fb841c853312a414c496d847e131a4acc33f072d107e15f841e835b09a408581ac928b11141ca45a58216169249cc1f904b124ae0be81d684af)) (q (ReplayFast.packedGroup 6 0xcfc401829510021af419f88030212137c377835109ee179c2be87c086a3129c3eb8341076e0e5a1a7c30b0f4d0cfe26c852a866f0ed41cc852d11fd0c8629583210e3e0a643a1827f10060c8438f83ef0fae126c1f587e7068209d435e81f9113a200408483b712820fc40aa87fd072e1e9c0f185a3089e0b2c0bd8422865f113c49943218502200c13e897b0e850c6622f84d6862b27a429542cf82261f9a145c4550502136a12dc46f08ce0a1c2b385cc84b3096413b874284b30a6413c871e83fb26bc347826f0ef505d603a8057005600a402a85bc80eb05d403a81fd051628920fec1fd02ea0f8c03a84eb0f85071614a84de82eb05d40e2848b11961f32104c4150b9505d603a8a1100ea139c1ee8209038a1f1c23e87f7067e1e5c0ba825906120eb42d685b3071616441cd825b023a1b32104c1fd00ea07143e6820904a20a2e27580748413071403a87c70f9a1e5c23982cf084e0ae41458208859f07143cb87cd059e1f1c0e287cd0f2e0cdc3d9832f140a160c2c6857500ea120c0e287cd067e0cf41ec87f6859f0f1c366428b838a1b3413586fc84131f1c03a842d057e07140fe86cd08ba1bf443f807710d6082425a886483fb139c03a41d986fa09420e2c4e300eb076403a413d8892071203ac07509c204f4245880312d604f4245880303fa1de403a848b027a1f2c1d787c7099e105423e84750d9609bc26b85e50bbe0e2c18a830b13ee042449b86fb0b961c9a0fec13d00ea122c23e826303fa0a2c16787cb0fea0ebc26b85df07161b2c2a2831587c21ec2167c4e100e90a2e09e848b0a5507f609e848b07ba14aa09ec13d07c6122c1b981d989d201d209ec3e300ea122c0ec81fd091601d41f1847d09d204f413786bc8493070c49541fd87e2122c03a83e309d21e9a0ecc4e90f8104f648083af11e901d609e848b00ea204c3e483e3100207643bb829507d60fbc36483d10fbe0e1c1de837911ed07662458075102607640fe83eb0fe507f60f884d5091601d440983e310021f243e3841508fa07f41f787de83fb0cfc24d85d50b420e941f887ae83b327a43a6413d891601d44098473131501d624582490e4a0a0424587c70f9204f4124872508aa07643f9828b0df2122c3e4833f04921c9422a813d09a2197432c87c7082a11f43ca81fd057e0eb418483f50b3a141427d858f0aea160412d834f083e05d42b0831501da0bbc0b9807512950a2e268841506161674185833f0b461fe41ca41d987d2122c124872508aa04f426887c90f8e105423987af07ba0f9c40087df06f2125419e89830be617c42ce85550b260d5c16482cb0642203c21581d883fb1f1c24587950f920afc09e865d0cb2105423e82cf03fa1fca12dc33f057e0eb41a8424989161e5414587c70f92096c3bb813d0cba196420a847d03fa1fcc364826104920fa43d7424989a2114c182859d0ac617cc2348248859f1e5426887c910020ee41f487af08a60cc42e4428b8916096c13d877684b7122c09e87c708fa11d412d8a170fe5096e3e487950cba19640fec309075a0cfc15f84d1082a19fc16785cf0b4616842d885570b3a16340ba8319062a11341a881a105da026c0768434827b122c37c86c9027a01dc3ca413d89161be40df877708ea11cc2f58209027a09d413f825b0e9a054447e413d8bd6082424586f9037a1c940df8777088611240fe87f30f920cfc364826b0762133423a828b04b6218c084839b0b4e14bc159813c85170a2c3a684971232136a2f5c48b0df207f43f987c90d9209ac1d884cd07aa21b2266c48b0df206f439281bf0eee1f240fe87f3088601c404081ed099a07843a68275092e242c3ca41fd891620243bb81fd0916112422187c90f8e1d3424b86c90df209fc3ca82bf078e01dc18c85810bd6136a404c48b037e1be23fcc3b10d9117661e585d88f8f122c40487c70ff2138440547f98f8e122c40484e907c61fe2404c4e70f8f122c40487c71446122c40483e309c620323bac9e50a0507160e28318886b26a421a467f859e19fc20f477385ea0b623b4c4a10991156e180855a8b830ed403b85c08a471dcc29184e90ed1150e1db8a2a8a4713841f18774800f148c2a180068b0f01ac042452b942220042708802862f0c2403b831705ca25f212cc175057e161a086c07304b10026004852b021928ae1a085d09453018c0b44a2787160e624bec3b512f928462758a0e93eb09ac50849ef825227ba217c26313e9107e244841e82eb12240ba4427885a10bc213881087b30f643f1492f838624bc4ba4a2587c60942223c5a10b4e175449e8447049d288e27582509443016c19d45c9860a172250ac1c3049126be13082630d99092e130824a934f039c4d74859934e04ec0998858934f235c097886e9217242c26d45f7942a286a220c93d0bee159427b834109b611041ce424b8216092a44ac3b5112915161d88544928b1154229870c81eb03d406e44838906269a142c2650509022604481e08bc7178c2ef85d50716251250fc3c904d227f218dc4d5037e0c142ce41e580ee0afc2d885570a9a05d418d81c9085a0cbc0f249a7857e269c0ba4a1d8106078a50dc45309b527fe22b830509f524ae18589fe892306f40f4892a879b0f1c35f42938bd6152a128ca0f07d6283c273849104a214d41e687e909ce25ec3a281f90de2) (q (ReplayFast.packedGroup 6 0xe3a005c0af0015086e01e82f100cd05be0b789150435002e00589d681370d4c18f87830a2a0b3203dc09b09e21404286850b08f60cc403d458d82da2492169c35507062684169418b83ba06ac0c5458789be04bc2d54585823e048c41f44df92de137a002c1d10009160e48689788b0319ec113868488e3127423844cd83f21334346457587c61a3a266c1f9099a07e41f184e90d15159e1a08913145512ae03a84ab0979075e08180b303ad0ebe1d78a09125225fa0b4c0bd05d605a40ec817e8acb0c7c3c18515006913d60548037020e075a276c105071105be0b7818e89b72364189885c8703029c03341af807606bc033426589ea286a032c26507010186032806107110f1622984db13060d3c24b8738870306fc1e241fb846613b41c0417983f605e22adc55b0dee138437a455b87c6156c376456180ea08fc262455b89d21bd21c0c1f7047e086210ac4e704b1001e003821503f6062a0bfc0e707021654016400783ee0852002c197000e14440428003000a05fa047c08f12a6111224fc28713090e5618483b507290ca6179832912990b2624f839b08720b24261837706ad15664a189f68aa30c2c01344f980fe0204008897089a309fc2fb43ad84fe260a144c28909f1074e0e984d087530ea41bf87e8801b00341d64379801a0de207bc00d01ed151600689468a5b0034488401d801a0072295c00d12c1144e006891a80cf003403344f982fa13e2282c48509ad13e616785851305136600682ff127d115607280d4875712543ba424989a609221bfc3ab06fd096e22a825a862f0ed418b40cb81c2032a166c2df0599110608a844089a302444dc448380ea247210ac0750429086e03a821a842f01d410b43bf89a6178a125c27704950dd600683030372253a065c0b9019505d618781748647217c46f830f11b50c862508374851f0e9c2ee8322843301d410c41ff8b2e02620ebc00d0ab5073e1728025013e03bc27e4175812e120a09ec10109a1015e0e981d111cd015643c8877039e21ea029c053100a0f043664053877e0f2c360402d81ce035a015c00d0072258a014c221136d009e24383af11ea271a006c02d001a186c006802d004e121420a80530c2600a430a802b07de0fac301861706421862029c027005a00342f684e70c390036029813d005600b4006805702ea18342f6818b0c0a0fbc1f880550c12089c303417589ce009a09ec02b13d2014c01384e903d209b4015802d001a015c0c5813d12e60f8c31281d70c8d04f601384e709d213e40154053804e13a4015802907c618aa015c1ff027900a60ff81750c6201d4014802b121207fc0ba85ff004e0a3c3218611005a188c12e89f50a9a1794029428f83fe05d401383dd0c9505d626c828f03f2107c0ba44d983f212742548174804f07fc01680270cc6187c31784d90c1e17ec0de81e900ee27d440a88170a9627fc31944d9805a259a225c44b07fe100c447444b913e101444841d78386075a20fc29512ed0f1e0be82ce878b134c22541ff89c61384016861f08aa0a04317860f0bf627d42a5855103fe25921d9c2870386171215fc3b10bad07fe0bd865b12e617b432a817d0c4d00b61d984e10c9e07fc31782bf0c1e009c01685fb078e09ac03b886b10e209cc1ea81f9142d07fe0ff83b280b3127c21c84c280ab25cc305405380aa014c02b8059050625221d9c3b3027a12744e941e59126281c459413d8c7a198c24386510c2209b431883c5057e135c2f285b10aae107c09e81e50bfd0ece26c83b289bf210444581171101136626c83e30c6e13ac31c44d989b2137c27cc3e304b1137e51284d989d613a432d41ff89c218ea087c10f03fe24da268c07501850ee61dc86a6899b1384347448b8a7a248a166c2b7059905fe0bf80d48907045c48b447d8376171a0b4c0bd134d0146028816888eb06ec48f447389c21aba238c14d09bd11a62a3851288c7118c3d083b70f51118e1e183ab0f451136226877f076e1df2226c3b507961e8a224c0fd13b50dfe1e083c30f1902661bf81d9070101e6036809900f1021e043833102cd110605d8440888b023c2c344438066066c27e444181d2032a21fc27f0dfd0eee21f86ab0d9a0eec360443f887e1f141e48804887f0f0c1de87cc887b02c44ce443589ce1c9a215c4e70d95109e27386fa831b06bc0c644238846101420188fa884723841ff88de87b314ac2728a1109d2204a1dcc25104b10ece32f84e70cc50eb621e843f00cd0e6e21c8a00841b00ac10643998f76021a1bec22303050de601e89ce844f115c0f88277093605f416785b50b76157c27c855912ea089c49a437382f628720ebc45103ad072622181c886a309c426b432f861628ac2ee8324862b0d044ef425984b21f9c1f5852a859f12641974259859e1dac35e810b04b213dc18a87c0869f124c4b4433f84f612541a0826102160e74220844486430d0423843158762256214cc46b08be119423685be84b32004167876b0aca098c12c893b062a1d0a12cc2cf0ed615940e1871f0d7a0b3c3b5852b053209643a1824b06e5099e13381bf0aca179c1db810b09ae118c1274283890a0ecc26b41d7850625d40be890f03ad0b3e1678a030a561c7c14a83210d4a1d0a190c6ef07d61f9c269829503d206f419089410ffa0fc41a785c2866f0c2419b42cf859e) (ReplayFast.packedGroup 6 0x4e43c7426b84d21e9438789fb076e09a449e85e912fe1e6a12fc4e30e9909462718776830f25cc0c3836900b20e1429581eb0111093627387e08483139c3d8413984d20f2c09c421584ee287a087c7410e661d241db82410a85014e02983f10126014c08782950499043e049869f0d5a014c345810f0d760854126c9770771043e04980530d7e097c087829b053a1a1433d8975127a17a4049805307d61ae434b82830d65085614d829d0b01043e4a08052812708540498053052a0932049ca19042a1db408787ff00a60fac3f4810b04a21d140f8809304b20fc43ec87e9068212643d483150596168c2d0834f0b72164c21084b106ad024e4bb83f104ea0a740494251853609364bb825904a21f0a10ac053049a127410a424d80a60714029810f04d62864273825912ee0fc413a829b053a024c3ae8763049a1d4c395827112be28aa138c523078e1c1a087c10f04e2096412887c3021e0854138c07500b109ae1f5805384ca09ac3c987db0646201437982890fd60f4c1a081f900a624dc39189f50a9a17942be87c480a7201437982710b62014c3c9810900e60cfc44a82530b4e21bc29782ad11fd0a2640286f304e21e4c267805307d21eac18281f9142e1c8c0de89f508ae152c2a684fb0bca0c62135c323021e0f64144807503f209ac4b68059126e138437887ff0e8a1c840be82ae85130a241ec810f12da01d4084853509c21f643f487450682140c13f85be86b70c2c4988a2a85130c8c08783e900ea07e450b83d912da016414443158fb21fa418a87a884670a34119426b891a163c13585bb04b1034e069835a869f1354223433d82160c52191c10f1432283c12c83230fb21db43e1833d12da1d1403a80590ffe0d3c24487fa869f07c4402827b0fb212542e985ef069d0c8e2da8a19141e09641ae84e10fb61f141dd832286bb043c4b6429982f60b3a126c3c90eb1043e087838682730a642ec410f821e0fac1f8837712ee27a413a8295053a093409c86ad0d3e1a14345867b044e1aea09cca19027109364bb897307360d7400d80610d2504e6049875d0ea61cac3b1876d0a46126c2b3409382721f3c3ec80930e6d04e612683a108c604e41db85970e8909361d0834102160e5c2d3893d049a27e438043a18e7a1c643f282270f41043e087826486471d1c13b89fc848313dc2f38504821f0c8c1208583121a01841eb83a1024204041c480d1021e07bc2d543a1921a0202144c4e105121f62191c32307a2160c1208535121a020413984de864709042c183d704e6049c19183a284d7125424987d48483099408483a104821f143f586f304d60ebc40242418b06055c48680c102a2264c4e4824104fe032427087448743030448685830742044c040859c867f014c2d8807310d90a4e145829313e9072615a82ad0b460eac2a681c884cb10bc35f41ad892a099419f409383e206b2002c0930009085e03a821708f213122b3c3b70596159a2e4c8b9112e047443441b5836a05e225ec4a3097911560fb82168443088422a42898f521d1439082890ffd171642b81251155014e0298792879b1e143c883cd0f8512f603a84bc8b6716cc364458f892a125c39b44238262233a1fbc3f7084510be27086c0875309142c7426d84da10bc1d444c3801a130a2e1c063144110de0d2843687fb0a7c0af43f787f60ff41fb88dc8b7f12542d084f70b2617d4164834f0ffd167e185859f143516f627286cc8b7710e450645b589c21dba2d9c4e30d9916c63c980770de516ae18182ff08b907ae0f581ed00cd134624b84d0801f003c139459184f228522c7c24300cd161e48384448acb0b842b24585856a16aa26dc2b705be0b421f2c3e5079d11de05e89aa881f06544c6438d8156103a011c19500450c8e23b813c810f0244043430d85ea0b5a0f2c30309760e3209cc7ff076e1f92099c323061a136a093c1e50272049c4498119110d049e099812710f904e60f281390256161a0f2c1e5111604cc44d41e58272235408a88bc826f024404b883a824307942c28121109204dc43e4121824a048441f412d825a1644447412d8b1e04a4096887286ff04841bf440f935a268a188c40f13350c36188830d10b516be15c832c827304e40998121115509b6217866904da1a322cbc2270e4116162d781e5023604c441e437f826e04e4427405780ae0dfa26fc12f0b2e235202bc0570b0a223a02bc05706fd079626f81e486ff2304450811511bd015e096811b1109015602b805506fe23b22d6ca0b04e516ae15682b311d104ce0968133023622022cec2730a0100160728004821b07e4086412f825e16744368117117904ee093813b109104be08c8133025d0ea6137826b0db505e610b817904250dfe0ea88e4854b0dfc1d483cb076e1e2a150c2a1054a23ba2c3c11f1165161609088ae81eb02fc07a40058446001226fc5af110e045c42341358b0e137c2c2813510f91676098811b109d06e60dc8036825f04bc428459790be048c459459190ba04dc46f405780ae01522c7c845026222822b0c899022a22ea280c58f0a02158441f813b1125163e2c7812f025604cc423458f93e204b409888408ac304e44f7885e8a03215c4f7888a85b70bd416d438f807606ac033438185ca0b0a01bc03707010cc6251856085e306c40db821880170be400542cd8606)))) (q (q (ReplayFast.packedGroup 6 0x1c1413b870a803b128400e8482849b0f84351424b856e0b42124c3bf09ad07f62d981fd085508de0fb823684830fd41ef807684670fd403b407b805e01ea0ffc0f103fd085617182d2841302d417f854483fb138c27086c883eb0a541f941cb87ba0f520c3c18707b20fac1f7808107a602bc0e541ad93620ff20c3c18700a20f640d6812e83e72164211886882bf280c139405180a205340a185ac80a301440c3815d0b5901460af805103e609ca028c15f02b601420afc18702be09cc14a83d883e70dc41b58482830f061c0ab805181260f641f583f109d213ac02887de8397072c04941e386e203d20e5c6a907ed06b61f583d0819f033c158808282e70b8401a858b066904e609c88d302e6112c1ff81ac83930bcc18341c184b2139c3e141bf86fe2104092888082e705cc22541ad823e22c20c6c68304a906261248562830f0fbc1ec4173880a100c08a88be827710940c6411b90da046c45e412f89be04bc09d85c482c721d446188a3119a001446441398272058a0b4c8cf1172045444b41638ac22342069c27b01a504fe2008168827304e408c812b110904e6457811f111d04c602f8a28823b23cc47782a311d5046e08e889a80a325dc4a087f30f5e1e54147880e809f013c02840cf819e04e4098811b109504e645a811710c1033e45388c9024a214a041c867010604c408d884c810722a4092885480ef014c1f0805307c6019402981fd027206b414881bf03f2222449b825d0dfa04243cb87e306821ecc185839d0b4e14bc2d1854d0aae168403a86670cca198426983b500ee170419b8317010604fc1998163102206240c3880d0e9e204c20a837b09020af424d85d503ea07cc06785170a360d0c10e81c102e6072a0dfc065035a0a4409c81fd00a606fc3ce81c90bde16dc15f87b483931e7431f807509c61f7c14381870e7609fc1e241bf835a01940fe813903f224dc0848291068206fc1858453073a168c2d084f703c6164c2fa81c9041206241d6825e8393125403a828705920eb43a541bf83f224dc084888904ba1b7c1c9844d0efe140c0e48336835b04e40fe8065035a1f8c39483410dfa06fc3cb41ad835a0e4c11a41ad928a06b43ce8715050208520d6c341092a08cc51585f70b4213dc13a82810b2617d41d684e30e0606b43924233892a1c3436f82af0516138c0bd85f30f5e25cc2aa87ad047208cc39842158dc606f418584d3042a119c23589031435085618584d30ba217dc2d184650b950826271880e827307f40328053076e04e4444825d09c2082410a85050fb908561db81f9126e1e7c084830b049508260fc89370212222412e8075076e08242a184f70bce141410a8427075e0d4423f87ca842b0a4432981870106201a104c6e1041213dc2f3824084130d0444a8780827307f42708139042a1b9410485e50afa1eda104c7170616134c10487dc842b04e42a184f70bce0854368857d0e25085609c854309ee179c1db821504de14142ad424b944e177a09cc6e1027209062be879a82731794387854d027108e613e84510921085618583b709a60d4410a84610b46174210ac35108be172a0fec06500a607f41ee8215052201d43fb87a308a619043e8878d060a08e439f83ad0be6138c0f187f3030e1fba11cc287050508561ee87d10fee125438d878d05261ba20fec06500a613841ee87d304de1e943c783cb03fa0a4410a85050fd90856182864500ea179427387f5030e1fc422781e283fb1e943c783050796133c38e84570dd627d40de854b0a9a13ec2f2845f06a1078e16585890b720c941b982ce8107113c04141bf872a153c4fa41ad92da03241bb835883130d840c482bb095504e637089f50f01043e4a88954821701d4085406580a60f84032410b8752131a069c281087d019602983e300a60f7409c810f035a1f8c3d9877b0fee0cf42d3893d00ca092c3a740658ef60cf42d3893d0b42164c0858341052e07f41438813091e07dc37e81bf049e11b40698811089e01943cb40d386c2034c11c41ad842a06b43af87550682078c396825b09a1078e143825081070b2c1a085d1065e168c04185b90532078a0d6c215049a25440d6879d0e76125c1258905143506b64a881ad0481093610a824d09c60a1c3ef424d85120906130827b089a169210ac7d10f460a0c3b2827b130617bc2af82870e7e0a14374410f87ba09ac1ee826909c208540858241021e1e7c2a887b6821f042c1db82690aba092c0874241842a1384120828704990906120854309ee099c143842684830a1c120421589c20f743e982710e8208543de427184e20a1e14b81c3819226d40fd413980a60f7409c81c30ef61d5438487650ebe0d0424a82810bee096e1d8875a838704e402983dd03861ca43f187b30fee0cf42d3893d03fa27ea0e1c1c302160a1c3ce87150616096c13083b2850f12541438289867a13dc2fa827b13050a1e38682610bc1070e3e8871b03860a0e27187f283871e8c1308495093e17bc2af85f10b2617cc2dc8075050e070c4968a150e7e11bc19882c9085a10843f7427189ce1fd209cc05307ba04e4135c4e10ece1d843ab83b70a8613dc2f381fd0a0a1dc209cc3dd04d2138409c87170f3e1f4c0e183b7021609e42ac87b6827309ac1348139076e042c19e855d09ee099c4fd86d082731c7413c87bd090e) (q (ReplayFast.packedGroup 6 0x8e419803f0162029c0568823103620640358043106a0bac0118033103a04a403d404381f2002c20c841702a20d8c41080dd0aca00644188773018e0d9a019c04b015a2064053881b00d602c4411808d10661004011881d02a2146441040238016106420b80f506a601d4101836d10620b4428a83f8801700fc0218835017e209c07480f9045220b4071882f01da207400581930336065c41c882900ce046c05880a7015a20cc411881b1032100409481d5011d002e076881d0042038c41780e9017e209c0198043106a087c01f841b082e060c2a3800b0366008c41480ef10660bac27f809f012a010441140ef85f202d4015402381d2002c0d9821f0836105c05f88270306141c076881d0042038c4178229105a00cc0218835007e278441982f901ee0aa4411400b843e106c20b80bf104e060c2a0853b01c620bc07480f9008620d420a8825004603bc17582ef106620e408d81bb1052002c0e3881881df087c20d8417017e209c0c1841501d203b42a485a90a8e207401080e3105e03e40198043106a00fc27f808d037e20e4259843281db03a405f8827043e106c20b8415041620940ca899081c7038c4da881c81c7010c41a82e701d208a441680f9017e209c10f803f0836106420b834b01c615cc2b685690a8e15dc28e8183030a066c0cb81cd03aa20e4414881b03720bdc0a78831104200d44ca831d13622062075c2e701c503a64da845481cf106c20a817681cb105c20a84b9034e0bbc21940e3883210541a582c2808726d4021882704561152021c04303320654071882b104a12b41af820081c706640cd80e190560b1441c4043936a2074010821f007e106c20b80bf104e00cc0c185070086208c0ac881b012213c44ad883305ca0b84176882f10620bf441c40df85fe2662021c21f0836105c05f88270306150401989b5103a008420c8141104202ec02184ee817f08ac117882b00930a9c4164047813e02744198829035606b201fc41b082e011c01f882301d203bc071881d1056207c024821f0456209c4c7812a809300fc41180e3103e03a440e80ef105603c441a80df017d00fe01f8141103e03844f5881c807f00fc41580e50292207a01fc821009200fc40e404380de01060a2881a807f038440f80bb01ce010c020803f008e106c20c8415028e0514416881b00de13bc279850f0a7a26e44ab8177039a209c0d488248093039c0248419082e03ac2bc80ed103e03d41a9807504060b441b6883081db010401f80470836106405e812b0a720d0c037806d103601c440c40eb808e14ec09540e7808e106c20b8415043e03ac41a80ed01ce03cc40e881f105608ac41381830a8214ec08f40eb81d6207c072882b01c2207410f81f3104e08b409e41f3808e106c20b81830a8214ec072882b01c22074023812b8836105408fc20b023b05dc41240eb843e010c023841b082e05040a38145104220b440d806f01d6209c0c1846912ad03ae1158231105603ac09e881c8233047408c812b1105042e0818264807b11cc358803d07c61ab2031c10b00c607ca08ec8ad023e223201cc11d0f120f8c06484e90f0d007601c801c841300e4104410b8072042a0ebc03903ad07ce01c84c283d700e41d441c1807207aa0dfc03908f906b601c84d8831f00e41ba4187807211d2006c0390019049e01c8544823700e429640678072171a027c03900cd00f627486ae807725dc02840398236090401d864d007100ee1f1803909d2040a01cc11b0076013c01e81870736195c01c8629031e049c14a83f107de0a7431686350c7e089c31041278076049a0c7c11b0076013c0c3864912ee06b2093c18f0c9100ee120811a8073128c01d8039024d06b6326818f89ca199a093c23f046d046e2fe811b07c613a42fc40fb8f2a1f7c1d387f2817f02fc06e80fb024d0636071840105d6024c1a980d90b2a02620b2c22302af038c4c4412786be2572092c301035d0476270878682371384300410d801e1da2069c0bd044a035203dc06b005e025c00f807b0a6d001e0d580068193070406987590192107c3e2410387de014a069c7c304c603243e289e907d61cd44f387b9093a0fc44e987bf0f321c44040c4150616115c04040c989c21f0a040c4d5125d01fe028801080bb1a044f4866f07de19dc24d842903e2017433d84d50afe0fc433983eb0cf20d0433e84150baa16841d2867480bb0f8c340401580261722008c01104820174081801513a2091c032c9e907b101760088987002a05340a18257048209b403280fd124e01741e982a50239019600a8011028609040df811b07a601761f583d8802b00440a4814b0286053412089d1002a10f449380fd02f1005612b826d130e03244bb81e1002621a445c812507ae23ca009c72f01a5001e0d4800680230194039801109f2049a008c0650102016c02e805f00fe0044009801500e621fc08680710482061c1e9839f07d20f9c1f584bd05aa03741cd81ad031e077a032c10f04da0192087c1f90319019612083d702ca09040c3812f11aa055c0a8853503e625dc064892107ce01941e0810e82cb09040c3825f025e14040ab825b054a23cc0b280530942083c150425f87a6096e1ee83e702ca024a087c3c3021e1d4212ac4690889093e2c2824f054e0aac462424f8b0a231a069c0d3049d094617881ee849f) (ReplayFast.packedGroup 6 0xe20c84150006001441a82e701d60b04161881d068e20dc0048833061e20641c68823039610041e783e700a500260028835000e207c20b801b104202f4004800b1061006e0018005106a105420c82e705860d1c4e188368013002400d83270b85006e0018005106a105420c82e705860d1c20388368013001441a84150832000c17382c3068e20dc075881d000e207c20b8997104202f4005883103960022005c383134201ea004c00b0006001441a80eb103a106420a82e705860d1c41b80091046001c40f8997104202f40128031007e106c19482f30392206c19d8819026e01bc05a811709de0d0c414850f09fa142403c81e70889002e0018005106a03ac40e8007103e265c41080bd082e0c7410a83271061002620883d6800b000c20c8415000a207400488330036208c209800b05860d341eb88368017002441982ff0036208c08280b3009e064c17482df001620e44188541041a14ec0738824803700244198007103e001440e80b90006106420a801b07ea103441b834d019a0114161401b801220cc17f8025000e207c018803f082a0acc415810704120e4441484af0982027441c82e9086d002620c841500060b94160830f1032001440e8381069a20dc00483111045002620c841500060b94160830f1032001440e8025000e207c05c8031007e106c20c80711036002403e899300d2208427781150a66143c0434009815a0122002c003004a106420a800510720ba416080091046006c415802310660c3c27c88188047001c40f8031007e105c20a82091052069404e804d0b5210c200dc0051072069c0048823082a106400182e9058204040128007103e00c420d80c101a204f441080b7003620cc18781cf103213bc038806f1035006e17f8409071212841c84009882a1064001800510720ba41608101071a20641878313106620dc209867107ca037a002c101000a20cc09e811b105212ec4f18413008500160048831082a10640018005058204041878819132e2084038813d1036026c0f2400982020d9409e40058202106c20a804b05ca0b7c4198831000a208c00580b30a82083429d811c800b001440d84f500550016080811b10520c0c003881f0012061c0d7882b000a209a004c41b082e02bc40c8009104e074412a8180801302bc40c8007103e00fc19c842513820b6c00d8353130204ec10f81cd0b0e0362001c5730ada15a42a3850d0a3a0024411800305ba012c17382e505d20b7c41a8833107220c401188290052207401780a9015e206c40c844508f607340e8831d104e270400d813a805f001c40f841b082e04040c381af10560df44134029800e00cc40f402380060ba441c82e508b620ca001c009104615b428f8007103e000c41a8029103a0404011808d013a027c0238067105220cc4138821041205944154023805220740128569000e207c018803f009a008c41481a3033a20ac10588248047001c40f8031007e15a4012804d0326000c41a8029103a040400488230ada147c29f81ad1066008c40d8037060620e422181a1104e20940aa81dd0352208410f81568047000c41a8029103a040400488230ae2142c2b68577004a00bc4188023015a20640ba80c1104100be20c8417006900a601285690012208c00188350ada147c2bb8007103e00c401f841b0832105c05c8343097e0d4c042804d008200bc40d882900d62064056802910560824093883305ea20c401ac31f006900a6003881f136e087c0cf819900522094413858d1059021600488230ad21474003881f013e20cc019c03301950106003881f097e0d4c28e8031007e01340178829008220b40a98441104101060538007103e26dc10f80b904420894415882703ba144c0d4883903422092017c1a3034a0382001c5690a3a001c40f803f0006269440e4003882e001c40f856d0aee01ec41880250ad20024411802f1042147c28685730ade00c401f804100b603fc41580e51072019c026819f0332068c4128827105205b4212813b03b607340ee882d10360884001808480f70d5426d4067812e264c40c4041804a15b42b48009104600bc4cb8820805f147c003881f006200fc20d841908ee02f41a9835501aa0d0c418821f00d201bc036881b10320cac051808b02ba20b4069882703ba0d144148839013a069402640238ad215cc003881f006200fc20a82f506f2064c02680a110520e3c0d8882709162092005c007103e105c17382e505d20b7c41a8833107220c408280b3024a075c10688271056103c4124009804a15b4003881f0062106c20c81430296208440d80bd0081001e0a48023105e009420d84191046001c40e815902b6054440d882d104200bc048806f0176045400484ef0a1e09e44dc40079046008c417800b082e03d41a9836302b2056c0a881e306d60dbc41a881b105a208441882e7012201bc125856b0a2226e40e98957039a20a4413895d000d010e15a88228047008c41481490085012615a88288087208c0ad82a91059010603783428047008c020882b0086208c0a380488087008c020802b805620aa020c1b701dd00ae0b0802a806704a408a881913b22082011c02310560524015c2b31045008e4198419082e03e40db80230056086c17d88310066208c0a088210aca0102019c8351066100404f8419082e056440d831f02e5))) (q (ReplayFast.packedGroup 6 0x1dc22c83f7000a00441208003022600a403983d302aa01dc2d780c1001a0904005812c8023107c01f400d8286000e0018011048200341eb8120801b004c0064011801a0044009c14d0b590046009803f001a004420f82728027003400180ad04e607e449b8250802301d401f800d002a001c008816b002e004c0088003108609040f48040802b00441208093002a05ac00bc00907ee00c422e40158482024c006801304e607e42d681cd0022000c0388009043206a40b5800300ae0fec202815b02c5004e0068273140600ca008c24107ad0036120807f0006004409a816b00e224e41208009002a090c122887f08ba00340188439027205bc08181df00260a7c00b40158006084c0da82168023090400189d1002202ac4ce81788023005423889390022005412089d100ea000c0048179005a10f44ce8059014a05bc0ef4015848227440018009139a05e2008c00300120a7c13680148007000c0e583d7000713e4001400584e60042001c241000604bc002815f040e01d402889f30186128402980230996116c1fb400b880a04cc01c4005800604bc10380ce8007090407e8527000600fc00880d1040e052403a8019018a00141f684a1001e0434190843900150016103814d12ee01d41f980050262112419682d9137e10e426440038006007c1ee802a803f090429a400b861a0b5c17b84c880130904005828d001207dc03a80510946036c06181fa801709cc004c009083a09040324009848201fc251813d12d90006000800900161b3401083df001207e400586cd0cd61abc24a801f04fe009402e82af02f605f4363897303f9009600483dd0d6a1abc1a0800b0d9a125449b81090b3e0f84350401f8012002c343828d038607f2005c00b0002107c01a400989c2007c00581fd0002002414681c28013002c34e83dd0d6e0c24000803d0d12002402e8a030212009c355400980160f7c358849b07ba1adc0128037007a06f4004824c808710e41cd832708b9010602086f08067010c20f803309d2138439183df04660172021c03b00660f8c21a84e10067010c022804712ee00ca023c043052a00ce394803300b9011601f805c80870fbc39483df09ca1c82015c02b079900fe120807e80631304018403b87b200ec0e2403389ca01da016c40b005a02cc17f81eb005a0bfc4e5402d80661304016814d13aa0f62011c90d004500de01b84e107c60904336403789c2139c274803d0de6096401f83f107d612744f483ef0dba274c01b80290ab61b3c04086d880831384379403f87d613a41f186e6807b00f4137826304ba1334341825d124100f61378000806b00fc085402380c207ba000c0230002008c08580430b790006085803f093a0104011810b007a0174136827309d2011400089e907e21a1c35083eb03e200d435a404589d216f201ec03d0087008c00f403d8046042c27289d30d99008e1f083df007a009402080430d321a6c348848504c6135c2ef838b14561a541ed802280870f7c01e804100861a843618415008a0f8c366404588a609ec4c185f3063619aa021c4e107c61b141f184e10082098c1ef803d090a176c1ee86b680830104085857509c21a32020c4e90d1900ee1f184a700a6137424e84a9094a129c27484eb0e9a203c37c83eb00761c9411c85530b6e03ea01dc49d08f2284c01d803f89d213ac3644005807e017c002403f881626ca01cc0390f2613843c8403989d213943cb40098682115c004845f08da092201bc0370dae138436a4037806e0f8c369403789d21b5200dc4a1001e006a009c05b00be09d400981c1011100d60c48590806710f422e400b87ea002a018c1bb138900be102819102e100b608384c1059900ae1e083bd007100a61f981f512ed0036006845c804b0f7411a402389c21a72010c4e50215007e274810a803701d40314017823205a2005c3e302050026269835a800701c40018009029622cc0978207056622da004c15d0012000c437811711ae0514452812311e6081c478801b043e088c473800301fa002c0c5801701a1006e004800310de045c46b8145114a048c479820711e20844471819f017a08f425b84b511ee23e40c7800b856223b2004c14b025e000c10382a70105001e250800f098d000e0a581208003000c417800105f20b1a000c003105e00044cf8834800b102c27640018002208c003881f000a02f4011400590660bac001882f000e207c004881b001600b4292857b0009002641980011046002440e80fd0042006c00f88190156277200dc095000620bc003881f006200fc20d841909de006c290831d063e035c418835308750086004881d00de27ac4104009800620bc003881f0062008405c800906a60d540058831103610ec04a831d003601bc011c1431041006e20d841907310026003881f01720084018841b083212fc29084ef00d226f440c806b00da206c0aa8820800320cc175809f0802000440e8003105e001c40f8009000e207c1a484bf106e14a401f859b03960262005c003105e001c40f835306aa26ec418400190660004200809f05d6000c4178007103e00fc12081670a6215dc002c0050832105c1aa82d08003100404f82eb000e207c018803f01920764005813f03fe02640bf8821031a166400089ed043a08ec415400b800620bc003881f00130d54002c2b91061) (q (ReplayFast.packedGroup 1 0x3c02c802f03da0222005c0050006003408782530482044c004815500520f4c152800b03c2010c01980550322093a005c00d000a0904001811307a6) (ReplayFast.packedGroup 0 0x4002824100760014001811103f201d4004810f04a6002c00e801b000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13908 : (runProg 6 (evenMask 217) (s13908,get4 s13908 0) p13908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h106 h111 h118 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s13908 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5850 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z1316 90),Z2472,(R Z4048 u78 78)⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z7058,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,(R u32 Z1562 32),(R u57 Z2948 57),(R (R Z4782 u78 78) u126 126)⟩,⟨(R u68 Z587 68),(R u68 Z1863 68),Z3353,Z5215⟩,⟨Z940,Z2267,Z3671,(R Z5662 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6253,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1347,Z2634,(R Z4248 u126 126)⟩,⟨⟨(R u4 Z353 4),Z7159,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 Z1609 32),(R u121 Z3028 121),(R (R Z4857 u78 78) u126 126)⟩,⟨Z659,Z1990,Z3424,(R Z5296 u126 126)⟩,⟨(R u4 Z986 4),(R u111 Z2325 111),Z3737,Z5725⟩⟩,⟨⟨⟨(R u4 Z149 4),Z6738,(R u4 Z149 4),(R u4 Z149 4)⟩,Z1430,(R u53 Z2728 53),(R Z4644 u126 126)⟩,⟨⟨(R u65 Z418 65),Z7384,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1735,Z3098,(R Z4888 u78 78)⟩,⟨(R u79 Z732 79),(R u57 Z2095 57),Z3500,Z5487⟩,⟨(R u53 Z1033 53),Z2363,Z3801,(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6825,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1503 32),(R u57 Z2917 57),(R Z4729 u126 126)⟩,⟨⟨(R u4 Z548 4),Z7479,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1825 4),(R u64 (R u32 Z3268 32) 64),(R Z5147 u86 86)⟩,⟨Z758,(R u111 Z2221 111),Z3593,Z5558⟩,⟨(R (R Z1179 u85 85) u119 119),(R u111 (R u79 Z2436 79) 111),Z3875,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5860 u114 114) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1327 90),(R u111 Z2485 111),(R Z4154 u86 86)⟩,⟨⟨(R u79 Z315 79),Z7070,(R u79 Z315 79),(R u79 Z315 79)⟩,Z1571,(R u57 Z2954 57),(R Z4812 u78 78)⟩,⟨Z599,(R u53 Z1879 53),Z3372,(R Z5233 u126 126)⟩,⟨Z961,(R Z2290 u106 106),Z3684,(R (R Z5671 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6453,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1373,(R (R Z2661 u113 113) u119 119),(R Z4364 u126 126)⟩,⟨⟨(R u68 Z367 68),Z7296,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1614 32),(R u121 Z3038 121),(R (R (R Z4866 u78 78) u106 106) u126 126)⟩,⟨Z663,Z2010,Z3430,(R Z5312 u126 126)⟩,⟨(R u68 Z999 68),Z2351,Z3756,(R Z5736 u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6764,(R u4 Z156 4),(R u4 Z156 4)⟩,Z1469,(R u53 Z2735 53),(R Z4668 u126 126)⟩,⟨⟨(R u65 Z428 65),Z7430,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1765,Z3102,(R (R Z4901 u78 78) u126 126)⟩,⟨(R u111 (R u79 Z738 79) 111),Z2149,Z3506,(R Z5498 u114 114)⟩,⟨(R Z1100 u54 54),Z2367,Z3808,(R (R Z5786 u106 106) u126 126)⟩⟩,⟨⟨⟨Z175,Z6839,Z175,Z175⟩,Z1510,(R u57 Z2922 57),(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u4 Z557 4),Z7634,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1834 4),(R u64 (R u32 Z3280 32) 64),(R (R Z5170 u86 86) u126 126)⟩,⟨(R (R Z810 u78 78) u96 96),Z2225,Z3613,Z5567⟩,⟨(R u32 Z1184 32),(R u111 (R u79 Z2442 79) 111),Z3879,(R Z5821 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5868 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1331 90),Z2495,(R Z4186 u86 86)⟩,⟨⟨(R u4 Z339 4),Z7077,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u79 Z1593 79),(R u57 Z3003 57),(R (R Z4838 u78 78) u102 102)⟩,⟨(R u79 Z639 79),Z1939,Z3385,(R Z5270 u106 106)⟩,⟨Z968,(R Z2294 u106 106),Z3713,(R (R Z5691 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6541,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1387,(R Z2689 u56 56),(R Z4510 u102 102)⟩,⟨⟨(R u68 Z377 68),Z7302,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u64 (R u32 Z1624 32) 64),Z3066,(R Z4875 u78 78)⟩,⟨Z667,Z2032,Z3469,(R Z5462 u126 126)⟩,⟨(R u68 Z1008 68),Z2355,Z3780,Z5751⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6775,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1473,(R u53 Z2819 53),(R Z4690 u114 114)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z7447,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1789,(R u57 (R u53 Z3116 53) 57),(R Z5072 u86 86)⟩,⟨(R u111 (R u79 Z744 79) 111),Z2161,Z3536,(R (R Z5530 u102 102) u126 126)⟩,⟨Z1135,(R (R (R Z2397 u78 78) u106 106) u126 126),Z3833,(R Z5794 u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6859,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1520,(R u57 Z2929 57),(R Z4770 u78 78)⟩,⟨⟨(R u4 Z564 4),Z7701,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1848 68),Z3323,(R (R Z5176 u86 86) u126 126)⟩,⟨(R (R Z859 u85 85) u113 113),(R u111 Z2234 111),Z3635,(R Z5576 u114 114)⟩,⟨(R u57 Z1248 57),(R u111 (R u79 Z2447 79) 111),Z3883,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5989,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z1338 90),(R u57 (R u53 Z2524 53) 57),Z4222⟩,⟨⟨(R u4 Z346 4),Z7131,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1597,(R u57 Z3013 57),(R (R (R Z4843 u78 78) u102 102) u114 114)⟩,⟨Z655,(R Z1949 u54 54),Z3413,Z5285⟩,⟨(R u4 Z978 4),(R Z2319 u47 47),Z3729,(R Z5710 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6561,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1393,(R u120 Z2697 120),(R Z4578 u106 106)⟩,⟨⟨(R u1 Z389 1),Z7353,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1689 65),Z3072,(R (R Z4883 u78 78) u114 114)⟩,⟨Z671,(R u120 Z2066 120),Z3488,Z5476⟩,⟨(R u68 Z1015 68),Z2359,Z3789,(R Z5761 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6784,(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1498 u85 85) u125 125),(R u120 (R u118 Z2901 118) 120),(R Z4721 u126 126)⟩,⟨⟨(R Z518 u15 15),Z7462,(R Z518 u15 15),(R Z518 u15 15)⟩,Z1815,Z3211,(R Z5108 u86 86)⟩,⟨(R u111 (R u79 Z749 79) 111),(R Z2212 u47 47),Z3579,(R Z5544 u106 106)⟩,⟨Z1155,(R u111 Z2428 111),Z3861,(R Z5800 u126 126)⟩⟩,⟨⟨⟨Z249,Z6978,Z249,Z249⟩,(R u32 Z1555 32),(R u121 Z2938 121),(R Z4776 u78 78)⟩,⟨⟨(R u68 Z580 68),Z7792,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1857 68),Z3339,(R (R Z5190 u86 86) u126 126)⟩,⟨(R (R Z913 u86 86) u114 114),Z2243,Z3644,Z5585⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2467,(R Z4024 u78 78),(R Z5840 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5851,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u90 Z1317 90),(R u64 Z2473 64),(R Z4122 u86 86)⟩,⟨⟨Z281,Z7059,Z281,Z281⟩,Z1564,(R u57 Z2949 57),(R Z4783 u78 78)⟩,⟨(R u68 Z589 68),(R u68 Z1864 68),Z3355,(R Z5220 u126 126)⟩,⟨Z941,Z2285,Z3674,(R (R Z5664 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6309,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1349,Z2639,Z4250⟩,⟨⟨(R u68 Z361 68),Z7198,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1611 32),(R u121 Z3029 121),(R Z4858 u78 78)⟩,⟨Z660,(R Z1998 u47 47),Z3425,Z5297⟩,⟨(R u4 Z987 4),(R (R Z2346 u101 101) u125 125),Z3738,(R Z5730 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6739,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u90 Z1435 90),(R u53 Z2729 53),Z4646⟩,⟨⟨(R u65 Z421 65),Z7419,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1736,(R Z3099 u128 128),(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨(R u111 (R u79 Z735 79) 111),(R u121 Z2123 121),Z3501,Z5491⟩,⟨(R u53 Z1038 53),Z2364,Z3803,(R (R Z5772 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6830,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1504 32),(R u57 Z2918 57),(R Z4730 u126 126)⟩,⟨⟨(R u4 Z551 4),Z7535,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1827 4),(R u64 (R u32 Z3271 32) 64),(R (R Z5163 u86 86) u126 126)⟩,⟨(R u32 Z770 32),(R u111 Z2222 111),Z3594,Z5559⟩,⟨(R (R Z1181 u85 85) u119 119),(R u111 (R u79 Z2437 79) 111),Z3876,(R Z5816 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5861 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1328 90),(R u111 Z2487 111),(R Z4170 u86 86)⟩,⟨⟨Z330,Z7072,Z330,Z330⟩,Z1590,(R u121 (R u90 Z2976 90) 121),(R Z4819 u78 78)⟩,⟨Z609,(R u53 Z1885 53),Z3375,Z5234⟩,⟨Z964,(R Z2291 u106 106),Z3691,(R Z5680 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6493,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1375,(R (R Z2665 u113 113) u119 119),Z4394⟩,⟨⟨(R u68 Z371 68),Z7297,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u64 (R u32 Z1615 32) 64),(R u121 Z3040 121),(R (R Z4867 u78 78) u106 106)⟩,⟨Z664,(R u111 Z2021 111),Z3446,Z5424⟩,⟨(R u68 Z1002 68),Z2352,Z3763,Z5737⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6767,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1470,(R (R u53 Z2736 53) u54 54),Z4670⟩,⟨⟨(R Z461 u26 26),Z7435,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1782,(R Z3103 u128 128),(R Z4902 u78 78)⟩,⟨(R u111 (R u79 Z740 79) 111),Z2151,Z3527,(R Z5501 u126 126)⟩,⟨(R Z1101 u54 54),Z2368,Z3809,(R Z5787 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6840,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u32 Z1514 32),(R u57 Z2926 57),(R (R (R Z4766 u78 78) u86 86) u126 126)⟩,⟨⟨(R u4 Z560 4),Z7648,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1836 4),(R u64 (R u32 Z3283 32) 64),(R Z5171 u86 86)⟩,⟨(R u1 Z814 1),(R u111 Z2228 111),Z3620,Z5569⟩,⟨(R u120 Z1215 120),(R u111 (R u79 Z2443 79) 111),Z3880,Z5822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5872 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u90 Z1335 90),Z2498,Z4194⟩,⟨⟨(R u4 Z340 4),Z7078,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1594,(R u57 Z3010 57),(R (R (R Z4839 u78 78) u102 102) u106 106)⟩,⟨(R u79 Z641 79),Z1942,Z3388,(R Z5276 u106 106)⟩,⟨Z970,Z2295,Z3719,(R Z5692 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6545,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1389,Z2690,(R Z4546 u126 126)⟩,⟨⟨(R u68 Z378 68),Z7303,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u64 (R u32 Z1625 32) 64),(R u64 Z3069 64),(R Z4876 u78 78)⟩,⟨Z668,Z2034,Z3470,Z5463⟩,⟨(R u68 Z1010 68),Z2356,Z3782,(R Z5752 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6781,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1476,(R u53 Z2820 53),(R Z4692 u114 114)⟩,⟨⟨Z493,Z7448,Z493,Z493⟩,Z1790,(R u57 (R u53 Z3122 53) 57),(R Z5095 u86 86)⟩,⟨(R u79 Z745 79),Z2189,Z3538,Z5535⟩,⟨Z1137,(R (R (R Z2398 u78 78) u102 102) u126 126),Z3835,Z5795⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6870,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R u121 Z2930 121),(R Z4773 u78 78)⟩,⟨⟨(R u4 Z566 4),Z7737,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1851 68),Z3325,(R Z5177 u86 86)⟩,⟨Z877,Z2235,Z3639,(R Z5579 u126 126)⟩,⟨(R u57 Z1250 57),(R u111 Z2448 111),Z3884,(R Z5835 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6061,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z1339 90),(R u57 (R u53 Z2525 53) 57),(R Z4230 u114 114)⟩,⟨⟨(R u4 Z347 4),Z7133,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u79 Z1598 79),(R u57 Z3015 57),(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨Z656,(R Z1950 u54 54),Z3417,(R Z5290 u126 126)⟩,⟨(R u4 Z980 4),Z2320,Z3732,(R Z5716 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6721,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1399 32),Z2700,(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u1 Z392 1),Z7356,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1700 65),Z3086,(R Z4884 u78 78)⟩,⟨Z672,(R Z2078 u102 102),Z3489,(R Z5479 u126 126)⟩,⟨(R u68 Z1016 68),Z2360,Z3792,(R (R Z5766 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6785,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1499 u85 85) u125 125),(R u120 Z2904 120),(R Z4722 u126 126)⟩,⟨⟨(R u79 Z525 79),Z7464,(R u79 Z525 79),(R u79 Z525 79)⟩,Z1816,(R Z3237 u47 47),(R (R Z5113 u86 86) u126 126)⟩,⟨(R u111 (R u79 Z750 79) 111),(R Z2215 u47 47),Z3586,(R (R Z5549 u106 106) u126 126)⟩,⟨Z1160,(R u111 Z2430 111),Z3866,Z5801⟩⟩,⟨⟨⟨Z250,Z7005,Z250,Z250⟩,(R u32 Z1557 32),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z4777 u78 78)⟩,⟨⟨(R u68 Z581 68),Z7833,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1859 68),Z3341,(R Z5191 u86 86)⟩,⟨Z917,Z2245,Z3645,(R Z5586 u126 126)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u64 Z2468 64),(R (R Z4042 u78 78) u126 126),(R (R Z5841 u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5852 u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u90 Z1325 90),(R u64 Z2474 64),(R Z4130 u86 86)⟩,⟨⟨(R Z302 u15 15),Z7062,(R Z302 u15 15),(R Z302 u15 15)⟩,Z1566,(R u57 Z2951 57),(R Z4806 u78 78)⟩,⟨(R u68 Z590 68),(R u53 Z1874 53),Z3357,Z5221⟩,⟨Z943,Z2287,Z3675,(R (R Z5665 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6361,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1358,Z2649,Z4342⟩,⟨⟨(R u68 Z365 68),Z7261,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1612 32),(R u121 Z3036 121),(R (R Z4860 u78 78) u106 106)⟩,⟨Z661,(R Z2003 u47 47),Z3427,(R Z5310 u126 126)⟩,⟨(R u4 Z989 4),Z2349,Z3739,Z5731⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6742,(R u4 Z154 4),(R u4 Z154 4)⟩,(R u90 Z1436 90),(R u53 Z2731 53),Z4648⟩,⟨⟨(R u65 Z422 65),Z7423,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1762 u106 106) u114 114),(R Z3100 u128 128),(R (R Z4893 u78 78) u114 114)⟩,⟨(R u79 Z736 79),(R u121 Z2125 121),Z3503,(R Z5492 u126 126)⟩,⟨Z1082,Z2365,Z3805,(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6831,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1508,(R u57 Z2920 57),(R Z4731 u126 126)⟩,⟨⟨(R u4 Z554 4),Z7574,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1831 4),(R u64 (R u32 Z3274 32) 64),(R Z5164 u86 86)⟩,⟨(R u32 Z774 32),Z2223,Z3595,(R Z5564 u126 126)⟩,⟨Z1182,(R u111 Z2438 111),Z3877,Z5818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5862 u114 114) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z1329 90),Z2491,(R Z4178 u86 86)⟩,⟨⟨Z334,Z7073,Z334,Z334⟩,(R u79 Z1591 79),(R u57 Z3000 57),(R (R Z4824 u78 78) u126 126)⟩,⟨(R Z620 u15 15),Z1935,Z3382,(R Z5266 u126 126)⟩,⟨Z966,(R Z2292 u106 106),Z3710,(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6533,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1376,Z2666,(R Z4416 u126 126)⟩,⟨⟨(R u68 Z372 68),Z7298,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u64 (R u32 Z1616 32) 64),(R u121 Z3041 121),(R Z4869 u78 78)⟩,⟨Z665,(R (R Z2026 u101 101) u119 119),Z3451,(R Z5429 u126 126)⟩,⟨(R u68 Z1004 68),Z2353,Z3775,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6768,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1471,(R u53 Z2817 53),Z4672⟩,⟨⟨Z462,Z7440,Z462,Z462⟩,Z1787,(R Z3104 u128 128),(R (R Z4903 u78 78) u126 126)⟩,⟨(R u111 (R u79 Z741 79) 111),Z2154,Z3531,(R Z5506 u126 126)⟩,⟨Z1129,(R (R (R Z2395 u102 102) u106 106) u126 126),Z3823,(R (R Z5788 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6844,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u32 Z1515 32),(R u57 Z2927 57),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R u4 Z561 4),Z7656,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1837 4),Z3317,(R (R Z5172 u86 86) u114 114)⟩,⟨(R u65 Z840 65),Z2230,Z3632,(R Z5570 u126 126)⟩,⟨(R u120 Z1218 120),(R u111 (R u79 Z2445 79) 111),Z3881,(R Z5827 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5981,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 Z1336 90),(R u57 (R u53 Z2512 53) 57),Z4198⟩,⟨⟨(R u4 Z341 4),Z7114,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u79 Z1595 79),(R u57 Z3011 57),(R (R Z4841 u78 78) u102 102)⟩,⟨Z653,(R Z1945 u54 54),Z3390,(R Z5283 u126 126)⟩,⟨(R u4 Z973 4),(R Z2316 u47 47),Z3725,(R (R Z5705 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6549,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1390,(R Z2691 u56 56),(R Z4548 u126 126)⟩,⟨⟨(R u68 Z379 68),Z7339,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u64 (R u32 Z1626 32) 64),(R u64 Z3070 64),(R (R Z4881 u78 78) u126 126)⟩,⟨Z669,(R Z2055 u56 56),Z3471,(R Z5466 u106 106)⟩,⟨(R u68 Z1012 68),Z2357,Z3786,(R (R Z5759 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6782,(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1495 u85 85) u125 125),(R u53 Z2821 53),(R Z4702 u126 126)⟩,⟨⟨(R Z514 u15 15),Z7449,(R Z514 u15 15),(R Z514 u15 15)⟩,Z1813,(R u57 (R u53 Z3123 53) 57),(R (R Z5100 u86 86) u126 126)⟩,⟨(R u111 (R u79 Z746 79) 111),Z2198,Z3540,(R Z5540 u126 126)⟩,⟨Z1146,(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),Z3837,Z5797⟩⟩,⟨⟨⟨Z244,Z6942,Z244,Z244⟩,Z1553,(R u121 Z2934 121),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u68 Z574 68),Z7754,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1853 68),Z3331,(R (R (R Z5181 u86 86) u114 114) u126 126)⟩,⟨Z887,Z2239,Z3641,Z5580⟩,⟨(R u57 Z1251 57),Z2454,Z3885,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6129,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1340 90),(R Z2581 u54 54),Z4242⟩,⟨⟨(R u4 Z351 4),Z7141,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u79 Z1599 79),(R u121 Z3026 121),(R (R Z4848 u78 78) u102 102)⟩,⟨Z657,Z1977,Z3420,Z5291⟩,⟨(R u4 Z982 4),(R Z2321 u47 47),Z3733,(R Z5723 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1418 u26 26),(R u120 Z2709 120),(R Z4586 u106 106)⟩,⟨⟨(R u1 Z398 1),Z7358,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1718,Z3088,(R Z4886 u78 78)⟩,⟨Z676,(R u57 Z2086 57),Z3495,Z5481⟩,⟨(R u53 Z1027 53),Z2361,Z3799,(R Z5767 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6787,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1500,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4723 u126 126)⟩,⟨⟨Z543,Z7474,Z543,Z543⟩,Z1818,(R u111 Z3256 111),(R Z5141 u86 86)⟩,⟨(R u111 (R u79 Z751 79) 111),(R u111 Z2216 111),Z3589,Z5552⟩,⟨Z1161,(R u111 (R u79 Z2431 79) 111),Z3868,(R Z5806 u114 114)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z7053,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R u32 Z1558 32),Z2946,(R (R Z4778 u78 78) u114 114)⟩,⟨(R u68 Z583 68),(R u68 Z1860 68),Z3351,(R (R Z5192 u86 86) u126 126)⟩,⟨Z935,Z2254,Z3647,(R Z5655 u102 102)⟩,⟨(R u121 Z1274 121),(R u64 Z2470 64),(R (R Z4044 u78 78) u126 126),Z5844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5856 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u90 Z1326 90),(R u111 Z2482 111),(R Z4146 u86 86)⟩,⟨⟨(R Z303 u15 15),Z7064,(R Z303 u15 15),(R Z303 u15 15)⟩,Z1568,(R u57 Z2952 57),(R (R Z4811 u78 78) u126 126)⟩,⟨(R u68 Z592 68),(R u53 Z1877 53),Z3359,Z5228⟩,⟨Z950,(R Z2289 u106 106),Z3677,(R (R (R Z5670 u102 102) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6409,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1363,(R (R Z2660 u113 113) u119 119),(R Z4362 u126 126)⟩,⟨⟨(R u68 Z366 68),Z7295,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u64 (R u32 Z1613 32) 64),(R u121 Z3037 121),(R (R Z4861 u78 78) u106 106)⟩,⟨Z662,(R u111 Z2008 111),Z3428,Z5311⟩,⟨(R u4 Z990 4),Z2350,Z3741,Z5735⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6744,(R u4 Z155 4),(R u4 Z155 4)⟩,(R Z1445 u96 96),(R u53 Z2732 53),Z4654⟩,⟨⟨(R u65 Z427 65),Z7425,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1764 u102 102) u106 106) u114 114),(R Z3101 u128 128),(R (R Z4896 u78 78) u126 126)⟩,⟨(R u79 Z737 79),Z2147,Z3505,Z5493⟩,⟨Z1088,Z2366,Z3806,(R (R (R Z5777 u106 106) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6835,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1509,(R u57 Z2921 57),(R Z4732 u126 126)⟩,⟨⟨(R u4 Z555 4),Z7601,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1833 4),(R u64 (R u32 Z3277 32) 64),(R Z5165 u86 86)⟩,⟨(R Z780 u15 15),Z2224,Z3596,Z5565⟩,⟨Z1183,(R u111 (R u79 Z2440 79) 111),Z3878,Z5820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5866 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1330 90),Z2493,(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u4 Z335 4),Z7076,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1592,(R u57 Z3002 57),(R Z4825 u78 78)⟩,⟨(R u79 Z637 79),Z1937,Z3384,Z5267⟩,⟨Z967,Z2293,Z3712,(R Z5686 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6537,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1384,Z2668,(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u68 Z373 68),Z7301,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1617 32),Z3052,(R (R Z4874 u78 78) u126 126)⟩,⟨Z666,Z2030,Z3458,Z5430⟩,⟨(R u68 Z1006 68),Z2354,Z3778,(R Z5750 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6769,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1472,(R u53 Z2818 53),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R Z464 u26 26),Z7444,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1788,(R u57 (R u53 Z3110 53) 57),(R Z5066 u86 86)⟩,⟨(R u79 Z742 79),Z2157,Z3534,(R Z5508 u126 126)⟩,⟨Z1134,(R (R (R Z2396 u78 78) u102 102) u106 106),Z3830,Z5789⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6852,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u32 Z1516 32),(R u57 Z2928 57),(R Z4769 u78 78)⟩,⟨⟨(R u4 Z563 4),Z7693,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1838 4),Z3319,(R Z5175 u86 86)⟩,⟨(R u65 Z851 65),(R u111 Z2233 111),Z3633,Z5571⟩,⟨(R (R Z1229 u86 86) u96 96),(R u111 (R u79 Z2446 79) 111),Z3882,(R Z5830 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 Z1337 90),(R u57 (R u53 Z2518 53) 57),Z4218⟩,⟨⟨(R u4 Z345 4),Z7128,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u79 Z1596 79),(R u57 Z3012 57),(R (R Z4842 u78 78) u102 102)⟩,⟨Z654,(R Z1948 u54 54),Z3412,Z5284⟩,⟨(R u4 Z976 4),(R Z2318 u47 47),Z3727,(R (R Z5707 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6553,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1391,(R Z2692 u56 56),(R Z4562 u106 106)⟩,⟨⟨Z387,Z7349,Z387,Z387⟩,(R u1 Z1663 1),(R u64 Z3071 64),(R Z4882 u78 78)⟩,⟨Z670,(R u120 Z2064 120),Z3472,Z5474⟩,⟨(R u68 Z1013 68),Z2358,Z3787,(R Z5760 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6783,(R u68 Z166 68),(R u68 Z166 68)⟩,(R Z1496 u125 125),(R u53 Z2822 53),(R Z4704 u126 126)⟩,⟨⟨(R Z515 u15 15),Z7457,(R Z515 u15 15),(R Z515 u15 15)⟩,Z1814,(R Z3183 u54 54),(R Z5101 u86 86)⟩,⟨(R u111 (R u79 Z747 79) 111),(R Z2210 u47 47),Z3543,Z5541⟩,⟨Z1151,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),Z3854,Z5799⟩⟩,⟨⟨⟨Z248,Z6967,Z248,Z248⟩,(R u32 Z1554 32),(R u121 Z2937 121),(R Z4775 u78 78)⟩,⟨⟨(R u68 Z577 68),Z7787,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1854 68),Z3337,(R (R Z5182 u86 86) u114 114)⟩,⟨(R Z888 u26 26),Z2242,Z3642,(R Z5584 u126 126)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u64 Z2466 64),Z3886,(R Z5837 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6193,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1341,(R Z2585 u54 54),(R Z4246 u126 126)⟩,⟨⟨(R u4 Z352 4),Z7158,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1601 u96 96),(R u121 Z3027 121),(R Z4852 u78 78)⟩,⟨Z658,Z1984,Z3422,Z5295⟩,⟨(R u4 Z984 4),(R u111 Z2322 111),Z3735,Z5724⟩⟩,⟨⟨⟨(R u4 Z145 4),Z6733,(R u4 Z145 4),(R u4 Z145 4)⟩,(R u90 Z1424 90),(R u120 Z2710 120),(R Z4616 u126 126)⟩,⟨⟨(R u65 Z415 65),Z7383,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1729,Z3094,(R (R Z4887 u78 78) u126 126)⟩,⟨Z677,(R u57 Z2089 57),Z3498,(R Z5486 u126 126)⟩,⟨(R u53 Z1032 53),Z2362,Z3800,(R (R Z5768 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6789,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 Z1502 32),(R u57 Z2916 57),Z4726⟩,⟨⟨Z546,Z7475,Z546,Z546⟩,(R u4 Z1822 4),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z5146 u86 86) u126 126)⟩,⟨(R u79 Z752 79),Z2219,Z3591,(R Z5557 u126 126)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u111 (R u79 Z2434 79) 111),Z3873,(R Z5814 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z7056,(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,(R u32 Z1560 32),(R u57 Z2947 57),(R Z4781 u78 78)⟩,⟨(R u68 Z586 68),(R u68 Z1862 68),Z3352,Z5208⟩,⟨Z938,Z2264,Z3651,(R (R Z5661 u102 102) u126 126)⟩,⟨(R u121 Z1280 121),(R u64 Z2471 64),(R Z4046 u78 78),(R Z5845 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13908 ok13908)
