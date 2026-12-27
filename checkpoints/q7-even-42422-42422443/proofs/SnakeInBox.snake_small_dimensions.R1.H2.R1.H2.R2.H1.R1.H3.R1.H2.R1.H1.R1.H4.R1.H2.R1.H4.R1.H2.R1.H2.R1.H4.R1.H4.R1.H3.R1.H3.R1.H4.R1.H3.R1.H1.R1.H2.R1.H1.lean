import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s39160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1859795) (lf 828739302619283468) (lf 90117)) (node (lf 11476983971) (lf 3416479) (lf 891802891542118436) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 8412535047308448284716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 48934106488855) (lf 963882478497087564) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1384601) (lf 1148555360443678910) (lf 6789095454835348815892) (lf 1384601)) (node (lf 1400875) (lf 1026919680013271092) (lf 891820483728162884) (lf 1400875)) (node (lf 4362575921) (lf 1144016568389681198) (lf 4362575921) (lf 4362575921)) (node (lf 51133398294605) (lf 138553766903908) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1543675923) (lf 3440941) (lf 82468741054486) (lf 1543675923)) (node (lf 12953460881) (lf 138553095921754) (lf 12953460881) (lf 12953460881)) (node (lf 8486466157489772093574) (lf 963869284357554228) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 59930430971941) (lf 124805710135328) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14564139161) (lf 3375445) (lf 91264834125856) (lf 14564139161)) (node (lf 101717107957911) (lf 1144014371514466358) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405532684431) (lf 9371873833230728282170) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958091) (lf 1022425979681292348) (lf 1958091) (lf 1958091)))) (node (node (node (lf 1335431) (lf 16443416757) (lf 7231790287708884205582) (lf 1335431)) (node (lf 125906229436579) (lf 102265185689658) (lf 7010591507102250238000) (lf 125906229436579)) (node (lf 106115557138605) (lf 8412580083304722071596) (lf 106115557138605) (lf 106115557138605)) (node (lf 122609976631447) (lf 963883578008715342) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 11476885643) (lf 3178761) (lf 7305649324896429572116) (lf 11476885643)) (node (lf 26941055082509) (lf 1144014369970962486) (lf 26941055082509) (lf 26941055082509)) (node (lf 97322144410151951708749891) (lf 138552692867118) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1810637) (lf 1022421578413490188) (lf 1810637) (lf 1810637))) (node (node (lf 7748434236364146507923) (lf 3473717) (lf 8117396137233185439766) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 16912416775) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564270277) (lf 1135009372893036598) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 127558583386144) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 102815008776339) (lf 3391835) (lf 990893079265738784) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 981890282486972480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151171) (lf 138550948331578) (lf 5839151171) (lf 5839151171)) (node (lf 16980484325) (lf 1022438074846249028) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1613957) (lf 16577781975) (lf 882783596853854222) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 954857687928700972) (lf 7305757431078695960632) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 981879284820557868) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691760790363645214744) (lf 981901275053113428) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13758734477) (lf 3195157) (lf 6936804515414115024916) (lf 13758734477)) (node (lf 130304812884109) (lf 1026926277217255488) (lf 130304812884109) (lf 130304812884109)) (node (lf 97926681115941660810297348) (lf 8043600170231632674868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038159) (lf 828743701940862996) (lf 14967038159) (lf 14967038159))) (node (node (lf 10256632912558071889926) (lf 3473723) (lf 8560280124589605617686) (lf 10256632912558071889926)) (node (lf 103916265447603) (lf 94568604172332) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698504331) (lf 9371873831031705026614) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 1022425978204897318) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 120958896783508) (lf 3359079) (lf 999907975236206624) (lf 120958896783508)) (node (lf 106115288719541) (lf 981901277603250260) (lf 106115288719541) (lf 106115288719541)) (node (lf 51132995624981) (lf 9371873836529263165504) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114718439) (lf 6051198665889813790732) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 335897) (lf 2056411) (lf 6936804512115580141582) (lf 335897)) (node (lf 3288670245) (lf 116557292929070) (lf 7969885253729721565240) (lf 3288670245)) (node (lf 1144019871287689398) (lf 138550545121326) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 52232909840411) (lf 1135032464785047638) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1187857) (lf 3293473) (lf 8117459186528457113620) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 113258758340686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834058006599) (lf 9371810779537410097204) (lf 47834058006599) (lf 47834058006599)) (node (lf 14899970264) (lf 1022424877619511318) (lf 14899970264) (lf 14899970264))) (node (node (lf 1253401) (lf 3227975) (lf 828746999200677914) (lf 1253401)) (node (lf 9002857884217955877012) (lf 927840489888661556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1062962225558880396) (lf 1144052856032051254) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909411) (lf 1022424879901212728) (lf 909411) (lf 909411))) (node (node (lf 999903581552459926) (lf 3482023) (lf 8191147092427720228900) (lf 999903581552459926)) (node (lf 34638576115739) (lf 126454441377894) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510599237781) (lf 9371972915721065496640) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007699) (lf 882782497342226444) (lf 1007699) (lf 1007699))))) (node (node (node (node (lf 548871) (lf 2007157) (lf 8117423153333391573004) (lf 548871)) (node (lf 1351717) (lf 3441023) (lf 8560280132286187012132) (lf 1351717)) (node (lf 35738222026797) (lf 7822257251347178405932) (lf 35738222026797) (lf 35738222026797)) (node (lf 103367511432038939215151174) (lf 1135026966555738188) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1138699) (lf 8523817025) (lf 792714901499150356) (lf 1138699)) (node (lf 3959808043) (lf 138550545784884) (lf 8191345268403510935620) (lf 3959808043)) (node (lf 4362543137) (lf 1144019866924613678) (lf 4362543137) (lf 4362543137)) (node (lf 14832853197) (lf 1144052859253276774) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812127763) (lf 3408175) (lf 6936723451720333836310) (lf 1812127763)) (node (lf 3959857203) (lf 138553767010404) (lf 3959857203) (lf 3959857203)) (node (lf 5436416071) (lf 1135026964945125428) (lf 5436416071) (lf 5436416071)) (node (lf 107598678058756990325784612) (lf 124806918242336) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 50031738707979) (lf 3539285) (lf 855780690384781344) (lf 50031738707979)) (node (lf 101717107859607) (lf 954865386187817018) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056395) (lf 1022435875286089788) (lf 2056395) (lf 2056395)))) (node (node (node (lf 1597579) (lf 8121147495) (lf 675618011578810382) (lf 1597579)) (node (lf 125906229502117) (lf 125354929872996) (lf 8117396151526836600880) (lf 125906229502117)) (node (lf 16980123837) (lf 7896125292435443646508) (lf 16980123837) (lf 16980123837)) (node (lf 135804116066455) (lf 1026933972792016974) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42334217707533) (lf 3293449) (lf 7231871355800711905300) (lf 42334217707533)) (node (lf 33538124849165) (lf 138550948438074) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624729795) (lf 119854821228590) (lf 13624729795) (lf 13624729795)) (node (lf 16980353237) (lf 1044959917515800588) (lf 16980353237) (lf 16980353237))) (node (node (lf 10182836929063844724740) (lf 3408183) (lf 7305757412386998288406) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 139654889193477) (lf 29140480991253) (lf 29140480991253)) (node (lf 5302231115) (lf 8043645207327418089526) (lf 5302231115) (lf 5302231115)) (node (lf 131407277777095) (lf 1022420480512458788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403094669) (lf 3539291) (lf 103359462211616) (lf 10403094669)) (node (lf 31339772813353) (lf 1144019869072605248) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150867) (lf 7822338327135587500096) (lf 14430150867) (lf 14430150867)) (node (lf 16980484269) (lf 1044959921273897028) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 319495) (lf 66528440295513) (lf 999877188910317582) (lf 319495)) (node (lf 127005875314855) (lf 94566926450732) (lf 8191201146618365050936) (lf 127005875314855)) (node (lf 69823216672815) (lf 1135032461966475308) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564384981) (lf 1135032464650829908) (lf 14564384981) (lf 14564384981))) (node (node (lf 9961448974183116652550) (lf 3162391) (lf 828743700665794580) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 138551351091264) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125908377182403) (lf 8043618184630142189620) (lf 125908377182403) (lf 125908377182403)) (node (lf 14966972575) (lf 1022421578950361108) (lf 14966972575) (lf 14966972575))) (node (node (lf 118207768879251) (lf 3375425) (lf 6493992588950267789338) (lf 118207768879251)) (node (lf 99517816152213) (lf 100066161770542) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132727140421) (lf 963870383869182006) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282196222757367775272) (lf 828759095103651888) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 87421577519247) (lf 3506535) (lf 1044956066809085984) (lf 87421577519247)) (node (lf 106115288719513) (lf 138552693473364) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995510293) (lf 954868682172563520) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906709681) (lf 8117234002149041668108) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 828740402130911246) (lf 1106053)) (node (lf 7046832169) (lf 9060679726) (lf 999900278654894136) (lf 7046832169)) (node (lf 1144019321196298398) (lf 918834384642424878) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 104576584825607806998102042) (lf 1144031961552978006) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 5435957263) (lf 3178789) (lf 693636808134836246) (lf 5435957263)) (node (lf 26941189365777) (lf 1144027564110495822) (lf 26941189365777) (lf 26941189365777)) (node (lf 98531217821732469624815622) (lf 1135019268363616308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1818840) (lf 124804904779802) (lf 1818840) (lf 1818840))) (node (node (lf 5972893719) (lf 3375437) (lf 828752495148040224) (lf 5972893719)) (node (lf 34638441930791) (lf 1026919681690992692) (lf 34638441930791) (lf 34638441930791)) (node (lf 1695823) (lf 8043645209526441345082) (lf 1695823) (lf 1695823)) (node (lf 811083) (lf 101161714188344) (lf 811083) (lf 811083))) (node (node (lf 158331889188880) (lf 3473779) (lf 7305739405685070168100) (lf 158331889188880)) (node (lf 94905178124558541550665754) (lf 139648580960376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470204565) (lf 1144019866925072448) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395718072385586) (lf 6936714439023520940044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))))) (node (node (node (node (lf 286739) (lf 7852564565) (lf 8117459182130410602508) (lf 286739)) (node (lf 55528357437477) (lf 3178881) (lf 792724799251415078) (lf 55528357437477)) (node (lf 106115557187757) (lf 837764096744439852) (lf 106115557187757) (lf 106115557187757)) (node (lf 119311441748167) (lf 1135033563625603148) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1812062219) (lf 3195139) (lf 882786895388737556) (lf 1812062219)) (node (lf 12550774955) (lf 1144013269854748679) (lf 8560289170271767347292) (lf 12550774955)) (node (lf 106115691389105) (lf 138552155930670) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853205) (lf 1022401787203895308) (lf 14832853205) (lf 14832853205))) (node (node (lf 10403094675) (lf 3178801) (lf 7010555464011580047382) (lf 10403094675)) (node (lf 12550840499) (lf 126452897874022) (lf 12550840499) (lf 12550840499)) (node (lf 5973286981) (lf 1135032462503346228) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644005) (lf 124807320944672) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10671579275) (lf 3473751) (lf 990888681219162144) (lf 10671579275)) (node (lf 100617327796375) (lf 1035930179480633402) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396576851988690042896) (lf 981886981401952314) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941613) (lf 1022424880303865918) (lf 1941613) (lf 1941613)))) (node (node (node (lf 7158066364012550996100) (lf 8523800663) (lf 675618014800035854) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 139648581017726) (lf 8117450194722365145136) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 927836089292013612) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 9371981930616901648462) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9887797121270329483268) (lf 3244301) (lf 6789194534027151147028) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 918839886025949248) (lf 97318390292645) (lf 97318390292645)) (node (lf 1613893) (lf 1144039658134208558) (lf 1613893) (lf 1613893)) (node (lf 69825364451415) (lf 846754801915494414) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 12147925139) (lf 3211577) (lf 8191201127926667378710) (lf 12147925139)) (node (lf 64325255864357) (lf 94568603566124) (lf 64325255864357) (lf 64325255864357)) (node (lf 13893214411) (lf 9371810780636921724982) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 990882084619517988) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14832328845) (lf 3318163) (lf 104458973855776) (lf 14832328845)) (node (lf 35737953542185) (lf 1026932875830526028) (lf 35737953542185) (lf 35737953542185)) (node (lf 14698602707) (lf 918839885153534016) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 127558583386192) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1368199) (lf 8120901689) (lf 7305649321597894688782) (lf 1368199)) (node (lf 8486322021408760414342) (lf 138550008930348) (lf 8117423177522647384120) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 138550008807468) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564384921) (lf 138552693162068) (lf 14564384921) (lf 14564384921))) (node (node (lf 87420906365067) (lf 3293463) (lf 846758099175309332) (lf 87420906365067)) (node (lf 26941189316623) (lf 1144019867529101376) (lf 26941189316623) (lf 26941189316623)) (node (lf 125908377247941) (lf 7527136372163099492404) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245034143) (lf 1022435872601735188) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 118208171532435) (lf 3178821) (lf 7231916395095520575514) (lf 118208171532435)) (node (lf 101716973625493) (lf 116558836432942) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132458639373) (lf 1135026965079343158) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 124806381568048) (lf 15638257865) (lf 15638257865))) (node (node (lf 122606218076303) (lf 3342697) (lf 747687703466000420) (lf 122606218076303)) (node (lf 864792845495992488) (lf 138552827691094) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 102762974726246480931749908) (lf 8412679173491640680512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15973843120) (lf 7231799293808627335180) (lf 15973843120) (lf 15973843120)))) (node (node (node (lf 1646727) (lf 8523800671) (lf 8117459183229922230286) (lf 1646727)) (node (lf 12416524455) (lf 139647037456430) (lf 8560145037491505184828) (lf 12416524455)) (node (lf 35738356228129) (lf 864793387331960878) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245066907) (lf 9371972930014716657754) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 3288604689) (lf 3309861) (lf 693636811356061718) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 116557293224020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 127008023060679) (lf 1135020367875260468) (lf 127008023060679) (lf 127008023060679)) (node (lf 843875) (lf 1022418280818081818) (lf 843875) (lf 843875))) (node (node (lf 3825475609) (lf 3408207) (lf 891802890870751264) (lf 3825475609)) (node (lf 34638307680279) (lf 837769596852715574) (lf 34638307680279) (lf 34638307680279)) (node (lf 61029271347279) (lf 7822338323837052616762) (lf 61029271347279) (lf 61029271347279)) (node (lf 109412288176133264657432618) (lf 999900278990553144) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1297071879269580816) (lf 3375481) (lf 7231970443788607258660) (lf 1297071879269580816)) (node (lf 105016045559987) (lf 94566053429292) (lf 105016045559987) (lf 105016045559987)) (node (lf 9002984002601856041108) (lf 1135020369485873228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 1335429) (lf 16980549845) (lf 6493920524759159963662) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3342721) (lf 7305766428382346068006) (lf 88255274378863047984037892)) (node (lf 12685107381) (lf 7600923344060025405484) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881943) (lf 1144052857508446284) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13624254603) (lf 3416479) (lf 6493992585651732906004) (lf 13624254603)) (node (lf 837764100167843978) (lf 1026920779659116598) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 106115624272048) (lf 1026933971449659438) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 1022418279878557708) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013723795) (lf 3309873) (lf 8191147084731138834454) (lf 12013723795)) (node (lf 12282388643) (lf 1144040758115811430) (lf 12282388643) (lf 12282388643)) (node (lf 7047159881) (lf 138550545678388) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 118753900298272) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14698111123) (lf 3227993) (lf 882806686598234144) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 918839887703670848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 9371972912422530613306) (lf 1728595) (lf 1728595)) (node (lf 1941733) (lf 1044959920871243838) (lf 1941733) (lf 1941733)))) (node (node (node (lf 565253) (lf 7986667575) (lf 792711602964267022) (lf 565253)) (node (lf 56628003282983) (lf 864785695381127212) (lf 990888681219424304) (lf 56628003282983)) (node (lf 35738356244527) (lf 1135023665873322028) (lf 35738356244527) (lf 35738356244527)) (node (lf 48934106603593) (lf 8043744303011894837332) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13758472331) (lf 3211535) (lf 7305703368091958116372) (lf 13758472331)) (node (lf 97318390243469) (lf 954868683179196480) (lf 97318390243469) (lf 97318390243469)) (node (lf 55531042054213) (lf 139646433427502) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 124804099866638) (lf 14967070935) (lf 14967070935))) (node (node (lf 14295670933) (lf 3326265) (lf 855766397941694486) (lf 14295670933)) (node (lf 93091568025198314593337380) (lf 918828892587393068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13893198019) (lf 9371864823832450269238) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 846767996055027750) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14832607381) (lf 3424613) (lf 990899676335603744) (lf 14832607381)) (node (lf 94298575369917379513745432) (lf 1026933975342153806) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569875) (lf 8043708263219759530048) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 5534662810227242549260) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 598021) (lf 1007707) (lf 6789194530728616263694) (lf 598021)) (node (lf 2751782949) (lf 98964972404782) (lf 8117450199120411656248) (lf 2751782949)) (node (lf 140200551866551) (lf 837768490630152238) (lf 140200551866551) (lf 140200551866551)) (node (lf 1794139) (lf 981902374564741206) (lf 1794139) (lf 1794139))) (node (node (lf 7600770206283894702214) (lf 3178785) (lf 8560145015501272629268) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 138552156397644) (lf 34637770711055) (lf 34637770711055)) (node (lf 8412670172895966150788) (lf 8412580087702768582708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699579551) (lf 1130500273559961622) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7895918115861830975622) (lf 3293509) (lf 8191147086930162090010) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 139648580960302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121509793800333) (lf 9371972910223507357750) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 1022420481854636088) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 122608365592727) (lf 3457387) (lf 7231916400593078714404) (lf 122608365592727)) (node (lf 864792845361676440) (lf 1144034162723766362) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510330785989) (lf 1135026965750431808) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007735) (lf 693631313797922828) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1646725) (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 1646725)) (node (lf 15637749925) (lf 918833288956182580) (lf 8117450202418946539582) (lf 15637749925)) (node (lf 4362592289) (lf 981886979388424238) (lf 4362592289) (lf 4362592289)) (node (lf 9224371956933029609626) (lf 1144034160576233562) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11879456911) (lf 3260711) (lf 828744798566613014) (lf 11879456911)) (node (lf 106114751766673) (lf 117656804851798) (lf 106114751766673) (lf 106114751766673)) (node (lf 127008023109831) (lf 954862085102796852) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1022424877887946778) (lf 1892579) (lf 1892579))) (node (node (lf 12416393367) (lf 3211601) (lf 792724797103849504) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 981884784928833590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 100949364644899552838074382) (lf 9371864826031473524794) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 882808887701962812) (lf 1941707) (lf 1941707))) (node (node (lf 87650737709102135901454371) (lf 3473785) (lf 882795692287361060) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 8043591158634331406380) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106587159) (lf 954875279242330188) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635)))))) (node (node (node (node (node (lf 155653) (lf 1859763) (lf 8117396131735627300876) (lf 155653)) (node (lf 12013854883) (lf 3359103) (lf 8117459195324550135844) (lf 12013854883)) (node (lf 9224227823600260169882) (lf 1135007173198659628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232641470487) (lf 1135024767532449868) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 1646745) (lf 1148555360443547838) (lf 7305604288900155785236) (lf 1646745)) (node (lf 3154485291) (lf 1035926877187244037) (lf 8117459212916736180292) (lf 3154485291)) (node (lf 4362575905) (lf 981890277923356718) (lf 4362575905) (lf 4362575905)) (node (lf 191321265094740) (lf 1144052859119059044) (lf 191321265094740) (lf 191321265094740))) (node (node (lf 1812111379) (lf 3457325) (lf 990874387567869974) (lf 1812111379)) (node (lf 864788446778294416) (lf 138553095938138) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8486466157489704943750) (lf 1135024765921837108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 124806381305888) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 972878684850667668) (lf 3424597) (lf 990883183660941344) (lf 972878684850667668)) (node (lf 105015777091751) (lf 864793393640243258) (lf 105015777091751) (lf 105015777091751)) (node (lf 1071978770998051014) (lf 8043735281518988918842) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958059) (lf 103360737443900) (lf 1958059) (lf 1958059)))) (node (node (node (lf 1597575) (lf 1135041811574325428) (lf 7305577264003856629774) (lf 1597575)) (node (lf 99517413531813) (lf 105563720572992) (lf 7231952435987167510576) (lf 99517413531813)) (node (lf 12953559221) (lf 1135012670756880428) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 1135024767666667598) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13624369291) (lf 3211529) (lf 738671708118220820) (lf 13624369291)) (node (lf 59926672416805) (lf 864793392096739386) (lf 59926672416805) (lf 59926672416805)) (node (lf 13356277955) (lf 981902372551442478) (lf 13356277955) (lf 13356277955)) (node (lf 2072797) (lf 1022424876948422668) (lf 2072797) (lf 2072797))) (node (node (lf 1220629) (lf 3506485) (lf 8191183113528157863958) (lf 1220629)) (node (lf 1482805) (lf 16912539768) (lf 1482805) (lf 1482805)) (node (lf 15638012101) (lf 9371783759039157452854) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 1022408385884373028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 102815008776331) (lf 3440987) (lf 999900278654697504) (lf 102815008776331)) (node (lf 9076653868811560468630) (lf 1026926278760759360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151123) (lf 1144016568390189114) (lf 5839151123) (lf 5839151123)) (node (lf 15906676941) (lf 990899678416175172) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1105927) (lf 16577781943) (lf 891790796242812942) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 981879285692973100) (lf 846777890384609336) (lf 88859811120682653817520134)) (node (lf 34638576148527) (lf 1135026964408254508) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048106303450790821912) (lf 1135026967092609108) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 7527046280383705464964) (lf 3277077) (lf 7010591491709087449108) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1035933474257108997) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 125907571876035) (lf 1135007173735530548) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587351) (lf 1022418280415428628) (lf 17114587351) (lf 17114587351))) (node (node (lf 10256777027746147745798) (lf 3506491) (lf 792718200034033690) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 138550009118764) (lf 101716973740197) (lf 101716973740197)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 124805710479398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120958896783500) (lf 3408231) (lf 120952453726240) (lf 120958896783500)) (node (lf 101717107974313) (lf 1026937273877037140) (lf 101717107974313) (lf 101717107974313)) (node (lf 51133264076869) (lf 7896161332227578953792) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 598041) (lf 2056379) (lf 7010591488410552565774) (lf 598041)) (node (lf 3825541157) (lf 125353251864622) (lf 8117459206319666413624) (lf 3825541157)) (node (lf 9371810785588751548574) (lf 1144013269854748718) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825608357357961290) (lf 1135033564296691798) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1140973581) (lf 3326241) (lf 990873288056635412) (lf 1140973581)) (node (lf 1450033) (lf 138552290615374) (lf 1450033) (lf 1450033)) (node (lf 56630687948871) (lf 7822338320538517733428) (lf 56630687948871) (lf 56630687948871)) (node (lf 14899970264) (lf 124804636737558) (lf 14899970264) (lf 14899970264))) (node (node (lf 1677910037) (lf 3260743) (lf 8117396139432208695322) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 954862087652933684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1062970472097464460) (lf 7527136375461634375738) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007727) (lf 882806690289319992) (lf 1007727) (lf 1007727))) (node (node (lf 999903581552459918) (lf 3359091) (lf 6936804524210208047140) (lf 999903581552459918)) (node (lf 34638576050203) (lf 138553901432934) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771141) (lf 1135033562820296768) (lf 134704738771141) (lf 134704738771141)) (node (lf 811091) (lf 76971182915596) (lf 811091) (lf 811091))))) (node (node (node (node (lf 155659) (lf 8121131109) (lf 7305793435686459179020) (lf 155659)) (node (lf 29140078338083) (lf 3473791) (lf 6936768496512700645414) (lf 29140078338083)) (node (lf 33539064504365) (lf 7896044227642150830124) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215151126) (lf 1026932873280389196) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1006739467) (lf 25770836032) (lf 828743699054985236) (lf 1006739467)) (node (lf 3959775267) (lf 138550545801268) (lf 972886377069412422) (lf 3959775267)) (node (lf 4362477601) (lf 954875276826345518) (lf 4362477601) (lf 4362477601)) (node (lf 16980353243) (lf 139654889193592) (lf 16980353243) (lf 16980353243))) (node (node (lf 5570224147) (lf 3440943) (lf 747680006884605974) (lf 5570224147)) (node (lf 3959873587) (lf 138553767026788) (lf 3959873587) (lf 3959873587)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 103360737280032) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1270046982567772170) (lf 3359063) (lf 882802288551657504) (lf 1270046982567772170)) (node (lf 135802102669479) (lf 963872585442574394) (lf 135802102669479) (lf 135802102669479)) (node (lf 8781650092016033906830) (lf 1135024766324490298) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056363) (lf 990895278759051324) (lf 2056363) (lf 2056363)))) (node (node (node (lf 1335443) (lf 8121147479) (lf 6124994650483552600078) (lf 1335443)) (node (lf 6641602578041397330052) (lf 10604306552) (lf 8191183127821809025072) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 918828890037256236) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 1135032464248176718) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9887652990688889487364) (lf 3326217) (lf 7305658332095684329492) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 138550948454458) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14161600707) (lf 138553095569454) (lf 14161600707) (lf 14161600707)) (node (lf 16980353229) (lf 1022398488803180558) (lf 16980353229) (lf 16980353229))) (node (node (lf 10182981044251920580612) (lf 3424567) (lf 846759198686937110) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 139654889250942) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107537483) (lf 8412580088802280210486) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777063) (lf 1022421580024102948) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12684845205) (lf 3342685) (lf 972880879511109664) (lf 12684845205)) (node (lf 66524279136309) (lf 954875281792467020) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698586323) (lf 7896125303430559924288) (lf 14698586323) (lf 14698586323)) (node (lf 15906480301) (lf 1044959921408114758) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 581639) (lf 66528440295481) (lf 6493992582353198022670) (lf 581639)) (node (lf 127005875298467) (lf 138550008184837) (lf 7231979461982978293816) (lf 127005875298467)) (node (lf 106115691405495) (lf 9371972904725949218860) (lf 106115691405495) (lf 106115691405495)) (node (lf 119311441764553) (lf 9371972926716181774420) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9961593089371192508422) (lf 3211543) (lf 8117396136133673811988) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 138551350525959) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117111747322053) (lf 837768494790950964) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 1022424877485293588) (lf 17114587295) (lf 17114587295))) (node (node (lf 100615985504407) (lf 3547567) (lf 7305649328194964455450) (lf 100615985504407)) (node (lf 103916265447589) (lf 102265185058862) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388872717) (lf 1135024766056054838) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257893) (lf 1022418282294476848) (lf 15638257893) (lf 15638257893))) (node (node (lf 105014032031895) (lf 3539303) (lf 6789149506826970382372) (lf 105014032031895)) (node (lf 106115288703145) (lf 1144030864188883028) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726248130400632900) (lf 1135023667215499328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15973843176) (lf 8559955859918876213260) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 1187975) (lf 1139548160517701820) (lf 8191183109130111352846) (lf 1187975)) (node (lf 7046897705) (lf 16912523310) (lf 8560280143281303289912) (lf 7046897705)) (node (lf 1581121) (lf 100063611633710) (lf 1581121) (lf 1581121)) (node (lf 122610379350227) (lf 1144052858179534934) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 2214731789) (lf 3195173) (lf 6493947550754970746902) (lf 2214731789)) (node (lf 35737416622121) (lf 1026937272199315540) (lf 35737416622121) (lf 35737416622121)) (node (lf 98531217821735768226848774) (lf 9371864822732938641460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1802456) (lf 1022407285701640218) (lf 1802456) (lf 1802456))) (node (node (lf 2214797333) (lf 3440973) (lf 846766893925957664) (lf 2214797333)) (node (lf 34638441930775) (lf 98966650683444) (lf 34638441930775) (lf 34638441930775)) (node (lf 44535523139599) (lf 8486367067296275890234) (lf 44535523139599) (lf 44535523139599)) (node (lf 811051) (lf 124806918438968) (lf 811051) (lf 811051))) (node (node (lf 158333969637400) (lf 3506547) (lf 828752496758816804) (lf 158333969637400)) (node (lf 94905178124558541550600218) (lf 139654889455742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406084) (lf 1144052856703139904) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852564533) (lf 8560181039900245147660) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 3244417) (lf 8191147093527231856678) (lf 55528894308389)) (node (lf 12953559227) (lf 1135009372221947948) (lf 12953559227) (lf 12953559227)) (node (lf 119311441748119) (lf 9371981929517390020684) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 9597722763) (lf 3227907) (lf 891794094777696276) (lf 9597722763)) (node (lf 11611234443) (lf 1144013270459334708) (lf 11611234443) (lf 11611234443)) (node (lf 106115557171377) (lf 1144026463994478638) (lf 106115557171377) (lf 106115557171377)) (node (lf 139103053766861) (lf 124803965255692) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 12013707411) (lf 3211569) (lf 7231916392896497319958) (lf 12013707411)) (node (lf 12148170915) (lf 138553900974085) (lf 12148170915) (lf 12148170915)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 124807723647008) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12550660251) (lf 3490135) (lf 999895880608120864) (lf 12550660251)) (node (lf 105015642742935) (lf 102265185566778) (lf 105015642742935) (lf 105015642742935)) (node (lf 1513254010252525584) (lf 1135026965347778618) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7315693645) (lf 104460249071678) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 106501) (lf 8523800631) (lf 8117243010447808053262) (lf 106501)) (node (lf 8412526040113757855876) (lf 139648581034110) (lf 8191237171017337569328) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 1135020367338389548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076798002144061472918) (lf 138552290508878) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9731940491) (lf 3260685) (lf 6936768486617095995412) (lf 9731940491)) (node (lf 97318390292621) (lf 927847085280706624) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412128323) (lf 138553900974126) (lf 46734412128323) (lf 46734412128323)) (node (lf 69825364451407) (lf 1022420479036063758) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14295408787) (lf 3227961) (lf 8560136009401529499670) (lf 14295408787)) (node (lf 33538661720085) (lf 810742501530304556) (lf 33538661720085) (lf 33538661720085)) (node (lf 13758980291) (lf 7822338321638029361206) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 1044959919126413348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14832607387) (lf 3514795) (lf 972881979022753824) (lf 14832607387)) (node (lf 66524816023605) (lf 112160790216780) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134467) (lf 1135019269168922688) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 999917871176597592) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1630343) (lf 66527500640313) (lf 738668409583337486) (lf 1630343)) (node (lf 1035927981128999046) (lf 1144008872278605868) (lf 8191210153817619808312) (lf 1035927981128999046)) (node (lf 140200686117047) (lf 1144008871808794668) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564368585) (lf 1144030862041350228) (lf 14564368585) (lf 14564368585))) (node (node (lf 113810124972175) (lf 3326231) (lf 7231979442191768993812) (lf 113810124972175)) (node (lf 34637904994319) (lf 1035940071326973957) (lf 34637904994319) (lf 34637904994319)) (node (lf 7822338331541218279556) (lf 7600923348458071916596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202699612319) (lf 1044959918052671508) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 118209782145171) (lf 3195205) (lf 7305703371390492999706) (lf 118209782145171)) (node (lf 134702591025317) (lf 125354929586222) (lf 134702591025317) (lf 134702591025317)) (node (lf 100344827939109294114947140) (lf 8486529194683838267446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 972874283179769904) (lf 15638257833) (lf 15638257833))) (node (node (lf 122608365592731) (lf 3359083) (lf 8560036937906308562980) (lf 122608365592731)) (node (lf 864792845495992472) (lf 1026940572411920474) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 121510599237843) (lf 1135024766727143488) (lf 121510599237843) (lf 121510599237843)) (node (lf 15973810352) (lf 675616915288408076) (lf 15973810352) (lf 15973810352)))) (node (node (node (lf 1187973) (lf 8523735103) (lf 8560181040999756775438) (lf 1187973)) (node (lf 15637749927) (lf 819754097288069172) (lf 8117450201319434911804) (lf 15637749927)) (node (lf 4362592313) (lf 918836583665713198) (lf 4362592313) (lf 4362592313)) (node (lf 122610245001371) (lf 1135033564565127258) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 5436088337) (lf 3162407) (lf 8117261029244364079126) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 138552693268564) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 118211393151171) (lf 9371873829932193398836) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 846761398985261082) (lf 811075) (lf 811075))) (node (node (lf 5972959257) (lf 3440975) (lf 90165322481696) (lf 5972959257)) (node (lf 34638307581975) (lf 864791194616987702) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232238784527) (lf 7896125300132025040954) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 1335331) (lf 3408249) (lf 846766895268331556) (lf 1335331)) (node (lf 105016045559963) (lf 138550008201260) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002017000365523092) (lf 9371873843126332932172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 1597573) (lf 16980549813) (lf 6789068429939049660430) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 126452897726469) (lf 855775194034716710) (lf 88255274414891845003001860)) (node (lf 139100906021045) (lf 7822284272944942678060) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804250415303) (lf 8043735292514105196622) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 10403045515) (lf 3514795) (lf 6789140490831622602772) (lf 10403045515)) (node (lf 1417261) (lf 100064618807350) (lf 1417261) (lf 1417261)) (node (lf 106115490054320) (lf 113257751363630) (lf 106115490054320) (lf 106115490054320)) (node (lf 16980353237) (lf 846753702403866636) (lf 16980353237) (lf 16980353237))) (node (node (lf 14161207443) (lf 3375413) (lf 6936804516513626652694) (lf 14161207443)) (node (lf 12282388627) (lf 1144040758250029158) (lf 12282388627) (lf 12282388627)) (node (lf 13490512069) (lf 1144013269855305780) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 124809065988128) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12550627467) (lf 3277145) (lf 891813885987192864) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 927847086958428224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 1035930176930496570) (lf 5839167571) (lf 5839167571)) (node (lf 2072813) (lf 1022425980218163268) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1155205) (lf 17114783975) (lf 828740400520101902) (lf 1155205)) (node (lf 30239724199971) (lf 864785690750451719) (lf 999895880608383024) (lf 30239724199971)) (node (lf 69823350956091) (lf 9371900847131911159852) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882133) (lf 1135024768069320788) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 112711552835723) (lf 3244303) (lf 792714903646765076) (lf 112711552835723)) (node (lf 130304007577765) (lf 981890280809250880) (lf 130304007577765) (lf 130304007577765)) (node (lf 55531042086981) (lf 139654889193518) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 1022401787740766228) (lf 14967070927) (lf 14967070927))) (node (node (lf 7822230218758660702340) (lf 3359035) (lf 882787995705966614) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 963864888861179948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698537163) (lf 8412643139197063512118) (lf 14698537163) (lf 14698537163)) (node (lf 1908841) (lf 1022420480646676518) (lf 1908841) (lf 1908841))) (node (node (lf 14832607373) (lf 3457381) (lf 1044942872669356064) (lf 14832607373)) (node (lf 94300641405253634983526424) (lf 113260301844558) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8043744303020015894674) (lf 8412643144694621651008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1958119) (lf 639588115048153100) (lf 1958119) (lf 1958119)))) (node (node (node (lf 204817) (lf 1007675) (lf 7305703364793423233038) (lf 204817)) (node (lf 3288670247) (lf 102263507337262) (lf 8191237175415384080440) (lf 3288670247)) (node (lf 140200551866527) (lf 864790088797028398) (lf 140200551866527) (lf 140200551866527)) (node (lf 52233044189211) (lf 1135026967226826838) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 927820697673220230) (lf 3211553) (lf 8117450179329202356244) (lf 927820697673220230)) (node (lf 91277957943850287122169894) (lf 138552155930631) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8412670172896167501956) (lf 8486367063997741006900) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699514015) (lf 846759199962005526) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 7896026202252887867526) (lf 3342661) (lf 6936804518712649908250) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 837768497341087796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130305886822541) (lf 1135033562149208118) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 846777893270290488) (lf 893027) (lf 893027))) (node (node (lf 122608365592719) (lf 3506539) (lf 7305703376888051138596) (lf 122608365592719)) (node (lf 1531963) (lf 125354929750116) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 9371927879724791709760) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 738667307118886924) (lf 974947) (lf 974947)))) (node (node (node (lf 1253521) (lf 140204310257855) (lf 6936651393026784149524) (lf 1253521)) (node (lf 12416589993) (lf 954862085975212084) (lf 8191237178713918963774) (lf 12416589993)) (node (lf 35738222010417) (lf 1026922976333217838) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224362949183415074970) (lf 1144052858447970394) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11879456909) (lf 3309863) (lf 846759197344530454) (lf 11879456909)) (node (lf 12953460909) (lf 138552827486294) (lf 12953460909) (lf 12953460909)) (node (lf 7896134315035445444742) (lf 1135023666410192948) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 124804905173018) (lf 1859779) (lf 1859779))) (node (node (lf 14563877015) (lf 3244369) (lf 828753594659684384) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 1026920781202620470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122609439695047) (lf 8412643141396086767674) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941675) (lf 1022424880169648188) (lf 1941675) (lf 1941675))) (node (node (lf 11208532131) (lf 3506553) (lf 7969876235535350530084) (lf 11208532131)) (node (lf 9224227824150620029098) (lf 810742498980167724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232775721031) (lf 1135023668020805708) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 6936804511016068513804) (lf 2023603) (lf 2023603)))))) (node (node (node (node (node (lf 90119) (lf 1728691) (lf 8191183108030599725068) (lf 90119)) (node (lf 12013887651) (lf 3383707) (lf 990882084149657636) (lf 12013887651)) (node (lf 1548349) (lf 7527109346167288709164) (lf 1548349) (lf 1548349)) (node (lf 65427317907527) (lf 9371909871923351961676) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 1646761) (lf 1148555359906676926) (lf 693635711844433940) (lf 1646761)) (node (lf 3020251171) (lf 98964972961844) (lf 8560181070686570725444) (lf 3020251171)) (node (lf 35737953509409) (lf 105561169854510) (lf 35737953509409) (lf 35737953509409)) (node (lf 191321265045580) (lf 138553901121638) (lf 191321265045580) (lf 191321265045580))) (node (node (lf 3422724115) (lf 3522861) (lf 6936714444521079078934) (lf 3422724115)) (node (lf 1466419) (lf 1035953265466703877) (lf 1466419) (lf 1466419)) (node (lf 1646665) (lf 9371909858729212428340) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 138000520839200) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1269787) (lf 3473749) (lf 828759092217905184) (lf 1269787)) (node (lf 105015777091735) (lf 918836589168787514) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071970524325265550) (lf 1135023666812846138) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859787) (lf 124807186874428) (lf 1859787) (lf 1859787)))) (node (node (node (lf 1204363) (lf 2023543) (lf 666610815545278478) (lf 1204363)) (node (lf 125905692598437) (lf 113260301967438) (lf 7305739412282139934768) (lf 125905692598437)) (node (lf 139101174472885) (lf 9371810775139363586092) (lf 139101174472885) (lf 139101174472885)) (node (lf 122609976533143) (lf 981897976518230094) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 7453250302387237781643) (lf 3227913) (lf 8117306064141126238228) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 102263507845178) (lf 33538393350157) (lf 33538393350157)) (node (lf 13624713411) (lf 117655797940270) (lf 13624713411) (lf 13624713411)) (node (lf 139103053717709) (lf 124803965648908) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 46732801122323) (lf 3522869) (lf 7010609507207108591638) (lf 46732801122323)) (node (lf 31339638579237) (lf 139646903238776) (lf 31339638579237) (lf 31339638579237)) (node (lf 15638143177) (lf 7527136373262611120182) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 1022418281489170468) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 120409073901723) (lf 3473755) (lf 1044936275599491104) (lf 120409073901723)) (node (lf 1515577) (lf 105563720450112) (lf 1515577) (lf 1515577)) (node (lf 6107586627) (lf 1144052856300486714) (lf 6107586627) (lf 6107586627)) (node (lf 15906676909) (lf 1022439174357893188) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 122887) (lf 16577650871) (lf 78070694543374) (lf 122887)) (node (lf 88859811120685952419553286) (lf 1026915281966759980) (lf 7969840217733447778360) (lf 88859811120685952419553286)) (node (lf 69823216705591) (lf 9371927868729675431980) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900403601495359512) (lf 9371927890719907987540) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 1171471) (lf 3293461) (lf 7231952420594004721684) (lf 1171471)) (node (lf 8707709976289488486564) (lf 105562176946240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747289283) (lf 9371765743541136310324) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038111) (lf 846758100450377748) (lf 14967038111) (lf 14967038111))) (node (node (lf 84023517546404981246148614) (lf 3522875) (lf 828746997589868570) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 1144008873956327468) (lf 101716973740181) (lf 101716973740181)) (node (lf 1679437) (lf 1135023666544410678) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 1022435873809694758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 990895282450497676) (lf 3424615) (lf 122052099571744) (lf 990895282450497676)) (node (lf 101717107974297) (lf 1035944473131794516) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133264076821) (lf 8043735284817523802176) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718415) (lf 7010429357724455305228) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 598057) (lf 1139548161054703836) (lf 7231952417295469838350) (lf 598057)) (node (lf 7046766629) (lf 126450682675205) (lf 8191246182614638837816) (lf 7046766629)) (node (lf 1144019871287689374) (lf 837769590141796398) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 104576584825608357357961242) (lf 9371981935014948159574) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 2214731791) (lf 3359011) (lf 1044916484390387732) (lf 2214731791)) (node (lf 26941189365801) (lf 138552290164743) (lf 26941189365801) (lf 26941189365801)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14899970264) (lf 1022435872735952918) (lf 14899970264) (lf 14899970264))) (node (node (lf 2214797335) (lf 3293511) (lf 8191183115727181119514) (lf 2214797335)) (node (lf 1499191) (lf 963869286907691060) (lf 1499191) (lf 1499191)) (node (lf 8707854107422429315212) (lf 7600923351756606799930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909387) (lf 891813887933464632) (lf 909387) (lf 909387))) (node (node (lf 999903581552427150) (lf 3391859) (lf 7010591500505180471332) (lf 999903581552427150)) (node (lf 32439015923739) (lf 1144040759793533030) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307415701) (lf 9371981922920320254016) (lf 119311307415701) (lf 119311307415701)) (node (lf 811059) (lf 990868890009731084) (lf 811059) (lf 811059))))) (node (node (node (node (lf 286731) (lf 8121131093) (lf 8117450174931155845132) (lf 286731)) (node (lf 55528894275619) (lf 3506559) (lf 7231916401692590342182) (lf 55528894275619)) (node (lf 35738221977645) (lf 8043618180232095678508) (lf 35738221977645) (lf 35738221977645)) (node (lf 103367511432038389123694614) (lf 1135032464113958988) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1812045835) (lf 25770786880) (lf 846758097832902676) (lf 1812045835)) (node (lf 3959775243) (lf 1144013269854748677) (lf 990900775847329862) (lf 3959775243)) (node (lf 96716463925156082222497824) (lf 963882476215304238) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1810651) (lf 138001326563388) (lf 1810651) (lf 1810651))) (node (node (lf 3422773267) (lf 3457327) (lf 6789194535126662774806) (lf 3422773267)) (node (lf 3959840803) (lf 1144039658738401380) (lf 3959840803) (lf 3959840803)) (node (lf 7047028807) (lf 8486529193584326639668) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 124807186710560) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1270064574753816586) (lf 3408215) (lf 891809487940616224) (lf 1270064574753816586)) (node (lf 135802102669463) (lf 981886983952089146) (lf 135802102669463) (lf 135802102669463)) (node (lf 44535523156041) (lf 9371909862027747311674) (lf 44535523156041) (lf 44535523156041)) (node (lf 1663147) (lf 999902478013808700) (lf 1663147) (lf 1663147)))) (node (node (node (lf 1597587) (lf 8121147447) (lf 6936651389728249266190) (lf 1597587)) (node (lf 8412490009117514285188) (lf 16912728197) (lf 7010609521500759752752) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 1135019267826745388) (lf 139100905971885) (lf 139100905971885)) (node (lf 8191327264458147414166) (lf 9371972923417646891086) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 9887797105876965343236) (lf 3178765) (lf 747678907372978196) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 1144016568994218042) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14161633475) (lf 1144034160575987758) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 124804099473422) (lf 1826911) (lf 1826911))) (node (node (lf 83418980840614172431630340) (lf 3473719) (lf 7969840199041750106134) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 139654889193479) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107553867) (lf 864791192066850870) (lf 6107553867) (lf 6107553867)) (node (lf 135805324288199) (lf 1022424878559035428) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14832328853) (lf 3162463) (lf 999902477677985824) (lf 14832328853)) (node (lf 66524816023607) (lf 963882481047224396) (lf 66524816023607) (lf 66524816023607)) (node (lf 14295916739) (lf 8043699256020504772672) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 124809065988176) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1171591) (lf 8121032793) (lf 6789140487533087719438) (lf 1171591)) (node (lf 819747502366670982) (lf 138550008913964) (lf 7305766438277950718008) (lf 819747502366670982)) (node (lf 106115691405471) (lf 1135033561478119468) (lf 106115691405471) (lf 106115691405471)) (node (lf 119311441764505) (lf 1135033564162474068) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 81605370723237347941498886) (lf 3227927) (lf 8560117993903508357140) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 138551351107648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 125907840344261) (lf 1135009372758818868) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099727) (lf 81370504888340) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 118209782161559) (lf 3359043) (lf 8117315074638915878938) (lf 118209782161559)) (node (lf 103916265447573) (lf 105563719991342) (lf 103916265447573) (lf 103916265447573)) (node (lf 59929625501773) (lf 8412697182392592056374) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108608659657) (lf 846773493613166640) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 122606218076311) (lf 3211625) (lf 7010510435711887654948) (lf 122606218076311)) (node (lf 106115288703129) (lf 1026938373388664918) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130857723297968) (lf 6493929530858903093260) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1253511) (lf 9335178535360133824700) (lf 7231970431693979353102) (lf 1253511)) (node (lf 11342766245) (lf 16912539694) (lf 7231979464182001549372) (lf 11342766245)) (node (lf 35738356260897) (lf 138550679355438) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610379350219) (lf 1026940569861783642) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 3288473613) (lf 3227941) (lf 7231817313704694988822) (lf 3288473613)) (node (lf 35737416622097) (lf 1035944469373550597) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211393167559) (lf 8043708256622689763380) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 1022408385213284378) (lf 1859683) (lf 1859683))) (node (node (lf 3825410069) (lf 3457357) (lf 855774093314916384) (lf 3825410069)) (node (lf 65425170178103) (lf 138550545989684) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232238784583) (lf 1135012671696404538) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007659) (lf 1022435875017654328) (lf 1007659) (lf 1007659))) (node (node (lf 158333969637392) (lf 3539315) (lf 8117396144929766834212) (lf 158333969637392)) (node (lf 94905178115550791936065562) (lf 837764092583591980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8117540287063797563540) (lf 7822347340931912024140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056437) (lf 747674509326467084) (lf 2056437) (lf 2056437))))) (node (node (node (node (lf 1138821) (lf 7852433461) (lf 666610812324053006) (lf 1138821)) (node (lf 55528894341157) (lf 3277185) (lf 7010591501604692099110) (lf 55528894341157)) (node (lf 139101174472891) (lf 9371783753541599313964) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110881991) (lf 138552156291148) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 10403029131) (lf 3260675) (lf 81369229426708) (lf 10403029131)) (node (lf 12550758563) (lf 864791193073483830) (lf 12550758563) (lf 12550758563)) (node (lf 106115624304824) (lf 963883575726948398) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832853197) (lf 1022407284762116108) (lf 14832853197) (lf 14832853197))) (node (node (lf 14161191059) (lf 3244337) (lf 7305703369191469744150) (lf 14161191059)) (node (lf 12148170899) (lf 138553901228134) (lf 12148170899) (lf 12148170899)) (node (lf 5973352521) (lf 1135033562014990388) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 124807857881120) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14698143899) (lf 3178841) (lf 846777889042399264) (lf 14698143899)) (node (lf 135802505322647) (lf 138550948642874) (lf 135802505322647) (lf 135802505322647)) (node (lf 1513254010252492816) (lf 9371927876426256826426) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7315693613) (lf 124807321092158) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 172037) (lf 7986798679) (lf 8117261024846317568014) (lf 172037)) (node (lf 1368103) (lf 94566925844524) (lf 891809488611885104) (lf 1368103)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 1144027563506466894) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 112709673787531) (lf 3326221) (lf 7010555462912068419604) (lf 112709673787531)) (node (lf 95119232770189) (lf 927847085414924352) (lf 95119232770189) (lf 95119232770189)) (node (lf 55531042021443) (lf 1144040757645852718) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364418639) (lf 1022421578547707918) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 12147957909) (lf 3277113) (lf 7231979443291280621590) (lf 12147957909)) (node (lf 64324987297813) (lf 837764099294576684) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698520779) (lf 7896125297933001785398) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 1022413883576811558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12684796045) (lf 3375461) (lf 891820483057057824) (lf 12684796045)) (node (lf 66524279119913) (lf 138552156602444) (lf 66524279119913) (lf 66524279119913)) (node (lf 14430134419) (lf 9371864829330008408128) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 1044959922616074328) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 139271) (lf 113643491687329514818043960) (lf 7010510423617259749390) (lf 139271)) (node (lf 1035927981061849222) (lf 1144008871808172039) (lf 8560145035292481929272) (lf 1035927981061849222)) (node (lf 140200686117023) (lf 1144052855360962604) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564368537) (lf 1144052858045317204) (lf 14564368537) (lf 14564368537))) (node (node (lf 113810124955787) (lf 3162395) (lf 7305766418486741418004) (lf 113810124955787)) (node (lf 61026184060943) (lf 112159112495180) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699579599) (lf 124804636344342) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 118209782210711) (lf 3227973) (lf 792718202181648410) (lf 118209782210711)) (node (lf 134702591025301) (lf 10604183598) (lf 134702591025301) (lf 134702591025301)) (node (lf 100344827939107644646129676) (lf 1026920778652483638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 999895880944042032) (lf 15638241481) (lf 15638241481))) (node (node (lf 105014031999119) (lf 3391851) (lf 6789194542823244169252) (lf 105014031999119)) (node (lf 833265998702641304) (lf 119857371611226) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311307530437) (lf 8412697187890150195264) (lf 119311307530437) (lf 119311307530437)) (node (lf 15839592624) (lf 8117243009348296425484) (lf 15839592624) (lf 15839592624)))) (node (node (node (lf 1253509) (lf 8523604031) (lf 990869989521752078) (lf 1253509)) (node (lf 11879653541) (lf 864790088797028359) (lf 8191237177614407335996) (lf 11879653541)) (node (lf 35738356162593) (lf 954865381221548078) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224371956933029675210) (lf 9371981937213971415130) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 5436219409) (lf 3211559) (lf 747680004065984534) (lf 5436219409)) (node (lf 106114751766697) (lf 138552693284948) (lf 106114751766697) (lf 106114751766697)) (node (lf 127007486173379) (lf 7896161325630509187124) (lf 127007486173379) (lf 127007486173379)) (node (lf 811043) (lf 1022420479841370138) (lf 811043) (lf 811043))) (node (node (lf 5973155865) (lf 3457359) (lf 990882084149297184) (lf 5973155865)) (node (lf 65425170161703) (lf 918834390145531958) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232104501263) (lf 918836586618650682) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 855787289937690684) (lf 1941731) (lf 1941731))) (node (node (lf 2617548835) (lf 3424633) (lf 855774094523088932) (lf 2617548835)) (node (lf 103916399648923) (lf 1144008871808188460) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834291348) (lf 7896161338824648720460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056439) (lf 792710505600253964) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 16443547861) (lf 6936642382528994508814) (lf 1138823)) (node (lf 99517413499043) (lf 16912539653) (lf 990883183661285414) (lf 99517413499043)) (node (lf 12685107373) (lf 7896071249239915102252) (lf 12685107373) (lf 12685107373)) (node (lf 119311441649815) (lf 1135023668155023438) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 11476787339) (lf 3547567) (lf 7010501419716539875348) (lf 11476787339)) (node (lf 24741897609229) (lf 138550680002614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1597507) (lf 138552290164782) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 1022420478901846028) (lf 1810645) (lf 1810645))) (node (node (lf 12013756563) (lf 3391797) (lf 7010591492808599076886) (lf 12013756563)) (node (lf 12550824099) (lf 16912416773) (lf 12550824099) (lf 12550824099)) (node (lf 14564270279) (lf 1144052855897833524) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127239) (lf 120952923586592) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14698111115) (lf 3293529) (lf 101160438923296) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 954868684722700352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1135033562417643578) (lf 6107603027) (lf 6107603027)) (node (lf 1941709) (lf 124807723745348) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1220741) (lf 17114783959) (lf 846754799298019342) (lf 1220741)) (node (lf 56628540203047) (lf 864785695515344940) (lf 7010609525898806263864) (lf 56628540203047)) (node (lf 35738356211759) (lf 8043744281021662281772) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106603545) (lf 9371909876321398472788) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 11611021453) (lf 3326223) (lf 8117360107336654782484) (lf 11611021453)) (node (lf 103915728511117) (lf 1026926277083037760) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926090784102505085681668) (lf 7084369478396991160372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 124804502126612) (lf 17114587355) (lf 17114587355))) (node (node (lf 1237015) (lf 3391803) (lf 8117450180428713984022) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 981879287370694700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13893197963) (lf 927841586850152502) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755045) (lf 1022421580158320678) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 103364428988556) (lf 3506533) (lf 108857020432416) (lf 103364428988556)) (node (lf 94300641436780481776779288) (lf 138552290820174) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1744981) (lf 927847084408291392) (lf 1744981) (lf 1744981)) (node (lf 2089199) (lf 639588118269378572) (lf 2089199) (lf 2089199)))) (node (node (node (lf 335889) (lf 2072827) (lf 792711605111881742) (lf 335889)) (node (lf 3825541159) (lf 105562042269742) (lf 8560172056890246201400) (lf 3825541159)) (node (lf 140200551833759) (lf 981883680853491758) (lf 140200551833759) (lf 140200551833759)) (node (lf 51133398278171) (lf 9371927891819419615318) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 927828394321764486) (lf 3244321) (lf 8560172037099036901396) (lf 927828394321764486)) (node (lf 91277957880799342247591950) (lf 1144026463994478597) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1630279) (lf 864790092555223092) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 1022420479572934678) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7896026205551489900678) (lf 3162439) (lf 7010591495007622332442) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 864790095105359924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1062970472097464516) (lf 138550679896118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007725) (lf 855785090914435128) (lf 1007725) (lf 1007725))) (node (node (lf 855771350710796430) (lf 3539307) (lf 792723699739787300) (lf 855771350710796430)) (node (lf 34638710399003) (lf 138553767215204) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510599237829) (lf 1026926276210622528) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 792710503452639244) (lf 974931) (lf 974931)))) (node (node (node (lf 1384593) (lf 140203773386943) (lf 675621313334919188) (lf 1384593)) (node (lf 15637815465) (lf 954862086109429812) (lf 891817185193279550) (lf 15637815465)) (node (lf 35738222010401) (lf 102262634922030) (lf 35738222010401) (lf 35738222010401)) (node (lf 9224371956382669815962) (lf 1135033565236215908) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 96766755192972) (lf 3326247) (lf 855766396733489174) (lf 96766755192972)) (node (lf 11879686289) (lf 138552827502678) (lf 11879686289) (lf 11879686289)) (node (lf 8486430125394151096454) (lf 9371900851529957670964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 1044959918455324698) (lf 1859747) (lf 1859747))) (node (node (lf 12416393365) (lf 3260753) (lf 846767993437601824) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 100066162311222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 131406606491847) (lf 927843785873408058) (lf 131406606491847) (lf 131406606491847)) (node (lf 1958115) (lf 882808889312575548) (lf 1958115) (lf 1958115))) (node (node (lf 11476967587) (lf 3187075) (lf 8117450188125295378468) (lf 11476967587)) (node (lf 9224227824150620029082) (lf 1135006073687015468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65427317923927) (lf 9371900864724097204300) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056419) (lf 7010591487311040937996) (lf 2056419) (lf 2056419)))))) (node (node (node (node (node (lf 155655) (lf 9224480056518695862450) (lf 7010609501709550452748) (lf 155655)) (node (lf 8338730055520019054755) (lf 3408255) (lf 8191345250811324891172) (lf 8338730055520019054755)) (node (lf 35738222026805) (lf 7600896322462261133356) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232641372183) (lf 981896877006602316) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 7379454317793767374980) (lf 9408965512754617893054) (lf 738671705165398036) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 98965107179572) (lf 1044942872669454404) (lf 3959791659)) (node (lf 4362543153) (lf 138551350525998) (lf 4362543153) (lf 4362543153)) (node (lf 14832853205) (lf 1144040757646000230) (lf 14832853205) (lf 14832853205))) (node (node (lf 5570207763) (lf 3359023) (lf 738672807629848598) (lf 5570207763)) (node (lf 3691421747) (lf 125353252028516) (lf 3691421747) (lf 3691421747)) (node (lf 4899528773) (lf 981883682867068980) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 101161713991712) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 50031738707987) (lf 3490133) (lf 846773490995822624) (lf 50031738707987)) (node (lf 135802505339063) (lf 927843788423544890) (lf 135802505339063) (lf 135802505339063)) (node (lf 1071978770998050958) (lf 9371900854828492554298) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1859755) (lf 972880880249536572) (lf 1859755) (lf 1859755)))) (node (node (node (lf 1335435) (lf 8523817079) (lf 8117234003248553295886) (lf 1335435)) (node (lf 125906229469349) (lf 119857371734106) (lf 828759093828583472) (lf 125906229469349)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 135804653068439) (lf 1135026966689955918) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1155085) (lf 3260681) (lf 8560027921910960783380) (lf 1155085)) (node (lf 59927477755949) (lf 102263642062906) (lf 59927477755949) (lf 59927477755949)) (node (lf 14161584323) (lf 138552827101230) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 1022435872064864268) (lf 14832804045) (lf 14832804045))) (node (node (lf 46732801155093) (lf 3359031) (lf 7231970436092025864214) (lf 46732801155093)) (node (lf 31339638579221) (lf 139647037456504) (lf 31339638579221) (lf 31339638579221)) (node (lf 1663051) (lf 7600923349557583544374) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 846766896543399972) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 8043618172539877081226) (lf 3490139) (lf 855787287454646304) (lf 8043618172539877081226)) (node (lf 35737953558581) (lf 138551351296064) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107586579) (lf 7600977398250670227520) (lf 6107586579) (lf 6107586579)) (node (lf 16980484301) (lf 1044942872669610052) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 188423) (lf 1144050110474928310) (lf 990869989521358862) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1035922479140667397) (lf 8117414170323392626744) (lf 88859811120685952352403462)) (node (lf 69823216705583) (lf 1026915281094344748) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691900403601361141784) (lf 1026937271326900308) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 43433863553039) (lf 3326229) (lf 7305739396888977145876) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 138551350525957) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125907840311491) (lf 7084387492795500675124) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587343) (lf 1022420479438716948) (lf 17114587343) (lf 17114587343))) (node (node (lf 10256777044238889312262) (lf 3350935) (lf 84667764310042) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 98966650126382) (lf 103915996995749) (lf 103915996995749)) (node (lf 42336231399437) (lf 8412679167994082541622) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1044959919260631078) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 120958896734348) (lf 3457383) (lf 127550328799264) (lf 120958896734348)) (node (lf 106115288719529) (lf 116558836727892) (lf 106115288719529) (lf 106115288719529)) (node (lf 48933972254741) (lf 8412670166292385923136) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927409) (lf 7231790286609372577804) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 79791760605869320014184452) (lf 1139548161054703804) (lf 7305739393590442262542) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 8926461998) (lf 990893079265935416) (lf 3825606697)) (node (lf 1144019871287656606) (lf 864791188308672558) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 104576584816600607743361050) (lf 138552827379798) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 3288473615) (lf 3424547) (lf 8560280123490093989908) (lf 3288473615)) (node (lf 35737416622125) (lf 138552290631758) (lf 35737416622125) (lf 35737416622125)) (node (lf 98531217785703672605851654) (lf 918833288083767348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1818844) (lf 1044959918186889238) (lf 1818844) (lf 1818844))) (node (node (lf 3825410071) (lf 3342663) (lf 792723697592205344) (lf 3825410071)) (node (lf 31339772796951) (lf 981883685417205812) (lf 31339772796951) (lf 31339772796951)) (node (lf 1062970472097415308) (lf 7822284280641524072506) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 909355) (lf 891813889544077368) (lf 909355) (lf 909355))) (node (node (lf 1297071879269580816) (lf 3424627) (lf 7231952429390097743908) (lf 1297071879269580816)) (node (lf 94905178124558541550665770) (lf 16912728184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771093) (lf 138551350984768) (lf 134704738771093) (lf 134704738771093)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))))) (node (node (node (node (lf 548875) (lf 8121131061) (lf 8560172032700990390284) (lf 548875)) (node (lf 29140078370853) (lf 3539327) (lf 7305703377987562766374) (lf 29140078370853)) (node (lf 106115557187765) (lf 8412553061706957799468) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610110882003) (lf 9371972922318135263308) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 2885787659) (lf 3162371) (lf 855765297221861396) (lf 2885787659)) (node (lf 11611234467) (lf 1144013270325116980) (lf 1044943972181082182) (lf 11611234467)) (node (lf 106115691421873) (lf 112158239719470) (lf 106115691421873) (lf 106115691421873)) (node (lf 121510733455565) (lf 1022398488668962828) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 10134659219) (lf 3522863) (lf 6936768487716607623190) (lf 10134659219)) (node (lf 12282405043) (lf 126451891093509) (lf 12282405043) (lf 12282405043)) (node (lf 5436416069) (lf 1026919679140855860) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644037) (lf 104460248924192) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10671579283) (lf 3424599) (lf 96762392346656) (lf 10671579283)) (node (lf 105015642841239) (lf 1026922980225876026) (lf 105015642841239) (lf 105015642841239)) (node (lf 1513254010252525640) (lf 8412697184591615311930) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1597603) (lf 8523800679) (lf 7305586271203111387150) (lf 1597603)) (node (lf 8412526037914533249156) (lf 16912728199) (lf 882802289357127728) (lf 8412526037914533249156)) (node (lf 16980091061) (lf 9371864818334892130348) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571222) (lf 1135033563759820878) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9887797121270128132100) (lf 3195149) (lf 8117315071340380995604) (lf 9887797121270128132100)) (node (lf 90673421238057828838834188) (lf 918839882200645637) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8338874188302428700867) (lf 138553766740014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909938767) (lf 1022408384407977998) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10182981059645284720644) (lf 3522871) (lf 8117414151631694954518) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 139654889267326) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107521035) (lf 1135012671427969078) (lf 6107521035) (lf 6107521035)) (node (lf 135805324288167) (lf 124805576261668) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12684845197) (lf 3244383) (lf 891817184522125344) (lf 12684845197)) (node (lf 66524279136281) (lf 981896879556739148) (lf 66524279136281) (lf 66524279136281)) (node (lf 14295916691) (lf 8412634137495366893632) (lf 14295916691) (lf 14295916691)) (node (lf 8523735143) (lf 124809468690512) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1237127) (lf 8121032761) (lf 7231862345302922264590) (lf 1237127)) (node (lf 1035920284480454790) (lf 138550008184839) (lf 855785089639366712) (lf 1035920284480454790)) (node (lf 140200686117051) (lf 9371981911925203976236) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564384969) (lf 9371981933915436531796) (lf 14564384969) (lf 14564384969))) (node (node (lf 9961593105863934074886) (lf 3277079) (lf 7010609506107596963860) (lf 9961593105863934074886)) (node (lf 34637904994343) (lf 1144019867394883648) (lf 34637904994343) (lf 34637904994343)) (node (lf 125908377215173) (lf 9371783757939645825076) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099679) (lf 124804502519828) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 100615985488019) (lf 3490115) (lf 6789194537325686030362) (lf 100615985488019)) (node (lf 134702859493557) (lf 112160789856302) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132727140365) (lf 981884782378696758) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608659625) (lf 1022424879364341808) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 105014032031887) (lf 3309929) (lf 7305658340891777351716) (lf 105014032031887)) (node (lf 7084382990303170461848) (lf 117658348355670) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 102762974708232082422267924) (lf 8043744292016778559552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 130857723297968) (lf 6936651388628737638412) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1384583) (lf 2089087) (lf 7969885230639977381902) (lf 1384583)) (node (lf 11879653543) (lf 139646903238702) (lf 855787288662622268) (lf 11879653543)) (node (lf 35738356228145) (lf 1144014369366392878) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610379350171) (lf 1135032465053483098) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 5435957261) (lf 3260709) (lf 7305604289999667413014) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1035944471588290644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 127007486189767) (lf 927840487338524724) (lf 127007486189767) (lf 127007486189767)) (node (lf 827491) (lf 792718203456716826) (lf 827491) (lf 827491))) (node (node (lf 5972893717) (lf 3490125) (lf 882795691481792544) (lf 5972893717)) (node (lf 31339772698647) (lf 1144013272002838580) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535523106831) (lf 9371810782835944980538) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 990893079735795768) (lf 614443) (lf 614443))) (node (node (lf 1297071879269580816) (lf 3252619) (lf 7010609514903689986084) (lf 1297071879269580816)) (node (lf 94905178124557991190806554) (lf 981879282806931500) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002018649834406036) (lf 927853681478058060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 6789194529629104635916) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 1204357) (lf 16980549861) (lf 6051198666989325418510) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3309953) (lf 828753596270444582) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 7527136367765052981292) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653084887) (lf 1144026463994839116) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 11476770955) (lf 3293443) (lf 990873288056242196) (lf 11476770955)) (node (lf 12550758539) (lf 1026920779524898870) (lf 12550758539) (lf 12550758539)) (node (lf 106115624304816) (lf 981897974504865838) (lf 106115624304816) (lf 106115624304816)) (node (lf 16980353243) (lf 1022408384273760268) (lf 16980353243) (lf 16980353243))) (node (node (lf 10403111059) (lf 3260721) (lf 792716003158392854) (lf 10403111059)) (node (lf 12550856883) (lf 138553901244518) (lf 12550856883) (lf 12550856883)) (node (lf 7047094345) (lf 9371981916323250487348) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 15234367520) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12550627475) (lf 3211609) (lf 855785088431357984) (lf 12550627475)) (node (lf 135801968320663) (lf 1144016570537721914) (lf 135801968320663) (lf 135801968320663)) (node (lf 1513254010118275088) (lf 1135032462905999418) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7315497005) (lf 1022435875420307518) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 303109) (lf 7986798647) (lf 738668406630514702) (lf 303109)) (node (lf 30239724216359) (lf 819749699241558060) (lf 8191246178216592326704) (lf 30239724216359)) (node (lf 35738356244535) (lf 8412670155297269645356) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777753) (lf 1144052857642664014) (lf 1777753) (lf 1777753))) (node (node (lf 11610988683) (lf 3162383) (lf 7231916391796985692180) (lf 11610988683)) (node (lf 103915728511141) (lf 954868683044978752) (lf 103915728511141) (lf 103915728511141)) (node (lf 55530505183301) (lf 16912416814) (lf 55530505183301) (lf 55530505183301)) (node (lf 1576329145188270158) (lf 1022424877082640398) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 14295441557) (lf 3309881) (lf 7305766419586253045782) (lf 14295441557)) (node (lf 93089501971846011145191444) (lf 864785697058848812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13758980235) (lf 1135019268497834038) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 1022418281623388198) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14832279693) (lf 3391845) (lf 107757508788256) (lf 14832279693)) (node (lf 66524279119897) (lf 1144026466142371916) (lf 66524279119897) (lf 66524279119897)) (node (lf 14698569923) (lf 7822347334334842257472) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 1044959922884509788) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 335879) (lf 1040507) (lf 8191102044336818536462) (lf 335879)) (node (lf 1384489) (lf 1144008872412823596) (lf 882806687403638840) (lf 1384489)) (node (lf 105015911309471) (lf 819754091852234798) (lf 105015911309471) (lf 105015911309471)) (node (lf 977398781112287384) (lf 8412697199984778100822) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 711647915559436422) (lf 3277083) (lf 855765298430066708) (lf 711647915559436422)) (node (lf 34637770743847) (lf 138552155930629) (lf 34637770743847) (lf 34637770743847)) (node (lf 8412670170696942895236) (lf 8043645206227906461748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122609976598687) (lf 1022408384944848918) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 6715326495144419672198) (lf 3260741) (lf 8117360110635189665818) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 16912728110) (lf 134702322458773) (lf 134702322458773)) (node (lf 112713566560397) (lf 1135032462637563958) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 846777891659677752) (lf 15638241449) (lf 15638241449))) (node (node (lf 122606218043535) (lf 3441003) (lf 6936768495413189017636) (lf 122606218043535)) (node (lf 864792845495894168) (lf 138553096126554) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311307530389) (lf 981890279936835648) (lf 119311307530389) (lf 119311307530389)) (node (lf 958547) (lf 6493947545257412608012) (lf 958547) (lf 958547)))) (node (node (node (lf 1384581) (lf 69826975227999) (lf 675621310113693716) (lf 1384581)) (node (lf 12416524453) (lf 864790093561856052) (lf 8560172059089269456956) (lf 12416524453)) (node (lf 4362592305) (lf 963872580610506798) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956933029675162) (lf 138553095815258) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 9731956877) (lf 3227943) (lf 792716001010778134) (lf 9731956877)) (node (lf 11879686313) (lf 1144030862041055239) (lf 11879686313) (lf 11879686313)) (node (lf 127008023044291) (lf 8412670159695316156468) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1022421579353014298) (lf 1876195) (lf 1876195))) (node (node (lf 10268893333) (lf 3178833) (lf 1044925280483049504) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 963870386419318838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364644900102929465414) (lf 1135019268766269498) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 1022421581634715708) (lf 2056429) (lf 2056429))) (node (node (lf 2885984291) (lf 3449251) (lf 8560145024297365651492) (lf 2885984291)) (node (lf 105015911276699) (lf 7084360466799689891884) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761367) (lf 8486457149184428113996) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 1204359) (lf 16443547829) (lf 7010429358823966933006) (lf 1204359)) (node (lf 125905692565667) (lf 100066162417718) (lf 6936804530807277813808) (lf 125905692565667)) (node (lf 16980091067) (lf 8043645201829859950636) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415255) (lf 9371900865823608832078) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 13624270987) (lf 3383707) (lf 7231862348601457147924) (lf 13624270987)) (node (lf 33538393350181) (lf 138550680018998) (lf 33538393350181) (lf 33538393350181)) (node (lf 4765294659) (lf 981901273039798318) (lf 4765294659) (lf 4765294659)) (node (lf 16980353229) (lf 855760901658624012) (lf 16980353229) (lf 16980353229))) (node (node (lf 14161240211) (lf 3424565) (lf 828744800177422358) (lf 14161240211)) (node (lf 12550824083) (lf 16912523384) (lf 12550824083) (lf 12550824083)) (node (lf 15638012103) (lf 7084387493895012302902) (lf 15638012103) (lf 15638012103)) (node (lf 65427989127207) (lf 124809334456352) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14698373275) (lf 3359067) (lf 972878680487821344) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 963875883977457728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619411) (lf 9371981919621785370682) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 1022435875822960708) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1351813) (lf 17114783927) (lf 855761998686978062) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 918828890909671468) (lf 7231970454783723536440) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 1135024765384966188) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865689) (lf 8486484175180238897236) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 13758505101) (lf 3178773) (lf 8191147083631627206676) (lf 13758505101)) (node (lf 103915460010125) (lf 1026926274868150279) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681079912863791333380) (lf 7600878312461798129716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 1022407285298987028) (lf 14967070879) (lf 14967070879))) (node (node (lf 47832446984211) (lf 3440955) (lf 990874387568263190) (lf 47832446984211)) (node (lf 93091568025196665124454420) (lf 1026915283644481580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698504387) (lf 1135020368009478198) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 1022424878693253158) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 120956615032972) (lf 3539301) (lf 990900775847247904) (lf 120956615032972)) (node (lf 94300641436780481642561560) (lf 963886879093735508) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 48933972369429) (lf 1135020368680566848) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958095) (lf 666609712812425228) (lf 1958095) (lf 1958095)))) (node (node (node (lf 598033) (lf 2089211) (lf 8191147080333092323342) (lf 598033)) (node (lf 7046766631) (lf 105562176487470) (lf 891813886658396216) (lf 7046766631)) (node (lf 864796144299327646) (lf 1026919677798285358) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909905947) (lf 8486529212276024311894) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 927828394254614662) (lf 3277089) (lf 891794095449096212) (lf 927828394254614662)) (node (lf 91277957943850287122169870) (lf 1144026463994478599) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435608825923) (lf 1135012671293751348) (lf 43435608825923) (lf 43435608825923)) (node (lf 14967087321) (lf 1130506870629826582) (lf 14967087321) (lf 14967087321))) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7305739400187512029210) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 918833290633904180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990904631520952460) (lf 1144014369366933558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 892971) (lf 1022421581366280248) (lf 892971) (lf 892971))) (node (node (lf 999886538786652302) (lf 3285391) (lf 8117360116132747804708) (lf 999886538786652302)) (node (lf 33539064487963) (lf 1144039660281905252) (lf 33539064487963) (lf 33539064487963)) (node (lf 134705007239381) (lf 1135032463308652608) (lf 134705007239381) (lf 134705007239381)) (node (lf 974899) (lf 828739301008474124) (lf 974899) (lf 974899)))) (node (node (node (lf 1646737) (lf 1148555360443678942) (lf 6493947549655459119124) (lf 1646737)) (node (lf 15637881001) (lf 981883683739484212) (lf 990896377800818750) (lf 15637881001)) (node (lf 4362575929) (lf 138550947823662) (lf 4362575929) (lf 4362575929)) (node (lf 1810525) (lf 9371981942711529554020) (lf 1810525) (lf 1810525))) (node (node (lf 1204243) (lf 3375405) (lf 882787994900365334) (lf 1204243)) (node (lf 12953460905) (lf 1035947767908483077) (lf 12953460905) (lf 12953460905)) (node (lf 8486466154191170060422) (lf 8043744285419708792884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 124805575901216) (lf 1876069) (lf 1876069))) (node (node (lf 14563877013) (lf 3342673) (lf 855775192826560544) (lf 14563877013)) (node (lf 105015777091763) (lf 138550680207414) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609439662223) (lf 1135020368277913658) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056431) (lf 891816086956720188) (lf 2056431) (lf 2056431))) (node (node (lf 12013838499) (lf 3219847) (lf 8560172045895129923620) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 9371756731943835041836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232775720983) (lf 8486466156383682871372) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 7231952416195958210572) (lf 2056371) (lf 2056371)))))))
set_option maxRecDepth 524288 in
private def p39160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2aa05c42b0605502640986ef0f2a0b9c141840d0e0e0aaca03c9b913ee24024e2c2e71389501618383a706ed500e3c187d0a8030a24184931507cd4ffe4868940a7fb1a742f652c1a5821fa29fdc32f2331241e5028906a7bb4f7403353f980ce4f7405853f7865e0ccc24653f58522107416553f38f7a22029f8c45109314fbe3dd87348db31b649b553ed8f7e1f2a4e2c28305b525ce4e289f712e54fae4f089baa7d31b2437448b7808a22da065c04501954f9e3d78722916f27f445b80ca914b27bc4528066a7cb25fc0f4894711c54ea62ca93a900cd4eb603393ad042d4f8e0bc8086932b2654464c9fd1191279650089e50fd14f860f493c7a78e23329efc0f103e1191e01c85c70c8e04ac967c997118327fc46048af915e4b3c17946478a22191a9eed3bd11454f6e0808142a7b305ec0ab52f5a5ea22ba9ebd3d7088e10ec64353d7997610e46f553d5889231fa9e9c44319754ee669093b91ac14f4641788371ac124ae4fb892aa79f204c4f3c9f713ce1fa248eca01123926664f78998a79b23649e5c9fd116d4f264cc93c793de23729d0d3c72742396a9e3c6b10d6a389a9e2c067114a27bc9e1c8dd03d14f062218d60a63720d4304931b0e454efe3408e1892f325e49dec9ff115d4eee22293b9888e31b29dbc40b14a14ed605e82c8a76710d424c53b1888632c29d7c91903e226c447053ad91d6228a9d5c0670b2e4ea645289ef12f54e9e17e808691db27bc47653a590be218c23253a38302021a9d0c6b31c454e7e18082ff010d4e7642e86a9253517d61f589450cd117b62f687f10be94e6e25584a30bd54e660c992a3883a4a8a9cbc31f063a4cda4a2c945129626a29cac85f10761f04440469b90ba1a6a9b7d36f1101263e4fb898ea7271e6c68c5391929625129c7c92d138f27844e3529f8d964a7a98ac771262a2502988c85b088a4c429c6c2e705bd4e2e42d843726211c9e3788726a7131e14400867aa70f138c3915385898a00c2996c41f10c64cb29c1c79b10cd4e0613d83d8a6ff14c42ae537d8a46021a99dc863252e100494c831d063e4cea9bdc8d911ab27f446a537991be229e4538066a52f218c3c68295052e4a5a499c9ef12654dde209935ea6eb267449bc9b1126d4dce3988758913f227c47f53718f3a1f2a9b7c7fb07f54db617d8496a6d31a8c20f936893b327643b8536b8f7a21fa9b4c8630f3621aa9b3c68b10d21fc433a533990c6201418e831f267219f29b2c8630cee20142015363862e4c8a9b0c4d10ab94d7e0c99354a6bb1eac06082c8933f28144cf535b90321aa443453598f7a22129abc11702bd4c4e431831726254d56431831708ae0ff29a9c5ad0b5e00c29a8c27d060518ce4228155074518b631987f90c594d3e3df8582a69b1efc3c7534b8a7a14e401853498df21f0c27c88410e714c9e2989326a68f20f443f534584e609b438b53438df21bf41275341879212524e9c89f13a61dc24eac77105b627545008908934f09bc181489b9136269a99fc0c105954cf650089a0a677150499cc53f00614cde29b85330061226644c89a0a66b028c256811f00614cce98f8a08a6631bec37e8030a65f16c4367867c92db27844b652af8d3e4aba996c6a310d54cae0d081a300614ca6135826523c94c9e3d592d6a64b16743408662a64721140aa839c921f201431a489d913a243a23dc47b06ed4c86485931f93ee271298ec28905b50f4e1e987708e4f138c393531b938e27844c853198f061dfc22583faa60f21e498382daa62f1dc44d2931593c22762989c45707f54c4618583e6a61f0a2418583eea61b166c304530b8b62211436781550c691a6e34d881910c924364f0890ca613215c144844705c221e4983c90d13c2282a982c10f02750936028824ca60711bc1dc5301877a019c49a88a793be229a97fc4a309f91cae028872b049d4bf602080990aae030a1b1c03f04da07ec117435986b21fcc1b152fb80a209bc12652f982d6040c09481eb25ef230497ac9ff11b54bce2d88676a5e303ac0f34113822a044c40352ef86220fea976c157108a0562975c30f07394ba63078617100d4b9e08f85d50ce216ea972c03d02fa021a971c1fb045a08ac40f835ca5c307ec11652df80a612a429884faa5b30144147824ea3774b648dd850f238d46d68da85090a0e46da8dad1bd0a1e46d296ec57b095213ea96dc20105314b6628b8513236d4b5e43182910f1d4b56298878ea5a701441388086a5a319cc3c752cf93fe244a966c0530a3e021a965c6f910be20ec40348eb93fe23aa964c0fb231d4b1e028826f04a525764fe895ca58b1b2c37252c390ba1e8440b88668eb71d6c3af87e907ce4b064f389f7127d4aee22692baa57f16ac34392ab90c21aec95552bd92de1dc444d89daa52b281449d48999132281a937d2950cf9401e93690070a9649ba95dc863052210441ff52a58dde204c3ca92a4a573055431752b786220d8295ac99f0b3a12ec44f89810b951c5637b8714a567211440352b182720702957c7a710d54ab62638030a55714ec33a52a9940e24f6500893ca54f0c241f352a5842a1c2a951c29107fd4a863b88a0707a728044ea43d187a602041e8529f90be11544424a03940a280a94ec13906b94a6e40c886ca53319ec4028400a52f19ec94ac5b70b7200c2949c83f110d) (ReplayFast.packedGroup 6 0x1a2c33a49c18a562702983c04b28d54c0e0259464a5cf00cc9fc45f590b617d2971c857260d4a9e0269462a5330c6ca1952898de24c6a937c86124dd1d7601f92e28eb71d743ad5271906a4e1a50cc86126cd285e42f936e940b099c9814a018f6e4c224ffc5150b2927f6431929893ef1bc4a2849f5908a4a224f7c85f24e127b642d92a693d7011c9ed49e98de24f9a36cc85f0db1278e3cf942693c31e7ca1249df8f564cfa4eec443261d270642c9324936f183c97343eb90b60faa382c6ef0e0904a601a81288e471bc43914219806e086210dc0370435085e01b8216897f00e425f44bd807212f2260c039098102be01980ae815700cc05540ad806602b2058c0330161051602381448287011c0a14147808e051a0a0c047028104b601a812c8193011406440cd808a0332067c045019d0906024824084870124121423f809208fa123c049048d04be01a812e848b0124122412b806a04aa273c04b09cd13a602584e889cb012c27244eb809613aa392c6f10e4926ce50089b6929b28144a648ab940a22aa454ca051151262e50289c092fb28144c54927940a249a009c9df0025255e4ef895691f3277c47c48ef93be23ba459c9df1165245e4ef891692c7277c4be496193be258a449c9ef112525564f7895491ef27bc47b48cd93de23324a5c9ef12c124be4a5892e924b252c492490592962412250c9b30941264e4d98992930f26cc4c3496f936625ba4ecc9e113b107e64fb81f8937327dc4fa491f93ee247a4c1c9f7130526ae4fb89b8928f251c4d5495b928e256a4e8c94713a125fe4a3897e939f251c50c4967928e259a4d8c9b1139d24664d8891891f726c447d48f1936223c24edc9b1142d22464ff889092a727fc4a9488f93fa223a4d6c9fd135923ce4fe88f28fd327b43f449d793d61fa24a7c9e90fd125364f187e88ee327743b848e793b61dc2472c9d70ee112864a784a09157253425041f991ce07e2454c8e503f1019e4558066914722a403348a19146019a44ac8a100cd004e44a8012912f225c00948939126004a448c891002551d625d87931022155405382cb04121c2aa39ca0f10f126865038a01134219a21f3c85b07cd0fbe42d83ee87d3216c1f443ed90b60fb243cc85710f119a642c86688cc72164331466590b21992333c8590ccd1c1e37787068e131bbc384470b8dde1c2aa27c053289d50e637d9438a7b3013c9ec53f390be4fca9f7c6f927dd51c63ce941aa8431e74a1052a390c64a8a9ccc86327314d6642f9358a70721749c1536b90be4daa9a3c85f268d4bb602792eca8df09bc395546d84da093298cc31726314a6e42e929aa6b721749ad53458dee4d12982c03d26094bfe02992fea6af013c9ab52af90ba4aba997c861265d4bce43092f2a5df218c97752dd80a64b72970c26d25c1093e028824e84a30144128425580a2095227fc05309fd140e029850289fb014c27e44fb80a613ea280c0530a01220e42f88829103217c440488590be221243fc85f10fd221e42f8886a527217c949425380a2094a116c03f045919e643086788cef218433b440390c6100a33ec8610cf919d643086748cf7218433d486990ba21a2103c6fd040d12be37d84ae81b7013406d40df809a037a39cc6f90e710566027815882b7013c0ad415f809e057a0aec04f02b9037602680dc81af013406b40d9809a0362061c03b018504ee01e813a82af013c0ab47178dee1c5a39bc6f90e6d1cd637c87348e671be4399422b807e08aa119c03f046508be01f822e846300fc11844d580821352269c04109a5136602084d889af010426b44db8082136a1fdc86307f50ff643183fc87ff218c1ff440190c6100238cc6f70e311c6e37b871a90db2174436486b90ba21aa433c85d10cd219642e8864a71321849c4534380a24d0aa34c85f28d1223e4478012a8d703d4a3254698d8e21faa33c5690b29519628493a8a8c7035c04e9461813e1e3aa2fc4ff0df612ac403545d900e0484a2b545b8f0e0a5c14a880728b316cc2da8030a8af1e1ca2b464782de191aa2bc785014a4cc2905c39b03b20e7a887d20b243e0dbc8875187a8ae46542439186a8af1224245921ea8ab12b42a180250b75514e0e381c1012a030aa28c7af0e49513e25484fca89b216442d8d92a8972ef435a8bd0a8931e5410a82aaa88f0c5c22b8632a88b216442b8e7aa887014c3164589810e4b340268588a8831bbc3788e7ca573121c24591a2a523076c37452898d8a4ae2903d291240e1c0c944543f8f6e1ebc659543d8b5217c2a1dc53d01aa0292a1cc51d0a4212baa1bc7bf286b14c42c35433a85a00ac08b824f074550c66f184e31ba550be84a90150ade424a8d8d01f21ae15bc86a51afa35e40fc2b791b0a85b013c02883a2a8531bc43d98837285150ae1718498a85308f4392542785f60b3249dc16d2601227e44f893aa84b0bec14882c6a8472484481c9e11205508601d80410acd507e3df8588a54f0a24953541d85c60b6aa0dc7bf0fa150663dd87cca4e311649f9526da4da49c24bac9e112e949b6381926c8cdf00f401d8017002a071c0de866f034d505e3088806a8130854a04541586120ce2190c321100d504e42d828908860f9aa02d38f28094fd601d803f27e9504634e85f2a81f0c4420c8360a81b0ce44ddc9bb13c224829c5c2870812)) (q (ReplayFast.packedGroup 6 0x201ab19c4e52c63259c45e562f82f618740ac562d8ee61e042b045678ace1de42af53e581e64f942c8562b863a0a5420048c5877224dc4625629804e00bc26a80c3103a589e10f87a50e2d4b5626b84d30f464b52b12c8c90281588e01980ef11291606394858109f95886396861b09fd578eaf188a0ac3f09fc0c095f8ac3b1dec3c68562ac37120c0f8561986a204eab0bc5250eb2585438d55fd8a461e74afe56158f321d62b09c81f0e3558464b388d292331f0444342ef914624641774d23888210e421e8d22ac1f021404183d6ac1b0504008823eac17147c280468f8a6a1a3ab04c7eb0ff217bab03c7730f02158ab02c95b118d22de04888b6921f20fc4414633908a055448786328743206c436439987421fec1cc560382de04043008144ac0317542f18806abff271c4a755fd8e1a1352afdc31b062a0f52afcc31306320f52adec0f72b7957de38984d6abeb047440355f3820204aaaf8c711045d57be094800b015557b63968758abd70e341c0880691db23b445880aaabd3040c09555e793d6579646595e3918204aaaf0c00b0159577e03180650436576409755dd8436576e12188f311d1576647888c4aba7022cae948b9a77a22e215ac7a50f1e0ad438b558d825256340a155d7862a00c2ae9c0cb2ba622e2aeac70f0bc6135aae9d3bd0159036604980f701b1574640187f7073d573e29d86d10cf9573613a822eab97208409c835d06c2572613b822cab8f0c1c1d38338a6fb01049be55c58e26136aae1ccdf1846102c6b655c1999a10245fe55bf881a101c60955bd8126030aaddc6a129ed27ee4c989fa99f32044409880b19f156e62cf859b1c8556de96089ecab6b04240a055b381ce03948c755b182fa0d341ec55af8122032a81cc0f301d240e2ad6c8cd0281164e01a8039006e427a2c7c58f00be164aad5c17d06c156a61b283d6ab4f171409555a591e2228aad1c59f0b363912ad0d5a11a36205472955a1901a203c67e559f8ff62014317559d85120b7a99fc51b267d566e4dc8a08ab3307d410b5597857208b2acac0f90605564e4318317256556463e1824b0e71563e094958d9182232aac5c7c30f1d56263db8878ab0f1dec2005585865e3f7aac1c31708960ff2ac0c44f08260ff41ff87fb0f062202abfc7932aa555f62958554aaf7045c0ac5579860e0de2abbc291083a0feaabac83f08b22202971c7b725c555ce18b844b07f555c63e1884109f21ccaab7c21510261c1aab6c30713cd55ae3b783eeaad3104c24a55678dde279aab2c7df10f1558e22583c1081e1252a87c4112a1d558640d8866aabf20a44f3555d90361094433555b8632093a94ec3c1061e2084211929caab3207c403555781d602c2aaac215067119962ce8664aaa712ec385555184520d82aa7c4192a59553629687b90af1552e9a5878eaa9322743b854ad903e52b2aa3c46909295516a2d8400aa3f113c2098883110a1feca8f55438a6254063e19500aa831da4331553f812600c2a9ec0f303e154ee31d860aaa7318ec2e5553782ee055aa9ac2290e2d54ce41b9531847a50a49c7d38f06ed54be378883713cd54b618883fca6cf1ee49b3552b852e0ffa9bcd37903cd54a637a888eaa4f1e3416443e986160fa2a92c17b02b9548e49287e8aa431fac3f988812a3f1e0c1fd551d840a00c2a8dc821027217baa8cc81d0a361352a8bc31106b952fe20e94bea9a7166ca69551584521e9438d5513850e0c241f65511937224faa87c29107f5543629a86950cf5542e1888806aa130ecc19d550785224bbaa82c295052e4d4aa81c21d058951f629a947caa0313e42c154ff881e4bbaa7ec4a709a553ee41d87c110fd53e60c28402a9ef1eac0608562a9eb20544f354f3929625eaa78d3eb0e0953be26e860892fb12ec3c988110b36172c4c2898127d625f438286090e76137439954ed8d3a1baaa75c19f080153a60cf933aa9cf07fc11554e5833e104c99d54e3894613ea9c2c13906264e142f954e18976172c2a9896d1309537e405859f0c76531aa6ec7c1107614742928732a9b706c407e54d984e60932976c11725d9535e35186e0a9ab12f44ad8066a9a718ec30454d18f42205c43254cf90161c12a66d2a70b09532e4c589f0a993279450354c7897652baa62c09b01ad530e31b8854a983045c0bc8156a97f0a4420054bd88321002a5dc609131e268aa5cc25f114952de18483e8a96b026c06f54b39146246417854b18e7a4f9e3c993e6a95f1a04a3189c0a95b08a41ad54ab940e4cf44e054a98d321baaa53c6a10dd5529620983faa94713442f554a1912222e2a4fc8c91129527634c84d10b52192440e85eaa6c31e8c9b0549b8cea52663bc8864a92f10a4435549588524aba347c68f0b5619d2a49c30907dd5246382948f8b9652364c389bca9171e8c40e84d10e294c2629d9308a91325d44d254878f4e219aa42c7c5268d520e3d3886aa9031e9c3558864a8ff14ac331547d8d1219d2a34c7c528d151ee3c0887ea8f309d411954778f42205ca35c6a310c951962ce82f98a5a198a17ac2f905ea021aa31c5cb28a3260c4d15433822e055aa13c7950e0d5096451891905e54fe635c85b10ce94f9e25d8704a7b70a241f753878f8a21fa9b7c0f901b94d9e14189d8a67f128c27f53258bba195a98dc3d313854c3e36f887ea613) (q (ReplayFast.packedGroup 6 0x9f49be855caf471eec39957a189c61cf494455e582025792bcfc50f093e15b4ba955f382c657cabcec8a713361912bcdc4d32ee212942c152d5a9c6128c96a57998f321c5aafac11f2be95e5e2a797958116038c05657938f461c5abb4c56d2ed15e4601c850f114d5e3e28e8086af1b0244b9a56cfad9e02b2bc5c96700cd5e2646f81e8abdb0234bb642cd91b207a2161c2c30ef60b3200fc51f004a007c00b802b005a57dc3899353045e0c5441095ed100d5846b0884e8af0f210c3ac57858e261d62bc1c18107a95cbe274972f09815e063988250a60b4c140f4577faef627aabbec8d903e15dee9e381eeaef3148c26b57778a3e13fabbac1812ee7149432b56cdad9a079aaacc30f2ab15dc6251851b09a55dbe46a818caedb03bc2a580acaed7153c0565757811a02b2b96c16b2ead1b5641e86d52e595da628484e4aecf05949f08142aecb1a44b76c5ab0cf557960b195e52dd95d8e41f8880aec315ccae9575f8116038c065575d8f321f32badc11902b10e5646d81e8871f0e3c1ca8806aeb3147427d575782025c1abaac1c92af55d4e30384e4aea3043c0ea815886ff0e1c1bf8806946716ac33b4a31946628c4043435384fe0f6200ec015003a021a1a1c3530686201aba7c5090ada1642b9fc1cd2e7d57be9de95eeae9b129426a574b8ab217742695749868608baba3c27f0eb15d1609d834506aa201aba1c7c30e695d060b595e88133025c04c878eae7f1864abd573d8e261352b9dc57301955ce607980e9207557de29195f6ae6f0b64064569d84da5a72b9ac56f0195578e01a95e2ae67073ca6256bb8f3e5aea40cc81910d155ee0bd957aae63141c24f84e5097a5cbe4a9895eae5b1f14443572b880e10e44f654858daa52129dfd3bf1cf55ca63cc93ecae4f0734abd572582060cbc09457238b8a4f260f493c90c815c863888362ae3f05ec30c8158ae3b01242868721114623ec121571b805e00ac26b808302755c660b2810927c20502b8bc10302de1714967c12b259e1902b8ac621023605629ecc11727b15c4e01480daae2309640fa821aae1f09fc13b8716abcf058c08095e6ae1b01ec03f8656ae1703c49bc5709813a036ab83c1e925ee04aab82c51b0afe538ab81c24f004e036ab80c0390a22229ab7fc09101915bf63d487ef2df710c443349b39366270ab7cc09b26615bde3c396f69d87013c02895d09d7f3afc7928f5906663b0a75cc0e51d715bde16596e105915bd675e816f1e355bce4ae84e68163152c07780b0ade30cb40b68128addf058cb76c10102815b7eb6f8fa90a1e3ec2accc3332b313b460b9816b1da15bae461812aadd303dc04980d6adcf00fc01d82caadcb03acb71c08d01555b8637b86fd2b993afeb708ec706563afab70c32d065e3ca2ad5c3d12b560f5ab6fc5170a263e729d6c1f527593a9607580f31d4957be46095eeadbb0d44b594eaf8092011475756db8126036ab5bc51d2d6d191e0818646adb301f403d83d8adaf020c04283d8adab3b242e38f90932b050c4ca8640ada7335466c84bb19a15b46075808d01565b3e97a81e8ad9b589446c53038ada4c0ab65c6f70df209fc3ac808307b15ace37b86fd2d653bc694a891a9dd73dac7b0854b1d313aee7788eeb065e3aeab64c7031e255b1e0b28142ad8b06041ec56c38a4a1d62b60c0d30b0d5afe37b86fd04f208baa48c79309765242b5ecf130b8e3c6ab5dc2fd0fa15ae64d888a2ad6f1be437d861509fd0bbe16882eea80b20dc21e9429047a5012b5ac2f704fe1f32b56c03d2d593cce7998ed3065e3dcab59c277045d5ac67848eff065e3af27a5cf4b1e12121c7814f4b8912122c7a556af84de093a983c56f260d5ab6088809526615aae2189535902e21b20ccc19d033200c2949c7c50db64a4a9bac81f2a694dce28f93728c870ef49ba8642ad53228c49b8a04ad4f05ec30e815aad4b05ec30e96a38a3a195a9b9c27326e55a8625184d6ad3f188c3148806a60b236c4608128957f09c41284a7582ee4c1251dca751476085455f569d83f608aab4dc22f06c609e439a5699863a0a541fd56978e72536439956958e3609e438a56938f46131c38d56918f560b2a99dc19f0d2a4ceab47c5350d1219e299cc805267149be3c68295052e49bab46c59f0cd1597e25d965ead171e6cab0c41b2ac15a2610a95228fab4e7c3e9c7d50ee61f4a938c6f124e15a1e402866b0ce24a5c2015685860e20e44a6568382f2057299cc67d0a824ce2b40c4f9108218aab3fc67126751a96352929aacfb06941fe55d7851e0a4caeb567b8d724bcab3cc53b0b055916b228706acef09d418156758d7251f2b39c31502260d82a0ac3b3282959c618b83fa87cb1dac1f289e4acdf1d2cb36c7bb0f9559ae32886e8a68f1ef49a35669909a172ab33c9d311fd59964ec894eacc71b1ca7d5523ab8e0c1ca915661a7d62692b2fc7050aa659764b789bcacb71af443f565984f208cab2bc52309b55956183894caca704f41bc565189c64a22b27c85f107e59361878806ac970a1c1f35649898a12bab23c2290f4a0b12b22c9b313e5590e18a813106b95906189835aac7f0b34164821d052600c2b1ec5ab0d22546ab1dc19f0b625432a9ac7a52a6958e60ac845d02b558de16c823eab170cbc10b52df89fe13ec96f958aac6b056c08cc11b0232) (ReplayFast.packedGroup 6 0x5e40ac580381a6507ac00c10f02b15ffe06081c2aff71a34bfd57fd8f3e1a8406089df0ac6087499b57fbaff2066433b86790b72150401857f98b6e14fc33a57f7ab560d6abc2c02f09565e12bfac21d040d5fce0c997f1862252fabf7c13103815fb63df86bb0b0d5fae3cf829105895fa64058e50afcf58aca5f822cafcb101c10a964b1de25052bf1c40d05ce0a0ca244459aaea1e0c22c57e1874e10dc91e57df847a4e3cbeec73d28515f6e28f84faafb314c4add57d78d1a53a2b3ac5b12ce95a4618b8400ab9b1eacb4895cd05915f5643588690ee61fac44057d38f261e546134a198d161af4435877914315d9eb3382acac970c24205964aae8b204c4a0893f27d6247c383884f0671190e0ba8642aa8b218caa2439582d60e52a8cc5a92a315c8e0b99722ae3b097cb8e570782fa5d12b49c16b2e0d0ad637b82b4a8b7218ca2d545f80a6517ab3fc42b2d253b7628c8edc8edb0424bb343e58eda0f92b0bc27f2c2d19ae335967ea95f1674a5754c79022531a97cc03525f11d76136875caf270c2cbc957858f825e12b87c79b2e1d156e0b6855aae4b05b4b92578d81d25e32b9ac0e92e695cee074973aaab31bdcaac472b84e61caaaccc2592b315b460b296d0ae0703e4b8156b58f3e5ad2be8c16b0255574e07195d2ab17098cac557cf8a4a5852be6c6c52cd522ae37988aa83f31bd40fc48a98dea22a2992c5212649128637984a093ff03d44ff56ab8f465aaaae2c17b2b894b7e13c92dea253147c8944fcf84f23f3a1d0c42f074157c613c95f0ae9309dcba4575182ee5d42be5c27f2f055cf6291973caf0309ccbc056f78eea5bdab0cc17d2c3149c63d89270acdf1e64b37559190865642acbc2752b2d56ce07495b2a07303d481c53098d764c224fbc82f13ed27ae0b189ea93d320bc4f446d9907a1b624eec85b13b926de25389b693df20fc4f7570981f25c22b50c51b2d415b6e07b96daa5271174949491990762462a8ac81f2a291a963d386a4a9c7146ca71546d83f651b297fc51b25fd4b8601f92e0af270a1c22283e6af0b20ecb4b445988b259c2bb0c3152f955d2e99b9397032e1002a0ac80f28295aae35596aaa59f05bc967570f886221aab49c81f0452277cb498293051e00c418a813106c1590641f936aac435dc4399561f8d56534250bc44f142d25164a283ecac13226443c55fb88524e0aaefc8430e714e8e13d93a2abab09d411555c58c3e056aad3c9e512520ddaa8ec4d32f26135aa30c4072c114b7e2919784a5ab176c2f48806a2670724a625131810a01fc15c9597004e030a897c08500fe0c0a896c0f901b65c24a3051298e6213f2893c7790b0d40b629195c49f9f1c4c1174edf820605bcad34edd84d605d445244bd8f3e1f3a004c03912aa229400484bc8b1703e4a62455f8f061e342c5401f803e449c287912a8ab70cbc0974557a5ea07c21cac5c92e0d081624382f083e7122c0f8401f803e44a4284912a823b1dcc3c182c4817723c447040b580461352050c91711bd027605180a10f1d025e40e9798803f007c88284a300a601042828edf1dba44ac28a8517225a44ccb1080972ee213542de85e52c021bfc83d80b5023a02ec7e78095013a00c205dcedf2256145489684a30a0a145c89996211dba025cbb89601016a04742ee912f0bca41ec26a870d0dfe16f400f910500a6010402f854f013a00c4051809b014240b43c797610e5244c430a933e816b44ac28a912d012e5dc42f285dd038102760f9961f2bbe0cbc88d4097894614148958515225a145c89995d52c42010476f8edd01765d2c2ab855b016a1794b0080972bea070204bc053013a081404b951c840b1e3c96f87290c2a50dc27e40b58176156c251850522561454896851722665754b10801f00a6010476f8edd2d4202d483d817f022604ec05f80b926fa00c4b879640816b43ec28296a12256145489684a30176156c2ab851722665754b10801f220a014c0208edf1dba157c3088807040a0cbc88d970f030257e4afd92cd016a00c2102c6ff2256145c899806300ca08141ca9711043644240f98581a68a093a1cac06300be23ac1ca420580a63b7c76e87310e52442404c878f2e2208144778031118603fc094455f8a0a5a8428b91330e964cfa05dc6a10175027602985810f1e081404e80308177128c282912b0a2a44b428b91332baa588402980411dbe3b74b03961d0176157c96a85370c22201c0e3817f022604ecbe5c313006102ee8958515225a17940e3401f8946014c02085051dbe3b7405d912b0a2a145c89691332e7a1c4c13c96212bee58042ee81ff003e581cb0e822d266e1eac3c740bba256128cbe580530082141476f8edd0a2a145c89691332e7a1c4c13c9621003e58040ff822d017600c2be5d5f72266145c89557c9805e08b2be3c7bf0a621e743c7560986125cac778833aaa3358242f785ed2a3218c2be2c83d27e5542e431950aaf870c4c18a934a87431aac1d057c1a97e4b5cbdfc19b032e4cc2bdec79d286e4a9e07c92a6af7714a42a957b981ca237445d81ef0882033abdbc79b0d355ed69e588c90196002c0a047d98fb61f643b857b388ae553aa9ac7a12a695ec618b844b2a1d5ebe10f82068abf157c2b187a32d415eb637d86f709ad5eaeb8a97270cf55ea61e092eaaf4f1fcc1ce57a58f3a)))) (q (q (ReplayFast.packedGroup 6 0x268acabc1c1038e02540d3570384de5c0acaac83f08a64fcaca9c19f297d6546c8889f310a949862719260b1331a5cb87431986326262ca7c19f2fe14bce0ca92f2b29b03940f4442d90361ea42168866adcf1e3429f85412dce00c2ca5c83b2c411b4629d86d0b2931e6c43246d18da219e2979c6cf25e551ee33b86790ff251eac17d8fd305d651e49e87e507a5651633a81b30cf9650e34b88690fe21fcc0cf869708021e3433d5941807e00f41b0593fa52a592ac00c177300158863dd9620b10f2104aa249d58de21ecc11e89d4a8eb25b49f586ef0f26621ca3a593d8e9655c2113c2270442093ac9dc6b129bd58863a596210e2964e639d8854b26f1ef43cd936b0d5a27044d293eb27ce1cec3e554839286226c4e046938d26520ac9ac6b328c9550699e9540b26764444f95931883e4d7ac88c85b127a6442c97c84327dd64b6136824e9133226417c592b8f2a5992c94c1e503c2649e04d80dab24b14b49b357b383265ecac91c7f10c696486b6d81deaf7b5ef4a38591f833e553ac8ec41908b1646e37798b287431e9c1d05919833e4a5ac8bc45d2ec5645641f845d27e5644e05f8302b2231f944f247cf8e961f3ac87c79d30d96436c259852b21714c42b0574b8a6253da4efc42b06220a44be089df043a5d2ac5ec10102c662f2a4fd49f0285642627b9696b20f10dcbf25655905a5952c82c30f026a0f141ae59038f821ccabddc52109b54af695e97bab1eb14ac340859d0dde1e4c25d98f511c9246636d8918b20326142e558838b3a620ac7ec041007e1c6ac37c6f731f960bec17986eb1ff064c1fe58e588b66392c7ed50b062216ccaa2986f03360884a2c54c78b3a531ac7dc06b006162262cd9888aa77166ca9d58d18f726342c7cc79d0d1263de29a8562b1eb260c2e558f3833e10640e158f18de21ec429689d8b1df078c53a95bd0379557e378955eb1db004c46158eb8fee0c5c22b9811034650b40d09330a8b72114a2d57e78c6e172a10fc29126ba56ec4ef82f7272e5d2c10f97e72aee63a60c98466b1cf05e49c0537ba6f607a2c72c1932a9d638ebb88714b1c31f0c39954ad885652b23f2c76b0fca0f9a456c88f1159637e05382aca97b0c44a5e58dd8fe219eac6dc1a53021636628b8590b1af5b547cb58d58c6e1732c5ac4bb3169634e3579464b1a314a44ec48f98f722762467c05100a61ce211fc23f11f2233a05dc0bb0435633e0c2989ab19b1074beb58cb83f6093ac64c4192fad631e3d28718b18b1a340cf967ab187032cc60d3cd03d15b3e04680eb2d9d62fe0818128b17b563c0a05305820605ac98258bba5ee07a2c5cc035007217424aac97b12aa12fa4d6c6b7135a25dac49c6f1312562de29d86bb0cf10c86016802f0641248e4c38922a91b523438558b58ba255f409180a7037962ce42d830b271620e496058b188720a241f541838296060ac57c9f91d1262b64e39270b1571e5438258a988560304b0e935cb14f1eec25e58a5acba55f2c51c5cb130e275ac50c11d0f9d50563cb8407101a085425d941513761c2ac4fc1950d7e19dac4ec6f10f622762abec6812af9626e362815503c1626618d8030aa73166ca9c588b901a622ac4bc4072829400680085491ffd5a3e35f81952d1d25164a29840b12b3dbc9605883b1066102c49c83513cd624616d93210e49623e350988d8182581ac45c6f110526062bffc6a12ffd225e4788896afeb0c4cbfa58898c761732c43c28113b150d63e29434b10b044409d588390b6268c4d489e727221dac1f758818a42134ac3fc7a5043e0b12c20c681308161f605b81c2b0f710ac09a984eb0b31a042959858afeb0a3cbfa58798ef21e341655877b036069ac3ac1a70222071ac39c0bf0172035ac37d61330de1c5aaacd51526ea5564c38c4a730dd54ee415953ab0df148c269586d8a62158ac35d5f5034d61a65ca84091685554640f9550a007499c2a59002b07b1a04c1e586781f60c0aab6c82d2ad96196bb88718b0c705e41a9586190824fbac2fc6f130896176040807b0605616e07d80c2b0b34c5cc2058578c7639aac2ac79713b1614e13d8302b0a30874165584f8d4203040e35507882e541ac26c52d0cd1612e03e807b07ad605ec0b8d19074e3572c0bc3ad302d49be937933908014ab640f92acb0932f8c5bf823d16ad611e3788837308b08f4ad3583d902212ecc1e98418b3a6102c21d3eb12da51d2c20c52b0ccd60fe4a689b4b07b5984385583b818a0792c1cc773306f1e042ae44a5894a1362c1ac27b07ad60ce29084d6b063071c07d9452a55b1e8c38a92ad0e2d60be1108030b043604cc1084d2b05b1294269582b88ce0ff273ace751a360e9c6af58299ac210f465d582782fe04ea27bc05309ee00c2a23c3172646511cc12c271049d53363c187870f1a53329b2c17b02b139d61d983ad198912b625685ba9cd34d943c686789ccb39e471a86af1cd138c673a8e650d5e38c21fac80507ea19ea9a2d3452d3a1cbc38b5345a68a0942c11c65702f606041cc5821b0260214291822b0e2d607e5bf843d16ad60762b3856300824cdac0dc0290b75606642c859d13c9605e1d98cc2b02b0f5c1af52ad84424ab2c09c71b2d2a08aac08c31708ae100ac07c2fb301b1e7c3e8580b85120c2cc04c23d300f0ddc16d890d1259540e1479502b00b) (q (ReplayFast.packedGroup 6 0x283c33b8dbb19a63064787c2150f2a5d1233bc7b510f21ab435a8677032a2e7a74fc7bf26e116c62138423085210142d8979326220a245f945b1880a16c421482410f7e2034222882d0616216c49f89432722260c44d8a0f11a216744f386ef0ed21d8443c86ad0d621ba437386370cfe06ec2e685cb0cce3a7c247941b0ef21e642c1944109f2398274fcf0f1f263a7c0b5854b2d9d234649f891f1282271c6848c4307560ce410a8e6f2e5259bc39d8e73285232aa120c80d088a20b418582412f264c443f28c4318661d9cc0c86b33325090640685bd088a20b4185885b127e4e4448f8a0f048216744f3955f0dde1d8443c86ad0d664e84cf28cf11c5e38ac1d583390e9667543cc820930c909069c88a0f127e24ac48f8941101a1114416830b1a12389c62183ab06760ce43da837906ee096410588790d5a4e8435a99e533ea27ac70488d1334a23ec3788240a9331ed435988788b6310a42d846798cee19e43f89498b42b1ed435a8878b41738acce48e2e8b63682421385b1101a1014222882d34161a34d088a07105a512c43c87b51779684635d86e6b4171114185893d32225e4c2cd8c3e8b631ae497985b10d1a1b943278651145a6516517939e8b63682c21186b90b620d9434699450dca12643bc87812f961f32d05d2f310de0f6cd085a018f6e6802cf3cc9d1c5666ac3cc881f1c5e2104b105967b3ce659cd05886f06ca0bfc3469a13341e551ad09c3d503021baad05c68d0dce1afcd055a1186ca11a2d07c6bf0dcd68363bc87810f99682e1b2886f33f5680e03e807b07a9659ecf3996734066824d0559f38f761d2ccf95a0bb4160bec5a15a0b85c60a1c222830b10de20b41b285bd0d1a551c1d283cd16ae1edcc03980b0dd608d45f197752d461cdad04c6bf3409681e3e997750dd1681634686e6b407126c2de868d33fb1f4cbba86eab2cf679ccfe92f332cd0aee15882bb0f1d659e437836508d20bec17f8301092a59d435c85b10d1a659c372985b0c9e071c51792e4b3fb21bc1b299fca9871ceca615a018f6a3272cffc351038d67f697999fb88d2125acf3d9e71b2567e697d849ab3ef08d426e873b0e6f1eec39b59f587561114185882d2c9666bc4a0893f1cde271c49599ab06ee674473959f1a9c61cdacf3d9e71cb618ec2cd882d101a32accf8873b0512111418588570fa60b8c17d99f533ca4dc435687bb25c608f473959f598861f4c5808e090f2e67d473786ef0976628c4a6867f130260c409185ceb3eb1f4c171966f2e5239cc713852913a967c665587b7088a0c2c42b99ef1ce667c4b378e6eb3e71c5ca3698e2b3e3215c37789e5129a281c4da887927ce1ab4cf28e08b3df1bc4aff9428b3db271ca1459e796062c045eb86c533ca32ac70499e933ce67ae39d87d2b3d31b14be686e90c9e4e7acf3c82d101a126c1d286e90fa618dc42a89f927d6271c9f394291cde1d2c73944f18ea221043dd84f10e65679635086e6b3c70b8c24d58a38dde12ecc5152f38d1a4bcaaa1c6c12a8505460c7815103c1678605c8191038514de05c85370ac5676e3d1933733b600c2cefc8410c5d67760bb815ab2d31a340ca86bf32d1676e263855caaf30eacabc59d985220c0ac17c799103e60bacebd29513d966d6cda8864b3ab1eec420874b0e65674e18583ee93675f744d994b0af7b1efcbde47cf8f761f3c3a5884125f64fbab34c80d2cd1674611a88410e964fbace7c85b08161e5cb3286f30dea07b478559cd91b207aace5c2fb26ba1e0cc0759c98f761f3ace3c7f10ef219eace2c91f067162264069888b3871bc43d99316b38309ec97259bf8f2e6162cdec4f3095d66ee027804d03b9638e3cc874b31c566e631d897c8e9f10a4433474d8e9e1d3404359b78dea3c3c0c3818903d966d63f88674b3671fac9f956b584ee0474b5a59b1847a24fc4958376b35f1114cc758e3b1c61cdacd1c44506161acccd159ad8852660a0f6c01311be07ae0f5805b03d966ae416823d2852213c1bb46d1832a1b423e7c7990f9d66a61449972b34f1d8443c59a590b60a1cc2ac52930a9668e2ce87b510f2281c99e9911326a101433f886aa9632034a585321a6420b82129c27304a555863e286db1109106e20d92ef0ef65582cd0c79511cd667e3b48666b33b501ca2458e190866382ccdc2e3074a1262cccc2152ade665e4dd833eb32b0c24143821507da3bc419f5993940e21e2ca1c41f328566462289322b1eb1e4c29586ef10ae20343db828931ea274c42689b527cd52ce20594b2b31f1e54cc5598d93ce268c33154518b9a514433155538f26554c9f382090e766282cc5c3090816592c10a9744acd312ecb3493e6b313215c37887af2cc952ce1848287104e215c3778795042a253c3f493eb120624949c8956f28920abc19c83e70e8a1d0c07683b7088e52cacc3d9731369661640d8868b3071e6c4355981a5c20e62cbfc3ed32fb4a544da597b861e0f041cd5979903610bc4345977903610bc43359758366125acb9c7b90a52274acb8c951097d65be1e4849891f314b447c536d884e4db2cb6c783059165ae3cc8714b2d3070c36896db03c5659e0ce85410cf9659639e89f6b2c71e7c16458ff882663facb0c42332bf0f0424a595dad32093aac1c4132b05089e40f822706bd5aa613396a8b2b729d40de5959aabe) (ReplayFast.packedGroup 6 0x327470e879731ea2034cc49a0a87cb27a4d008a0b140e4cf41f28dfb1c3a30e435982f90fc666921f2ca07267a282449589831416271c0c3818913d26804444810b088a20b4185880d0b3a53c41f298b90dde1da4c9a8ae51be230cccf399cf19e15e4ea4c8ae315ce67a2ab3d3a110f2281c99e95671c3a38ecadc82f8aacf64d44e08df0aa3321bc1ed836534125464234936caa330d9408583db10de6824aa389e90cb2659c3468241179216aca8c81850386070433d81390a82680c0615519888a169e18583ef13ba0a1c5f945898f76638a120c9e902161114416830b07b60d9449f892b0b4e090417d879f0936506c1d296b50b620de409e85890d3a16943248a3307aa1b1409b9957005a54622c4d391141e27a4222882d2f2663b437786f12932682a120c5a713d2042c222886f105a0f6c1b282412a8e1624ab3869d0dce1bac35686c10cde19543298bd7335e06140e08a2f02724e7cbe587d2b35f4e4450788790f6e5d1465355678482169c49f89e90616216cc768bc9101a1674a78952f0dde292e5f1966f17b916262d39391141e27a4222882d2ace63b4a4c8bbc8483042c12087bf0d921ba42c487790b06161c029851d2b7a034c5258185037a00f40bf939f010e126c527c27f0fa5292e3bc85a70d921b9c34e98ed0cfe1ba44f4810b088a20b4ba28a4b149e38ec24d87d32f9f540413f97ce8b13090436486e70d3a19fc37487bf0216506c9f682ff060214945278185333e06f401e817f0b11667eade985b0a7a161a527c5a731da27a4222882d2e8a292c57a8af333d238ea525c9431136667c49f42418b4e4e44507893f125625044e389e9088a20b418586770b621b14519979331da1bbca4c99e71c3a293c205824094671a7452545a7a722283c4f4810b088a20b41ed865932ce6824a618bc91466169acd3c4b10be5667ea78859d333d668e32499938d821b82c76c9e902160f6ccb38e42af2727a4222882d127e4e4450794f11c86526470e54f193d2042c416830b10b60f6c40699670b3a279a9c1c81b270527a608585bf8d46660a2d2c69d31d90fa62118c60851b13744f4410b821622242df84050b4a53c408583e9257e22242df8445105a0c2c42d97931bb21a741468dd331db16a4324951a851b4e4450788890d620a3443c880b0f5e377c6f1874b2e515e4e211810aae8b4e4450789431136167c35888790eca19a2787c67f0dd50fa644485bf080a111441683e90b4a22249c88a0f084623466df94991bb119de6219499186516c69c88a0f2742169ed00887887d322242df840507d21696bc984230856308a1f4c8890b7e11144169391141e108c3438dbf0f6a685443c8dd30d5a292a146d391141e24fc2cf86b1334e279a085c88929e216fc2d88405088a21bc41683db06ca169c1e8843319be1a743cf83ab101e042c6df974b283636cc15e8461249e49442a78ffc82172b2c56384450616042c2d28dd882172b2c5638445061619dc5048a07123e24ac49e991106760ce41bc837707d24c4408595f303ea061414688bf2cf6223c2d08dd28b4f53c446885bf0b4e1efcc07869d0dce1b245a145a7884e169a527ccf129323422525c6490dc9169e2df85b1080a1114416830b149e292c5fe8c330756203c7878c430b4b52645048a07123e24ac49e991106760ce41bc837707d2169c2d295f303ea0624c764f0f98661ed434e8a4b149e11141858a3310f22824503891f125624f4c88833b06720de41bb83e92622042caf981f5030a0a3445f967b111e168461f48d1a9e21014bc99391141e24fc4dc85bf05361114416830b10b61a74ab392bf0dce1bac35686c10d9218dc43c876116da0eac4078f0f10aa279c468873b0b3e5ca473055678d3a4e445079a0110f21ab451986e50c924e82519c69d0d5a1b945198649032a512aa78d4f10b7e16c444484231b9553c62df85b129e222246e58427187153c62df85b1080a11141859793127e24ac4a089c719f63c3c724966f1c9a66ac65054c38d1a684260ec5a9183952ce2d4864933bd4c263cd941a9f271afc5194c1d8c925a022dfc429111216c42df8431085222242d884450d465edca688c1b331e371a2dfd7b7085e33522d8c8890b7e16c4202880d088a20b418583db183a37642ce9911174e27cc50394991b7e3e4c21585bf0b621014406882d183a37645d3844506161674c888a07293236fc364885b18466794bc986e70dd236cc49f867f0c6e557cc5192f39bc659bc6ef4f938d9220b42198cdf0f3e0eac37494c327d930762df880d0b6220b460e4dd1929e2134a784c1d880a11143468c1d140e19dcd088dbe983b0c2c49e991107d2166c0c2967b1ba519de3da8879174e1ad49798dd28b7f10bc218879b0b62101435194d110ca1fc433b930927da1cec60c88890b7d306636086e6947713e431a45bf888a20b42df893f14125e4c9888c1f183a1d9c35888788b7f2034416830b10b6247c4dc8c1907560cec19c88550c7600d451d85bf1ba252cc60e4c1999ae33642ce95668cef1a8c43287f129a22034416830b111219dc60c97932e8a203441699a319ae66bc6ea4c19983e668c60c46778d465344444867725e62cdc4448f92ae8b36ec7878cd29f272d74cd78ba28cef222435194d1088a0c2c33b83e92f26061433c86bf166d19de444882d2722))) (q (ReplayFast.packedGroup 6 0x207cc35874cacff19fc40683db06ca3b047b49a290b3618ec3de942126e21cec1d0882d0616216c1ed8ba7145e0eb421b885513e62794c8886ef30d259fc5ee4f6f8a6a1af4d0c86749ed31b0c41e88829d830e840858bea958f1da4563867f084616f4565474d8386070405f813502621d32563da132d1e0e843b4867f101a16f40859a171cf60eb421b859d33ca1bac35686c50d922264d148e370cae14b40c0813530f631541438409316617d47608f5d1ed23c1c98281db2e711da6c4986a1158e1da4a4a9a1d16d91da6c4986a1158e68842cd880d105a0c2c42d836507a2646c3de99e526e21ab435e873b344e4cf44f287691ede198c1d68cd6b44f18ec406882d13e621541d68b5cb237684cc49c6a1158e68842cd880d0216347495794d1292a10c46898ce132362ffac44c59b101a20b4185885b0fd2279c4a7892f1346271cc698e2f193a110ccd54ac7958e1a841d09a21344e11acd0e99e50d8e1af45eb859b101a20b4185885b177a634c4d189a91306624c4f3939131122f8c3b58f1d272a4be421a83eeb44f0e84d139a1333ca1af45eb5a27874218ec406882d0f7a4dc439d9a13174e0eb4cf288550d8e27cc5de933d31a5684e36599e4958f68841d0810b158e39ecb478bea958f1a841d085f70a8a16f40858beb344e684c2118ac733c9689e085882d101a166c5f586a10bee16f4185885b075a679437586c9113238dc32b98d30302268c7b789e6b4436884d169a2702163414a4087eb26d61b2c5b25a2da68e042ccf286c516dd68ae13c8358b4430e84d109a26b4530e84d13c10b1cd667943658bd0b4434d1c1d09a20b44b1b14cf25a238616216c6ec8c871bc61674cf75a218d42042c5f59a1f8d8a1b9ad0ec6cb0dcd686e2058c54b4331fe4441c45f11052b1e56386eab42f376c3409a139bd60e846da5a118d7a6812d05c7bd26e1640e41d94fb32061ab4a775383885e4e0ad03c6a3335939762ce859b1cb963f63d098fcb40701dc01f803d00ea0f5c1ac59cb8846672acfec74b0e3167ee44f83e6a57b14a495e59f58ef221b2cf3c4430481677e2218c62a64308f499097dcb39f0eac62d54978d46525ace2d8a3335f18dc37454138616504acc4c23d194d4d1e36193469caf1e6c351997729a22194b8787eb26d61b0c67f8c3d2fca395aac6c1012b1965c614483e69477210451d5967880e0ce2ca2c4a309a955ae49e933d2ad563d63df8584b1db1ed4c2a554b8f7e552ac1bc69d25611d363a692ac932b05a44ca4897806e225cb8855298de654a2be7c5ef0be6194c26a556baad619a2bc9c1fb1f9d591e37787930b6128ce35c8a32aacf13542f955198d8a04d432b54ab85f64bce3cf941a95971b9c37586c5158f2264a55865693d314ec35d867c8b63216c3db828913b10906405830b07560854b25840b338a24fa085c889048227a45d3888913d209049798dcb0d3a042c0f6c6c90dcd042e4f4888904824bcc6e5869d0b6237645658ac702161114416885b06ca36fc46886b30a5a2824503933d31c61b146e9859f0cd206140c48187038204e466f83d10756203cab68f070de61bd40f652f3911209044f485b11bb220b4185885b101a167497986c90dd2679437386371b6619fcc518ddf2e5259bc39d8de333de321a979cdd90b3a1114185885b11a228244f3952f0dde4bca32ec8990cad16c644489e9048268245d345a78a4217ca120c2410d4227a4085886f07b60d94a1086eb1132169caa384690302651424b45a78482679408585a726da074cbff45a7888a27a412086a128421bac44c968f33ca20b4364810b29561b1432b85b10b4e06140e081390cba4e7c545964b14a152ae0c0817f092a074c0e048998f3a1494290983726e1197ea55887887cb52643598898848321bc1ed836504824db4234810b04820bec24d96b526da0d941f2869d0dce074c0e0813702720f521f2c9e904820bec3cf941b0216680424d9519088a20b41b298ed07ca1b14ab3867f33f90f9617d849b2d6a603c3e986e90f061eec29297cb2c8e1d62120c10b10de0f6c1b283e52a8e090434e86e70cde67ec17f98310272684a120d79306ca042c1ed886f07ca551ca8c824113d2111441698ed0cbe1ab45da8bc916ae27043db96088cbf1efc37497cf05fe0c04ccf85a7030a197c0de8a2f0c9e4b92be7cae5340d5e4e1b2810b07b621bc1f295472a325e4c34e98e30dba19bc2d29a0328a604dcbe782ff07a9638e34e86e6af9f0f6ccfd579393d2111441698ed17922ef45da94f1a9321acca5543e5848227a408584450b4e06141f287bf0d92197c572999f037a00f4cf4804f009a077a572c6e90936506c3e987792f9d197e373869d0dd21efc32f999f037a05fcb5186570b06149433bc77927d9197ed03849a87cb11144f482410216169c0c283e50d3a070c0e081370272197417f830130b6007432986ea8cbb042c1b2849b149e0f521f2c9e90216680422282410b4e0614a8c882d061663b40c4818707ca19fc32e865b03821b9c43c81230d8a282c50489c71256197c6fd8e1d18723284cd299ab0dde3934b378e488cbf263c4c189e9105a203434094f115ae2b6c6f88e030dde1bcc37a863b0c12223c2e784e132e10f96a8c98ed13d2680422282410b4e20b4185956707ca19dc43c94992f260a1c32f86611be2) (q (ReplayFast.packedGroup 6 0x2ce450c97d50d9610d45e98b6704822cf205cc6a32e1e4e0c33c947707b60d94471888301722e845e98b67282a2cf205cc0b9175d220e35e88830fd61fe4a4d48e38d461d6e36599490fd64daa33cda0702161e6ccbb80b90d465344b87886517621fc433c989f02163c1c5b746799a16376c7389415188918fe35181950d7e19e2259c4b30f7a26a43ad846b0b3a02e440685bd021620b4185885b253e222c4e788e3176a1a040f5863f1b9e2f741d5884f0f322db440f8b5733de652c5f1463f905a20342ce80b9268e1ef494f8bb50d020c2c42d863f2f4a1ab44e089a313ce3c7436f8f188c7f18ec5e844b39352042c42d830b105a167405c8e190d02373c7418799101a16f41b284b30756213c68e881f197667bccf98e88896718fc4d4810b0eb64f4c235810b1116284c42d830b105a167405c8e190d02373c741879916522cb440698830312061c5088e6b1ba23a243a599c927da0b8c65d8e3705121ee43579807295e08ec25988929ba3042c416880d0b3a0c2c42d86f12b4e08f465d4a1188d6042c4458a1110b60c2c416859d017238643408dcf1d0620345f58b2f16522cb459585f71ba267a4ce48e890de2622c4eb8929130e0de40b185cc8c7f1d6c235810b111628444d4882d017238644068b29165a214431f863b27a63746464830b310606240c3814306f224a4a9498189b9f20346e849a9b40e1d6e6e7875b0b3a2034416830b10b64d1c4d48e2f174e2f441d6863b1cc61ab44e089a3131e26e4aaf885517c61cecc814e6387b60d9422f93589c5f373c3ad934713521a042ce8659101a20b4185885b0d964d64ce294fb086a38bcd118ddf1bc61cec427879927da5de2717c59d1b9e1d6c9a386cb29f64dd49b587fb0fd64d6421a885b061620b440689a90d0267142de83ad1ede1e6471793ed2a621cec42a89f3311664442038d149c5f16749ba8681101a16f4bbc8e631c5e6224a578f711f6612c4bba8714aef31674406882d0616216c37895a731126622717ce630d5e38baa98c79928364fb437487552eea195ca56985ca6eb2034416830b10b6213431d8ca733de398a7b7c30b10b6510473e9845195d26a62ce80b9101a20b4185885b1b660eb421b8bb50d9653ec648985f1c211d6e3cd997701722034a3b86a332925c3c3f5936b27e61ab436584350eb664dc4e08ba3167e26a49c8938a8eb71d6c5af4dcf8b3a02e4406810b105a0c2c42d8dcf1bd62fac70c83ad086e3dbc35686c5138239ac4d1863b1256263c4dc955f06ee182442a99f71d113dbe08580b91b9e38643408deb0b3a2034416830b10b66714741879926ea39ac7b78c55271662cc4a186f111363a24c69874b27da38da9bac10b1bd610dc1d6859d101a20b4185885b1ede31549c5893f1256557c1bb99d11d113dbe08580b91c322034416830b1bd610dcc418185075a16741ed83651cae3474203991112520de409e8f6988c2078272bd3750e761d2c74495311975373e2ce80b9101a20b4185885b06ca4e0c35194d12e1e0f445d886811b9e374637798a309761e4c6e84dcf821620b4185885b1bc2312c1d6989527152ec60858db519d6383cc838c2e9673525c214877310d21fac43f475b967209045d840b99ed25de43ad80b9075620b418599e50d7a2f5c2de934733ca1af4406949529023dbc3f5859b27e6373c21a8e56af4b0c2c42d94fb26b22f8c5ab843530bd3da67b494950eb61ef4bbc80b907562034416934726e22f44c07873b0c762d0c42a8b57081627cc49e94129ed31d6c3de859d2ef202e41d5880d0b7a20b418583db06ca3da49b8873b1ede2f445d3863b086e101cca84f6f8d424abca40970f080a1fac9f98f6f086a64cabbcda130eb52b2e3508aca8eb71d6c0858beb292a02e435592af29a210c4783c10b17522f7cc838b449d83158c2b396070a665de49b8475b9d821d6c08594952d1e39ea760c75b0172042cb4786a11cf6376ca6892af086e39c4218824118891d6e0858ec1292a67943648e370a5a1b14350846b10b602e4416859d075620342de830b11162b2c4e786eb1976101447188990cae110c14487b903d606043ad8f072cc95ce62138c549d83167405c83ab101a16f4085882d06161a84cf286c51d8237ac7358437080e18ecc8889f31ede2154060873b2cff581c9b84ec18d4202e41d5880d0b7a20b495794d1080a10c476089f31edf1bac31b88990cae215439d8b649d831674406810b105a0c2cc0c99110dde10dc6f04b65b0ba1f4a563c44316b11dae4d189a913ce4e443b583ec8ed3148432b46ed8d7a1bb205ccac701721da4a4a8b6c8ed33b0456380b90ed219fc1ed83651ede2d9c1b283db158e3b047b480b9101a20b4185859d0f7a4dc439d8b6d16ba2d949578437344e1014c884ec181722b1c0858b6e958f684c05c87690cfe2034085882d0616216c68e92af29a252542188d1319c22ffc377938b127e5a3c4f3859d1a151d363ce87cb2f4a1f42376d36b0ff251f205cc769158e59fc21183a10cfe203441683db1d824d1cd1499e50c761ab436386bd0cde2f5c2cd842307420c2c42d83db145e2ef429686ed13ce275c4a789a3132619a4304818509c6070c5f180c101722d0c3a6828717ba2d5c3ca88f88ddb0e84517885f0dde1bc43768bdd17c61e8c3e0883b2e7202e404e81c2ae73) (ReplayFast.packedGroup 6 0x54be20783fcaa531a8406087ab1d81548e3de965aaa43113c2079520aa3b0f04cc8490f903e206c74088211c9254747418bdd31ca1b2c6cb890f2a61547640f881b1d02208472495232a52547422684512a5d54c605c8d56aa5f355c05c8d96aa53207c40d8bdcaa47207c40d8e81104239243f9951d32c2355c05c8d9726ea2f72a8ec8891bbd51f61448cb6a8c35a8c39953dd9b2636146cb94c71aed0a7614e8554a78f5ae43a453b5938259849c253ad8a3a13fa981c42705f64d72930c2fb32c5491e3cf93b4a4830274c354d9f826e17b26b5c6c130012e465c88d9d248235ac6cf86cb26d6366e3f5946a9ad7491c6b588891b35491e6ce949724831e6c6ce51258c7e36727c9c1952b9d3d8e3438674921f11744874f5d82960f241ce4f5b8d7e51f272bc73b1e39373e40e8716928f19242d489f4919b09bc100824c8b8309649d644d9919a23dcb0644cd811603221fac0f9254e1efc06e433b82d607a49e396ee843f3dc425d98a4841f0cec10f820f027e107c667433b843e083c508813f060e101440683ad083e10c43518c1529a236645d8873d042a1cec6cf95c70f7624849b893eb270a35e210fca11041e101440685bd06ca0f441d6813f105a36945958b2f1a3a107462a821f067639ec34683f5033e62dc70c967b1c6e39ac2cc85b7099a3a0c26c86ef097608547b19522899b18ec40685bd099a1e643f887f90b6e1c54b1084d32ee23a2429092608b334f9c5f544cd8e761d2cc5788548677369420e8c55080a087c42c880d06761bbc3788e832cde3a2219dc307105a1fa44f29523125e270c10a8e832cde3a2465d843d3355087e2ce859b1cf66314735420f8b7e284468e8307165e2cac09f8da506ca0f441d6882d2fae39eca22859d043e38643408dcf1d061e641078599091a38dc3cc8b2b165e5f5c73d8e190d021674a228d1d060e20342de882d0fe61fec402831f2c423a24c45952f1252268cc2089c131a606143568beb1cd64a8c4a384352ca5083e595813f1b4a2cbcbeb8e7b1c321a04295859d288a0c1c5948a11101a16f41d6882d18aa10343cb8f572a4655b4b2a8209041e25ac4d1891b3082270419d81850246049c26687f30e3612c4bb8957d0aa649040549302899b100414b81bd30b6461a10fcb2b027e369459797d71cf61674a228307142220342de83ad105a0d94350821f18aa10347ab9523248e595410482150b82246c741833b0b92171491f8855098e133439d951d26e21fcc3c1840131d20fea60ec40d2d1117064f9891d13e20c1c4068f5b067617047ab9654969b4c6ca144b3d847a3792508cdeb027e4da46b749fd93fa1a5cc8c49478326077c31796db0c92194409d81bc87eb1a8499d8535033e5a3c1fa929708ce100a2ccc7bf0f3e166440187852f81166643182910f3e123418e831f2a951236abb98e9297d0b7e2cf86af05f109063438f9284774f74b72413f821604fc5a68dea846f1e743e8413f82160c2c42d83db105a0d9421b83ad046e04fc1e89125169a2cac68e8c5508661a74203880f0482592cbf08f571d0624fc23189e7103a247c2cc833b230e39ac0918b3d306104fe11b83ad086e042c18580b907b620b41b2823b02721a0c62a869d0b4a0a1c204938b1cd6250449f9295121a24ac4a48379027e2fac0f68e3708c232ec17387b905be12340729693216a643486145998b32167c342d3e71cf51a0e217935a84774e0c72a4237875a10dc085830b0172216c1ed882d06ca0a6c72b83d108c23d748928baf1a3a32ec34e8407101e27b4a30828924a228444a0893f1d12247c49589e706720de41bb95f3047608dc46188c711de251c10c86830d0a1e4c2cf88f91cd6307471b5125821602e45a68e549caf0eb421b810b061602e442d83db105a0d94191842d085639545958b2f1cae1a742d286ef101639ac2308cbb2fbe3a24a94873b0ea654c4a09923d127e0f5c0bc89b913ce44942fcc5f910a954c6241919707ae195437555298f7604e4410842b2a5212f4c259835010610ac09c88210d3a1954c3d81c70bde17b405b962926a554a61ac835d28da1fec9f74dd1885604e4a8a8dd12aa21324aeb54af8202578a72bcbaf1a3a395c74154a38a562762a4dcc25042a3382a0ac6a92a69503617b96b4983b1b0460e53e78d1a627a9e9c83134294e16408957ea6eb1134c7f529b8f3a642a7d9c78731d53dc640893e69edf2044bf44f1d8f2a55ba78cc79b2ab907fe0ff974893fb1a5c20f819f08021fcccfa89fc9e0f4b34043804d283d398e3f99384969b02e4085879b0d3665dc6e68cfd086e1a8cb8794d1169a30ea717c73b0e7a1ccc7444dd18f4a10ac09c951504520b2caa884c9016e5d825d8c7952ade0854a064baf8d5210c43d4929a969b5f947254b3d8b521924a514b39976a28665ee8be313662d5a509d92901f20792508c82d2826273c4a0884f33d9273e18599b1282526a635e868b13522194cda87eb0f02596a4d4c6bd0ee61de4b2d87f90ce9238e0c083d691071b2c9b546d389360beca29467988862d32259c4550da64d6205cc679342219e444187bd253e02e42598bd6910712cc05c8679268e6844406882d1cb637642cd83ad086e2f5c185885b0d9653ec655985f1ce519e605c810b096639ecd048bea817312cc33c947727061a8cb8780b90852))))) (q (q (q (ReplayFast.packedGroup 6 0x206c4108e510b3a32dc3db89df10ae2c8458e890f0dde202470a84bb0d0214ac4ec88e513a626144d58969061a172c9c28f712afa154c0b78519042202a49d4463dafe24c9c0c294ea8c731e4c3ca8e15264e31422e8c59d10ae1bbc359852d0ba227643ca8c5105225fc420b9313030a51f46ae45d18d66282c43c88332f6635721c1c81b003e368458f8b2331910d5e2c587d2803f206c00f8be685d71d643e9401f903632dc3db89df10ae2084728890f0dde20243f886611bce007c6ae883306160bac70a879327ce39dc2ce834f8a565992175c83313be206c4108e51163e2c8c48786ef10121fc47ad8e770b3a5a2420284090676314200fc81b0cc2379c58f8b23003e10142048c5105d60cee06097ff0d4258740c797fc85d7206c3f882ea803f206c3f8801f05d7582440d88211ca2243c70a84bb196e277c5908b1d10121fc42ce93c70d0214ac35896471cce2614bf389f4803f206c175801f0cc2379c65b89df0fe61fac2158c5105ce679435686c52416399c11a883125c50c362ce84bb0d021742175c34f003e0c341ac812305c6007c175881b0cc2379c65b87b713be208472888090fe61fc43f593e71cee167419d839f046a4c744858909130624f4c5883e70fbe4b8c356865b31aa1ba219dc81b0fe24f9c73b89df104239445908b1d121e20240ec815533ca399c70a932f278d0c361a7801f05d6206c3308de706461fc41ab8275061a038418182b90676072c0de433b856208743cf835704120b8c40d8cb70f6e20847288b1f1646243c3f987f10fde1fb43f5839f046a5abc98e87bb121624243c789ab127a4e14c588e15030a048499b430d86ca0cec8ca908d02da0c3487d81d902aa46b49978e6686771224860833b260a446c0e5915a869f007c40d8661230e379a08ec79f023a1f4200fc2eb070a0e0c1e183650cc218f400f881b06aa0d3c6f38cb70f6e277c42b88211ca2243c37783230fe24f9c31c8e7718a21e5417389dd02c6059484649dd861a434484690b301e607a418195952e32236c07d901d30b24ef4bca8fc2803f206c3f587f10fde1fb41a1834f16422c748849105003e09644ee912b21f603cc9e249dd869e0d5483d816b21f518f640d86611bce1024628863986aa0d3c40d8cb70f6e277c42b88211ca2243c37788090fe24f9c73b984f1c2a1e4cc2c86810a5623944e98185130625a4b14430dadde0404ac742eb86ca1fcc3f887ef0fda1fac175839d07460d3c1aa8343046a206c3308de710423944487881f06460c3431c96a126e627742048c51309e18f470a84bb226918f631e816302ca423a4eed26d23dd18f640d86611bce277c4108e5116422c74487832310121fc49f38e770b3a18f470a879d309e1a84628855d26fe070420485271c66061435985f48c7b12ec9e390d30d62563231cd137317a4352186c81b196e1edc4ef832309ba0c34170890d14161834733883127a621e471986ad0d621efc2c1853b1ced18363f887eb0d8a18d2186c4dd018a0bb4719856f236262f489c42eb86ca206c3308de7196e1edc4ef8857104239445908b1d121e1bbc19188090fe21fbc3f687eb027a055473388310b364cbc43c8a0b14124fac486898f13ce182c306830d0c7a18e426e89dd06860e2450082eb2b3a03141768e3309c6571c74242ed8d92507a175c2ed05d60b9c033971d0b8225fc7b8859723e928068e6921b25c62804130930693bb206c65b836513be2c8458e83230fe61fac1cd823525c6280417682eb260e229c49a83bb249d198640d8cb713be1fcc3f887eb0cc235741e0951d08a20e6c733823513ba4cbe35886b51cee3e4c71949dd906250ac9714661903632dc3db88211ca2243c40487f11066532471996b91cce1b5c99788790cc216747c98e768cc30c2c419881b196e215c48786ef10121fc44f3894f127e27740c295cf1cee1984b2399e51c295ae61858833103632dc3db88571042394448786ef10121fc42cd89e7127e28244ee8879030a1ac4ae78e76a9930c2c419885710362084728890f0dde2024b5c8e670b3653249e956b99066206c65b88211ca2243c40487f1265e5264b04532f861620cc3778a0b140e24f4c0c89dd1cee061499785270a6a591c70a46958d2a1572b04d3e71ced559642b87b50a5227644a08a0b2aca0f9aa75d8591c294f1e29586810b3a1e4c25d88570dde4ed44e094c7134a268c9f5896d13b2260c7b885550aa61ebc2e882650a2e03bc0b793c693bf206c4ef8c51050632daa3ec669106658224efc81b13be32daa3ac4bb314a4e124efc81b28fa39dc4108e51163e2c8c1448da128ea1a044ef8e14a8eb206ca758d5d10660a246d097f1030a541c21a84170f3e2084728947d1cee16743b787670502215c48787ef0fda199c1f29475134953ae40d82891b42541c22b8be6a8eb51d471997c71c2951f640d947d1b42106440d947d1b421fcc14094eaa8fb206ca3e56b5846a4b8ab44c85706164b049885577881e55dab3ec83307c9596e4198d5cacab5fc40c28668a70f1b6c9c35653b15a2692b14c59d3169583636499e4abaf1fc49f355c78f761ce24efc7ab13bd51863e4878ea647108c24d4f5d87821eec41087f30fd6114435f932309323d749cf875128c21ba2abfc45132c1277ec4789deaaef1134b3e556f88461252a98c45527e5) (ReplayFast.packedGroup 6 0x54a4c89436786ae206c487801f1042372c1248dd30c76166c88d8dd90f3a04341aa8dbf0f6a5e846f187bb0f961cec41388570dde20243f583e528ca10d44d1898f1372279ca9d8855027a0dc41d292eb1a5d0d5640f88210d921982124c357021a1fc47ad881b1042372c1ab810d003e243c3f582491a5e182c6df8d2f021635b46ec859d1592209c1b38c8711a20f94505867f138e064c20c94bd2fba58ac0e099e10f06378c1aa96968c17209caa18367190e378ca1f887926665f72124c10d06ae207c41086c50cc20d5c40d801f0fe204344fa879d103e20840aa860d2d421374328851d1b9637642ce8acd1592209c3f987eb1b7e182c33f855d0ace513c05f808707860922305c52d0f6a1b140aa83e50cc610d44d28975307615e21abc10d003e243c40d88210fe20d5c30591091b66372c697911b1bb2531cc9d863713ea374a4eec63713e9182e305801f06ae206c410907a8c170d5c00f890f1036182c8848db313d23762305c01f02160d5c40d860b0ceb22246b6460b86ae043400f8827121e1bbc40d87f1034a5fc4ae79a0106ce21e4505888910ae36cc6438c23224a36fa1b3c43f0892321a1abc357235a043400f890f10361fcc1b38c6d021631fcabb8a0086cf0d5c8d6810d003e209c48786ef103620243f887b713ba18ec2cd83670216111c69b88790f2612ecc9d8a0b141235442d889830d7e149c2e5867f0ce90d9e8d689dd0b36007c31d87b706ae04344138857121e1bbc40d88090fe61fac6ce844910f2282c504912b131e26e44f3860b29a60d9c26e88550e762c84bd18b909b3b348469b9577327635424eec357235a043400f890f10361fcc7ae89dd08924dd469049dd9036243c00f91ad06ae3d743db810d104e1fcc4ee8e031b16197cabb8e5a93bb206c487801f235a0d5c41387b710f2282c895810d0fe627746ce512b938e4facbee94b11a6d36769ba8d9c93bb043436291ad10361fcc4ee93751aed27763dd801f104e1edc43c8a0b27d6043442b890f0dde207c40d882110121fac25d8f7113ba1cecab887332d4249ec2268c131afe449614198ec9ebb1edc41386ef0216111c69b8d4b10f21e4c50593eb0b6252c47b885291ab61cecab88d3e86af043400f882710360c8c3f987eb2a3a11441e0956332f60d5c24c823505c60fa47ae912b1b153d76191881b121e007c08691ad0fe6558c1ab87eb08a25ea409e83e90f6e65ec11a942d104e207c410863b2a7626444c789c71412659443c844715524f747ae9124a35b206c4108ca1021a007c413881b10421fac8d684510782558ccbd8499046a0b8c6c2912b888e44aa8d6c10d003e206c41087f31a8a042c9ba8d84a237575c086435788a2657a086c10d10360d5c5ca4a01992232ac4f4c9c1298e269442693eb1ee123e63ca936686af007c44490d3104e215c48786ef103620245d38b572ac61edc5bf844910f2282c50393eb138e4cf4bee8be30f760d5c5de89e9176a1e749b8980f0e762d0cc55879505064d9c25888f90a4e15743448bd693d34fac377879313ba14a49b38b4286af243c40d87f1163a2ed44e08f7117ae1cec4f4853b06ae5fb24efcc9d194e550c65944f789e6160a1aac13109ed043600f881b021a44d214fc2892ac9043640d8b570846007c8698447053e0a2441387b710f2281c49e83e707d60434504898f1416243423583db10de243c40d87f30fd6280433e82e325c6567411a835507820e7c09e953b10ae277c8ca91ad10a22f4430c91aa93bf024437781eb01ca23649e588d52b5e063447c879516850d5623583232a8e11a41aa91a725f2433a33ec4230cf91f9e29d97ec8cfb4c8c4ef849687bf1eecc07429f9036007c08590d32236456c413832310122d5c3db828910f2282c5048a071306263c99e867d0fce0f7c14f8bb50f3a2c745de91cd309a2f5a8e6c6890a6a59d42ae8bd1096218eca9d98bd0b9d0a7e00f88270f6e21e450593eb21a6243c40d88090fd62774a5893851ee22d0c5f1829f0e761eecb5a87348cfb24f4144801f104e215c48786ef103620243f889e73032166c1f78bd717a20614b3a86b90cfa2ed42939646a2b7111c5ab513591122e9a895c28925c5446e88291099112007a882c81b174d43ee1e09322a1a7206c4108bc8a0f722246e5501d9d3e643ca38974b01f64d42783c1b10ab92c863f99374963b1e7440f88210fde1fb4be3866128e21b241808b1d2999198629887bf0f3a198258ec6a12d424dfa124c249073d28063f887ef0fda1fac17d849b068604724efc3c108d127763cf82fb0842554a14ec76f05391f7e51d84f92a0256440a9934a8cb7193cc0187531e0d18f6cd785ca8c730a2447c45d18a12165a1c1c44f27e5007e40d8be710361fac00f88831d15007e40d8cb7003e11242238be71aba5ecc6d0401f9036007c5f342118a621efca1b858330e65a8494d401f90360e0c73b801f1b4232dc3db89df10ae2084728890f0dde207c3f785d11c661efc31c863d18a208443ce85310cb61ab4330c5832d421a842ae465b90360e0c73b890f104239444ef8cb70f6e007c6d085d10fde38cc3df86390dde215c31e8c5104221fcc330865b2f6624346ae8a0b106621e2330c81b003e368448788211ca2277c65b87b7070639dc2e886c91c65196e6289437018a4dd49c68de68423)) (q (ReplayFast.packedGroup 6 0x548c5eb401f821a0b743f588f912fa166c00f863b121e207c410860d0f7a4dac35689e9164228041b8881b06aa38421b8c2370f3a4dc413e8370964304343f5881b163a51a45de4a018f625e82306d95502190dc6350837085bb2c7440d860d16fe0b7458e88f9003e206c500460d963a206c5d38b21163a206c08687eb11f2007c487952326d61ab430689e916fe216408687eb26d61ab43de9469163a23e44be859b003e20ac31d890f103620241d68bbd176a2d5c29693710e7621544fc89f30fbe4cf4b2a8b428c1b2c743064b21821a1fac58e845f27e52c7608687eb1105262e298858292fb206c00f88f912fa262c4ee810d0fd64fcc22d8bd0942b02e45bb4a0181722e524facb8d01722de24eec9dd1a95277e6b680b91a5d277605c8d8a8b8301242e0497d821a25f422e881b17a2262e9a3810c92fb66cc086490789721d0c38248f9821a1fac44190d285bb5484086c82105ba043440d8e548fc31eecb4b47df8dde23e2342c85b33510b76086881b05ba2faa1b3c1fd05310b76086881b0fe21a143f0881b021a358416e890f10121fc42ce83671c321f7c340949113ba39aa1b3c10d10361f846b083670f3a207c41087f30fd61a84a9494a733ca3b0444c86c5017e195c0408b65030205ec3ac839f0f76269c11b47e1821a007c40d80b91b4a1fc49f382dd021a007c487881b101239ec2ce87e11c3227a434086ad335e52423f0c82108321a840c994a733ca070444c95188fbf0b74487810d003e206c40487f10c76166ca4886810d091a5612683cb33f119d641594d28c5714d43ce86948b33369405c8d6085bb20843f5881b121e007c086873b0e7a3a249f787bb1caa1fc49b88e190cea1f2c3e9877905ba11ac3ef84ef120e38dc31587e11cd61abc2cc47e18fd6206c487801f021a208472a873d1d121eec39d93711c321fc437793ef0f2619d462a87df0fa60b7423584ef0fc21f2c3bc89071c6e14a425d880912fa511473d859d19761ba49b38637320125f6086881b003e243c39e8e890f761cec3e587790d1a4fe2315c7eb1036243c00f810d1042395439e8e890c561eec40f96a10e764dc470c87f127de19d43ef87e125c2481c4f4868d1cf51f8635687e11cd61ae44f48e7a920f55c42c38e6b0d5a1f8631d882b12f913be07c89a685bb1fac40d801f121e043439d873d1d124fbc4108e550fa609bc17187bb0f961de433a8c5526e2386411a881f0c565a8440487f11bd60c0465d87df05061cf474487bb0e764dc470c84bb0f261d143a186ef0fc226d44de890712de0b742a9855501de13bccb994450d1a3e8a277cb2916562cb45978e37275213bc0b080868fc30a0c6f5873d1d121eec39d93711c3212ec3c98743270a1f844c2896d121a108c16e85530aaa03bc1548f7d1316222c2ca896314290b763b2852b0a520b7473d8e37018a5fb23f0d38509761f844c58e372ae254e4735498b850612ec3c986ef0a521ee4cb993670ee24af44b489a5113a155416e82a90ae6108ca32927517d61afc73d47e18fc259a23efc6810b33166473d46758f3e1f2a315c73d1d121eec7174355821a0d5440d8e1889e72eac36594fa86ab206ca7d86cb176909261248b908423111c2248d1e821b0844086828d8d5a6812108d10904220d54882421186aa18ac108801f09e6043435886b30b3a1ab4487881f10362ef45bf8bd1163a2ed4340867516710846279810d0c561ac4359859d06aa1ab440f881b10422ef45168a2f17a21f7c1088be3051a2ed23efc7f10fbd18ae1aa860d90362f5a2afcd93021635421aac01f021a18ac359860d02161ab440d888913160d5469f8d2f153e2a742af4355803e13cc08686b30b3a1ab4487881b10121fcc3f8951d13ba05546df8355147636cc6f186810e7a52424c5c01f1112043431586b10c1a042c40d8dd32afe352a315c01f0c1a042c40d8d51221255fc6ec460d8c56206c3068caa91a322246ec462b8c1a043440d86b30d6218ac46889df19212346306810d0d66206c64e88d109e61a04315860d0b3a0434356890f103619d465948d18c1a0434358881b194d18ae306810d0d62206c653810d0d6613cc2ce881b193a18ac146c681051918ae40d835519210a36487801f0e7a13cc08686ad10121fc43f594b1292226d431b898b051a18aa33ac8090fe255c4b40873b0c6e524232dcca30d6a325a306c60d0cea13cc08686ad003e243c40d87f111122b246ec86b30d6236fc6e983552f9a36ccbd98d2f1366378cb4084f90cb655c233ac60d003e206c33a460d821a1ab440d8b211b261acc3588d7f1b162aa4555855fb3d2108c57244f3a212007c40d88210fe6372c3068d45021636142798e432aee2f22279c81b221220846e5801f1a8a042c6c2840f194211243db8af515e60434356890f0fe61fac35986b11c3a2f2471d844d2a5e53fcb4c81a103460a043c19909006239342799321018a157a306c81b221220846e5810d0fe6183472186b11792547471d460d9042206c5e4881b104244246e5810d0fe61fc4a8e8e3b0d6a3e4c70e460b855e03b4155410d803e222408643579afe042c69f42498216356a086c24906ae04341b3c82108462b2a124c357021a007c487881f103620846e582491ba618ec2cd879d06aa36fc3da97a11bc61eec3e5823704fa0d9c33f83719d82) (q (ReplayFast.packedGroup 6 0x1baa321c4ef08d6190c77e8fb306a20c8caa386f91b4a32ec21c8ed325be1ff2769c3651da63e641c298bd1dcd1ff63218da50dfa1bdc277846b1dfa0f0c7d9822d069632ec21c87750f0e0b241e28b2f274e0d4401f85251e660e143fe84649f6b3a747bd854b1f093ece7d98fb49f6f148c3ac4fb588d6190c77e84ef07861df437b87750df21f443e5875900fe614a7d9c46b0c863bf43c3877508560b2a3fec7f71002200c3fe87ef252251740e986e89e6720043f785f11f2e5b5472a4efd89de551c1b287870eea5accb6596d71dfa0b2c163827b270256c40c081791da63ed477395e50b7a171ca644efd886656aa321c4ef0c8601fc37b86f92e8e3aa63be87750f95190e23584ef0c860a6cc29958e8c8711ac27787870eea190c01f807514a60b2c16384172701190e321846b09de551c3c388031dfa3ccc20194bd070a5b2c7544efd9dfa5fc459797be9dfb1074b7b4ea99d523b9cb688efc8c87190c14d846b09de1e1c4018fb30802065c0cd8fb730a63a4c78682a51e053ede37e86fb00e663ea7d9c46b09de1064aa396cb1e41190e321841d14a63ecc5a2464390061e1c20084ef2a8e1dd4790864305963cce52b8a532f7d190e37b86f9007e5efc038974689df13bc7a586429d8709cc12746438c8637aa277c64309de37ac7618f0908fe3c32761c4832b2113be277841d09de44143218b2b294113beaa18643220a3b0c3fb88030fde3ccc219881f06be06ac09881b528ae13bca9b839a9f5709bc9a14f338c86573caa191051d86551c3c386f70df21064ae398111f560c0caca807f01f6515c08787591e653eaeae788010dee1bec3f7808504fa3ccc53a81b9036a043cc0085bd29623edc75485f726de15a4c8784d51f5217ac2a8962f2e623eaa799cf211ee63ccc2448ce0ab9f01dc0398302ab8f3b0c3fb880307e65efc1cd8073134d56ae37b8deb18aa34746d2840929ea3ca2ac9cc551b4a10246f5551daf7e10029d9d51d1b49190eac986432b8e56acaa386f71d063c744da9295082636949d9964aab8f1fdc401848f0c960e6aac9d5930c85192e37c86fd0c95564e3fb88030df21bf4ac9842308a22dbaad5d7390c85564e1cd84990c970bfc127464389360bec62a88030fee126c17f934307361144aa187872ae61fbc882835b08d63b0c1b295931d7e00f453a980102ee16f42fb939f0a0a192c321840b1b49190e7948f591f12098c4288642ab271fbc882880306b63472882c03f1d861fdc3be878510061bdc3ba86fd2b1e550c13a822d05f64d0c1cd910502aa5f04232559189123d62ac7c77d0eea1f42abbc421093555ae13380f105e54e9e37b86fd007e09d49d3822caac31be437d861d09fd441637c86fd2d5e550c76187f710061bdc3f796e12912565c1ae810f30025d448829456a9433b0c3fb880305ee0af49a194a10735554e3be87750f99393e727873d1ca5551e37b86f91d063a2439e8e8aaa871be437e96af2ba154de0ea8464aa5f5b2477f54a18fee1e1c4018775058e548417b839f08ca52840a781d528ad54863c38775058e0bdc9a1551da9ea31542058f28aa33200c40f87870dee1dd437e87ef08460d6cb218b21266202dc16454f59d06085462a54eb806e098c9bc53898dfa1bec9c454d383ae5c7aa35c7750fde51aaa66c27326854e260cc9388a9935eb47d454b1835604cc0da94569c7b38f470f86af1c8952863fb88030df21bf4127839b220a1192a44c6f70dfa0adca3ec275045951661438309090a11c4cfd9448a89f0c244098287042a5124a11833884773c4c7518ef901d605ac11d5447822e5be2a1bc30706ed4f1e37b93c6a85705ac0f34a3ba6ee481c51d53ff852e068cc0853f98fbe377a9eec52b0a5a369a9e3c5a9103a564a893c773224d4e360c99810a40f064c903537391122c7a903c45702aa01cc00a920726e54d8e291979a9477115c9b18845062e50b40aa97b303265b642018a3b052e4dce06d81dca5670c6495952758fd61fc493a533b8f8220ec467532f8f76577a990c51d0b054af628e96a70c3a00b427d52b184e20932096c12d0022086a51dc1550dae115cc088b1d052e511ca2c8a3aa4f70a0c9c65275809e014c31a4ab9a942032a55bcab71572021a936c08b3185481e36b81e0a3eb043ca9b51cd80a65e3a23dc7b9061610dc41c823d0e4e270c4e5893d113a24bca09847b263946b6188952ea257104c99d512583964f6244fd72b113e5f8a88dc3a72b4d2ce63d98b38a21320c4ba251058736072c1cf50d38d7a5fea2bcc52d05be52242bc507b880a5ffa3b3c6b10b3e5d14ab583ef140e1d9c43c4fa38b3e6132393c8350e4d3e4e41788789efb1fe4338887e9ebb092caef4f5b906e273a795d64b1c5f4aa49e94d9d8b3a53d26adc42325611f663ec94989a3f1154ab04ca38df21bdc3ac4c978dde216c14399a0971b1bbc3c9852911cd2de639c873509525f6a5bbc79930252ce62219413047a4ffc16d4b2184f208b258ec31d052a100a50bc35b04e256aa50ac28305ce2752508c4c90be525f610a8f2a8e4f1ec4393490f8f7a285a47cc095006120863db844110f1207e00f803f007a0d7a40dc1932979183600f96430262572495b4371942234c21aac01f00ee00fc01e807530290b7650a8b8a821b0c3ca8e401f803e2c74086881b0fd6) (ReplayFast.packedGroup 6 0xfcb598277045a0d2ca838f7b0afe3adc07380e31b3115fe02786f90df6511c77c83dd17221c847cd857f0c4a140a6f4d63704863adc39081d701ba15fc7cd4b1b9a720e147c88179009e0d9402488f504fe37a479681f52c6e3adc0eb80d7012600747518505163622826f4c27f0dee1bf401f80870a0a3e7445080ef01ea366675195971e9d2cf602e825904b63cb47a79489167934e60bc804f00fe34e412c825b1e5a4e9c7a74d3981c201fc02486f70df22284658cb192e8e3ea2651c36511965bbc7704c658bee1be437d85ff0c0e3e7c9d68f9a96b3012412f88a0967b236c7bd961b1e252c6e0778f9c96331414a50850d158f55847cd4a6f90061fbca44835d2dc1221e0b5812890cf3ccc14d80aa8e9f022cb9d8f9c8c97064499844ef9f4a221c43a83f2884b10fc632441b8df21bf416c82551e7d10563be87750c9653343e643f38dfa106c37b8a6f04623b9c1f984ef0df209542128f23082a0f6c2218b3d1eed109637e841b0dee29bc1188ee707e634e41b48f250e9e1be42778b1b10ce3b9c1f984350f0e200ca8e823d08062c646f44415882a1be437e84ef04aa106c37b8a6f0462109477383f31e46104c7bb8ac7042a305220ac6f90dfa13bc12a8a6f0836105477383f3086a1e1c40183fb12fa53d479d4a6f884a0bec1f9841b084a3b9c2778d3916b21be437e82551e6a5afc3c3877514dd2d66212877d0eea1cec17d87cc958f4ec46cc486787e63b9c4338ac7172d29be21382c490cf10941f984350f0e200ca52474f967a318a212c4251dce0fcc21a87871006110c21e8ba91ade2b44567886688373b9c1f984351a721e1c401881f08361d3c221843d175235bc56888679bd2100a3a7c41b084b0fcc21a8a6f16b1106e20d842507e610d469c8498884b0bec799441b9a72200c3f7842306b5105620d83f31dce105421284372765106e3f787750e9d1056b7e83f3086a106c65887ef0eea219c20a93b2884b1fbc3ba88672dfa3b9c1f984ef0dee1be437e8d99182a328c1b484731ade10941188ccf042a09547914ca3adfa3b9c1f98775194655746b7843d1901328e60a86f71b3234e437e82311946333a658cee707e610f46584f359ee60da47a343f387e63b9e277946b1ac10fcea3583f284a31be437e826f04a13a1e01e86fd0df6026c088803099632fd437b8cb11a721bf41188e8718c532e60ea8120967b32c410a8bf4964b1be437e827304a1272e9e5977c92fb3694d0d8d1c87e732ec37c84ef0dfa09544be83f308c23cf469c8f5f26560eb465c43f38f0e200c4e583f3080252245928b3d047a1be437b8e7f10061e1c2008d39083252fc68b8c4f1d0f0e9c651c2151e492cf659288030f0e0fcc20086f90dfa13bc12a8d391e6e106473a4b2592fa13bc3c3880307e6272c20094890df21bf412a86f71bc22cf47918419297e526a1f9c97d0df21bf4277825507e62b445678b3d1bd2119c79e43f38df21bf427782551a722c9479b8f3d07e63cec23e8f00964b13bc37c8b1b047a2c64bdf49cb92fa272c37c84ef265634e47a549cb8df21bf427782551e6a272c37c86fd09de095469c84871e6d272e277837112fb34e44e5897d0826126a4bec9cb09de1be45928b1b047a2c644be848f25212c9637c86fd09de095469c8f371e7a3a1c2478b27164a4a424e5c9cb0df21bf427782551a7253d479b8ca31b463a1e42788511e8e3edc7a24ca389de1be437e82551a7253d479b8aad1b46213c1d58f472a32333a4bec6f90dee39fc3c388030dfa53fca878d17189e08c44be49cbaa5e34e427787750df21fbc4e5823d1972328c743848f10ce3a22743cf5f1f3221447d985251f2d328e69c849b0df2272c37b823d1cfe54bc6518c4f220a108c68b4ca38df25bf474449cbaa5e1be437e84ef04aa34e43f78f471e6e272c42883ab1e8a14947d98ca300de09e4afd86f90dfa13bc12a8d392a5e3d1c1858e87080a65c44a089c72852546468b4e879e4634e43c388030dee1dd43f782c506b63b9a4e5c6f92a5e34e474387b32852270c4e5893d113a504c98e840533c554be39d8ea8aa3b110ca7acb91047a32022ccc5991ca9532641b87b30886602a65cce871abe08f465c54b18d8a47d2a50c5130a323e7a55fc6f90dfa2afa753cea31d4e171c7474d399a723aa258dcaa1163608f4538545dad7a3af29d9c4ef06e13c86a978f209bd306840d1933086e30dc46f4532b967a3222948c787100654727bbd9df199d3bf62418f769a63074c2004b3d967a34c2769cd6f088634c2537c4ef0f0e200c37e86fb14de31bc5388c89086e320499584029a731be437b827f09de1d6404183d71dfa0f5478c85251da61bf4128877d0f0e200c3ba87ef301e1f44590849106c20fec37486eb0d5a1a8434e868d036e4a4469c8fb50ffa0aa47448d61197608f474b4d399a7237f470b80b91af14a4637b8c53189630bc61d89e91889441678e997d2c953ede2928fb384fa328a799c6f70dfa51f23fecf2f1d2a152c79646439d46153c7ce44efa8d6190c6f584ef0ffa3bf63be877509261f423fec4ef07823474b5987870dee1ff4ab993b29dcf53d468e47fd8f0e1dd417d82c48c873aa4321846b09de200c37b86f90dfa1fbc13f96cb0eb21494ac795971dce1ff41b04ee7836e1baa769c6f70df209fc7db47fd8376)))) (q (q (ReplayFast.packedGroup 6 0x174070880110062c9424895952e66035c3258ee302420a6c0ed92e504323ebc28e88e91f5a23242ff814288fb03cc563874f1f563d0c00884b11b323e1437e86f72b2e3cbc02d805d10061be43f78f6b08fa0d6c1958d0d2e2223ac49883b9047a317a592c1d501ad139624f84e4963711b40f5423f847e0502563c0f101e63d4255fc1032d25245628488a688fb3dac23e8f84922709fc9be42a5809e0a9247cc48526f122f60b981651dc922e602580491e8122de0b88f6c90cf6304b7f474f81e63ae2325c77d0f0a5b6c06b81db0b0500460088ea90a460512321c1632b1918960c7864a8837058ca5743bf87122afa11dc591116e25da0a2c77d0eea3ecc3e840119e26106c7d283bf1df208ec75b80111d9603940d581a91ef63a8c0a2808b0e9e22e4055441b80223b2c1df8ef9035218921dfc23b1d6e106c1df96b71e263e747cd80e50a125e342b788bd12fe16521dfc3bf0dcd1896751823b1d6e106c1df8fa12d6e3e743218f9b0aff15bcae9423b877e3e840088ecb009a3a1c77c823b1dc23c4c0b2857f1d46190cb67457f8afe3e9402680111d963a1c3ba83bf0fde21943c2855d100219ec7d0803d0dfa1bec0498031026613bc36496da8aff3e742bf823b1dc2319402680111d963a1c77c876d1e2508ee7ce804d00223b2c20d83bf1f4200f4087823b26623e9404480931d46190c07780ad116a25fcba78f9b0a3a5582277cbb517921a045eb441b8dd60efe0088ecb035a06e40db8ef91ef63c4c75181452dca4ef446d848303d50bbe075876c857f0134a9f42a9890a5c2a152c10f266109c63c287750ab908ee08794d284634ef4b71414585360aa41528f2d1e663d3a008c01104763d84091826704c63d3c5378f2c802308ec7b0816d00223b8408082711d4608c40948625028908c611d8f610dee1bf4191832f065a3cb47bd82bf046109c60088ee10202011c7ce823b1ec205b409180350dee1bf4077814502520c8c1978f2d14de5afc1188f4f2dbe0a6c2439424828b04040238f9d04763d840b680350df21bec45f88c31192229c28296df0a123e6c27f85f7028a0d941b78b251e7d00467ce823b1ec205b401a804f077e106c461857f04e23adc02288a1277a23ac1778f2d065e5c940948ef901fe004410b84ef1d465e54154864319463dea277c6fd0df600ec47c42ef9f3a15fc01a83bf04763d840b682711d6e011445093bd0836230c027812310061bf437d87ef007e0bbc191835d025203fc08180311df202547518cb12f290bbe11d812314de3d3c0228f6102da00d437b86fd06c608c479f829b05dd09c67ce857f0836230c1df804f04763d840b680350dee1bf42778f4f10ce3cb401f94471df2040c0948323065a0d8cb5f82311ef63cfc7d4829b057e2d6475193bd04e1219e20d88c309de3d3c7ce857f077e013c11d8f6102da00d4197972502523be40038011288e228401d88eb1d460a8410b44ef84763d840918a6f1e5a5c9477c81c90b15106e3128f9d077e08ec7b0816d006a229c0248f3f083602149a1441b806a3e741df823b1ec205b4453804b1f36258c37c86fb28ce13f21dfc5050a2a14245638f9e84e3023407680aa820f237449988db11d623040b6803504c60cbc2ad8129077e0ee40038011020e0414416880d114a085c10d894d0f2a26d448341f381e207ca11dc123006a200440186fd0df63e7427782711e7e0124312841b1e9e096c789816b12263e4448a82d11d6e013458d823b007603dc04980311972035a11dcb1b04e23cfc20d8f4f04b6012427780351d46219c11d4b1b88363d3c1388f3f006a0124312825b1e2605ac7ce84ef12263e4448a82d11d6e22944bd81cf28ce52d248ac4ef114a245424582f09227096c02488a5122a0b3c69c48678dee1bf414d82a12b923cb220dcf1312263adc58d8ea30116106c1388f3f0c4a012427793bd006a05ac4338f2d04b24f1258dc27b01f62c6c24982bd06052c6e37e86f72b2e3cb41388f3f083623ac4608f7b0666566414d8ee7012a2c6a773c7850eea616c2ae81b116373be478988878206221a489c41b0c4a23040268b1b1e5a3c4c0b589130076024c99880ff1b323dec6f4c333025136663c28775057a06ec2ae95bc922700d41388f3f083623ac3128b1b1e5a096427780491e264ef475189131ef6124c59e829b0476555c658c643194706cc7d04b3d81f2614a58dc04d04f6106c9de86f70dfa00fcb59822d2b2e0c8c14d8ea32bde5b8c0b18ef9288e3b82489c2a92b31106e20d827184e24d0a20dc0351e7e012420d8ee102c62cf427788a10c4b15fc7ce44ef8a0a1bdc37c89128837106c7c8862509de3d3a266c0e30999189631280f11e25189679f825b1e7e012401a86f70df2189445085051961244eba396de89df124458d441b82f213bc79f8787100610d4489841b059e3adc7a780f9194636641f98449088e37a424983fb10ea2dc40eb8fa49bd309ec21a9853079e541c1084d998fee1df44404ca388d660d2489cf3f1226328c7a7825b1f3a34e607a847705e1328e46d8b1b09263c4c7bd816b1f3a03ccb0d4b1b84f605e427783d68aff03cc78944ef9e7e1fdc3be8ca3070a3e442bf84ee963303cc0f4457f8afe18960b58f128aff0e147c8836511ea00d437b86fd1a722cf458d8fa916322d646f481f51e5a) (q (ReplayFast.packedGroup 6 0x113c0d349e380e601a459549e185122ce240fc31707451aee4099554853f08f439340738d463ae458d8075007e01dc9c1970f07b2573c0398a5d14c6299c52c8a3507661e54206821523c6475420f84773316296a039c6a31d725c3cae7807700ea4e0c1ec8b1b007a01cc55e8b07150229141d982e71d9642c491485c92f6e2baa039d38300e62a14405938300d22a3c4d48a7f0d466524bdb8f350fd629ecc9b8a7880e71a8c75c806900ea01cc03b807910260a7c56789a915766524bdb8f350fd62adcc9b8ab0853f204c3518eb92e1e573c03b807527060f6414f86a32e1e01a452989a914866524bdb8f350fd62904c9b8a3e853f00fc173840d042a227ca0491d723aa107c4278aa480d301a42358889053e2c6c35d86a327065c3cae78a67150a2c1c52482e7042a3cb235dc069053e222479a8ad48c571e54658429fa6e601a60348a39053e2d6457d429f94721aec571862b15b201a47528b090f262acc5648a6b007600fc35a881f149a278c4f08f25080a0a7c554481f94721aec571862b15b22acc53587b71592215c141985514164f4c2248447145a2a749bb8aa88d7728e440f86bb15f5207e5ac80688d7728e45598a6b0f6e215c3158ad900d23a945848793103e1aec526828311ce226c95f8b010b3e1ac4331867f03da28b240fc5290a562b8c95f8b0080d328e45798069147218ac56c852915c614aca618b008d7728e4a558ac880d328e4559862b15b229ac3db8ac910ae00ec01f80690f261aec52689e313c23c9420284211552500454446bb947218ac56c806909761e4c5598a6b0f6e2b2442b828311ca26ac9528a89103e3c0c65c8b1e80d328e43158ad914d601a452682830f2e1aea034ca39007e2b2401d80688d77010451c8b090f3200fc38c873b1df22c5458f8827156629ac3db885711ce0f4c44d89c30e4650a426e8a9d1d5a2c047678afb24e22b8c3df86bb2cf13b3e51c930b14593ab651c8ab30c562b6453587b71592215cc2c89c1145a0614358845131362bea559c6ef0de22c2477c8b148c5728e45648a6b10ae00ec020879d25362b8c58f94211d5a18ac413962d0ac219fc5798b01301e4dc4293859d326a293439d83e5134a112422389c70fbe2a745848ee31df249c458a4a399d9e28e479a8ab094732c6c7678abd15d228e43ca8a5d0506573c377885700ea01cc03b80792f6e4c2455b8ab332e626d4cf58f709e6b1a7ca104f2d807e01048ec803b1fce154435191de9e4b112454e84472f622aa2791c54f245d3c86199832f1ff53c7e00f92b680d3109c4f1401b80d2005c00a801b1d4a60ba789c4132ae53be63cc8ef89e0f00f401d868d038d3c0e01e803f003e103c95b4ef9807e0104cfe4ee7860e3a1a772c59d07c91e8e01f80410f461c6a771cafb1552481c5164ee18826125a20dc04708353b3e3518eb89d9700ec01f804123ce3ffc15092229d7300f401d8429038d207e187881e9d6f1a740e34ead8d325082752c03f00822074751c7990e353a1e37793ce8be300f402085f3261e17c2570cae1340537a68b483332329366640285f29a731fac3fc85f29a1b138c9864cb9953a02e45544a97952e2c6c54e4cb18dde274c47f944899472044a484c659e3a102ccce4c5f89764a925acc69d007a010432485ec903f0f0440f4b1b902e63f2574c6a32e1d2b8600f830f3281289e028804f100a1fe41d14a25944a1acc5134ac795c2222457448ef8a366512474d58b10db5764b9242c1837e070416080c28e9f0594b66464b94ea175c2f3880686370c6c090447d907e51a21eec7932cbd0afe68c888919bd035e23e805b01c2004425887850f0e200c37b87750dfa1fbc32581a9036e06d47748f1f10da3c3420082bf2b2e3c5c2ae80e90a923ab46bb8e0d07ba3c8406b8f10857f11f4325805b036a06dc78180e71d5a0afc098874f2d7e554a3a7c775002212c43c382c52b7a4dfcb6d464b8c96016c75680e91e2d192e23e803b01c22004401804d057e048431294c4857f00ec37e86fb057d11f623e80ef00b63c5a23ece9300b7016c7524219ac2227aa02dcac701e6038400884b10dee1bf401d95970e9e3664797804d01263eac7c28f4308fa086477d805b054a2c947678f95066611b497c42198dfa1bdcacb8f2f002212c43c287752d5a3b3cacc829b1e0e030a02dc0f31dc62b1c00886fd0dee565c79782190e063ec43a7804d0076024c99884b11b323e1407088011006048402d88c911b2035c58d8f9481af09f4049803b0fee200437c86fb01ae192c0ed9777259a05fc317405b81e6004437e8ac70dee565c79782190e063ec43a7804d0076024c99880ff1f563d0c02d80e10df21bec0a181410bee0dccbbb864b1f2911f607980110dfa2b1c37b95971e5e1d3c7d58f43009a00ec049933101fe12c46cc805b01c21fdc3c3880311d223bc461847d1dc658945ac836506de3e547b584912e66035c06d93870802118223ecf850076317a10cc0f30dfa2b1c37b95971e5e1d3c7d58f43009a00ec049933101fe00442588d991f0a016c3c3880308fa3e541fd821911d223bc4618b591dc6317e1528de91d9d2d6602d83732c4908660fa805d01c21bdc3f7971104320a6c20580c3290e365a23ecac708fa09ec07986fd0dee565c797874f1f563d0c0fa804d0076024c99880ff00b6) (ReplayFast.packedGroup 6 0x62e44c293eb12da4a945828817290e2b4c29587970aa91aa6589803300721aa49ce86a52a6a1e445698b050a561554b2e92a49eef2c4c20f868396260e845698033006e4b0c3418b0515c22bb27b6c33f28460aba564c2d315913dae1b798bc8c4b4a342a59010802b005431242a5802a0a927b0c01525213d7e00a93889eb700548694f51802a47327a7c01522553d2e00a92b29e8b0054a74433b802a0cea3eac0150fa927f600a89fc8da700543694dd1802a37427a0c0152a953cfe00a99e89e7b00549374319802a0c6279ac015310d3cb600a945a9e4b0054c374f23802a6332783c01525593c0e00a98309df30054beb4ef1802a5f0a771c0152ec13b3e00a93a29d970054a724199802a0662760c0152d0d3ae600a963e9d5b0054a824ea5802a4ce2335c0150cd53a8600a95449cc700547314e53802a514a727c01528ad0bd600a82f49c97005499a4dcd802a4e5a6cec015252d32e600a939e996300549a54c65802a4cda5d8c01526a52de600a933096b300549694b39802a4b32018c0150061021e00a808696572cac59c92390a9648c259cc5511e452cae7fb8ff50a923fc2592c54b1fa92c5611e8b14963f096c13392168147028c2a14b1b9002669c008431d802a1ffc18f831d0522552a58ac72726664f4a572c6c115c92c264089936922b012c48a4b0790b236722abc0eb0aad1d3e084874e96031024a2c45798d5e15e23b3c8310ecd170601b85c0853b1d7c14e460d8056183231cc8590c7107d602481f495f70a1c6324af78816513a579c4852ad52bae3c08b78920f20344834ae3901a54e2186c8110619087e3c9821e95c31e4ca3a4ad988863d6a542c40b15092b563c9983c801f058c00744e58a0e1392567c0f916492b2607296fe957f16cccde4abd803e641255dc01f2a2d2ade00f950a9567007cb214ab1803e593a1adc01f06b50d8600f836086bb007c1ae4823803e208a3f6c7ed0fde1fc43f585e72e0d225e17d84112fd507d60fa889695531e747604aa58fd64d1254ec8372fbd2a5e1849966951f215cc764a8990262ec2542c81333292a063bc96e694ff1e64b104a7b901e55b253cc01f2ce50aa6c60973a807b099c154400f820204a2004c54b001222c40568005001e00f2535ca6314cf1cc4a2f4a63803e5c8252ec0150572565c04a985b0362676a48ac0f31229296e2a5868694b361a45d34a5387460e6c08d9804949b1dcc3bc858494933f948e1854b237108462208210948b3f442a7913a94874714824856f2381290629184d10eb128fe4e096611ee109c600884b10d4209c2474ce9f28e209f43ce87bf0a62643c2ae80fb0962004499383028c4f07d4474435f803e0d7a0aec6192a49055e0b981e8823305e4b8a95eb02ae0574313811894730044750854b1f2918ce3628632946b1d4ca0c4a2d8c0e1db250fc0e5157d219e0728866820f05b4075810725e1278e0b6832f0771273e24f850709810d0e40383432be21c44ba387bb1eb925ce287803901e605c445047698bca05fc3b447a38e4625cc2bb47198732556c1ce468781d65d5a337c50f0a2e4a1225bce4b042a204c3ca832305362bdc1848287081619bc78e8c6533322ec42f889b5137e05b41338dcd252a24141f6860b055e040caf495e31186141445997570a8a12dc26d868708523952343d1f12cb249da337ce550e76102c7258e531c9e1e6c3dd87cd05c6213ca2745f19026102c1438c65176211bc88245ed860e0eac35d45578aae5b92161c2c3059207f41174355a07645ec1689184849f467481d856f233501e600a804f27c501de074856f019d01ce93f90090a9649e2034c0150d4e04e400f835d2c86201473140418ea21f2a01fc0153062125a01ec0390a96143ca6a401b8f7a4a7a00ac015003e00f401f940f00e629ac554824f153a0104a098941138e01dc0348b2b002a006c584807910762c54bee8b1e80f301cc0348b2b00f22b24a98936b00e601e45648015084619ba020c073008200f400a801f080a6504402824f163e32e4a088af280f311ac039824f00d22cac03c8014849f01cc0348b2b322a28b203ccb1f0f7a007c1aa8cb90ff620142f88af280ef01cc0348b2b0f7a08dc03980691656005400f87a300f201dc2f68759272a093c570842b2b9d093e00a803d007e093c247849106b117b6039806934162caa127c0730f3a01a459587bd0fa101d62ba92348077109c0e340198f8a1b1c4424017865e459a00ac073151201cc0348b2b00ee005403a83d900e6005c00c803f008229ac564803b16121e6477c87190e36093c58a873b0fd61fcca028a97073e0e6c9a39638807701cc58f801515920ecc5598a6b0f7a01dc03a83d9007629343cf89cf1552216cb958289128217b49b893ed15b22b8c3c998d08bdb01cc58f801515920ecc03b807507b229ac4e78aa92e5624fc184885b0e7617b49a38afa8bdb26e440783b300e600f4020882b1d0e21542cd859f0c6e2bcc58086870bd9273e0398a6b159200ec526879f27e9069e184972b1de2659a01dc03f05360b9c10a95cf23a9005600a84130076278ccaa87bd253e287a01dc07314d600ec00a840500e62c7c0398069165620b41d580731552110c4e78b15107654c4516403b80e62a2200ac07700ea278ccaa83d50f7a00f401d8017002a4a7c7838495037a))) (q (ReplayFast.packedGroup 6 0x41e691391171ed648427fac27504f60d627decfbd01d603cc7fa4fbd9fba03bc8c74fbb9f7a41e407780e91f7541e67f180e320893ef607580f301ca3ef281cc17102ca41e207bc04d01ee021a818d5b3207241727dccfb920625dac819522f84ea09ec1af51ef816647ba903c7770f12158a8f7c191037d120624091869f5f059c7d751e581ce411228dc0530a36021a8f1c05123c540be022902e89f705acc5d812e8957538c27d84ab0be5478e771803103f60d82065c9cb0195473608b815aa387136464448c582da231409751c18f3a4dfa2b0c7750f0a1582272c56f2f1a58c427251b9803e0d24403516da2da48a413091eca2db098c13391dea2570cb419991e4a1b705c4a7550d9aa5600c2796c3171e593dee1d5823d1ef5434e184840b15f6666c5444679886e19e2006c2d10019402e2b785948c4b402c3129282a017153c2a4900aa19f05b4af150a5895e3b8a004c50f0011427e2628030a11f1ec4b2850498b3e52ec16f5011803e1be4421964ca01b146413588532f39402628497529fef1e143be85849fd715bcbc6963109cd04b60b6832f02593f9e38997c92e79000602397b50196000444a495582e64f222c8c50f12aa16427b1c1fb28de0144291871325c20aec632974c8a7716ac29d8f629fcb00ac01282989fab0854a24940727093f4627189e5131a4c327e4c6b113813ec68db85511fc53ebe0b6817120ed3ea6802854b24d13e9607c80869f431c4cb2c4f9f809e01441cc4f9d80a209cc0434f9bad0a26027ccc8ef0b053e5e0b8803c9f2b204495a98409f270a1cce94c358b3e167461a4c3b9022205468949bb8d7626ec95244b799fa30ec25b8d869f2307240de4f7d807200dc0198fea9ef720cc1bb4e7f8bba5eea723d19722da0cbc8474c4b891e0772624c0db03bd311e86c832f24a930de295964684e309c4bde4c21a3de48f419790ce981f0c4c1164b3f967e3084d038c4898032c1c4d14b3f967e312c4448c46967f39fc6238b3f181e590460080b91c8e30da59fcb3f08b64d6247cc26711f13dde144844707d539fe3658b3e9c8f5edc62445f1861217c21fec1850d46345a0d0c31f03420ff26f2c4bb291e4e1268bc86910d61fccac34cf984d2059c4278487260132d613c827f06bd2f9605b829314c92ebe28884c0962b0c247434b138e9665aa2d3c5a70bdd2c3e67c8d0f102a391a582c28f2f5d2c062918aff894e135a08ad6ed0cf6045409d47658f361ef43e547618eca1d84cc644d98422319c2228c70831b04240c6423f861e0d6a064c03502d603c444a400d84b6136445d80c90016003411f40cf8ae6033a266c0e331821332576c4472b112b4e13a835a8f53114424a410d8f5e3e4a01fcad30d5a19642b486b31c622f944a38a3b17223a2457f8aed1bca0434a4b94950d4610a40a887a90dca609c01f4aed94762e4465a86a315d92bfe22886a3196a3794576d3832e1e534468b8c4f113e39fa569c6ad2c8121fe3b9887e95871e6c3e545818442160254bc26d31952a0e42e87bb0f361e3a04cc099018529960c8943a948f09f413793ee8f4b32e43e84229882e5fc414883112aa21e9411481a90595286e405964510a927f6409821516022bdc54b8475327e246a4c4c859294525ae060987929ed24961b7874e924700cc01b8039006a42947e08559213d2066a0382ae8faf116c3d0c7bd0d96221234dc0390d3649ca384c7c525563df4c5b46a9887e0f92352c2fd0fa51a5e3d784e30d6a4a22341c3072a6515562248b14885f111c1f243a18f321b049f6941b0eaa59ac65c433796260e8457f8697066e66b45614337885e2a0c2aa8336885f2c4c1d08aff0d2e10bccc2433796260e8457f8697085e54d45828a1b13fa2e4401b8039006a0c24203833712424fac9529899148d10be50d83a115fe2c4c4fe8b910d2e00dc01c8035080a10bc2188a83148e0c242aa833712424fac95286a48aab0ecc58743a1962600dc2aa868315da1a04569949507422b0c5878a8307662034354841f1722069c53246a9962615543418aed0d024abc56946838aaa19fc589881916261a0c2178a828d07155433f8b130d06204c3524683880a2c4c01b80350d060cfc184841f17211a0e2aa867f162624849f586830d4b53445824683962600e49528431148d15565898037007200d43548b910d062a0c184855515a61e8458288130e122bb45d786a5148e1014ccb92a48e131a0c54187a1160a204c37786a917220c2442c8037007200d42ce98b9130a26044c493eb129a2494384833d10962c3a3d0cb130aaa2b4c35586a917221a0c5418309006e00d4a9a84050d361344576859d102a62e4491833e8d3700cc01c8035201a06d486d45558d522e443418a8306122c4c01980390a563ddc2aa896b1356260c48f87d71ef62c143d08f91102a1a6c5764f91962600dc01a98b9067e2bb4202939c9ef700dc01c88130e151f5e01980390a563ddc2aa896b123e26ac3548b910d062a0c1848b13006e00d43eb859d0e160cfc5768b05080a50527bbcb130f221e4c3cb8b05148e205cb7d4683962610bc34146a99eee2c4c3548baf0522107c0198039006a3dec56980c10d565aac7e4900d2e3657327bdcb130d522ebc576841f006600dc57092c316091aa6589841f006600e45238f7715061aa4576859d102a) (q (ReplayFast.packedGroup 6 0x11340f042eba5f20baa987c77d0eea05143e5530b862e4c2c1ce530d83024e02985c18107a25b64b6b8b59103d4c0647799c925fd4a0e284850f2505157e73b855f1cf54be629287d2997f4be41d683b3197d4be669383ab19a54bde7458da5027e3582978c451078e1262973c80f101a33ea92fc79d24bd4b962a5857ea5a70424a4f52cd809a014ca0f52bf849600c2598c59d28a10f9ecb883e7050e2cc217bc2f705fa021a95cd2b9245612248c952b78ef21e043e846a990661aa2908d2110ef2506a92fd62d0fa148069548aec9d2b0c24417844715da4aa4cb84e918f6a1e5c143964b2aca4e443ed94728c4f3a647488e8f1d2a189c74b434784ea0d1a821c5730ada410a8e1c7810ee606bc0d985628433142410c4feb8a123faa343cfcd24de1a1a769c4d91da6470a86fd25f21be0cbc90052b593d6050c084907ea4df49bc7e652b3a5c210ac1b152adad9e43aa955c8d911b623249de95e1028539967328566863b200c18e400981de0022154c0f30551294e4028a52a4af05ac92b526d90b263c27cac6811f2948463df96c0819f03a406749e384c6278a306c4190c193f9e3639434942316b450844218842484255fc2791fcd2a0e37c8a8293171efc4c545398a722afa935c7932c513c9620c8f249cc7201473147a38f621e8a933c859337d495e075926c942b10f450a5001a2d20a847ef4ef1a83e40042c380531de148a621e843916e141c6025804520e1477e914832f23bd459e2ce8ca2a13353f4bb88634a0971484bcd50198fd6648a800d41f282e1e143be8586831b02440c64fb1a0324164197904a9ccb534429090992f753966935916704c64612710ce651cb21acc3588e209cb3389435a8e5894933ec45244fe1a002153c2a892569f633f847d85239ad22119a890c17102ca4482910c16b2195080e028820318c924ee01a893aa43b303c119520597062cdc5ae9105174521fe434886b0fd621fa88fcd7f080e33c2240c481223d46f641f845ea30f1a740df50098ada40228bbc1cf2969447e8bb91869fc3153c2a48fe0865b0cb48de455babe6156c88f43f790f60fda83ad20501e6039483a52059fc63fc28fbc1af092945e63389876a2d75e142dd4ff18cde4f148b58ff0a133159c3d394d10ac614cc26b4f6b802e43dc8c291791ed64222196c32d21620cac84c51e58bca06d42b35031a062479282ed23920ba039c83a5177890611fc8c2487d90fa1e3a82ed05d247144e613d8fa4a1c7372c6d986811bb107d687b91431fba459c8bc8109011a07d283cd2052272438a2e9c27929cd158685d907888f311e4244922086d70dac2ef85d30bba1584403436b86d647da1a3c34729cd44ee2e4913aa0bb44fc933921d20ea00360b3800c9ebf072cabd4673812a030a0cecf5f0ce6067203ac07520b9303e607835c98cb319484f9172a1b35a640d090d8981f303c1ac4b7993be372a400c80310022de2852cee306b90e5608799dc865b46f4199832d23a900361b7800c833b067433890a5100d05060f488db1182236446481010282003c1ca83a922ed3f8e0238fe2a2d719bc8b593c4a50f1484c164085810a020432b528182f6473290fc27d1f49485e3ba878705951a3e2d597f90d1e559a904c7792a4d40e63b9996c82c740e40b145018a3a14028fbd6010acd34f61d38d3c9423207450851d7996216128e2c4070816308a8ded1d7243e0cbc8594c47988e47da26ac5d506421352382c8130e0a675c4da51b7806a46a60b59378a2e700c45d884aea2d7144c2869280a21705ac0b890c8a11b50c46df508b890a436a6f4cde9210e422c195908ca1a350ac97b9740a05f442c81790d1065e47ca89cc32f24cd41de83b9094802f422400b9184a08b471482285752379442e817832d0656428a883c32f118942ee85d9227065e477283bd19d065e45ca817d1eb21920ccc9214fbd806a00e40198fc69f733ef47dc4ff1a51e141c9434fe3809640ba0b1c16320ee059c845455babe6156c8834fc18a1e3fc27dec0f11f793ee67de80f501da3f8a58dc047008a00147dc47ef806a00dc0198fc087ef0fdc4034373a2d6098c135920886d71fbc58d436986d2493c89c836f24350da61b5911f06d2442a1b5c36b06e6485a8c0c36b06e645ea8a3d1b7208a44048ce91472352471c8b991bd23020244084832b0e06127c0fa4d998fe6366294bc5af0b56655a948c16502e2447a946c09101952de60908b7886431bec19050f1ae8257cc878527f81e6011c0b297912f1143a60b190e8a057011c81550e9abc6106c08190e8a4f3161ca0f853909fd49de079851726f119be07981e911ba237c45289150cdd47b601c80f323d949ce2ba925ea06303c481850f586d243d28f2d1e5206140e60b59038a4d70984133916886a706041a951e581ea479292ec0bd010d47b62879378a34b01249735177a4ba09948f3502b8092011481550a7a14e46941329168a2d747b4132926aa19b23ac10d50a784c609ac8bb5029808e40a27edd5851fb537a66f4832d065e45aa84dd0a7219a099484d50a784c609ac8535033808a40ca937d1130a96445a34ad46d24de1a52814c045205149be1898360a46b022cb9d416382da05ac0b190f8a463143c2605079a0f242ea7d2c04d1f49007600e80c2a423088c1e58358816b17cc2d380b5010d) (ReplayFast.packedGroup 6 0x4ee49dd93d482eb05d40b98f0882d33c6c0b48ed49daf01240238ed69e5f3d0c12c8f2e85730ae4b3b546185f61182975d2eb047e0e64421992c8b03000c1e087990b01517e0e8858a8b03007c001823f2f520e644218580a82f0f0411f4d45861e4bac6a28398a8071fbc1b988a4a7eb1ef49105333acde48826dec7bf254e1f426b2cdbd017235926afcd5f086e368a968c7c728c1474e9998bea9a8b210cc65835e97d309ac12e826323a52dce18087830ef62d269cf87ca84ab35146c242018ef6080412a45ef976217ba33ccb4916e619e45c14b8190c24b4243ec86307f221f25becb7d105a20cc5f44b7d96fa209c5c053b1a7620e729a2d9b332914b7e28484e729e616528bfd19706de45fa92fd8dd10c9177e2ef8822a4431f4cb0a87d0a3974d1470c51a78fa243663e987bb0eb12ece422839e96eb2edc5d98b8502162dd25b8cb51172e11242238b70834743640d1803081430284178519187aa11441ec4cc199820dc2698cd3107f545f6c0b8de719be0eac69742c7846e1eec1635163a22e5da488a42c7a29a0b1a8abc04f1e7d095612a824ca29b1deca0150598f7e449c3e844e5a44e48948a7905909ca488a895c7d10fa61eec12950f3865e45c251ac5752b5d0b1e3e9879f24be4b7c1634255946a095284bc039006e47f2761c7311d8540d681a8171244140d68d0816d212d387ea6c98a704a9373665d8e1f18fd003600691629a5b4e7ca454563ac3a158c6e684029983209c4198d2c990b211438c4c6b84c2099c12d91ca801b43cc81a9157001a4532633cc67339e321262bcc57076631aa65fccbf198139d630d9416997f32fc3598d3d9cea0dc265fd45f28ce32fc69e5087a08e460c88191a1001a4642822c035006e421a821d043208936060aa845103c935066a08d80a0b715cc2b6905aa0df15cc83750f999a633843598cd6a1eb43d487c509da256427419590c28d53167435441ff83fe10027edc279045508469fa821098db328463680b918fd3efe7ed8fbea07b40f48d382d922f951ae025804520cd519e65f8dbc8c8b1454322523f9ff6152c91f545f997e33ba161c7ab0585516e10a8795055d1f8e41b87b30fc55166037806d07b23e7a686c8351a19515e185837693f718ec33a89fb10a930066009464a8a720ac93894cb10a951460a7831aa82b5054882544f9b3a636a281c5010a05511ea148deaa877487c2c34dc3911237e264ac59f0b3a370a32dc65b0d621acc64a4b5987460e74b6b8b58a86b4d443e5539b9fae45442a59154a6cf60a46f54d4f8de21ecc4c44d29805e13fa660cd291982335c1d68d069a53353c69483ab1bad35264188d48a57f1bc4183823d074e10f4ad347e3847a10f418383a7300d1f7641c8ee68fb7210cc70974309ea4afa281d39b0a050be6141852d10b20be43ee87e32542526217cc52d10b20be41f289a50fb64d9aa18c8891c6550a664384491a5d0aae173828305551c9e2718726a84b1e742b15421847a48626a7c3b31a9d35264198d48a8330eac1839846a82b10d48694d4f9a0e0e9c6a752a9906210ec9e992a9140d503e41886b10cbd277673389dd1c75501e187835ea8034f6c70c53bba7764cc27ccc1e5239a078a26cc4a51f3110960bc96348423084421284d89a93209c6a453f588761362393c72705b255329f1ccc3021634626a2ce51021635125c6c8891ab92de65bc8de695c712ec5c6898715c54f6e6d988891c294f3e42d8309102a56da70fcc6d021632da1abc3571c65350671a8e1f017235027bbc2e30979327e2238f768fcb11ec64f4685a52a10e43f28684a79b166c58a533f8c72253a94dc30b2a65262e94d933f13154f262cf882b0d5e138c17c9049134a271c4269270a71f20e411e843d271e1c9a2d0c6f30b42279a9e0c76b0cd14c5e296931705bd4ece5048a072a822c1a9d8d82507454aa62cd92a88f47138c3d1476b90b61daa9d7c8610b56404299cc59b2bfd028e01780a2a6574cac3e852a9902a4ce28d6c44d23594806223920113d93dde7bb93d2a3e32bb4954909e9eef4aa47bb4fe99fd2152c8f85355a35a4d541ea400d81ce00329d3c2d305b2484a3eac7bf259a1de499087d48ef31de43c087caa5631dfc3c485868cef19dcc7a5229a56267e28bcc2fb09792d2e13380e7219d2d269148b4b0cf22d22760cec10cf545d68d09097065e45d208fc11f22f13f0e13b83989e433f0c7908fe8a51b4a345d34b5196a22d529d1c35107b14e7e3ab8755010d07f60fe947c963f09841338b1f2d3a47aa9b9d37316d94e5e2918f9ca7130c3c1ae53739686102c5ca535d83c6077c2288394a6a74f34ad75209878229d2001c3c1330208fa000d7b50002225445d80032b591fd63fa87ff0739427e22393da8acb1eac904935d0aca0a4c147909e977f007cb2640cb81ca032a16ecbbf05ba2f3a9a6c0bd01f916662cc8e8aa6970f241e38086a68b35dc70a810b1a6d456e8ad8b94a6674ccc5f353438dde216c184983f2549345e0c98d16a6730c242039910962b216c58a528d972a101c5b64bcb81ca4a324d0c52d1342526240cc795050e085440c92a4972f2fa45cb8b8101722f2a99bccb7088e368299ac79f26992d465a88b4901722d2a999cb9502162dfa998ccbb27823692579caf301e24eba3f0c8410fc14cae3dd82eaa64f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26600480988233002408c42bb80120aea1a1c00906852cd600495ea8c9700243254b1b80123d2a1fac00907e92bae0049240956f00247a0409d80120272558c009254d29e600492d494df00248964a6b80125f1a529c009156d28e600495f486ff00241bf49f580125c1a4d6c0092d3d25e60048a7891a3002455848cd80125802089c009022522e600492e8916f002496b478f80121e3a403c009100d225e1449492910327d45ea468387561a0a14fc29f16ad200e6b28d268d53394471986a91ab9127e24f84e8900326b42ca458580121efc3bd878d0b091ff63bd87830f951fde74284e31ccd1e1e5f18bd1177a4f245f34785899208b23bec009092e126c1bf84688b0b36f42c2477580124bb4bad4543aca60b7a23cc0090f3e4b5c5758479005e009c2a143f78012217c1fb476385120a0c59a47619cae1f4a37ecde71a5e04fc6b641a3ad32068a37dcbeb0df344d45f346f797a21ac45eb464791a239da0ffc89705f6104414881ff093509261248e888c4f478cbfa45c19a7e33c41d58e328aaf0f049c444d59d16615c72a40118a1e004223cd2fb1c3d11b63569042882b3b0473443f390264d0a0bac30702e9035e35380d68403233410043bf891611e218ec79f06390d1e3fc8a5283fb0ac40fe42b7856e0d1a0a0c16b02810676430819c8677148426a4315902249aa152c01f1e4909460238cf880ab015458d417588923dea0b4c7630ec1051628f8a6a825b10ac19d40d7862a398a058c6af2091016e131812c802b20446f240118a9603bcbb689790b2d002600886eb001201c49874009801200463ba877d2b1e3edc3e540098d3a0efc00481b9035a563c00a8ea908d63eb43be8fb30dd2603c20a851f1e6622e40088175054a170406b8eff1dd100467d9851f11721df4c078f33082a1ba42358fad0922016c06b81691e763ba40088efe80b74824794401180b600442588ee91ad611b43fe88db04b24ef474b8eed14b63d0a00ad58f001206b40dc83bf0d3a1a8c7d68011002a02c40ba825105363eac77d81451e2e3a4c78080ef0a9646920a2c3bf001206e40d6958f002a02c402d814484a3200c799835b28cd05160ba8fad0dd20a94aa18f3b04a23c2477d8ed71dd102c6b6e817d2702485c0988b3d1c9d00567d68fb30dd2147c45c801502ea0a9406b95431e7609447848ee9116e3ba40a286f70dfa07c42e088db16424ef414d80b0828b3a6412e8e96802b3ecc03f96dd242e614a004c3bf0d4605147b081bd002a563c2ab8ea908d63b447d687f70efa1ba4a2f980f082a3eec7578f331ad6002424888811472456c1f945578d461a8434e83bf028a3d84ac780110962200c2ab835d14de5bdca2e8ebf1f123ed476385c719c5155e34683bf028a3d840de80152b1e3aa413d8ed11f5a3eccb6585570dd2020cb07851f06460a6c1b2858b1f763fdc74e86470d865c9c31388db1196586c78d8ebd1e2a580c76a46279d4e189c747808b1d55191e76887f70df21bf437d84650dba4a642fb80310112189c46d899708da3c6c9dd864088db11b40f84627a77a3a9c0558e8e88db11b477e455790061bdc37e8b2106c25b2a0a2c3bf0efa1dd4ac794890aae124c3e5800988d63b447d68011028a147c20a88b90b823c5c74993bb1dfe00222e0c0110962016c6b587fd21b63baa2abd58f03660efc34e86a10d463b447d6877d0eea191c3e59489028a09f403f8303028a147c45c801100721fdc14d95210c4e155c1f988830f0a3eec05888b1277a229446d81e91dfd155e401835f057e1704b5885571d75191e3be87750f9609ec0a296cb00fe502a2e0c0110dee222470a8e81097639421dfc69d0d421a34351867f037606dc0d88f6110061bdc37e86e90b82563cacb83610c8e56f43c38eb3077e12540ec9372877f56f437b86fd2b2e03ecc2d80250f0e200c1b0846b0dd23b447d680110fee1df43ba86f904f612440bc83bf11023abc1f987cb0e762ce48eb880122b61b1499b8f371d6a4eec02d8d6b097638ac7378e7d2792398275acd851c92434c61c4eb380223c347c48ec71dea3acc428c5c7143d200600884b131ae3c447648ef7143e3ad23c3c80306c21e1c75f8f368f0f1df43ba87870f95191e2e0877d301d17067688f611f5a200c37b86fd2b1e565c1b085c11e5e51749c08f890c8e21447ac45c190061bdc37e959706c2004437c829b016e2004c738ebf2da63c24b5785c09e5f020c9874f0988fe120c78445c19e1a016c2e04d6b9ad63bfc0f888df12c6165c7974d6b802200e4033937912fe165c78b4787828a020c13e86f90fee200c37e96cb07aa12449d847858fee51a49b742a58f0a1e1c15280a501f2075c6b580dc9e6f004437b8cfb19d212ec6884efb9df609ac12f8f369df73dcc12e8f46803b03ec00e48b99f5622e2058c0112dc602c477d4e9d802212c47da8f851d3a3acc2bf8f80a8e706b437554678f0e200c2008a7528ba05a479d4ee9802200e44509379277a3c5c77495ed1d255176ae193d5ab7e570279dc01109623c347da8e9d2d9e3bd2794d4b107293bfe77f82591e01170679485c11e753a9e4608011096257bc753812e8c8f00447c48ec70c8e3bd245ec6a12b7922de780825d1e1105a645e816882eb05d445b8f1a9f5b004428785111f593b4676896f4a7770044258945ca773) (ReplayFast.packedGroup 6 0x534422864d0c5d2f868cc8fdf0a964672588cb1120d649a42b7926496232c44833856d20d12c462b992728997132c2b3487f863e065ca5f4809998a33f41078d1a87c3337cbdb86a319aa0f84a3b89a90d9621fca7d991519b2335c62d84051622336c65e86ef102221642ce8cc7106e504c18592c087c318fc670885719aa1a8c66b859d0f3665240f6886b29a25c3c66e880919a643e45888cd917ee209c3da852d198e1bbc3ca8c97050e226c4ec96650cd2282c1f08878978b1cf46514b11883e106466f45658d223b2a17ac6a705ea1592212c6df08492bbe7f491f2946f20dc51b42b981f60ae254ccafd14da2cbc5738b170aaa2a7a543c5c50c8129f602280eb00664f12539c525010e09fcd154a378f6608f4c48445388aa28dc2278453091e16fc6de4a6197c202e45e24a379216114c51582010dd528ae32a8653197128a664d8fa31949288636386e6921711542278a210922123c22a8453086a242c54d8a9f25862a6417d8a73331e28da485d33b1452242c5368a6901724d6c5304a2996222c5c05c935b15dd242e144823d0f66305c485931f145e28ac96197dd145129ce78c879b273a29f453980b9150d1b8e10086e298d315cc92b4c29803e3cb45a74c17892a126c21a941c975b013ca214b4f881e55ca56cc40d2fc6508c35d4aaf83720d7a0d2c1a5289d279620584471d2126363a593ef2d3a5e62368c1e303be055423042518d4666b412844b9a402323a128c01b175a166c5a7836515b220c442b8db1155e203435186d133065344cbc970f080a107c6d78cd1182e358c3778795042a0a1c18483f3162a27944a7894d097224044c693eb12365124305953b1e3a094435d46d18d621ad45cc8dad0da2369a5d6da0715b25edc6d44b4fb40e2b646d88d2510de04fc9b48d628fb7638402987da87ff48e41ff4ad9a6d22d3c9c18ad91112339a56ccad900362224bdb8ae9175a24fcb258c2a975b20c435194d11bf24f347054ad9887610fc2208ad9169f22246ba4ad9883e2d3c9af8c688037380400d8e051c062224d038daa8037006c5d6489d913a1bc43b8442d9076548a00dc01b1c021f5c6b986cb1b566454a7d8d35191a37fc1d68ad9080e33942048c29085a380a691c6f1106a4ce493849198612300223bc3c125d508467698d2304210efe1df891908e611dc8c24919877e465c243918885930bdc3cf8291083a5fac164827924b91b560c390ce89ff1ee4315443792321b5427f4211842210dc7694e398c9e194465c488191022f0270dc5250ef24c826c1c17b2d4a195c9a785250ef1350e211855699071efc2c34c6f8fa65dd424d4b8da5f24fd25a4c08b002121ee3df92788f0f138c058466585221074a5f81b132c511e621d8c8285f31ed417c429f8f625992100c68d0d3a1a8410093471c3e0a7c212866510764e5444184788ccb080470f93470d1a1a8c37486cb0cfe1e1c5eb460d9aa239dc05c8d92884b08043de869d0d464a7c5e482010dd20a7c3de929f0d3a1a8c21286ad08461ef494f93470d1a1a84351887b2ade125c1e683010b1219945eb447988f20c4422f4479803e4e54965845f1076007c53f87bd08f21832590c01f2fed1f966e28e3f1c72350c70d87e51b0528563cf88b68c1b0c4420c860d0b7600bc35487d3229a2c84a5e81ad1e3d1aa6c2e947d306a0d6a2c4c79916910a7e10093470d1a1a7435086a3053e20ec4418bc92cde53ec356883b0f7a19fc2c48665976a2f445f394df17b916266a88e091cee396c7378839337110961c18dbc853f0a7c9a3868d0d3a1a8c37486cb08490a7e3de929f1c3e4d1c346869d0d461ba45e48bd70d5a19fc6de9581030a19944d289c716fe2f445de829f17c510965e48bd716fe167442c8ba717a22db45ab8be31072205495f42018d461aa45f586a30d1a1aa473d86a11c3214ac6b0869d1caa511433f8b8d003e3a2c2cc842503265fcc40d841906220dc462a8281040232ec9f487971c6e28543dc8e890b123cd47418ae31cd52e3635186a91ac21a7472a86a11d161664212820e8d53398c34e86a30d52372c4448e508d531aa47318c6e8d53398c35186a9171a34ba27bccb109ee00c2354cea71cc61a74351867f27d216747558e8f11121aa2755c43f28513a9e7318e998d1a1a8c3234e638d3a1a8c7318bc90d461a74350842504a9398e3518e9916fe1a8c3508e991d4e3aa45da8b57106720cc3db8e629d531ab43744ea79d323a7634686a317ad3a6634686a30d3a1a8433f842527d2157c1ab859d27720f94413965a9d2f0bec33e4e938f325ca4a0d8755197131be35186f8884b104c43193e90326113473a937507fe125c24a86c50fe61fecb84842503b910de637843719011236cad81e0863b0c742464e8f9a5e59f46df4c83888e320a73ac193264e104c22692bb235a63ba55dc419157516d63e195012d0213e47ae85b5196139a641695789cc7112432f4e57902a10fc18381698b3a05a432f4e4f8f261e5c59f4e1f8d8e1ba26f2c8891b21239e37887b311cd36f65ca8be7179202e45bf47a3906a1e8a6b5c2fb2aed0fee248849307f52d36378828916992e063598bbc801300245c0487d801221f26b2c00925a134fe0048e74884b0024212438f80120e3a693c009237133e60049334977f00245df4bd580125d6a59ec0091ec5)) (q (ReplayFast.packedGroup 6 0x218c789958308962a5455e82950eea11da36cc2b10db11f9636586e28db31ef4c8b86d9253e1b2c9ac94fb08b61f923e1c457273116d636085b509f31b0427c414782ca4f840a344f989f21f0a54fc40b24012a6e26480308043008466e4a73804229ca515c0211455109601084248dc7008437145658042159254cc02116010bd601082f4834b00840d24a95804230a227bc02109ed162601085889527008474942c980420b22545c0211c71080601082008f4b00843d2431d80420c720d1c02103452a060108b728bdf00842f745638042158a53bc0211a5929c6010939e882b008420a4a6d80426702534c02126950bde01082f694bf0084c0e4a5d804242920cec0210339295e010917294a3008463243a180420e82489c021122529360108a5c80d300840344a3d80423d6a518c0211e9d28be0108b1a944f00847a2412d804204b2512c0211ba11d36010874c9447008479f4a1d804260ba4e4c0211e790c66010831892170084540486580423cb2152c0210549205e0108f228fc3008478347df80423be2335c0211dc518d60108ece8c67008476541998042066221ec0211d7110c60108eac87b3008475243cf804219aa1b4c02126f908e60108ea081af008406b40878042392a038c0211b3901be0108cb880db0084658406b80422ec2018c0210061014e010808680a301448c0917e80a343d487e404f89c64862026c68b24bd010e3468cca80471e4c6724021949a0f6403580210086008c0268a6c8047010c0358a6d06ca01b4028804f00de008a021c06b087a01b4028804f00de010c1b2823d00a6008ebdb879b32ee242c01183cf158a0da43e28d0080a72c5c99d8ae6808701ac021804daf6e1e6ccbb890b0046516454d4043953e28bcc8a8ae680430f64035843d0ad2014c021804d009e11acd038a1d14da01c45978021153e2eb47cf83c1162e20bc11c936d235e10c457e93d309c6282c89b927d138e059493b92708863289c0298051009e211431986350d7250b45128317160a2aaa010da0714da10f4029802106ca10c411e87e1162d10f60298051009a3462218c365340e01c4597885714da15a4029805115fa2a649e9966f0e6e1eec5058b0b0e76603c59193eb14a2042c78e87df15562a2c296991f160501c6536805300a24cecbe29955162e2bf454f84e3284101ae0359a0714da01c45979955153e110c5634071888e2b1a035c431121601ac0388a5f0892111c54a8a2332622a8a038c06b08822224534406b80da01ac037807114e22b4421e843915422ab4c988a30886329b4566843d08822cbc2188a2e8d571a7432b43d9949a10d40368051009e01bc40b89c915ce5edc3cd997707b2008c5938af115622b1435586a3265a219455387eb0fe64aa41cf8af90d8a118a011d9770046295c53b8ac10d464cb4b878aa3331e28f252bd97700462224351932d161a2a4cb878aad331e295a573cb23159a222459749c9a6761ef44858b23162e272439d873d0f961e6458549c9a676242c58b934715fa138c591882924e227244c98ae70d3a2bd431b8ce716061af43734ce78d5e167c3044af5a58a28ba573cafd164601b4029804d00e22bd432b863b0cea41bc945490baf6e1e6c011890a902f01bc0388817340e2cbc5918ae7153e11445174b0595162c149004ae782162b1e5558ce7145d2ad61418d4e949b2ad402680530f7e4b345268677158e1b245174ac780a6014403780712f6e008c3ac8d9b0e712ad657397b70f36008c4858ac7292e2ad2485c06f00e24cec3ac8764902f242c99d93f48d575edc03680710d461b84ca492750cad10c6c8a8a9e804765dc01080232586534440b84310d56608268cd055243215bc90d4d0f803e0dfc11f4d07904e4802680c053009a33be926856f20c5339e226819333752ade55b923699a70c145d94bad80a601449974b05a76e2a2a467c423282d1f0e42087c3269255c446782730a4a1944043941f0b0603e495b45b5975a16d255bd05f0ade48ea4c5c30b2992334ca9947c5875a0e9c55846db8506670a159d5bd039e06f2158cd1f0db64a4c42f94fb270e4d64a4287eb0ff61fe40f6869d0562521436d94fb1a3e1f1470f970d010a0bac70d875906061e7c9f642b1a59a1e64b94941b0eae1d54129887b0dc6073c0ea921f2b2a05fc5828121156e32c415982b1269e262cbb88ea299bb007c7718806955f2abc1ad4ccb8d7a51ea5fdc6bd17f6548a120c241251916e66d284071bd5090634684050d7e4f9c0ca8241038216e4c1386e497f746f49ac4b6b94c6201a558cab116d5161642e86ab238229acb508584956334645588ccb10b64e4c31f86a3292e341ca68970f19ba343c5fd86ef0f2a0a1c67386c50d921b2c6808cef1a3614b421d87b525424f4a673cd190d461b9a672c59d0a565382558d393265a34623f3c7e70f7e2ac4a0d4cdf8caa367a66dc80f081a542266cc67f3291334e39d8f7699a310d4a7c4b01903a00c42648b768003011c074800086931c4c1a48d2714f22c02663c6eb0dce22e4bba4c17821e056cae28c16998b1de49a74cbd809252e2394d6332b5d15f6394857d2c153296bdc86b6992f4c54b254c8f86de32360b295b498b7147c76187311a51305e30989f497ef03949a9994c8fdb47d40879801071a0e043f68613100d18be13f8b38829b) (q (ReplayFast.packedGroup 6 0x25340c38189038a085c30285fd1156008c2e5898512da55f407796e3165a22b210bc1c503ee015c0548127015a267cc208189030e0c2440986ef10b216744a689c10d0214ac381820d0e0200dc14d82170046172c28b898512da55f407796e3165a22c44a58893115615b438e84ea842f07dc02b830910261bbc42c859d129a07144248e8a838b2ba40544127824e0a2464981c5024e1dbc3af81f7061202a414d805710261bfc10b81248027004cb7542178dde21642ce84bb0d022b549c28ae1276a253440889bd0bfa21244b789870aa605bc07782310c89049e093859d03f31bfc092412783ee0c2440986ef10b20714093894c838b02a437f89b5015a4e140924127815202b402b86ff0dde2164295879313a6049425d8681270a2b849da8015137a14642fe896f0aa603bc2b88800824b085c72a40ad95d23862054c05703ee204c37f86ef10b2071425b859d01522b7c56e8c2f1af21e5410a830908160a1c18a81f92892182c1578269024a0a14056812711620cfc54288f71242246c0c393eb252a2534385964b096a224c4548375059e09120fcc40b061208542ce88131202247c58a83391096385a092c28708160c2410a87950b3a204c4528895116223cc194812507ba0abc48088ff1356247c58a929506720fb4b25884b03120db449d889f048a1c2c0fc84b5111d091638f824487bb0a140564329850e102c18482150f2a204c5428f6d031202b218ac7431c2d0a16205808d0a5e2be2054c6ff038a12dc2ce805703ee204c25d8681050a085462f8ae1276a00544de803301521ab431b898702de535c4be8da5165a0c241f989bb0bfa4032142cc5500ae314c39d873d189e1eec56141c5850a0714d038c55050a07142099a0703ee395414ec2150d02317c56a89bd030a25bc4c38314850b4da470c41c5838a087e9b48e54838b07149b48dea838b015c0fb81c518aa107c1fe86ef30822b547ca89a313060c341948b071092314a0e2c1f7042a317c56a8ae1137a26fc0c280a7130e241418697e3024632ec20f86a30389015e02b8e5500ae1bfc10bd36915d212da02bc05703ee38643cd8ae9340e4cb46178d790be236d202bc1f71ee226f44c3830d024a087c4da899f3082023425d86810b3a204c0b78a3f194614ac1ee85150c6e1ab407780330f261bbc42c8057053a535c59682172752235c142429d9ee226f44c3821f136a267cc2086810b3a204c0b78ca30a560f7428a80ef00665b8c45888a514aa0a2e5748b2c80af07dc7b889bd130e0c34092821f136a267cc20808d09761a042ce8a3f194614ac40983dd0a2a03bc01987930dde216402b821711ae0a74b7188b1116a25fc2ca85710ada062c4e984a10516224a14ec8590dde167429584bb0f26087c51f81f710261a041ee8f71136a26f46518515130e267cc20808d061a049402b821711ae084c12b86ad01de1bfc14d8233050a0a744e987ad09b21a048fe86a30a2a3a2c31d880089b31364b2b8ac31c6d0a76c20828703150a164cf98410a56216414e421781de00cc4b188b30b2a02ac2b8856d13a61284142801283ef1bfc377885919d633f429586810f2630ec2ce821703ee087c7b88ca307ba03bc4da89bd0a2a267c4c39841061a05bc0468103317e22fc46188d512c622cc0558595053b15c40c5828713a507de6758cfd0d0212ec37f8c3b0b3a07dc4c285cb0c6e3aa410b41f78e7633f43c98681097614ac9f5896d270a154cabe826501de1d24047829d11da07da3a4c7930dde26243d68ac31a3905be2ce868109760c340b785ca842f1e4c67e8681097614ac5468a91138228fca6393b5134a268c132851912da260c2a9957d061a03bc0b788a100ce23ac4e881f7275249b44f4874883ef07dc14e821695fb0a1c18484bb18be3f544dd89b508de64fa57cc59d050e0c2454283ed1282250c9f5889b254a17243334af59b8226a46dc4af1901a203c4058cf695cf1b7c1004ad195824e0c63f4acd8ca6014a562c73b2eb91a3e09c869d003e1af4b1e86530d1d2b065608c752f6e31fa560cac5190231f45668c710f7a31fc5608c770c762b4463c8c59076620ac57494770d462fb463d99490f2a08543f58a1b16121cec9b88c7295a32b1464089a918fd2b36d038c7e95832b145604ac78f364c249f6827d29a2664c27c96c2958b31fc3518ac518fa22246384a47948e0c0a562d9ad18fd2b069a38c80955b1b143714aab974a10ec5c94aa78b361bc441a8fd095471facbd348cd86322332550c28f30a110f60148025016e10f2408c811291a172a51cd8750385044e0898a39037908c6118899693c309b47e144f3a5b22a5c1654483908a2efa23fc47f248a12248d5447f88fe120c8cf43a7874e2a846d443a795461ef464584f31bee0e9c6b8843913c2309c5538d3313160eb46fc4aa78f7a2a9a4f0c3a71ae22a8c3de8c8b09e637dc173840913c234cc553d91717550e9e55184f31bee322c4f78d33074e309c17382830fc6338cb458dfa874f2a8c4f78d330f3e0e9c671950708b62eaa1d3caa3268e37d464584f31bee0c1c1d39405271e1cec9f68dec9547370c6fe44f389e637f45508dc31b512a86d038dfa952b5a74c3247a580821eec3d240418f76010236cce431c821b643ba8e45111210a46e247759c86660c3518e428db31b645e04477803e) (ReplayFast.packedGroup 6 0x1bbc2418245100d0aee4f182af88e23c2a08dc17307263dd41c48f57072e0e441b28e8d0dea1bbc08d8807177e09165318a751e4e3b14197821b11d624c423989e282370e5c1c88e8d0fe2046c122820d050b3dfc28f8a66848b3e0c0798f0a84633a6cb748eb0841b017c7c3850b009605cc1c48f5700c23a3437a86ef00ce3de459e823f1e4e29d401b8ec511420cbc866406780be3e1c285804b06ca018437986f10dde00e4b808067126a259c4ad84e9098218ec2e383bb1d8a0c8c53a417384e60e247ab839707223a3402e8065055e098c133811b1e4e3d340fd8b3d28de3de41188145041a3dfc3ae822d02ee1d540b942318fe23a3437986f10bee18844d68f8d1efe13a47c1895d0ada25dc2ca420d8576242c25641738de61bbc90f80531f063ac407d856f1d36152c2c8405f82f6017c0b9820d1e720e247ab82af04d6184cbb98f8e841b05cc02f8e8d04ba096412f820d1eae3c9c7c788450c2618741c085250685083612e825f1eae5dd47c741739e160d9437a86f102e63ce412188f30419071603081c482e705cc78542138c3a3dfc025806104261434bc5417387263dd40b9838927123d5c02f8ec506ca11c410f82311ef21484142942b11b223744ae893313c63c9c1098244850b05ec32b423182f60e247ab83931eea11c402f81731d8a00d411882850533012cb528f7e850b087c030977326f2144c7c7423182e63b1401a80610c3a3dfc025850726f2087e0798f8280bf05cc76283651d1a1bd437885bd1e16017c2f185d5166a0e3c7ab93891eea0abc23888c5065e3c9c10f824304623ce4122d7931f1d087e47999cc80bf3c2c2de81731d8a0d9437a86f10dde3de4122821f0712017c79c8285048623d446089532fa2273c07f962f1efd087e7bc8299048a3c2c2de81731d8a0d9437a86f10dde3d5c157821f0fd61fcc40e830d1e720e6c12188f51182254cba089cf1de63dfc30e8f5e861b0d941c983631eea3c9c2389106843f3de414c82af0b7a0d9474686f50de2087c37986ef11ea254c9188f82855f3a3412e826b04c63ce47c78f2707220e5c5b542999e1616f403086f30dde0a6403284c112a6236c0e242998c26046c9b28f0b0b7a05cc762803500c21bcc377828b0982254c4ad88c72e825f447798007039222840728eb08517143c7c1405f848a3c2c2de81731d8a0d9437a86f30de21bbc1c283891eea3ce4142824311ea23dc460895311765d04be884c11de6002c02f81c92e6e3ac2142c0610de61bbc032825f09823e3c4a9835311b63e0c235953c848b16f40b98ec506ca018437a86f30de21bbc191938907123ce409788bf118623cc4ab824300ca1302118c3651d1a1bd437885e30baa2cd47ab826b043f090c79c8391072e201a10bd5e91de5084e37986f10bee18747bf850d09d105ce0b982131e1505ce0b98f5702f63a3412b826704ba09ac1318f4d1e723e3c7938391072e085c1a485251a4e3e0c7bc80531f4a184c07d8eb1028a3a6c9728f7e842705cc7ab836500c23a3437a86f30de21bbc1098a750b7a179c2eb85e5071e3de47ba8471042e3ce412188f511e6254c46c84c100be079a10bc391072e192a109c1731eae0d9403086f50de20c8c10688f304863ce41c98f7508e20ee449988dd03d5083603081f991b2071658c8f8282e705ec0308e8d0fda0e041c4838d02aa192c79c876907860d4409c80492e1a3de47a88f272eea00e412c8f830cde3c2a030ce8d0dea1bc40308f0b02d605cc0b881651d8a3e1c7ab8edb03f20d941c08389071a192c79c95db038907e678581651db605ac762810f02e23d5c0b98f8700c6058474686f30de21bbc1ca8c172d4e17dc2de85e51efe5cbc7bc41f78aea1ca20e2c6f50dde0c8c1a8821b1e4d068e2078476831310d49e9416fa5ea2c62093d5a5043504960d081a280471bfc011879d0d420494298986d26fe1984b5086c92dd263d2092c12500461a843ce86ff0cb2049ca4b86eb155222640b787d300ae4adc39d827f0aba126c24c84b1080a104c21a8c550f2a347465d87051b4905be35086eb11325b6c373806f151605ec36e8acb035e312a093c1250046049c0b786a10f3a157405f92b726a21de20c3c121006105be0118127014e04943ce84b102de4abc9968405030e338461288191add061e37f802303f2049409380bf09624bf40b786a1255e1bacc19802f080a1e7499680a70a6e16743778859030e33cc5ff8ccf0a5a1e541438c630f720b9cbb34187a55e1014377818718a6305414c8bf5150610e49e78829189d061e95289bf120a5f8ca2d828715a105be68e8deb18aa4a944df89052fc632ea093c0230d421bfc554412580461bfca9440ad8f7e1e74a1a947081532dbc10a8b44811f16e468e4057a1b208da011c0570046087c6c340578152023c0fb881300ae1a042ce84bb024a172c31b852b0522107405689c10d5a61040c294bf062e1b8a056c0ad1349049620e82910d0214ac4c280ad8f3e610a047c0a915d2008c6d24057815a02a2011c0a9015a008c4c0896900ae049c38181f704261c0401b830901520a6c40986ff0a5604942ce86812afa0c340b785cb0aa603bc1998519051622849de96e30156023c4a2402383f207dc02b80a9024e02b4295899f0e060834380803706120a6c40986ef10b2167434089c13082)))) (q (q (ReplayFast.packedGroup 6 0x12c284908a80ef3e0c0038f4d00b61bccb9f8117224a4a040e48f8d2d4e3dd42fb8eb11efe0b4cbb4963100ed001601a8f0b0a4205ec0038f4d1f0603d40308103012a0014048808d1d623a6c0ea80f71eea095c23a93792d261424057409582063c2c01a80071e9a3e0c07a80610dea1bcc58c969311b216f414c888e812703c4025850b11f1004e31b8061150e03aa003c0951eae004c04985f71e163e0c7c3851501e6016c0038f290dc5001e7c38f0b00b60184762800701d708047c54007806a171454392cf132e266c4cc800711822374453812f076207c2049cf0b1f0603cc02d80610dea1bcc1ca8ec5006a024c7588045023203fc08b8ef3012203aa08cc0931d62011402d83951d8a00d47858f8300263e1c28a80f3012a3d5c03093c300c23a3476e88a51f1e098c12e8f27167a3ce2049c1531d36016c1ca8ec51e163e0c0098f870a2a03cc04a8f5701262b3c7ba81590232057a0acc471006a016c01592fb1e72012412e91a882a7016c1ca8f83014e054c758815926ae06f20acc3951f21054e785805b072a3b1492b85690ade538c7bf41458dea1bcc0ad80ff01d7223c16640139e1602547ab8f8300b6018437a86f302f614840758f8f04fa487c1b48eb101f6011474d8033011605140ad839501fe3b1400985bd0cad051637985f70c3218747c68f7f246a58c4bb440eb82f603cc02d80610dea1bcc135851701d63c9c13a80531f4a03ec7588e9b008a00ccb11808b0426223c07f815a81d709ac02d803704264a041ca8ef31d8a21b408d409582f209ec04a891300f2146c7c785211efe3c2c7c3827b00f214147c1805b0dea1bcc37886ef01e603ac76283950bee017c274832306a2257c79388eb04ca086a075cf8301e61bcc37880eb1d360514758856f25bd0516b74805b0233075c37140eb82463e0c05380eb1d623e440bc805b286606f2075c56f24ad02567c1806101f203ec7858eb11d3603ac7c38515012a29f2075c17900b63a340758ec50bca305a075c0330116011403086f50de61bc41548f8d2e7e3bcc0818feb002602be7bf85bd2d49025603280fb1d3603e4758808b1e16038413d81791f06016c04a8ec518d23e341ea8e8d0646007c08c81cd260a3bca04ac05b1d1a1bcc37883950bee017c00f8345135a3dfc27496312e69017e53a85bd12a9016e030805b1e7202bc0bc83851eea02547bc805f04ae097c12d8f8f1e9a0da407c80fb1e163ac474d82d90999017e02f8f8701d614547c140eb86ca1bd4378805b1e72090c37780af01d623f44e888fb1d8a00d404a8f7902f2012402f8f8700c2228c07089131f1e21343a340eb812a3de4057838d0702016c79c83651d1a1bd437886ef021e29e453a961906463c9c12c95dc812b02bc1c28f7502f2016c79c805f1f0e0d9437a86f30de21bbc28880eb1d8a043c04a825904be096c7938f8f1e9a58642de84c112b2254447d895d048e0b64758921f0a3e3dfc27485fb0bee3e340eb815881d7017c7c38511015e0e147ba805b1e720d9403086f50de2171c064895912b623ec4638243048e096c16c8f4d1d6203e48998216815f016c79c805f1f0e0d9437a86f11eae097412188f512a603ac76280af1ef204ae28880c8815f3d5c02d8f3904ba0d9437a86f1048623d447580eb1d8a046c793938900be3e1c47e89d101de3e3c46093bd00c2148c7d087131f9e0a6c01784d72e7a16f42a280c102563a6c00580ae82371bd4377832f043503ae02f8f871eae0d9437a86f100b63ce412e824311fa27440778f8f11e623647468177012a3de40758a750bb617a41c78f751e16018423893df03e23d34070827d06d103ae291823f069209e43899786812b0d9437a86f100b63ce412188f512a623cc024805f1f0e018437986ef0072144444a84c10b863e2c0db8f0b00cf03ac74d405b80be3e1c74686f30de21bbc1c48391072e3d5c03385bd00b605dc53c8f790a2213044ac895112a626c44ae88db01de3e3c04a8a63100e16a45ea81451efe13a42fd8f8d03ae3c2c75880e502ad025602f8f8707123d5c03385bd0dde1bcc1c883971d1a016c53c8f790a2213044ac89b101de3e3c4a988db02ee0e4c7ba80611e4e098c7858471012a03840f3409584e62ce47bf8f83009625ca02dc06707263dd41c48f57072e0e4402f8f8706ca3b149c4805b1262273404a8f7901de3e3cbc982bb1e4d03be37886ef10a609ac28c8746812b017c03384b127f9016e76285bd1eae3e1c74686f30dde2304475895300b63c9c0fd8363103a201c0358095175e3de204acec51f0e17647c58edf1de602540e3406787263dd41c48f5700be3e1c1b280610de21bbc0338f8f10a609ac28c874713a224e415783bc81931bcc37785c70981019e1c98f7507123d5c1cb839106ca3a3437a86ef02e603bc7a6846f00ce201c5df8a6314ea3c9c76289e3065e43344984067872e0e4474687f101920a140778f4d02e60e4c7ba83891eae017c7c3836500c2012c2858f8301ea019c7bc84a72bee08fc7938a75006e3b1419796a8819303bc7a6817307263dd41c48f5700be3e1c1b280610de61bc42fb86231efe012c28584e912ca257449b8a05064629d476280c91e1503be08d815302aa3e0c12286231efe083407480ef0461091608d817307263dd41c48f57072e0e441b28e8d0dea) (q (ReplayFast.packedGroup 6 0x1476d8f83000e3e1c2908f0b01e6004c01a80331d8a3a6c0bf85e503523bcc3b685f70cad00e6420865680273e0c78580f3000e3e1c0158f79000a3b6c03086f300263e3401c8ec502025a4c0f485bd11b2236c46f895d119223ac4b190092d8e3dfc2fb805a8073004c01c81ad0dcd004e0098e9b1f063c2c079802b1ef2001c7c38521000a3b6c03086df1f16153c58c92ab038e17dc0bf85e50cad004e7c18f0b007200ac7bc8013000e3e1c0d48ec5000a3b6c08080f300c22c64b4988d911b6237c2de88c911d6258cb6385f700ce3dfc02dc4a329c65dc42b4854527ca63640328f8f2bee5dd402d401380723ac402f8ec5000a3b6c0808f0b1d623e0c079802b1ef2018458c969311b2237c2de895d1192258cb6385f700263dfca7197710ad215142c740138a12004a02fcf0b1f0601840d481ad1d363e2c0b7979680733e0c0028edb1de6042402f8eb1012200e202fcf0b000a3b6c7798f8301e600ac7bc8077011a3a6c02f867f0eda17dc0338f7f2e0a1b9a033cf831e16018458c88d912ba1bcc378850900ce139a02fc0051db63e0c0158f79000e3e1c7c585dd0ab206dcbb88ec51efe017c30386df1f1901de0028edb0212011c37a86f31122236c0e28f0a80cf15a4b6d405f8de61bc410c4007800e3c2a01cc0e900563de40028edb008e018437a86f3112200e446585690ade050c7bf85f729c500e637a86f31571001e7c18515000a3b6c07980071d8a017c7c685ff0071017e0158f79000a3b6c02f8e9b007218047bf80670b7a1714bb885591f15019e002972d1db500e60028edb02022654b9189eb0b7a3e2c01c88d280bf001476d8101006a011c03086f50de607a446c88c9111e27ac045805f1d6100e60158f79000a3b6c4b380391efe1a84bb8405f80563de40028edb0bee1804b828f7e800f3e0c0798637000a3b6c0038f8d0dc617fc1b28146800f03cc28a802b1ef2001476d805f0b7a25542fb86011efe5c14a718eb10ad2001c9e588d902ad001ead7975f000d017e079851500563de40028edb00c207a446c895d00723dfcbb8854527ca15a4a7185f70eda4aac003c0071de500e637986f10c0213a2015c0391f0e1bbc379802b0a2213042e18f8b02563b140028edb035a3bcc785820106ca06dc033971880b73d5c08d8f2680733e0c02d8ec500723d5c78580f30de61bbc015850f097e152c74d92310b923e2c0028edb03623bcc9829719075249fa01ccf0b0de61bbc015850f097e152c74d805b1d8a48c42e48f8b007203cc0c080051db6011c03081b11de6017c4608887064607a446c88dd11922294646825706ca0f5202fc04711b6232c450942b191a095c23595a880b73e0c37786f300560a2c25f854b0a923a6c0db8f8a809344a40178ec280271bcc378801280573c2c4a988db0389004e2b784e6800f06a474d4005800e016c0248ef3039607347ba8f8d000a3b141ca805f0bee004c7bf4005800e012477981c91d6200147bc802b1f0e144478580610192254c46d994c809300147bc802b1f0e144478580491d8a171c06496052e8101260028f7900563e1c288800700b61bcc37886ef072a17dc0248eb103aa3dd402f8f7f093e257c4a984c10b8603aa02fcf0b043e016c1ca86230c5217dc0028f7900563e1c2888f0b00c23a3437a86ef00be0c8c00f8d27135a3c9c1a28f5708e2098c05d81ee8093016c1ca85f700923e340028f7900563e1c2888f0b0072018474686f50de61bbc02280e500be0c8c00f81f71efe18a431189ad1a4e0d147938f5704c6049a024c0051ef200ac7c380071e16016c0eb8eb110a23ca4762402b800e3c2c0028f790072016c030817b00ee4734779802b1f1a075c758804501ca02440a2402b82f6016c03b91cd1de63c2c0ad802b005a001c0028f79007201840498f7f257a14742b48bf71d6207540698f75034210dc7c180530422143c0798257278a01249148f388127018437986f10a0e3e0c58c856d2de6236203bc0071e1600147bc86f10bee186430e8f8d1efe141c24f894b117626bc0098ef300ee3ac40ea8f75012621d435b40939efe15b47c1407781ca28d2009c0051ef2141c378849f129626bc0038f0b00c207240e58eb11eea15d465240079e1600147bc805b00c21bc40038f872a4a18742fb8f7f0a0e127c4ae81f8800f016c8fa8ec5000a3de403085110b8e03244a9895b132e231c32097410bee4d5c7794005800e3d340308f0b000a237c0f94005800a3e0c02d86f312c2004ca92815d0bee18747c697691efd004e4b0805b000a47d47628f0b006a3e0c0038f4d00c21bcc3788f870a2a004c7bf809309d23d5c2fb968280273e0c7c3851512c6004c02d800523ea001c7a680770bee538c2b489fe80ef3e1c7628ef302065c5c9678f8b0b7a5dc42ac81bc8027016c00291f51d8a00d40038f4d1f0603d403094c127b24d5c7858f571f0e17dc1338515002626744cd88f113622454453811b01de3dfc0248f271f1e3ce40fd9780800b001c7a68f8301ea018400281c9039607347858eb11eea3e3416984751396033a002c0071e9a3e0c07a80611de600147c681d703b23c2c7588f7508ea272c5644005800a1ab402d86e2800b001c7a68f8301ea016c746817b1e1601dc77980051d8a043c1ca85e514ea5a9cae28613182e349c7bf8f571e4e) (ReplayFast.packedGroup 6 0x117c4424015a8ee090c5cc8b9d17462ba459b86a3048e2ea44d48ba127061a042ce8b5d042a4ed400a86ad0c6e1b82123c24317322e745d184bb15d22cdc1238b9f0b3620c49c18b5d18be0fcc4da8b83133e650c7e48ba0848f090c5cc8b9d17461bbc5748b3727062d7462f89ab10ae1a8c5748b370f2e1e6c563932d17362e0c3da8529050e2392121c243174d091629b8a3884872e7434f8ba52c3e2e8ccc194811552101400f80a70b0a2d745cd82451752090c5d08247083e2e0a123c6b30a5a16744138b151202268c5048ae90cd2526459b83e328b50916a40801f0d3e660c3de9345046e682c21a82bd0e76107c90242438df21e9c3448535330663e40d7925e8463293c02b41f9a74a56543cf83f483ef191c73d4073a17a42bc16890268057064c0e1400386b20d8418788e2800300040d6800315161b7c9ae4001b35a000c0bf806f0a4a148418082fb0ef2045c51586e70d7e1b2c0158001035206acc4281d3032616048e5805f02b201ca02fc05f0d02059a015c1d914ea658479440019456000c17f817f0dce1b2c35f8a8b060201bc29085250ef2045c7a88677335a141417d81dd091e124422684510386030c013802525f604ec39b801f32d651f40fc8001005607dc0b3c2550b3100ae84b8373046247248c18721237d000619b802b06e608c48d09147230646fc823856f2206059c1b780008463448483a4117b0721d32001c17f00de149417f83011ea20bec5458677000619fc36f821f0d1a1a843518bb516ae2d0c5f58bd703de2f445de879705061ed407540039516600417f817f06023d4403785250cee1de43fe8a2b0a4218dc17d82e30dce2264d03823103560444c42801f32d6091424a92ef00060e94b0c8345023e50e408b86bd27e620949ca8b5105ba2dfc0af82431101045e97786ad0dba066408b8207104a08d45b88b51172e1d8c9714245803e65ac17d83010ce61b9c33b84530dba2184c79867108d240445f38be317ba1cf41228bbd09c62f42122d01320e64a3c5a49284846305fc0378899060214943fe8a2b0a420bec11881b50186009c012813b003e52f4cb5947d282e36f2121c24329921e1c5c3424394c22e42118c17f00de0bfc54583011ea2149433b87791456090c11884930385090e24781c284631b9c0bf84950846104c08a86dd32aa36f210fc45326b1086e37b8bea84331e7c2794217833e1b749f9887d28aa0fda023c0472065084e3cf82ca841b1bbc4098307223507e600d8df11c3234dc64885551c2107de2de86810056396c73d8cab1c4e15546a841f385ee12f20d1ca530346211a0e2c6cb16ae1b0c3658bd1174e071441f93f3086a1ef435689ef176a07bc0fb980d16860b9c0f941f78d9607bc35686c313de2e541448bd1174e07143dc883f27e610d43de8bb501e20b8c0f9879f0f961cec0fb8be32cde01045ee82f717ce537c3758655179107de2cf852b10b249c43d189c3267a0f4c2a6866283e72e5414487b90a562164c348b430f2e1a1447f82ad328e24244b8931d046a03ac2a7857709ba138c39c8be283df1bbc3788a4a838b1b2c3638bbc81e31ab433f869d15ce1a84351868d01e264549a386c7038a2f5c5da87bd2aea07bc6c58d851b2e537c6d041ef97ba1bbc3c98b57177a0a243dc80eb17a107163de9763086a55d43cc966f0f961f4439d8bc9038a2f9ca26880d03de396c7138d931ce634241848d2283df16745f186f1105207bc6df8c9d1afe33c488f93ce83df16744069465134a268c4e3955f24e2340c1848d8a838b1e6441f885f11a25564c3894552c2635941b38fe5303503c607886df0d1a1a8c350869d0d5a386473d8e551bd627044d189b91d1620340e28e370d824fa426a8e6b298e20ac74197290e7621541d2848908e60ecc23f91b31a3a106423241c58d463a2c35686a30d3a39543468e7b0d42386433f89e91d0659bc74493c91cd61b145f540f19d321a8c0e286c101e2209c4188e6681e3071436086df27d21a8c5e881ef01e219fc356859f28fe226c5068821038a1b7c9f486a316ad07be0e286df27d21a8c3508bb4838b03c435186f90d461a8433f86ad0d8a22240e2801b1be2167c41883e5088232420e2ce670b3e20c4295867f0cc6226c5068821196d03c635180f10d8a1be2078c6a1038a4f74437868d0d461a7433f86ad0dba3254331889b141a26944e3897527ba21bc42b8dd31b7e4f4c21a8c8727ae03c46b68de3273259bc9fc8c22838b1b7c35193e9174d06866518bb4833b1ce4bed873482ef26ac48f8f1d109e1aea0b9d6570fa505be2db84ae82bf1af4277415da6522fa492a4159a7724cc20abc8610fcd03d607a820482a71a9c8f240ff905603fa072c48501c9024e40e80928067186c019414d885610f20a2c5332c91050e3de9178828316a40a6412b95e22c3a02ec05d0281049e00f8ef08237178c19d4119889a4d5208bc01f033903fe40689fa81e31abc39340ef8b3a4eca075c859262d01160228b4a81cb05c457940cf8aae1a52064ce83004639ea05dc79d0ab902be6748d772402324204ac02317bd024e2678a7132d501de1248e8480cf427461040619c92361467d8afb1871017e306877480b7030417a40398a4a3e72019c51d00724eb2015ce730d023932009c2790e265f24afb4007805e1e12002c02b1ef2))) (q (ReplayFast.packedGroup 6 0x25749de835322b2455487591512f3e454a1a9c76d0d0d07d63e981732ee2620438686ff093a44ac0fa81eb11b2257419a91590eda446219ad1630eda4554bb4915284bb0d6c070869d0d421a8c34681a10dd2024c2fb87d325f211ac19d944509324c8c24d81b3037206ec21380fd03aa058c12e833502e6620484c87130e1a00bc5528352866b0cd4008d18f1fba450c8c5808d00210cd619a81ea86a7058c7b5856106a607acbb8988111b212744ae88c92ed24ad488a435b8d3a1a8435181a10dd2024cbe685f7256e1f4c97c803900a629c413f827925e205cc24c9323093606cc0dc81bb06a65a940ea934f00ea1704272435382c615847b58b19066b236446492b51f9a49bc9564093834211ac351833b0d1a5114350869d0cfe4be4637970d010a1f4c95b8657036606e40dd842708465dd40b0817b1f724fc412e8353066a024c7eb907f1dde4524083914e866b005c7b5908921ee316c32186072319024e23597751f72097431b81eb11b2236c46493bd1182024c7a492271fde42c488691d52bd2296cc5f89eb0e9e180c19a8f9b0b95024e23581eb11be258c7dc9775012615a43df934f2096316c2b085950b1e143c93789252419024e7dc846b189200a401380892eb262041268093124a28b49074353acb208ac3cc80272836312212ecf552326456485f8ff924564464083892523c251b490941a18d461a8419d869d03423a745f58bd1176a2f9c5e4993b17ba1e64a0d825c83431a34351833b0d3a09743df941b0fa64adcc0687770f324d3ca8084ed2e8e2f5c35186fb0d46208c3e9873b0d4219fc37493230932126c31b8d3f07e201842ce81a117b90d467288dcb1112395212ec6a30d1a0cec350869d0dd20d2491d835117ae2fac5da8b57177a2f9c5e487b500ea209c139825d0cbd0d46b7480df1ff200a40449881002248ca1a4cbd717022faa1a1c54b1ff215b47f9407580ea2ada139c7d30a3e1cc41399129244200bc3954075a0b601d219dc69d06760d06078995515cd0cee9a394fb26d60cec41f8200867702145c64339ac161f4a19bc8350f0d0cce13f8b8c86530a1c29688572c96651c9c88a070fb10c5622887a92272125a08cc44d0826064c770849504f60462188d9150fc90c3640e803100d613242f5969515990bd635c9a0485bb200c6db42d994de077a169c12319b50b3e184880f13cd0b360c8987c85971eac0608aa114bd0af655987e0857710ac2118302855f007c1a08806855b05acbbd96ee855304c40de429b8dde0a0c472862b13560b8c3b0428bacb251e43e6426d850e0c24377885704bf05dc4724111822227d211cc6ef097614ac3c982870b3a216c62f821507e626d49da887713a508b62a3945a845307ec1368a97339208b210ec2291a8e08749a38d5884532dec11486cb1ab208766ab9a07043a34aa114c2291a5608e46a68b7b043a3564158888329f61b8c69d87eb104a354c31b878719b2355a11ccb7b0d1a4f9c3f899491aad08a6d038d56843b22246aa41a38d82033e2da84f90dc5024e88b8fcd0022444a043c09300a5001e0198007229a021c5a7826a810f0a14003c0070272021a003c033229a4bbcb45800708b22d3c22b86fa800f021cc71831106ba00cc3e98cb511c6001c8a692ef089a243c043864925f20d8410483a50c6e1cecb45857d0fa24ccc3c88b7d17ba286c5f34007819e00cc8a692ef089a243c043864906221f4c65a92f906ba0604c71869d000e1fe42d586dd0f7e1ce49104007862232d41b0801f034617cc3d283df000e57f2043c03325f20c448a6840125de1f4c95b801f10c6021c1ae81812eea22e469f8cc7269e32d40298217a2ee536a043c17f035a195c45c86e6806708a410e831104b2007c431829b006606b42f097f108020a2ccec970d268e08e445c88650c3e077cc1540338552066c188829b10c6007c37388b9043a0aa40888229010e00bc01985d7079e16ea019c21d05360c44431801f0dce22e411482a9010e00bc12c82ad1a624bbc0fc817f100e0fdc10b81390066289cc7a86dc842f05fc3bc81392ee5021e1888259055a34c49778863003e22e40888031042e14fc043806d07ee1b7210bc31104b20ab469892ef03f2218c00f88b90ed205fc6b2996b055e014c7a881172872194cc7a816f0ff21b74c8e82170f3e097a157c25905fa5c34354822d0bae343a156c31110c6007c45c99d902725c32154c2290622096420099d901f6070a14dc22904d50a2e18882592b2908a610e81350452125410e956306220d6c18081fd08025ccc000828584021baa114c301043a0c4453683fb09221ff4a96852528e50876188835d06c208741fd83cd03fb2a040fe421d86220d7412c801f050a1ef44f7828b07ae583cc2e82290f3e08743e592cb0eb10a661418a3685170c441ae82592fe261741eb428586220d8414282b903790a16188836106ba096400f82852a0e4bbcc2e83030ffa07f403f966f0e260f5c54b886504d6608c2189410850b0c441ae83f904b25a2c135818107ae4c4c37d427586fe238a135c6eb01e21ba2132c3cd0796014a12fc22d16410876188801f142a021c10e8a172fe909769d39057059e417a076c0ed05e1096e12b8bb284b309ec569425787860f14029425585ee603200ac0152f6e2e9a124c83f2a45005600a8ba6848f) (q (ReplayFast.packedGroup 6 0x186430b808100fa11ac0e741738d461b9c375841f15d25edc04a938328ee52040b98e65036a068405f81c9010a18643758085010211ac55587f30fd6072c0e7c46508d60efc5ac83d083972ac42359479261a09bc5d984631c8e2e4c5a089fd17b50726bdb86a30dd6399405f846b15d20c0c35186eb28ee051a0d0c6a30dce1bac2358ae92f6e51dc36280850213051c042810882e7222404ac04d27065edca3b9a07012a1a8c37586e70d8a0214b868ae928ee0c0c0a3416587c200520abda071bb904763788829053d03de6158def0f2a1ed4194408988761104568404da6d20474026808917b23794a3b8089009a2ba408e938317a6055c55880f71881055e044804d023a22245ec411db40e04720a3c79b2655026604c8e06823b022400a4099956231047368afd1b21013634586e701120134bdb86b90d16660c21499430f36055c04c811d002a051c5c9411d885204720a3cbbb179e4aa45e3411d91120052084d70d060502a67f0900324b10266d0380150d1665e44448ab0809b681c3459979011251dc57499432f6e12dc084811d316e01346708d6f184a378457a8c5f10b60a1c3ca86ef136a65cc644404d8d1604740a384052cf604242a2997928ee2ba4ca197b7096e30ec42e879b009a1e04252828b17be2d1425d854501524e144de898702ca02646d18afd156105966c68afd1a0902662cd863b23f6173cb868123013206fa0a3c869338e21aa08ec68b330606140848ae90d1665e4ca194772f6e12dcd038405023a051c6708d6f184a0c2462f828732fd051e0848ae90d1665e4ca194772f6e12dc202811d028e30546678c5f137e2414bf18ac0828f51dc25b8b4515fa2dba08ed47717bd0426574868b32f2650ca3b97b7096e16f45db868b28ee1a4c3d3853524be06bc55440898c7e02240848d95340e376ca3b8e712706342c5748c45113e32b2044c08902131a8c20f8d1681134e0c0448109340e0f82084c0890c7e0424d038d688213681c044863f28ee37545748c1f1bae11e4cc74089a7060224a3b88890c7e2ba46208ab11cda03de44f8ca8811318fc6f2407589b644bc0b9406196660b9c5a3404b850e0c24b2583ed086a633a008c69d0676004435680f115ce1b7c35086a30d1a43ec3e9914d0e763c4c02586c12956506c3cc80611b26342462194151cdd012e0788ae7229a3c4c351868d21f61ab40258e7b1cee364c684882719564804202849708a22f5a025c0f115ce453478987d30e761a8c346944521f61a84356867f00961e64ce487d10f5a01d471b8e8b1caa3474ad08da51d1251942ce830932b101d603a8e1d1ca239349e48e3b0d8a2f2203ac6ad0b3a01d44e089a3113626e450680891d0a368465b882f15d9022635692e7104e21e421a915b09321b141d288550c76362c5768ca680eb38546bb8df11922209c217404b81e22b9c8a68f130fa61cec87d868d0d461a8436f86ad00961b14228936d00c304aca2280c900c201d451f8d7719d22bec61640758b3a38347308d111b2e3a044e088310c760c244d18f5313cd012e5ee8bb5147e2f2201cc039004622243598e32807338ac35980c8802300440d0868d0d461a8419d869d0072022497c817b2d4a1f4c95b94010cae07dc9a7815501ee042403a81d501260efc7dc83711b7e1acc8c9923b246e48ac1a1858d0096436c919902d23c101d63e9810925f2195c2fb92b7269e453403a8dbf09024ae40dd80fd14e205cc36884e5103632fa084c27f11c503de8a687d302f606b40d981b1039607240c9996301fa0844539945d245900e601c8089802209aa01cc01103421a8c350833b0d3a4be43e9914d00725c3404286572eea05fc04481b303620644cb18481021203dcce4833901b601d46df40f7a43a303c07b41098fa61efc08e933314ba596407bc32d07c102260ef80931f720222049d5bd301a1efcb6d4089ae1a02140ef80f703c24be432b817f02c21f4cbba9401229a4adc0de809324de4e6c084846107b6206c1f886650112036c2b487bf269e4ccc62d96591ed615840f488d911be23544b1818b0b2a02347e04089804e0224126822b03164dec7b5411da56e1efc9a784f5244103de95b80f68127077c1b2809301ef5dc4c40934f2e25024e937939b2e32024a01cc6a100220cec351940125f2068434e97cd0072077c07b8fb9028e059207bc7d3037656f407b8279023905960d0869d06761a8435180112f9a00e40f085f728021f4c97c868d039e0594782918f1fba152c8c5817331024264a7e870f0e261c343ab802d0ff609d4557912b304e3daa0e7d2b70fa64be488c8ed924de05ccbb8909929fa1c3c3898757269e1fec13a8aaf197e44320b2c1650eda07a48ac939b11b25dc4c40895d093a0cd201cc5f7280245343e992f9035a06cc0d881931f72658c0a381cf0072014c5388a7304fe09e40b9945d09023dac937910f055a42ca0e7cfb900fa03f40e7821107ae462488890b502c61204bbf41479f7217dc1b28845213249bc0a38093a31e3f742a5918a80230684374809300220554228997503c100460d0835b2422038403e869d0d421a8c37480931cea0cec12e97830846125c0fa8217002107d6b5281d500ea0d5c6a040118846007c19197cd0bee1f4c2359921037a0aa4b0c834503ea585c3d287771a7e00440f588d911b6) (ReplayFast.packedGroup 6 0x2dfa25ac04d1d0112b60268c50894f013470a44a5809a38ca251c04d1ccd12860268be6893f01346d0449d809a362a244c04d1ced12160268bd6890701346c9447f809a396a23ec04d1ca911e60268bc888ef01346504475809a379a238c04d1bc511be0268d6088cb01345ca4463809a2f8a22cc04d1d0910f60268d5c8873013465b4437809a3a2a219c04d1ad910c60268dbe885f013464e4429809a32ea20fc04d1cd5105e0268dd2882b01346d2440f809a3a22200c04d1bd50ff60268e3687f7013470c43f9809a31521fbc04d1c4d0fd60268e7a87e301346ec43ed809a10ca1f3c04d1a390f8e0268b6c87bb013468143d9809a34221e7c04d17f90f360268d14879701346f843c3809a32421dec04d17690eee0268e088773013469b43b1809a33a21d4c04d1aed0e5e0268ad6872701345f94391809a310a1c7c04d187d0e160268c32870301345a1437f809a304a1bac04d18990dce0268bdc86df0134657436d809a38aa1b4c04d1c190d9e0268d1086c30134730435b809a365a1a9c04d1cf90d460268e50869301346e54345809a38ea1a1c04d18710c7e0268d8481c7013470e40d9809a208a038c071163a1054201853f0a820c7c01840ab81b24dbc81c408b8116038c45780aa817301345588335067602e4661433b809a333219ac04d19f50cb60268ccd009a4f8a195c7bd046e09f4d05415f809a1ef411b934717ce2f245e88335065a0cac00a8bbd089e547c9ca86bd02be2f8c9e48bd6866b01345e4934717a21ef411b8bb517ce36f45ca847d107e216c5de8b5726d6548c3dc828902be2f5c57193c906690cb602689ef0f7a08dc9a38be717922f445da8b7f075a0cac5de832d0d5a1af40af8bd7279227a419acbe333922f72196c04d0c7620344f78b7f0f7a53ec5f18b571366514c5628bdc865701344f78b7f0f7a08dc5da941b2cc61e6450c4329882e001a08fc44f1dc104460e181c7023e04420f7c04d268e029c37486b90d82529c27786eb009a1ab457390fb229a2f5c5f581ef17ce2f245de8b6d1e26209c48c8b94814f0bd4026829f1516194432487d30e764adc8a683290d426794a1282372606183c30b80a7017e1dfcc1c8b5714e212c44898bdd10464c8c24c849b1ede201c21a840508260c143b18b43315626d44df9295120a0f9ca2d8b5a8653013414f86490ca22a2c3e9873b0c6e13bc5eb8beb17ce2f245da859d104e328c5ee8a93177a0f9421a8ee122b50c9e0268348855301348e9429f809a1bea145c04d309109be207800684bb01346014043833e010a128c7c518ad091e0269592848701341a84233809a4bda10bc04d286107d63df847d0d8e091a0f9c04d17d5072e37781ca839f008c68941cb907205ca0e4c18f026651420d0c797156905ce4098c1c82af4194827832b20d9051e36b84f681ef1c5c38d87553059031e3dd80530ea607ca04cca2732a6067c33683d8812b2504b9540758de21ebc4c4406186126442026c04d13522ba49c186a328ee5edc2df9347268a101421a80610db2025403a8b3f187a31045fc86ef0b3620ac9e78bee80eb025403086a3009a4d1421a9477270626a4d03807519ae375ccc78dd480eb025402689a92f6e018436c86a3268a10d43de80750b7e10143cd932d28ee4e0c5748bd316ce17c4cc7873b26e2026204ac04d13525edc03086d90f364cb49a3947727062ba4d038d911ad2363c6648c0d1b120ecc4158795042a18ec50d873b0ec9018635199490fd601343de80750f364cb49a397b728ee4e0cd03809500c200545c48b8f17162d6c5c98b090c761e5410a83b310562e149b8873b1435018604a828710b2013435199490fd64dac3569469268a10d403a85bf080a1e6c99693472f6e51dc9c18ae9340e117c1b28015018e2da40308b63168e2d84377879516121ee429689d316be23fc07b40c7ac960c2449f89431136051c063889f02ee2d52063d64b252a252449f898f123e2504486830917b62d4c5e18bcd1772625c66d87b905ce49eca9d93f7018e5c620a3c147179a3e8c5dc41478612227c0bb8a28821316742cf8cf481ef637c554409580ea4e0c5748b33009a51dc57486a332921fac9a2843500ea16fc20297b70f364cb4d038b41268e30d459f936b0d5a51a43de809518163024603863b29be28046028b91155202fc5238236812b0c241f38c35127e2c544158b3a80eb1a8c3ad804daf6e02549c1804d28ee2ba407b9a070b7e101420f810900ea306c6e38cd51b920e9cbe98d670a56663c439826c80eb51dcbdb8ae9340e01349c1809501ee042403a86a3025600540b281ed0dd61b9c9ee86370d5a1b14042825104665b140a38681298e02a459881571b760cbc19388271e623002084d7b701ee681c35186eb04862ba4a3b97b70d461b9c3628085292a042207bc5bf08d61a8c57497b7012a4e0ca3b86eb0dce05ccbdd80f70d8a021412896c5028e072207bc095111211ac9c186a30dd60684b6294772f6e05ccbdd86e7083e10145748095009a2ac455581cb0392094436080f6839711ac35186eb03422ba4a3b8147b0ce051a0e4ca49091202a207bcd7501ee382a0d0c09511121a8cca4938315621a8c37397b70dd6021430c8173083e10142358ae928ee1fcc0d0930d04de2ecc5c98bc716822f6c57e8b7483431fcc37386eb010a))))) (q (q (q (ReplayFast.packedGroup 6 0x12840a1846513de12dc1c18015075a113c9b58019008610d49a384db0f7a0214b868303000e1e7c45b854700824b740e241cb8942050c23289ef096e0e0c00a83ad00324d1c26d8043090a167c42c8435000e0f8c2a381f50caa5374301966f0702072c1b941f5828611944f78284838b050c23289ef096e0e0c00a844f268e136c250882b008612142cf8859003210d43de845b0e7259bc1f18235041a0dca0a1c3db038a07d42ee81430d3a28820fad95503e9050e1ed81c502860ef2021c6ed0d1a010c1de87090287050c26041f58492097a0e2c019086a4d1c26d84650f7a1e7419586ed046e17f424281f933ca167c7f386ad098214b40e283810ab20a1c2fa818502a71a84a5383032e1a02fc0e18153230d071600c879d0bfa07140fa934709821ef41e3814307790f1e26d84790b3654a49b899e5094259bc39d86ad0c76423c23141c5803207d4260879f10be050c1de869908be20fc29b95bb0182529c29988cd0acd050e0e2814306e5071629487bd08ca216c2508799038a655425b8019097a110c18584530f7267243e684630e761a0c5a6953307c61e5c1d28d6b070107165fd8545090a00640e2845e828715140a1801917f6117c12fc485038b20fc0e2936a8287119425e828910b61ee43c985290dde12844059955096e20b41859665028612142cf934709b506262d88a0b15d9050e0a184230fbe050c12f83810dfe1bbc2328287078e07cc15482f5151e658426d8a0b03110f1ecaa868f0bb9097e211879f05f6653ca818a3d1d2d050e3c986ff0a52097c3cf842705f6050c346881709360aa41e3932b0dd5050e294838332aa050c23284b7097a1cec42d87b9169a10b4231425f87c612841c0825f03e60e0ccaa8465096e679c25e425f87020f8c37784a110ae1ed434686330b6e1194184828704bd02ae037936d084e02aa281c2870a05181e36281e08b0f5dc4422862d0a424262268c69d09a2159c66f80bf14ed15a617e92468953065cbf742238d3a04e432a8eb72a3602dc248414d8f3e1a745128139003e0bdca8198a9029a12442f78eb7017a02d45398223314109163d580c10489124609c85ad0b5e189c035425184a2319a1c1c44f07050bb60ea96a505d90ace005848f0d92288c37481ed145606cc6c181e082af471c427919c80170bfc00580cb86021efc36486e91c3618d424a400b86021efc235856908a2124414286c9144667945158e1b333e5e6c029816102fe0acc0de941f224e161c43d8fbb03224fb4254874b14ba596405c8de9205e079c46c88db11be4f2c46089630b2a143c0ab80cb2ebe002c7ff8f212de23f1a281c4451c5e4c420adc02527fe056a23dc2591f490d062298018866720744c6411f8e96181a027c5df0db100663d08019107e4fca00cc0192f8a4e549f9811f08f64d641a09395009e126437583330fa511ee00a84bd08ca12dc26d846308f61302027d3950f7a5d8c96393f30fd64d641a0860f2f8a006423285dd096e136c25e85030886013a307c44f27e5116e3e09575089e51a4021885f0832294cbc2819d28da25e478f813922d5113e021811f08b620fc227860f1076001c21a85e10a8f118c25e84b709420f8c242880f060e21642cf9846851745349a887fc823f1f5c2a3828b107e0054003861b023d151e41f828b08d6001c1e8428b8032183c41f883b107a187423587d70a8e0a2c96383be8a8f1404135428b8a8e013e231828b009e130230ec7d72ad2005230dc27b2f060a12129c253258e6832307c7d7107a136a259c52d0a520eec1fd84f909660ef2138c8630d8209c2306c59f2bcd181e3dd8799103a65ac6e7946d30c267c2265c6c52965016e21380c1309e04dc09984cb00b50f7e4138483240213aa055c49b07be1e7ca0692212836014c8c880ab2699001e20c80068c0b44fc592913c8c071ef412a46018b7a1afc2ee45ff94da0bec72945fd8f7a114c3e845fb8a4a060402945f1a7160a1c5478940869b0f6c21d8d5e855f0d2ccff411190c263cc088834d055e19c40df41f78f6620dcc04404d809a07da0b3c04d02cd00e602680388437013410d405f809a017a2f4c04d2801179e026944a80ef013403b45e3809a4efa0e2c04d0389032602680c8815f0134057408f809a023a120c04d04811786026917c86af01341ab45df809a18322eec04d1b79176e02686f68bb301343fb44d5809a13522ebc04d2395173e02686fc8abf01342af45cb809a177a2e4c04d18d9171e0268dcc8b8b01344ee45c3809a4f5a2e0c04d288d16fe02693668b7701349ed45b9809a2de22dbc04d26e5166602693d482b301340ac4591809a16622c2c04d22b51606026945c8aef01349734575809a42322b8c04d223d158602690e289df0134277455d809a47122acc04d14b10afe02682be8aaf01344be4555809a277a2a9c04d34010fa602683e88a9b0134c0b4547809a607a2a0c04d2b7114d602694408a630134a1f452f809a5112291c04d2741147e02693d08a3701346ef4519809a2cb228ac04d1d0514460268b288a17013456d4507809a308a27cc04d1b6513de0268d2e89e7013469044ed809a352a275c04d195513a60268cb289cf013464344e5809a318226dc04d17a113660268ca6899f01346bf44cd809a388a260c04d177912fe0268cf0897b01345ab44b7809a) (q (ReplayFast.packedGroup 6 0x2b9c10086a10d1a39d431b80070fae0f44297814700720c743df82ed1c36412c0ef80d32b7a17a402682430b3a17840ff8be100460214aca80110fa64ccc245873b06e2328c358836080471f5c121859d0f7e0c740038651034616240ad84370046083c6ac415b857e21c429a815b111210f425681730969056e28d84e709ee11d44d98470807319fc34e8ae704021a843468e75000e0f443eb819302b65b6c01c8083010201ec0bf80db037a00a420e84d32b2a0934008415b83be5a941e881510bc22c420a8c431042e0ff201cc67f0d3a2b9c10086a10d1a051c21a8e75000e0f443eb81932db607540a885f70c9e056c06d807d01f200443e982c90bd201341218251056e0af42458be1310200bc01c42bd86e21acc21842b7a34640148b282ef224509460268d3d04a232fc24387b71982197a126c5e9009a090c15e848b090e2f8201cc3d1049a08ac026824300720af43e7848b090e40048bd825d072608f41ba415b8402064c34e86a115ce39d433f868d028e5b6c0a8864f03aa001c3eb8029004e0094068982700a606f420e815b0fa61d5c01cc3d1009a090c15e80392571056e26983d125f6487cc3084fd20322ddc2f4804d04860af401c85e103fd054600380852e1a195c06d92f9004a0c0cc13841d0379051e0c981e303c205ec0a3970d1b06056c06d4147800e064c9cc81e32b7a12340f0817b163a1f5c73a81510c3e184c0a382b70fe6100cb84914c856f218c15b8806828f1efc06a8146856f193cade83d10bd2013412182bd077e0adc90f97992f7600e42a681fe857b16741b88cc1086217041f242a982ca141c10a851a854f14541fc821507cd09de20b841f04bf22242514249879e48041c941cd839a0e62118c6ef289224143f4422f8566284a116c1f50c0908365c883cd08160dd20ffcfa924b507f6432967083f3103c2378429299210520fbc5c315a21054220843283eb29142a885491fa507ce2198177882a222424f4015802a07ca0bac2772745029e42187328133506c986826a805b00b400a829e805b02640169729098212f43dc81770826029c17d817503df1ff4ab941ad94d212620bbc0990fa6005404c802d097a11940bb972909820bec0d681ef1516028a0f7c015013200b4b9484bd08ca0bec0bb81ad03961b9435681c5894207cc1c081c507c5072e34684a103e60e041f18327038b209c54f41adae521e649b7801f0e2a1c5c0e28139000204d4098806f03fa130c3bc86eb143a06b40db80a4838b0bec6a181f482ef0264016972909821e6400a87d305f60c04cf294a70d42226454586350a6e1b74518817708460af20bbc465014707cc1c083e30b0a3cac26d402d802a026405193711d3e1f4c1b9878126de0bec18099e5294e1a845158899151618d4000942501761b7426b8aff146200b4017950d149a470c8fb835908d212841c081cb07c5028e00a80990146119405382fb097a1ff478981f4814f02643e940a3802a026405382fb25e645e43dd84a103e60dcc25e8463104e1cf405140a787b600541de84a103e60dcc1548381038a0f8c0538176838b12841ed81ee814f07cc34e868d08f21214c9d89e909b61ab405386e882ef108c1e086eb092a126c18086d300025ba4b9981c282874adc9b0823081330264137801502ee3a5c04cc17703ee4bcc00a81f30942209c1f18099055211940a18755097a07149008405093602ae1e480aa838b00540e281f282870264232801503ee05dc97981f30942209c39d8373097a028c06082c681470ef43c984c10a521bbc00a81f310ae0a240a1818908f2179c519832681330f8c0bb81f725e600540f984a10e765ec420897eb096e12f413c84490d06118c3dd99c9046e28540ff822f0132028a0bbc4bd002a07cc0fb81f50f6e05dc87d83e283ef1cec1a082fb06021f1c25e81f7070207cc154846503f21ab43749a051516176a0fcc1f30942209c54f8aed07c6282c211929d119e4fac55e847904121624406942706e507de3e482ff06020bec1a081f5032f104c789958308961e3414b8295032e12549a08031122618bc3d284af32ba16cc1a341f583e61edc0ba4177802a05d41c084a103e605dc1b981cb1dc211940f7c585331d072e21a844b331e11920bbc4bd07021e64a0d801503e6128441381770826119454f81c5864e179c51981ee82ef00540f984a1104e125c2258465153e1ab4d02832682eb0e0425e8283094200540f98857096e0aa422481c504de0f8c1d5830702ee10143ef848503960dccce4879908c6506c37881f702ea130415399251259072e18383ab101e00540f984490506209c42b86ef042a1e5454e84630f7608dc1de8989053a2484496894f067a18347344177802a07cc224828309420eac183817708c667ac3414177802a12840f988570f76672411b8373077a1bbc3ca89bb02ee240411688e4838b12f400a81f3096e1124154838105061284171826f07c60eac18381f708c61eec25084b7002a0aa413783e30756203c20987df050a121400a81f3089212844138637014e28ac2ed847910f220cc50483bd137264e49b8415fa94e080478141438dde661c7b8407181820b0a021c19f00e100560218485268e136c250814308ca113ca34936b09821ab40e584790c760054a5383bd09de537c19b83732cde118a00ac1cb02be) (ReplayFast.packedGroup 6 0x2c00c83fb083e11f41fc83fd0f2e0a0c3dc802d34120fd42f180ea80bb002400580cb00590026209800905f60acc0164055904e20c4251400980ba0154004800b0032104c211840505f6027405780c502ba03fc07b81cf0d66080417d81071062480421c84770b8e028c340822f027a04220e7c3910a46279427540f78016057400c83f50016006421182012b42015420284130012017404e80af02ba03fc184852f018a107c26a847d01921abc55380f681ff002c00c80ff0829057604e9a0481ff080418f80c504020bec1718815093e0dfc24e86b50c760572062c4cf0016006417183fd085e1edc22389ed12822434ace80c503c600b2057c3cb003603fc41886b5015d03fe00c83fa813b017402a800b0032104c211840504020bec17186ad013a18dc07f8577032a073c1d483a7003630bc6f9885b06120a1c2cd882b154e08c4709966f1c1d073e17d8201080a108c209800b0032015402e86ad013a18dc17180ff032a15dc20f83fd082a10a423e83f90a52216c18487b90f2e0a6c55380f70a2906560ca801b020e13320cac827015e209c2bb815d04920dfa0aec8270f2e215c071815715a2133c14185291faa0d6cb378b911a1a264c47341578b36215c1848287240208c4217836f154e59bc27440e388ee0c7c4f280e281ff128c07f8436825720541a840ff893e20c404fd20108710276356805d00aa002c00c84130846101410082fb0dd619fc346809d0946027c07f883102ae04ac25c83a882af30449008bf0825710e405cc49f13ca129204fcca9188238947038d9113ca39e204ec00b00320174375868d0dba19fc14286ad00aa104c2118493080a080417d8301017203140eb970901b60e643fa809f2e0635943dd966f10861ccc26e809d0d5a03fc4138553015e04ac2bc81068257038c4f4836c8173108c100800b00320174375868d0dba19fc35680550012104c20282fb03ba04f405c80ff104e02bc084842f099e2a7c1c24109820e0b7c4d1898f2a7611dc1a189e5063d041e26c849d13ca0e3a07fc41f09aa0ff4064833701ef59bc20740b980161bac34680550032104c202809d87be0fd202ec009005a002c8ab860680ab002400584130846080405c805531360f8a02ac41308460804005801907d20f9c19a83dd06760ec43db8447281e0f64007c68d341e00b2004c00b0032104c2118493080a080417d82ff030a06cc3758a8b00aa003c3e387c90a4a1b9c356805d156202e42bb87f507322a8c04e969d25b61e3c004852701ee1d64397839d15d60c1415980ff0212073c33488270ed60cea07fccc918ba33fc6768c9f1a1501760d986e708261bac545800b0032080402e80ff0b8e16440b387b70c02093202ec00f035e06cc373945f1f761ab4211841303561bac29287c90f8e124c17f805502c62a2c0c2800b080a080417d846b0fea0e64551809d18b65a7496d8fe30f1e0024293928701ee1d64095872f073a2bac18282b300ba041c1d483a70036166c41593c10775041e3f786e70d5a292405481f111c2276c39d83b5278a222c1ef810701c628fc1b641078b1a437c83c84e10d020d1207fc413001600640ac400f892606cc21184130dd60154005801904020bec00785212f76134c01795d52f322a8c0ac82010846104c00581b303561bac2498055001e5eec17d852109a600bcaea9799154611ac0b1977106025ca401480db1fc606bc3f792fb01723eec7238c4702ba4f1493b850d21bd003e24981ab0366108c20986eb00aa058c0d782fb060211ac01682b3032a064406d8fbb001e01762538a4903ce23844ed888c801f002c7dd82fb05663ef40b18a8b00320804235800f2d3a57541cc902b005e02e4bac85d7149202a41da8ff080ab5cfc373400f803214bc7de81e502c61ab47dd800f1492429c8dd90292756055a007cfbb02c6079c46d93bd1182015402e80a9109e03fc00790e51f96153c873400f855a0eac00740ff83ea450202ec1e711be258c46e8fbd074e006c07f810726f2500c84d805d2275041e00d80651fe2137428086750f7659bc4c887cb27d61e44483836881ff165c2c784e10a2e143c07f90dd23fe403c7d38106857b0cb41f342b7a8be070a08bc779022e56f40e1819103a2331406d429f85fe0c0400585fb092908be17d800b26ee08ba0f7c2ff06025e0c2fd81ee8017002c100ca2b29d9002e005848f0066114c100802d08a2171a100c201151600b42288aac8533209c22c420183fe0802128d6e903850806005848f006608043db8453086a11a45659a09049b17142af8167281e175a10bc3a9093a0c7ca0784828403002c247803308a616440ffc4510059075684f83ef050e0e4a03bcad109e62e4414c837e8017114c0168451089a085c03b966f0b8e0bec24784353412080400580c90abe059c56583570bae07fc35981d4842f00b4226845308a20bec24784350a3e002c100859103fe0d5a100c45114560a120ffc59102ce682456585df29e2175a0eac833104e10f20adcad108160e4a0a9c3950379051e0a3846b00320a7a0a3c15b08d600640ea8153028e16fa0a9c46b2546553c2399811147609ac00c914d051603ecc2e938100fa5c340a9869d230e17a42f280a883ab11ac00c81f682b70064235819303ed051e444843f087900e66a289e1280d008e33f81930d3a))) (q (ReplayFast.packedGroup 6 0xa761f3840d07f10a6e3e887d30f32596214cd0630ae605420c3c66b030d08ee0268ee5048503a6074823a851b109c03b42758dce5cfc135425d878201da12dc34b2c2d05d6225817484a710d40ba425182160872126ca6902190376d0286bf0d72530ca5a80dd2eca5c32124c07d00021d6440e877d296a08be0d780fc844705442ba85d91112107c271840e843f48bc65a87d2842f0fe444484ac82af1a9c0ab40cf8d8a033a101c46f087a222427b40198f7a217c00c9347005a220c3eb845d08aa1b2c15887eb0ff61fe441d83110a02080c34e970d010a09d45c683030f3e1f2c53796c32ee652b40bd817f0bc20b6458881b103660b742b8924920c2490c860919518d23fea101da1d005908062de8681009d07ee3a9875100a507d67cb80a883cb172421c40f988da290a045d1851fbe40ec8b482a10115028624580a12a79014607d869901f2151401681e50d921b14a71805121ae435480f857f1f89014626280f9005a077407d81c7031e06440c98051006107be4719381055e57e45df812f8716081a028c0f901c216f40b181ef00a2080c0fd835f05fa0fb2028c05107320c8c2f04051825e13ec45f90fd235e40fc02897b483df430c8cb972d2239079e80a9307212507862d7831a83af0ca40169399089a10740c987c300460704135887f304e05fc32981d705921f4a0ebc6530caa0bda0eac07729da5034bc141cf8912129c3408350818f078401640418f3e010406341cba3be42f20e2c25d06fe042c25641978bde01ac0998a9b0bd50656000947082fb10143ef824082f300c427a8a5082eb00047704173832607b43fe9811004505be0b7815f09cd05be0b487d7085105a6444843882bf00042268ee082bb1acc4d0415b861e096a0abc42712d5054e3df8e1a828b0004895412781ee2d92092c00115c9046e2158490823310ac1114117883212a2086c00127e103d613380f48213000424c41078d3a337a07fc17d02e903de00087d28017002caca40e384fe17ea06dc5ad0289036629f816e8197110c4c540c5800231ba05ac68102d102be3408e5681474ac4093409d82365eea041c6b305f101e6377817280b704e42108a25003e1a7402d822300764a5c05e80b480ef1254005849a80df1b240f040338dde64aa004c50924c6480c19790e0800300b400086a1001100569bb8022801300043ce820105f60bfc180800b05c6002400a849300326794b478a2305661bac29b86ad01b618dc44c806f02f607740c281af031e470cb0e85671552509452f93712cde131c293873b2bee00cc38c882500ee2e442678483093a0c7c2ce908e80ef59bc211840500ee01e4223841f07fa103cad1908e80f310a427284770726136440a815680ef101403b94b707d60fa414183ce80ef250c9c8889b141e017420f968d07e901762a9887880671cec1298207060a00cc2af85c502b2164488481d48067056403b4015800208045654009800208042098aca80030174004800b092a0054437820105fe0c0414280a315160a7c0c08f512f061de40198001084a01e49a78b710aa6093203cc05d050a00042128009001612540c08a8b04020bec0658a13018a3e62000c00905f63c0c00086e680bb0024005801504020bec1719961014601e4041935f1446032c057809d0cfe3c0c37386eb0003017400040af8012002c04180cb144600540518522813b015404e8aed140e4cf406c80af07760fdc0e783d881b30e9c19a80e3068502bec9a89c10795027624e8483063e127c19d80af099e18ec0ca966f066e0832041c01505fe002c00480a300f21edccb0886f04020bec1808083043602742c281c5042d02be24e83a909060c7c24f94df06b50276ab9877b032e1ff2041c00b00124d0404180a300f20c04cb0801504020bec04e86c10d5a02bc0fe93190b120362057c86f0cfe16140e580ae81d7043414c40af8752120c1bf84cf0f2e0be2051c009001665a4346808280f301e451184bc80f301e4356800b00124d04cb0820105f6139426c83c3087211dc2758393053a18ec4e0836f13462a4cb37898f085e34342744079801600249a09961092a005410082fb05c6027437480550c6e0a7c3ea81ef0cb62b44272815b0492136421c8477101e055a00ac00b002a00642144015802a0a3400a86ad043e027410d80150d5a0804004821f013a002c24a86e70cfe0e9417d82ff060211ac73a82b3325201e40bc80af0a0a1ba431b829f018a078c7cc81850ce60e247dd903d325e38f472e8e21101a38c441483f50a32028c33389a3130626e42e688550e8246da062d5bd2eaa054c1e0848c813b2a2c374405d80120becade82b6802b002c00a97c50012080417d8a8b013a01bc27886eb0d1a14bc1fd847d07f20fd4207852b0f2e1b6c4e0401580120804180800b002a1efca6184950196020c02e86e91c3618d2041c00905f63c0c37580010b16094202ec495003210941e093411526032200ac05d00120bec180800b092a005405785ff1e06020c375829f0002148428e8116815f0024005849500320bec18080af2b7a036c0148191024a06f42ab9961072a109450940af8016006417d80af02f204642ab9961084a3e62057c00b00320bec50981dd084a064c1e08556814714ac2968df2813b002c24a82fb268205f40af405d80120174002820105f6) (q (ReplayFast.packedGroup 6 0x4c41c1801b0636001c0de81ef029605cc0d1826b037618dc5e2414b89761e4c377880d0b3a18e401689850d8a18f2098c1b70d422aa405f94a7061e1944327825700a6087c0da8259090103fe00080b103d200b42288155343e125c0d98606816316f42fb8131007e02c4086802c816316f42fb8131007e18dc094859d001605cc16380b10d422264cf2865704f6052c0bf81270e76423c0dd874b108603fa093c79d0f96623409340b18bee16f4098800b058e084c41581730c6e04a400d8383298e02c418d41318bee16f41b8813104d504ce16393e9052d02c619b80b1037613743dd874b014d04c609485bd0002529c87d838301921e64ce4941b03760cdc0b940ff81fe032208dc6590a8216741a2411984a6056202fc14f0266078202dc25106b500ee33f842b06a2016c01d81310595016e1a8805b03ae003c215801b04ba017a02dc1d70856046408d805a8077030401d4351801e19fc0a6812d0697006c122c04d0d02090a096c1d7085604b4122414d885604643758653029903661a580f906a1006600c80d885bf006416f42c780320b1a159c01905650a5e00c8296833700640cd429d80320a7214cc019053108ee00c823a842f006410b42038032080a124c0190491088e00c822283ef00640fb42bd80320af213bc01904ed07e600c81f8854f006415341f3803207ca0bbc01902ed0d3600c834c809b006402641678032059a193c019064d090e00c824282a300640a8421b8032086a02fc01900bd0e0e00c85e2819300640644381803220221b9c0190da10dc600c84d484670064119436d8032173a1b4c0190abd0d9600c946086b300642e343538032170a1a8c0190b810d2e00c85be82b300640ac434780321642108c0190421091e00c8246868300642ab432d80320dc2195c0190cf9083e00c820e827f006409f4329803214ba18ec0190a310c6e00c851486230064288430d8032211a180c01908cd0bfe00c846085f7006471a427b80321b72116c01908f9086600c846e8427006421b41ef803210a20f4c019083d06f600c84148377006420741b7803210020b9c01907f9054e00c83f8825300641fa411180320f9a082c0191c5903fe9c4830f280e4acc1cf40f9858600b2056c81d00dd023e1d5882d047a50da037c74b1626538cbd14067850e0a241c94039806a00dc851400b8c6e0064a61804d0b3a02b400d8681001600e406c94c71f2a328c3568297030a1cec6c181731ed100e600580ad003659bc01694c3003201340f6802303ee019c2c8400b815a006ca618019009a1674b8680850f7e18dc01686c92096054c6c18039086a115c0f9800b01b259bc99983032a2a019c21b841f07ce103c214808f10561bc49e740678a62503c12f841680171b24340859d1f2a328c0c2873b03be4fb43e9879f001500e636481530cae05fc0f68d83015a1efc825801b0032021401f806f304600e40d881b3032607dc803810f011e086415f88432cde092cb4d806681b312d428d88890a2902b6b8686a12e9602b201fc1812eea18dc06c867f0ffa1f4c000827b2e1a5a8c32b930d07ae1a8499280190d1a1b7c191801f0036054ccb581b7007e614c21581bd01fe084a01fc7d300020544121804d0b3a14bc1b281851f2a610425a89a3101a260c4c785cd02225e8cc938fbb01f205acc5e81e911b6230409481052abe00fca9d8e5e83331ddc3bf87ca82230e1c1c69929005903660c080d925f2195a06cc1812eea18dc000827b0ffa1de40dd94250036195c98683d700321b9c2908323003e0d9412186ad32d60364026852b298e1a0425a880d1662048c0df8275317a08b206cc1810cae1484000930d2d4609ec4309a0901b204443fc81ef033219ea0ddc27b030203ec02988990a420004bba8637261a006412180fb003e65ac37386ad0002006400d81bb0f3e01049f68151005a682402694c70d0212d41b093c906a506ee07d800130a506de0db81bb2262000a17cd4e30acd0bbe7f68fd9191e3f4a16fc3f905ce10a216ec7bf2b7a667c82c42d98af633e2166c62f0b050b265588407093d0b1e29183fd083e1abc1fa42c3811211040b7415dac1a00b2030c81510f2197c0ae8a070036061483d8060856f1a5c23842b3947607da158c6ad0d6268141f842af8d9a14ea14bc6ad340a086a0e1c5290a560fda00dc01b00320fea055c0ab051902f640e869d03820b340e18137026602f453896270619078e0e9802c803700b41e1801b0b75046e215801f0d3a04e40a682cd0236169a00dc297003620c4d0483bb0d620abc1d48aed140e24f4504844703c60ee4285839710ae11ac22884a70562167c184880f059e225c2d099b6856355fc1d842af83c60ee40ba85ba852f00b40f183b902aa1b1414b84f90002114424b8607053f06cc37341e386ca078c14bc46b0b75078e27c886f0bae057c016419b83360a5c1ff410f8b02064c9af829f00460704087843503c6077679481dc821f16049af8019053e043c0be852f0bc205bc0c98203009a054415783e106e233041839499141224aca1b8379047a04f423881df0d8a105c2cf8ee72cde146a157c29d042e103415f410f8b020a7c0c986c903be58ac9af802319060704087806c853f1604016935f053e5b6c011802a853f4d7c3648023053d0ab60de88bd03810a7e01599e52b79) (ReplayFast.packedGroup 6 0x1ae42d83290aca06f2025c0150f3201ac037807900e216a440e804b0002109cc3f92610ad20b1405b8225010e193409b943d032e13240d88031029204843ff87fb2b3e18c416c92fe80f301c400a806f327a00cc08f406f802a00cc03787bb0e96075c064406f80de01c601981d7068d01be0f481bb03de1ecc0198219047a00545128111060e16f441c806b0f320c7410981d70466203c1d581bd02b2000421381f92536515c42d8289058a15a4134873f125a24a4c238209044a021c486891d0b460584170833d01ce578a035c015006608643c587830f1a0a44149828f03de0564037811100e22074046807900d6032c0dd8213061a1a0c190873b00620ad408940cb806600543c182910e9603268bc823280f30a440388015006601e4058d93d023d02361488033084e08ca03cc033043207bc0dd8783052201bc08881bd04260eac065407180660d1a037c015006628941a3401580e2005403784270066075c1a385a503a901c60378015084e0004146940d00f2672c038407980de00540f7803300f2056418d81e9011a05cc1098219037a0c2c14683a5153a06ec3dd91790e76202c3dc828910b620e423586ef003612cc3c9877107a6599449789f30bf20de2046c015295601ba03cc1d7002901be00a804b8066075c11940158066005402580070465012e18d8213101600540a98423000200cc10c8213105a4c8c1378497074a06f41a38435050a1f4c34e8d5b0c6e1cec0c288552a223e4a00ac01503d20c6c025829d036e0d040008405092e1134016404b80660864109882d02220eac18381530bda2a2448d873b0e7a249c0dd9861046a0dec1bb813d0232084c0198219041e08b4265802c802b00cc10c8111060e0a9c0a9831b002a012c10983ab00de08cc1968ad902de00b2037c0330432054c08882130bda246c94a892112060c1c1d58a890e8a04a440986ef08d601bc0de80ff10b60a1ca098af72d0a516c07685a3011a5dbc488406f8c66017e011802c8097005409484050fbe0d0200ac033043220e4088881302a61bbc42c859f2d0a01e448d81b70426204c18383ab0bda0cf42028341024600b40c98015038100ce10980b103d2003c094859f00be06f403781110612216c025822d1056203c01981bb0de2275c4c9814f02e61abc2718609015b18dca76406d829600b2019c06f0222203c05881e91056003c094859f00be06f4184885b009608b43dd8033325e4cbc39d874b06361bbc4a689b51e3a054cb5d8041020e1954a5488ee8067210c0378111101e02c40f4882b001e04a42cf805f037a0c2442d804b045a0c740f78289005a01b40198be502a60d040648333054e2534167831b136a23fc48d893f0f2a0fcc1188f1d0c161aec19f80ff0a260b9436a4033816207a4415805f037a01bc088880f001e04a418481ef0512210c2cf885b009608b40b980ad0a5a1ee418d83631d0e00cc0bc893f02a6006cb958157036d01b6016824b009608b403581c900be06f40f782890496210c0378111101e02c40f4882b001e04a42cf830910b6012c116803100da05cc29687b9015a0c6c019817902a6006c35380db01820be20bcc85b0dde1e4c99f406d806201bc088880f016207a4415800f0252167c02f81bd0612216c025822d02f201b43ed84f500361cec3a58a57063612c43778793307e533a037c00f029e05cc05881e900de06ec27187b10de2069431b804b045a084c415805f037a04a4163859f066e339c500803b13220c6c0a999a509a2006a037c04b045a04e40a7801f0d3a02c40d28653095619540b9929d036e017c0de885b0f76210c03793af265e0c6c09481ef03ee08d412a86ef0a5a0a243dc81530f2a55244e241a5809653b4116419b89c662744c88ce6829f00b4025822d02971a740f641178d3a407207fc111037a054c1a0951281931bbc378831b066606ea058c04b045a251c016405f829605d405881d702a604a419481b701920c6c02f81730a5a03fc088829d005a4e340b782df050213fa07fd7b30059017e10980c90636202c05881d702a61e5409481e9062e218c025822d00be044409c84192f66572c78f821b03de0a54b15820925c20a0c5358185003614acb4689a527d6353c38381bb0e7664ba02fc0c90636084c0ba80b103ae054c0f481290b3e06dc02f821b03de20aca0497e30e761cf448081bb131e213442194ef2f45017e1098175036e012c11693ff032605bca04873b0e7a06ec02f87da8193012c11681750d3a032409c84192f66284478f819b0442045c01840c983ae012c116869d103a00b49ff819308ae2c740cb8a9916ee1da40a781e08163012c1168691034a00b2025c02d3412084c07f81b7016207a44228129065216f4064879904a206f412c801b0a5600b436281550b0e069c0a98247050e1e5c025801f2c2629fc0f7820903760aac37887b32ccd012e12881bd034e054c14380ff048e02c40f4802d02aa1b1409481b704b2006c08883ed0612012c4a2893f030a247c0ef82d30559069e09480b103d203fc0db80c904a206f412c802d0d8a16f40aa8587101a1674194951502220ecc18481ef2e56069c49f82092abe631c3a581ba84b368940164251816207a40a5ca3b005904c618b873b0eae1c9411a94a733ca001cb628619176503262de81290b3a02c40f480ff0192)))) (q (q (ReplayFast.packedGroup 6 0x4ccc91087d105361ddc006827b2dda0374117400d808600048b680e10dce1bac03b8413080a0424235804f064604340e981d903b6011c07e81b5206a41e48ba81cb03e247b446f891705e20034024872f013a1a6c9418f9724b10036000846b001a434403940958dd65c342de80e10dce01dc2098109000211ac3b98095021a074c0ec81db028a417407e800d210e06d48689121219642f40398267014102563dd877f0dd65c3429286e700024adc13d96ed0b560922047c6e700c31b14016404380860054444804f0e760c8c0a887b500c21d2c22c882f001e1224359808f08822084a028a0b140e080c4e3893d24e201e425193c70262073c11d408f802a05a4021406180860054444873b0032023c0308216811f013c0a8873b0086023c00d85290032005444481d702ee10e4b238094811f006400a88890646023c10b81d7015a05dc16488310d6a027a047c01511120186a0484388087018400a8857009e1cec21885070f6a010c20b82f5009a14b404780190dde3c743ca89b513a60a0c273408f8086105c06d874b08e2010c20b82f5009a023c19182430b3a026421a80e7294e679430c861726160362073c043082e090c378804f0862005417a804d0d6611d4413808f0f6a1cec191801b0ac2270460089a5060e271c1018725108a08d407340db8c9253b204cc04f08620054021841705ea01343598475104e1ed443c8a0b138e28243a584710de2023c42b83e514f6080c9e381310ac1010e0478015009e10c43da80610a0e1cec41886b501b60fc43468043086a21e450593eb138e3c7493880990a35036e00a804f08621ad42fb808f0f6a0184283873b0b3e11d440780db0a361d2c2ba84712512150c31b8f0e81b7167c29686b510621ed442b86ef1e3a1e544da899f1406274c4a6968d27a60a041828cd0811f11d40278015064601842c080db082e10c42838433005a68241f8859f0a5a20c41f6800506121ed442b873b101e023c4a7851b138e1d2c938847081b710cc18482f508ea0db4088804c80c3005402781d708660c2406d83f100c2105c23a836d0223203c01680b588ea209c21886b3128e6894121801b056602d2030c04f0862005406d83f10d661ed40eb843306121e7c418859f005a07dc273805d0ece01849008a09030a090c2028b15017b02f428d40db802a013c0eb84330646682417a817d0bce105c41880afa402139a056d52909461924a53407f80fe01ec13586ab0dcd016e1df848103a60a7a027c04f00b617dc01681ed27d21a74005824281331d2c238405b8f7e000402d92b703fe0424cb7802d0d924844166406d893e0d6c1bf8a3f042a0c7c0568a1a80b70004a0d87990f7e603c02794c30e760c8c14297cb021201dc21a841306520da405b805b0b3e1bbc4098f1d220a26d4b4284f2809f1efc39d832300da005404c801b009e352427680af00020a14c07941b2f960e3c3cc810900ee0d8421a8413220a1272057d4c308fe005406d8417068a002c09980ae809f0c8c036809900361efc39d86c1009e0f442f080db005a4d8c0f697cd050a008c29285b904aa166416e83ed247e490a027d4c3050a04941d086370c923064209867f02ce013c8b3805a81331e74350819511d2045c04c81ed0bc217140ca97d9060209c42c0867901ff0fb491e406da9860ca43df873b064601b417180010f9209f406d80ff0d82068c422809933ca006c9b1853904d61494328943b1f4a0bdc293853d283e0c6426e96a5073e321411a8435002a14c4088888908b210e425686f1105e1c8c14187972635044600a853109ce141c238828305b61e5c44e40ff80da000406d834501db002c13540db8d3a668c13b406d80da036a073c317103e618c1cd40db81b645349c6802c81b74bcc3df8323046e506c14d801b0f32595c01693e90d92484497c80e305ba09342c083ed09020aa457740cb802a0c7c23b8a9f068503262bb812b1561016e00a805b096902de0e28014816309041f8840707b1023e3ca826c811b108c1328076810f000421a81ad023101e6164849f13da10e2038d66f08e101be12f801480d71b141b9404b886a007c0fb80d9083207f2010c30f003e2cd40c3812f004100ce11f81b5280d0056016806f045a1a74019806b0466001c08881b70096054c00a821902de07b41738283023e1f8c0dd406f806601ac11982130432001c107406b806601ac1a384130fbe00cc035834703de094c109822d101a01bc0f4859b00f206ec10c8329011901ae03c806f00660864109882d010e006c016804b02a61e5c03581bb03d201c400080150f3200ccd04941b050a04a40b981c30c6e066a043c4d1002901be02580150f3200cc03783470162021c0dd874b10826754c3082a51529021e058801b006601bc1a381ef04a6104c1098219016e24b40478086816f07bc0258153034204a40cf89c90d9e00b2058c03300de0d1c0f78253042608b440682192c760ca4094859d00f206ec046d419010f09bc08840798002672400a406f802a527403585f700e200cc10c8213105a012c0a98015063a0c4400d879700de07bc08c80b103761bc411e87b313aa01e43b883d305d20b9408889c304de1c940de873f061624bc9c894571f260df41d792d280f31bc43d9808f125e1dc2038c04b02a60a0c0f7406f8a5214ac0b982af0251) (q (ReplayFast.packedGroup 6 0x5e0278385099e010c027873b002e50544138e28802f010c027873b08164804a0a8c98801b480400a84d9085e3cac1c94009801a002433f8043021200040278323256e1bac373801703b6024c06f81db004a026c0df817f02760454324827a802f013c0218109001219fc00092b70dd61b9c01b8525001a006c1468323002e59647d085d304f25a74115829b0e221d2c01780270efe13f445c803900f605fc0394039800240c4084867f256e1bac37380370a4a01dc235865714e216f407e81af036a00e42a4803d03d6236c46f88c1122e01148629021216e42a416880f4808b5d04af990ec807b00048da90ff233241048c590910202011201cc077036a06bc146846b007244048da92c9212a2c7c20d403983d6236c46090f1210a432483e8925215900de0bd8038802f0c8c0218001051a00dc01e80172062002433f86eb001a006c03b841308d64a440f888d911b6237c46488d51182245c02c90bb05e20bcc3cb828300c606bc0169a09021a0ca4100855b214642148128ecd219241f419883250eda1d3c0c682d51072167c1a740638086000401b9031002e11ac94881f100ee0024006867f0dd6236446480590dce018c08440598a4a006c33f817f036a06ac02c80fd01522cac7ce80e505de154415091f8807b2c7c8ee8263244d00de00b8043000240c4004867f0dce1bac95b800d003601dc084804f0a92020c047803901223f8c01b808b00ca06d40b1803c80cb3df40fa40378cfe01dc0328509006e06d43124091809e010c08480090cfe000495b86eb0dce003400b8083011e00e400d8549206201dc209846b0e7609cc30a902b2d460ce43a581fb0e5a03f40da81630b2636640f5839f11be245c04893790b1a02541798099282a133a04ccd7b043a04140858e28812b488c85b832f23b102460328c6b0115023e00090310cfe1b9c375801b021201ec0b0865102f605fc01e97db0afa00a43e881e3058100f62c985491fc600dc032808b007a09848f3408b800211ac91190db23b1020e0068009008619fc37386eb051a0424041804f0086002400680170116000498090310cfe1b9c37592b7003601dc084846b007201647f18163006e3ec40f8806511be258c2ca856f244a436c8ed408b80024c0400d90310cfe1b9c37592b700ee0424235808b007201640b1803703e20194130826711be41348f48963201501660da85e501fa29c4b2b403788d6058c0f888df12c6023c01a803700b242848059016811f11ac0b181f111b6230446f8fe30cfe01dc209810926f224542c68063035e00b4d04810d0402023c8418bcb2045023eb96974121dd022e37586e7051a0424041c07b0caa05fcc40802900e7030c031c1e3037d005e02180090cfe1bac006801b051a01dc000804f1cb2018c039801720ee41142a785491f7e020c047808b00f6195406180293101023e9fd916e8117010c0278109001219fc00092b70dd61b9c01c9029001a3964031807700e6005c83b904500361524041854f1f7e06bc8189301011616f4874850921e6466a045c67f0dd61b9c29280610cad020e848930103cd01ce00d817f036a03f45248a710bca595a031c04300023964004867f0dce1bac95b800d003601dc084846b009e0c8c0b0803902c606d40d58a49011604542f283b7039d00e60ec86192f5609ea006c0090cfe010c14680770002013c19185450f3a08dc3d687bb2c0e60e405f96db035e06d47d092ff2062020c0068017049e41dc72c903b208a45148cd858f01224c1c4bb816127964e5c1aa80cc801b0034031816b2216406c86390810ade03a2006c0012062042421a846b03e2236446f88d512c6245c01c858f0b2e174400680651ece3d948af8073244a419c08180a105e602442b5818b05060a8c64b4039800240c423581f111be245c46e88d928d60a341919069244e47ac8b0803921be2c7c864809117960bcc08188a50416137c44740838086000402780090cfe08dcb0396db20621eecc1c92ff06460a347d08077036a06bc3ce854508d6020c047817103e2237c48b800d21762c7c81282f1005a0b44086814521590036000903108d607c446f89630b2e1744032902321720284168802d001a42aa047c0430a8a1e7402780090cfe000411b96072db601dc0d781b506460a34c1c8fa10f764bfc04199e50d5a529c209801720ee3964822942f03ce0edc7d782fb1afa30c464d861900aa2a7a041c001006a05b41978083002e41dc72c9037260e45c2041c32f02da0004818828d08d60c8c0f888df12c6245c03985d121762c7c829820505a200b400691d080e700048a5905123b6219c168802d239e003608681448013010c1468077000211ac0278323001a1a8411b87bb2c0e60e4b6d81b51f424bfc8389031206a248c8ba907922da00249bc400d801a00b2024c01501d60172006c01b00860a3400687571c9e01dc2098109086a013cd04810d002a0da41ac80b701060d5a006c01b008601dc2098109086a0a34027800d0d1a1a74016810d008f00540f28369016e0d5c3cb8082801b010c03b8405051a0424000846b009e0c8c37586e70a4a023c006805302c219540bd817f005a074c0ed81bf008e030c01480272fb6134c7ed869b22da41e48ba81cb25065c2a006c323009e010c000828d00ee023c37585250dce4adcb8685bd012a) (ReplayFast.packedGroup 6 0x87c32a865300a6009405f87890ef2159c1b588431481009e0068475004e16941a4802b000e1552015c00d004e16940078561002a11d4413802d108a003418785a506920fc400a86c502aa012c77284310f7e16d40f693e90146193c069825702b62a5c5574027882e003c1f8859f002a0ac400d852b08ea209c006800703e6009c01d86631136283457684e6804f141c01386ef0de201c428d4027801a001c0f98797002a0ac42958475104e0624273400d82ca00260068323004e101401a800d0646009c0be805907b6009c0fb800d002a101c18483db080a00bc00483230162157423a879f0086209c9f684e70036158421886b3293247c45058185186e02f4016400d801a010c0138015009e6814015805d009900ae004800d009e68143cf93ed0d4a00bc0158045008e073c3dd8041014e0504a71810680bb00343cf800927da1acc0a8405983ae07ca027c04f0029010e0608042809f009c3568045001a1e7c00486ad2cda011e00681d7093e10e474a8458808b00340eb81f3104e2224057400d804e0114021801b001a00b2021c02f0cfe0024b3f400d805e010c33f81ed02a2682402681f30056091400a81f7128e0154359800c808b00bc19180430cfe00b40f6815107da00140f9802b00121f4c3bc86e704d60ae407d86ad0d8a4c344d38303010a025c02281c10bca02ec00d8e4f03ee00540339564808b074c0e6402f804e0054016802b001200bc0169a09009a0114023802d001207dc02c84e7082e10cc027828913da033c9f68e9f128211c43c88075003501660228047005a01640a886b300ba127426c805524010176022802d00b20544359802b0d8a251ccf2801b03ee0c8c4448243290601e202cc02b00121efc0f686c927d25ca49f68cc51d3e1f4c0cc87fd0b9639fc3cf999f14ca01bc29c8611145d011e016802b00120c8c202935f0b021e7c9f6802d34120c8c015840526be011c027840703e5013e016802b0646105c21989470612032405a4045805a68240158009064620c4022840526be16043cf93ed008e167c0fb83e50ae210c2023c0b1090501160169a09009a167c0218831001201143cf93ed03e605441a983e4808b1ac42cf8043106217dc016800903e6480402281ed0d924fa466287d30d3a6174b51404589ce054404483e4808700b40158009005f1ff49c6402b80860114023804f005e00b4364819300565b6c0ee81c0806b043c016402f804e036402781d7008e010c19180270bc20f440049251249e00d42a2854f1ffa00b4ade81af036a418c8ae90c3232e00bc2de8a1e806b493c92a851700361e7402c80bf036a430c8cb803502d603cc2cb897b197a48544d3912a80b31e742b181930059013e0238323004e17841e88211009e160407f404f8646009c2f083d1008e0844004804324a21e7c92787790f964fb4add87bb02a2006c2a785491ffa492cb6d92ff19dd011e21a802706020a1431b9a090652011436286c90d5a009c101804d02a2005413b8d492932167c50487dd131e0064304966f044501163738043804e017c17f8323004e0f442f080f10012010c02f82850d3a031cb528cc5040607cc0a8813f008a0d34222832c808b494c927856d2499010e142863700be06c40d981850d42006c01380f106461a74346867f0bc20f4400480430b02090c0268ffb248620542ce98410a96518a021c1990ef21ff43e982fd06ca33e41089927249e0a64929402fb4120d2a013c00901ed005e0ac80468013010c004801703020f241424017802a013c0218323001209fc1ea8017008a009c01740458d1a1ab419385230dd236042288525062a00e60d9989a805f00bc00b869d0646032402786a100361a340e1803900860024022832904fe0f540ba8ad109d611dc2178439061208e4033859d023a0dbc3a584e8804f00bc19180430012005c022869d04fe0f540ba8059104e009c0654059802e1a8400d80430646002413f83d502ea013c05c4027805e0a0c02780170d42006c34681c300720c8c0218009008a0ca433f827f07aa05d41d2873b153e133c241806d326a1d2c4d2989d004d00be191804f0086002400b80450d3a1a3433f827f07aa05d41c28391095a0e4c1bf83430d66209c017404584fe011201cc0170d42006c34e868d0cfe010c191800904fe0f540ba804f0f221e5c3d28039008b4db401ed191005900e61c2837507220e4c1bf8343105e1acc017c30901de2bb200bc0430002002413f92b706460f540ba86eb0dce18dc29280e30d5a02ac00780170e964ccc3d68025003600540178797004e12b41c9837f105e00e4acd8aec805f0ca4027873b0386009c378882f007a00e44fc802f13b2019c267403d895a127c54f8438807300241d2873b101e2152017c82f13f227c44e3989d140627dc033805d05ae2b42013c323041a11645c88d0709d1009605f9424802f0054004827f06460f5402186eb0a4a02ac01384ad00860c8c004827f07aa1bac29280ab004e2cfc37781750dce1ab400091a70f22015c00d80170a52209c01281890725009e0218323001209fc1ea81750dce1ab437585250156000402b801b002e1cec013941513ca0dba013c00904fe010c19183d502ea127c012c0430646002413f83d502ea1b9c35686eb0a4a02ac0078001234e1e4402b801b074a1cec413806d0905))) (q (ReplayFast.packedGroup 5 0x6fc0e881d30021003e21580050ca604e42d2801f0d3a002c006800f04fa487c373801d037e00b40f681d3095600460a380091f76001409c85bd02a246c427d91ae801f453495b842b083200143298139003e1a74006800f0fa200b43bf87bb002217cc55f80132e8e0efca0382fe8027001409c85a50d3a002c5088a71002619ac00f880706be0c341c582070062063c0104013816603440c880a48023001434e86e7083204e400f800d100a1fe42ea821f04b60bac1df822724160bfa007c005256e10ac32981390ee61e6400788050ff217542d685af043e4884016800b00a6001409c85a5003e1a740f684ab033a4b841af83d71eba47bc52b400f8f32106400281f3003610ac3298139003e1a7400697cf005200b40f68151001e038c02d82c0801f1e643bb8773001a01f49109011040604fc25a86ef002a17c410b4005801e004c01686c533ca006c00a800b001a1b9c135864f00321efc0d1904b004e095429c82dd009a008c017824303e6222410b803b08120a1c21c8531000a401c93382e705da0bfc0c28011061e11ec0ef40239476008a00cc04d0486004c016826b0c6e1b14373867f33ca006c00a800d02a21accc9a94c71136283400c82c32cde012201dd3e90c9e07b4003800b036606e403580d301aa014c335821e804f005407c800c8027009c00d824300260132013c00b0d421974135401381da003400a8889058e270444d8a0d094a005400680f900aa5262005c00d007619440c0865502fe005402a800f0026006c0178abb048601344448177048a002c252843b1dc9004e00786a1005e04b401d8181004e05fc01794070d42049c32a80130176617495b403b805e009c09a83c5030600b2019d947140d009e013826a805f002415f8014804f002432a8027057e0e02013c17f03022aec0bd8027005e03c40d982ff018d00be328817f03022aec0138405085600340bb8203027e128c0168203001a05dc0f6823302a2140c05b402782fe060455d86550ca20204006848115660d740018313004e071c52681c0804f1a3433f85c5002a059c6a4821106d2002c2cd83e502a1003600a80270f3a1a8429b800d003e05742188033005e63dca128567240e0fc429987790dce19ac39d8007294e0db431b89b7117200ac808841702360ada017c033004e1a8400680bf035e06a400394a706da22640174033804e003401980358f3a1a8429b801f284a159c90385330dce19aca5381bf11721da2019c0270d42003406080bf006a0db4015802d33ca1b14a538899007e021432b8033024e2af400980bb05764ada01ac28b297900be12b938880570c3c350813904d6) (q (ReplayFast.packedGroup 4 0x1f4c87d828501c615a41378005003619fc346869d018a049400b40078012139400380010006002400a87b7000a006c346869d07b20cd4016815f06760af42238451281e125c01c83dc800f000400180090fa61bac373806107ba002c003840500ee125c0c0827f0079002e00480030a4a001400d87970f260f3c1b3828d01561d5cbc1400780060024356801509ca1edc0038857106200b40af833b0512111c0198aec800f0024002801b0a5214ac25f94c307b1001600080030012005407b86a1032a679411b94a70e764adc35687bb0a4a0094043808d01c6012425f84e5079a01dc0848a0b140e10142098037138e24f415e833b24e227dccb883dd046a334a000c001000700bc002869d0dd6001409c85a5003e1a74329800f001600440068007029a60dc75b8e53002601f403f984b04ea000c1878229157e17cc69c929703a60e8a006c00f0016120400640118d3a1e7429b814300d1002e00780050ca604e434e800b05ee3c0c7fa84d100560f5c607400f800a194c09c869d00161064007879d0a6e134406b802b043e0f5c17f821100ae014c05f8567006a09d4028400f800a194c007842b00260044016401380161f4c0028139003e1a74c2d801d057200a410f8097100a5f3a008c0050272007c2d2869d0ca607b425586e7001a) (ReplayFast.packedGroup 1 0x10006001c21190fb04de125c14280050dce0cac36281d31ab60312002c0010006001c991914d0846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39160 : (runProg 6 (evenMask 217) (s39160,get4 s39160 0) p39160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6507 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h87 h104 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2942 121),(R Z6833 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z3875,(R Z7546 u104 104),(R u65 Z849 65)⟩,⟨Z1498,Z5096,Z1498,Z1498⟩,⟨Z2198,(R Z5677 u124 124),Z2198,Z2198⟩⟩,⟨⟨(R u68 Z171 68),(R Z3259 u128 128),Z7057,(R u68 Z171 68)⟩,⟨Z1023,Z4290,(R Z7797 u104 104),Z1023⟩,⟨(R u64 Z1621 64),(R Z5234 u87 87),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2353,(R (R Z5860 u62 62) u124 124),Z2353,Z2353⟩⟩,⟨⟨(R u1 Z389 1),Z3530,(R (R Z7196 u80 80) u104 104),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z4642 u62 62),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1816,(R Z5387 u124 124),Z1816,Z1816⟩,⟨Z2573,(R Z6298 u80 80),Z2573,Z2573⟩⟩,⟨⟨(R u68 Z592 68),Z3707,(R (R Z7417 u80 80) u104 104),(R u68 Z592 68)⟩,⟨Z1370,(R Z4965 u15 15),Z1370,Z1370⟩,⟨Z2022,Z5541,Z2022,Z2022⟩,⟨(R u117 Z2744 117),Z6542,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2982 121),Z6893,(R u65 Z26 65)⟩,⟨Z899,(R Z4068 u15 15),Z7634,Z899⟩,⟨Z1537,Z5121,Z1537,Z1537⟩,⟨Z2228,(R Z5722 u124 124),Z2228,Z2228⟩⟩,⟨⟨(R u65 Z218 65),Z3351,Z7088,(R u65 Z218 65)⟩,⟨Z1088,Z4368,Z1088,Z1088⟩,⟨Z1680,(R (R Z5275 u62 62) u87 87),Z1680,Z1680⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5994,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨Z436,Z3568,Z7244,Z436⟩,⟨Z1282,(R (R Z4723 u62 62) u124 124),Z1282,Z1282⟩,⟨(R u68 Z1859 68),(R Z5429 u62 62),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,(R Z6342 u80 80),Z2623,Z2623⟩⟩,⟨⟨Z637,Z3735,(R Z7440 u80 80),Z637⟩,⟨Z1392,(R Z4983 u15 15),Z1392,Z1392⟩,⟨(R u57 Z2097 57),(R (R Z5584 u62 62) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2784 117),Z6614,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 Z3039 121),(R Z6938 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4150,Z7690,Z940⟩,⟨Z1562,(R Z5169 u124 124),Z1562,Z1562⟩,⟨(R Z2264 u48 48),(R Z5765 u124 124),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3413,Z7118,(R u78 Z274 78)⟩,⟨Z1122,Z4448,Z1122,Z1122⟩,⟨Z1736,Z5319,Z1736,Z1736⟩,⟨(R u112 Z2432 112),Z6125,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z514 u15 15),Z3594,Z7288,(R Z514 u15 15)⟩,⟨Z1315,(R (R Z4918 u15 15) u124 124),Z1315,Z1315⟩,⟨(R u117 Z1917 117),Z5463,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,Z6422,Z2675,Z2675⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3784,(R Z7471 u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1421,(R Z5013 u15 15),Z1421,Z1421⟩,⟨Z2143,Z5607,Z2143,Z2143⟩,⟨(R u117 Z2843 117),Z6734,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u121 (R u117 Z3148 117) 121),Z6982,(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R Z4216 u87 87),Z7713,(R u4 Z982 4)⟩,⟨(R Z1601 u87 87),(R (R Z5206 u62 62) u87 87),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2310,(R Z5805 u62 62),Z2310,Z2310⟩⟩,⟨⟨Z334,Z3473,Z7154,Z334⟩,⟨Z1155,(R Z4544 u124 124),Z1155,Z1155⟩,⟨Z1770,Z5351,Z1770,Z1770⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6202,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩⟩,⟨⟨Z546,Z3645,(R Z7347 u104 104),Z546⟩,⟨Z1339,(R Z4941 u15 15),Z1339,Z1339⟩,⟨(R Z1973 u104 104),(R Z5508 u62 62),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2726 53),Z6502,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z754 u80 80),Z3830,Z7509,(R Z754 u80 80)⟩,⟨Z1459,(R (R Z5048 u15 15) u124 124),Z1459,Z1459⟩,⟨Z2175,Z5642,Z2175,Z2175⟩,⟨(R u57 Z2924 57),(R Z6785 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2946,Z6852,(R u1 Z11 1)⟩,⟨Z864,Z3883,Z7562,Z864⟩,⟨Z1502,Z5105,Z1502,Z1502⟩,⟨Z2210,(R Z5685 u62 62),Z2210,Z2210⟩⟩,⟨⟨Z175,(R u64 Z3271 64),(R Z7070 u80 80),Z175⟩,⟨(R u53 Z1038 53),(R Z4306 u62 62),Z7812,(R u53 Z1038 53)⟩,⟨(R u64 Z1625 64),(R Z5246 u87 87),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 Z2376 112),(R Z5868 u62 62),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3538,Z7217,(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z4686 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u4 Z1825 4),(R Z5395 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2584,(R Z6306 u80 80),Z2584,Z2584⟩⟩,⟨⟨Z619,Z3715,(R Z7425 u80 80),Z619⟩,⟨Z1375,(R Z4969 u15 15),Z1375,Z1375⟩,⟨(R Z2028 u104 104),Z5551,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2749 117),Z6550,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3001 57),(R Z6902 u80 80),(R u65 Z30 65)⟩,⟨Z908,(R Z4100 u15 15),Z7639,Z908⟩,⟨(R u78 Z1542 78),Z5129,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2235,(R Z5740 u124 124),Z2235,Z2235⟩⟩,⟨⟨Z244,Z3357,Z7099,Z244⟩,⟨Z1093,(R Z4414 u62 62),Z1093,Z1093⟩,⟨(R u65 Z1698 65),(R (R Z5289 u87 87) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2393 78),Z6022,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R Z461 u14 14),Z3574,Z7250,(R Z461 u14 14)⟩,⟨Z1296,(R Z4729 u62 62),Z1296,Z1296⟩,⟨(R u53 Z1874 53),Z5435,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2645,Z6362,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z683 78),Z3741,(R (R Z7447 u80 80) u104 104),(R u78 Z683 78)⟩,⟨Z1396,(R Z4990 u15 15),Z1396,Z1396⟩,⟨(R u121 Z2112 121),Z5588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2788 117),Z6622,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3060,(R Z6943 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z952,(R Z4178 u124 124),Z7694,Z952⟩,⟨Z1571,(R Z5181 u62 62),Z1571,Z1571⟩,⟨(R u112 Z2269 112),(R Z5777 u62 62),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3422,(R Z7122 u104 104),(R Z302 u15 15)⟩,⟨Z1126,(R Z4462 u62 62),Z1126,Z1126⟩,⟨Z1746,Z5332,Z1746,Z1746⟩,⟨(R u112 Z2436 112),Z6134,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z523,Z3614,Z7308,Z523⟩,⟨Z1322,(R (R Z4922 u15 15) u87 87),Z1322,Z1322⟩,⟨Z1935,(R Z5478 u124 124),Z1935,Z1935⟩,⟨(R Z2691 u56 56),Z6449,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z742,Z3791,(R Z7484 u80 80),Z742⟩,⟨Z1426,(R (R Z5019 u15 15) u62 62),Z1426,Z1426⟩,⟨Z2154,(R Z5614 u124 124),Z2154,Z2154⟩,⟨(R u120 Z2898 120),Z6744,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3207 u128 128),(R Z6986 u104 104),(R u68 Z159 68)⟩,⟨(R u4 Z989 4),(R (R Z4244 u87 87) u124 124),(R Z7720 u104 104),(R u4 Z989 4)⟩,⟨(R Z1605 u87 87),(R Z5210 u87 87),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2321,(R Z5815 u124 124),Z2321,Z2321⟩⟩,⟨⟨(R u4 Z341 4),Z3488,(R Z7173 u80 80),(R u4 Z341 4)⟩,⟨Z1185,Z4552,Z1185,Z1185⟩,⟨Z1789,(R Z5361 u62 62),Z1789,Z1789⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6234 u80 80),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z3671,(R Z7400 u80 80),(R u4 Z555 4)⟩,⟨Z1346,(R Z4946 u15 15),Z1346,Z1346⟩,⟨Z1977,Z5513,Z1977,Z1977⟩,⟨(R u53 Z2731 53),(R Z6509 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z3839,Z7515,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1470,(R (R Z5055 u15 15) u124 124),Z1470,Z1470⟩,⟨Z2182,(R Z5651 u124 124),Z2182,Z2182⟩,⟨(R u57 Z2929 57),Z6796,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2954 57),Z6865,(R u1 Z15 1)⟩,⟨Z877,Z3887,(R Z7572 u104 104),Z877⟩,⟨Z1528,(R Z5112 u124 124),Z1528,Z1528⟩,⟨Z2217,(R Z5700 u62 62),Z2217,Z2217⟩⟩,⟨⟨(R u1 Z186 1),Z3319,(R Z7074 u80 80),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),Z4311,Z7849,(R u117 Z1058 117)⟩,⟨Z1637,(R (R Z5256 u62 62) u87 87),Z1637,Z1637⟩,⟨(R u78 Z2381 78),Z5966,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u65 Z418 65),Z3545,Z7229,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z4700 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u4 Z1833 4),(R Z5406 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2601,(R Z6314 u80 80),Z2601,Z2601⟩⟩,⟨⟨(R u78 Z627 78),Z3721,(R Z7430 u80 80),(R u78 Z627 78)⟩,⟨Z1381,(R Z4974 u15 15),Z1381,Z1381⟩,⟨(R Z2052 u48 48),(R Z5563 u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3011 57),(R Z6911 u104 104),(R u65 Z34 65)⟩,⟨Z915,(R Z4118 u15 15),Z7663,Z915⟩,⟨(R u78 Z1546 78),(R Z5145 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2239,Z5746,Z2239,Z2239⟩⟩,⟨⟨(R Z254 u14 14),Z3375,Z7107,(R Z254 u14 14)⟩,⟨Z1103,Z4422,Z1103,Z1103⟩,⟨Z1712,(R Z5302 u87 87),Z1712,Z1712⟩,⟨Z2413,Z6061,Z2413,Z2413⟩⟩,⟨⟨(R u78 Z472 78),Z3582,Z7254,(R u78 Z472 78)⟩,⟨Z1303,(R (R Z4904 u15 15) u87 87),Z1303,Z1303⟩,⟨(R u117 Z1900 117),Z5442,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,Z6385,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z687 78),Z3756,(R (R Z7455 u80 80) u104 104),(R u78 Z687 78)⟩,⟨Z1405,(R Z4996 u15 15),Z1405,Z1405⟩,⟨(R u121 Z2121 121),(R Z5595 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),(R Z6666 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3071 64),Z6952,(R u68 (R u65 Z117 65) 68)⟩,⟨Z967,(R Z4184 u62 62),Z7701,Z967⟩,⟨Z1585,(R (R Z5190 u62 62) u124 124),Z1585,Z1585⟩,⟨(R u112 Z2275 112),(R (R Z5786 u62 62) u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z309,Z3428,(R Z7131 u104 104),Z309⟩,⟨Z1135,Z4468,Z1135,Z1135⟩,⟨Z1755,Z5340,Z1755,Z1755⟩,⟨Z2442,Z6150,Z2442,Z2442⟩⟩,⟨⟨Z532,Z3632,Z7335,Z532⟩,⟨Z1328,(R (R Z4927 u15 15) u87 87),Z1328,Z1328⟩,⟨Z1942,(R Z5486 u62 62),Z1942,Z1942⟩,⟨(R u120 Z2698 120),(R Z6470 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z746,Z3800,(R Z7495 u104 104),Z746⟩,⟨(R Z1442 u124 124),(R (R Z5027 u15 15) u62 62),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2161,Z5619,Z2161,Z2161⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6756,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u64 Z3217 64),Z7018,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R Z4252 u87 87),Z7739,(R u68 Z1004 68)⟩,⟨Z1612,(R Z5222 u87 87),Z1612,Z1612⟩,⟨Z2334,Z5827,Z2334,Z2334⟩⟩,⟨⟨(R u4 Z351 4),Z3495,(R Z7182 u104 104),(R u4 Z351 4)⟩,⟨(R Z1207 u56 56),(R Z4580 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1799,(R Z5371 u62 62),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6250,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z3682,(R Z7404 u80 80),(R u4 Z563 4)⟩,⟨Z1353,(R Z4952 u15 15),Z1353,Z1353⟩,⟨Z1985,Z5522,Z1985,Z1985⟩,⟨(R u53 Z2736 53),Z6521,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z3858,Z7523,(R (R Z784 u14 14) u48 48)⟩,⟨Z1474,(R (R Z5070 u87 87) u124 124),Z1474,Z1474⟩,⟨Z2186,(R Z5661 u62 62),Z2186,Z2186⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2978 121),Z6889,(R u65 Z22 65)⟩,⟨Z887,Z3892,Z7598,Z887⟩,⟨(R u78 Z1532 78),Z5116,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2222,(R Z5707 u62 62),Z2222,Z2222⟩⟩,⟨⟨(R u65 Z208 65),Z3331,Z7083,(R u65 Z208 65)⟩,⟨(R Z1070 u87 87),Z4348,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5262 u87 87),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u112 Z2385 112),Z5986,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3550,Z7235,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z4706,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u4 Z1838 4),(R (R Z5415 u62 62) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,(R Z6329 u80 80),Z2609,Z2609⟩⟩,⟨⟨(R u78 Z632 78),Z3727,(R Z7436 u80 80),(R u78 Z632 78)⟩,⟨Z1388,(R Z4979 u15 15),Z1388,Z1388⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6594,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z3015 57),(R Z6934 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,Z4138,(R Z7674 u104 104),Z924⟩,⟨Z1555,(R Z5155 u62 62),Z1555,Z1555⟩,⟨Z2244,Z5753,Z2244,Z2244⟩⟩,⟨⟨(R u78 Z263 78),Z3384,Z7111,(R u78 Z263 78)⟩,⟨Z1114,Z4432,Z1114,Z1114⟩,⟨Z1726,(R (R Z5311 u87 87) u124 124),Z1726,Z1726⟩,⟨(R u112 Z2428 112),(R Z6078 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u78 Z485 78),Z3587,(R Z7259 u104 104),(R u78 Z485 78)⟩,⟨Z1310,(R Z4909 u15 15),Z1310,Z1310⟩,⟨(R u117 Z1909 117),Z5453,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2665,Z6409,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z697 78),Z3778,(R Z7464 u80 80),(R u78 Z697 78)⟩,⟨Z1415,(R Z5006 u15 15),Z1415,Z1415⟩,⟨(R u121 Z2128 121),Z5600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6714,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u57 (R u53 Z3122 53) 57),Z6971,(R u4 Z151 4)⟩,⟨(R u4 Z973 4),(R Z4190 u87 87),Z7708,(R u4 Z973 4)⟩,⟨Z1592,(R Z5194 u87 87),Z1592,Z1592⟩,⟨Z2295,(R Z5793 u124 124),Z2295,Z2295⟩⟩,⟨⟨Z329,Z3469,Z7143,Z329⟩,⟨Z1146,(R Z4506 u62 62),Z1146,Z1146⟩,⟨Z1763,Z5346,Z1763,Z1763⟩,⟨Z2446,Z6188,Z2446,Z2446⟩⟩,⟨⟨Z541,Z3639,Z7340,Z541⟩,⟨Z1335,(R (R Z4936 u15 15) u87 87),Z1335,Z1335⟩,⟨Z1968,Z5498,Z1968,Z1968⟩,⟨(R Z2716 u124 124),Z6494,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z750,Z3806,Z7504,Z750⟩,⟨(R Z1446 u124 124),(R Z5035 u15 15),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2167,(R Z5630 u62 62),Z2167,Z2167⟩,⟨(R u57 Z2919 57),(R Z6773 u104 104),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3237,Z7042,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z4266,Z7772,(R u68 Z1012 68)⟩,⟨(R u64 Z1616 64),(R Z5227 u87 87),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2345,(R Z5836 u124 124),Z2345,Z2345⟩⟩,⟨⟨(R u68 Z366 68),Z3503,(R Z7191 u80 80),(R u68 Z366 68)⟩,⟨Z1222,(R Z4612 u124 124),Z1222,Z1222⟩,⟨Z1808,(R Z5379 u124 124),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z3690,(R Z7411 u80 80),(R u68 Z580 68)⟩,⟨Z1364,(R Z4958 u15 15),Z1364,Z1364⟩,⟨Z2003,Z5531,Z2003,Z2003⟩,⟨(R u117 Z2740 117),Z6537,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z833,Z3862,(R Z7540 u104 104),Z833⟩,⟨Z1487,Z5080,Z1487,Z1487⟩,⟨Z2193,(R Z5669 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2937 121),Z6826,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2943 121),Z6835,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z3880,Z7548,(R u65 Z851 65)⟩,⟨Z1499,(R Z5100 u62 62),Z1499,Z1499⟩,⟨Z2202,(R Z5678 u62 62),Z2202,Z2202⟩⟩,⟨⟨(R u68 Z172 68),(R Z3260 u128 128),Z7061,(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),Z4293,Z7799,(R u53 Z1027 53)⟩,⟨(R u64 Z1622 64),(R Z5239 u87 87),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R (R (R Z2371 u14 14) u48 48) u62 62),(R Z5862 u62 62),(R (R (R Z2371 u14 14) u48 48) u62 62),(R (R (R Z2371 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3531,(R Z7198 u80 80),(R u1 Z392 1)⟩,⟨(R Z1229 u87 87),(R Z4644 u62 62),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1817,(R Z5388 u62 62),Z1817,Z1817⟩,⟨Z2576,(R Z6302 u80 80),Z2576,Z2576⟩⟩,⟨⟨(R Z595 u80 80),Z3710,(R Z7419 u80 80),(R Z595 u80 80)⟩,⟨Z1372,(R Z4966 u15 15),Z1372,Z1372⟩,⟨(R Z2024 u104 104),Z5543,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2745 117),(R Z6545 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2998 u124 124),Z6894,(R u65 Z27 65)⟩,⟨Z901,(R Z4072 u15 15),Z7635,Z901⟩,⟨(R u78 Z1538 78),(R Z5125 u62 62),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2230,(R Z5723 u62 62),Z2230,Z2230⟩⟩,⟨⟨(R u65 Z219 65),Z3352,(R Z7089 u104 104),(R u65 Z219 65)⟩,⟨Z1089,Z4372,Z1089,Z1089⟩,⟨(R u65 Z1689 65),(R Z5277 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5998,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨Z440,Z3569,Z7245,Z440⟩,⟨Z1288,(R (R Z4724 u62 62) u124 124),Z1288,Z1288⟩,⟨(R u68 Z1860 68),Z5430,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6350,Z2634,Z2634⟩⟩,⟨⟨Z639,Z3737,(R Z7441 u80 80),Z639⟩,⟨Z1393,(R Z4985 u15 15),Z1393,Z1393⟩,⟨(R u57 Z2099 57),(R Z5585 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2785 117),Z6615,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z3040 121),(R Z6939 u80 80),Z88⟩,⟨Z941,Z4158,(R Z7691 u104 104),Z941⟩,⟨Z1564,(R Z5170 u62 62),Z1564,Z1564⟩,⟨Z2266,(R Z5766 u62 62),Z2266,Z2266⟩⟩,⟨⟨Z277,Z3417,Z7119,Z277⟩,⟨Z1123,Z4449,Z1123,Z1123⟩,⟨Z1741,(R Z5325 u62 62),Z1741,Z1741⟩,⟨(R u112 Z2433 112),Z6126,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z515 u15 15),Z3595,(R Z7295 u80 80),(R Z515 u15 15)⟩,⟨Z1316,(R (R Z4919 u15 15) u62 62),Z1316,Z1316⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨Z2680,(R Z6426 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3786,(R (R Z7475 u80 80) u104 104),(R (R u78 Z702 78) u80 80)⟩,⟨Z1422,(R Z5015 u15 15),Z1422,Z1422⟩,⟨Z2147,Z5608,Z2147,Z2147⟩,⟨(R u117 Z2844 117),Z6738,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u117 Z3149 117) 121),Z6983,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R Z4230 u87 87),Z7714,(R u4 Z984 4)⟩,⟨Z1602,(R Z5207 u87 87),Z1602,Z1602⟩,⟨Z2316,(R Z5809 u62 62),Z2316,Z2316⟩⟩,⟨⟨(R u4 Z335 4),Z3475,(R Z7159 u104 104),(R u4 Z335 4)⟩,⟨Z1182,(R Z4546 u62 62),Z1182,Z1182⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨(R u112 (R (R Z2502 u80 80) u104 104) 112),(R Z6210 u104 104),(R u112 (R (R Z2502 u80 80) u104 104) 112),(R u112 (R (R Z2502 u80 80) u104 104) 112)⟩⟩,⟨⟨(R u4 Z548 4),Z3647,Z7349,(R u4 Z548 4)⟩,⟨Z1340,(R Z4942 u15 15),Z1340,Z1340⟩,⟨(R Z1974 u104 104),Z5509,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2727 53),Z6503,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z755 u80 80),Z3833,Z7512,(R Z755 u80 80)⟩,⟨Z1461,(R (R Z5049 u15 15) u62 62),Z1461,Z1461⟩,⟨Z2176,(R Z5645 u62 62),Z2176,Z2176⟩,⟨(R u57 Z2926 57),(R (R Z6787 u80 80) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2948 57),Z6856,(R u1 Z12 1)⟩,⟨Z869,Z3884,Z7568,Z869⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨Z2212,(R Z5695 u124 124),Z2212,Z2212⟩⟩,⟨⟨(R u1 Z176 1),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R Z7071 u80 80),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R Z4308 u62 62),(R Z7818 u104 104),(R u53 Z1041 53)⟩,⟨(R u64 Z1626 64),(R Z5248 u87 87),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 Z2377 112),(R (R Z5872 u62 62) u124 124),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u1 Z402 1),Z3539,(R Z7221 u104 104),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z4688 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z6309 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3716,(R Z7426 u80 80),(R (R Z620 u14 14) u15 15)⟩,⟨Z1376,(R Z4970 u15 15),Z1376,Z1376⟩,⟨Z2029,(R Z5557 u62 62),Z2029,Z2029⟩,⟨(R u117 Z2750 117),Z6553,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3002 57),Z6904,(R u65 Z31 65)⟩,⟨Z911,(R (R Z4112 u15 15) u124 124),Z7640,Z911⟩,⟨(R u78 Z1543 78),(R Z5135 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2236,(R Z5741 u62 62),Z2236,Z2236⟩⟩,⟨⟨(R Z249 u14 14),Z3359,Z7100,(R Z249 u14 14)⟩,⟨Z1098,(R Z4416 u62 62),Z1098,Z1098⟩,⟨(R u65 Z1700 65),(R (R Z5290 u62 62) u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2394 78),Z6030,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z462 u14 14),Z3575,(R Z7251 u104 104),(R Z462 u14 14)⟩,⟨Z1299,(R Z4730 u62 62),Z1299,Z1299⟩,⟨(R u53 Z1879 53),Z5437,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2646,Z6366,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z684 78),Z3749,(R Z7448 u80 80),(R u78 Z684 78)⟩,⟨Z1398,(R Z4992 u15 15),Z1398,Z1398⟩,⟨(R u121 Z2115 121),Z5589,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2789 117),Z6646,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3061,Z6947,(R u4 (R u1 Z92 1) 4)⟩,⟨Z958,(R Z4181 u62 62),Z7697,Z958⟩,⟨Z1580,Z5182,Z1580,Z1580⟩,⟨Z2270,Z5778,Z2270,Z2270⟩⟩,⟨⟨(R Z303 u15 15),Z3424,Z7124,(R Z303 u15 15)⟩,⟨Z1127,(R Z4463 u62 62),Z1127,Z1127⟩,⟨Z1749,(R Z5337 u124 124),Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z6138,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z525,Z3620,Z7313,Z525⟩,⟨Z1325,(R (R Z4923 u15 15) u87 87),Z1325,Z1325⟩,⟨Z1937,(R Z5479 u62 62),Z1937,Z1937⟩,⟨(R u120 Z2693 120),Z6450,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z743,Z3792,Z7490,Z743⟩,⟨Z1431,(R Z5020 u15 15),Z1431,Z1431⟩,⟨Z2157,(R Z5615 u62 62),Z2157,Z2157⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z6746,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3208 u128 128),Z6989,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R Z4246 u62 62) u87 87),Z7728,(R u4 Z990 4)⟩,⟨Z1606,(R (R Z5219 u87 87) u124 124),Z1606,Z1606⟩,⟨Z2322,(R Z5816 u62 62),Z2322,Z2322⟩⟩,⟨⟨(R u4 Z345 4),Z3489,Z7176,(R u4 Z345 4)⟩,⟨Z1187,Z4566,Z1187,Z1187⟩,⟨Z1790,Z5362,Z1790,Z1790⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6238,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z3674,(R Z7401 u80 80),(R u4 Z557 4)⟩,⟨Z1347,(R (R Z4949 u15 15) u124 124),Z1347,Z1347⟩,⟨Z1981,Z5516,Z1981,Z1981⟩,⟨(R u53 Z2732 53),(R Z6510 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z3840,(R Z7516 u104 104),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1471,(R (R Z5056 u15 15) u62 62),Z1471,Z1471⟩,⟨Z2183,(R Z5652 u62 62),Z2183,Z2183⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2955 57),Z6867,(R u1 Z18 1)⟩,⟨Z879,Z3889,Z7575,Z879⟩,⟨(R u78 Z1529 78),(R Z5113 u62 62),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2219,Z5701,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z202 65),Z3321,(R Z7075 u80 80),(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4312,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1643,(R Z5257 u87 87),Z1643,Z1643⟩,⟨Z2382,(R Z5970 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z421 65),Z3546,Z7230,(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z4701 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,(R Z6318 u80 80),Z2602,Z2602⟩⟩,⟨⟨(R u78 Z628 78),Z3722,(R Z7431 u80 80),(R u78 Z628 78)⟩,⟨Z1384,(R (R Z4976 u15 15) u124 124),Z1384,Z1384⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5564 u62 62),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u53 Z2759 53),(R Z6577 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z3012 57),Z6913,(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,(R Z4120 u15 15),Z7664,Z916⟩,⟨Z1548,(R Z5146 u62 62),Z1548,Z1548⟩,⟨Z2240,(R (R Z5750 u62 62) u124 124),Z2240,Z2240⟩⟩,⟨⟨(R u78 Z256 78),Z3376,Z7108,(R u78 Z256 78)⟩,⟨Z1105,Z4426,Z1105,Z1105⟩,⟨Z1717,(R (R Z5305 u62 62) u87 87),Z1717,Z1717⟩,⟨Z2415,Z6062,Z2415,Z2415⟩⟩,⟨⟨(R u78 Z473 78),Z3583,Z7255,(R u78 Z473 78)⟩,⟨Z1305,(R Z4905 u15 15),Z1305,Z1305⟩,⟨(R u117 Z1903 117),Z5444,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6394,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z688 78),Z3763,(R Z7456 u80 80),(R u78 Z688 78)⟩,⟨Z1407,(R (R Z4999 u15 15) u124 124),Z1407,Z1407⟩,⟨(R u121 Z2123 121),(R Z5596 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6677,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3072,(R Z6953 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z968 u87 87),Z4186,Z7702,(R Z968 u87 87)⟩,⟨Z1586,(R Z5191 u124 124),Z1586,Z1586⟩,⟨(R u112 Z2279 112),(R Z5787 u124 124),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z316,Z3430,Z7137,Z316⟩,⟨Z1137,Z4493,Z1137,Z1137⟩,⟨Z1760,Z5341,Z1760,Z1760⟩,⟨Z2443,Z6162,Z2443,Z2443⟩⟩,⟨⟨Z535,Z3633,Z7336,Z535⟩,⟨Z1329,(R (R Z4931 u15 15) u87 87),Z1329,Z1329⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R u120 Z2699 120),Z6473,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z747,Z3801,Z7499,Z747⟩,⟨(R Z1443 u124 124),(R Z5030 u15 15),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2163,(R Z5623 u62 62),Z2163,Z2163⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),(R Z6758 u104 104),(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3220 64),Z7020,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),Z4256,Z7744,(R u68 Z1006 68)⟩,⟨(R u64 Z1613 64),(R Z5223 u87 87),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2336,(R Z5830 u62 62),Z2336,Z2336⟩⟩,⟨⟨(R u4 Z352 4),Z3498,Z7184,(R u4 Z352 4)⟩,⟨(R Z1208 u56 56),(R Z4582 u62 62),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1802,Z5372,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6253,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z3683,(R (R Z7405 u80 80) u104 104),(R u4 Z564 4)⟩,⟨Z1358,(R Z4953 u15 15),Z1358,Z1358⟩,⟨Z1986,Z5523,Z1986,Z1986⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z811,Z3859,(R Z7525 u104 104),Z811⟩,⟨Z1476,(R (R Z5071 u62 62) u87 87),Z1476,Z1476⟩,⟨Z2187,Z5662,Z2187,Z2187⟩,⟨(R u121 Z2934 121),Z6822,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2979 121),Z6890,(R u65 Z23 65)⟩,⟨Z888,Z3954,(R Z7599 u104 104),Z888⟩,⟨Z1533,Z5117,Z1533,Z1533⟩,⟨Z2223,Z5709,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z212 65),Z3337,Z7084,(R u65 Z212 65)⟩,⟨Z1076,(R Z4360 u124 124),Z1076,Z1076⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5265 u87 87) u124 124),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u112 Z2386 112),Z5989,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3563,Z7238,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z4708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u68 Z1848 68),(R Z5416 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,(R Z6330 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z633 78),Z3729,(R Z7437 u80 80),(R u78 Z633 78)⟩,⟨Z1389,(R Z4980 u15 15),Z1389,Z1389⟩,⟨(R u57 Z2086 57),(R Z5578 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6602,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3036 121),(R Z6935 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z928,Z4139,(R Z7675 u104 104),Z928⟩,⟨Z1557,Z5156,Z1557,Z1557⟩,⟨Z2245,(R Z5759 u62 62),Z2245,Z2245⟩⟩,⟨⟨Z264,Z3385,(R Z7112 u104 104),Z264⟩,⟨Z1115,Z4438,Z1115,Z1115⟩,⟨Z1729,(R (R Z5312 u62 62) u87 87),Z1729,Z1729⟩,⟨(R u112 Z2429 112),Z6106,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z490,Z3589,(R Z7266 u104 104),Z490⟩,⟨Z1311,(R Z4912 u15 15),Z1311,Z1311⟩,⟨(R u117 Z1911 117),Z5458,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2666,Z6410,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z698 78),Z3780,(R Z7466 u80 80),(R u78 Z698 78)⟩,⟨Z1418,(R (R Z5009 u15 15) u124 124),Z1418,Z1418⟩,⟨Z2131,Z5602,Z2131,Z2131⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6716 u80 80),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u57 (R u53 Z3123 53) 57),Z6975,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z4198 u87 87),Z7709,(R u4 Z976 4)⟩,⟨Z1595,(R Z5195 u87 87),Z1595,Z1595⟩,⟨Z2299,(R Z5794 u62 62),Z2299,Z2299⟩⟩,⟨⟨(R Z330 u87 87),Z3470,Z7148,(R Z330 u87 87)⟩,⟨Z1151,(R Z4507 u62 62),Z1151,Z1151⟩,⟨Z1764,Z5347,Z1764,Z1764⟩,⟨Z2447,Z6193,Z2447,Z2447⟩⟩,⟨⟨Z543,Z3641,Z7343,Z543⟩,⟨Z1336,(R Z4938 u15 15),Z1336,Z1336⟩,⟨Z1969,(R Z5501 u62 62),Z1969,Z1969⟩,⟨(R u53 Z2722 53),Z6495,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z751,Z3808,Z7505,Z751⟩,⟨Z1447,(R (R Z5044 u15 15) u124 124),Z1447,Z1447⟩,⟨Z2171,Z5631,Z2171,Z2171⟩,⟨(R u57 Z2920 57),(R Z6779 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3256,Z7043,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),Z4274,Z7773,(R u68 Z1013 68)⟩,⟨Z1617,(R Z5229 u87 87),Z1617,Z1617⟩,⟨Z2346,(R Z5837 u62 62),Z2346,Z2346⟩⟩,⟨⟨(R u68 Z372 68),Z3505,(R Z7192 u80 80),(R u68 Z372 68)⟩,⟨(R u120 Z1223 120),(R Z4614 u62 62),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1813,(R Z5380 u62 62),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6270 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z3691,(R Z7412 u80 80),(R u68 Z581 68)⟩,⟨Z1365,(R Z4960 u15 15),Z1365,Z1365⟩,⟨Z2014,Z5536,Z2014,Z2014⟩,⟨(R u117 Z2741 117),Z6538,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3863,Z7541,(R u65 Z840 65)⟩,⟨Z1495,(R Z5085 u124 124),Z1495,Z1495⟩,⟨Z2194,(R Z5670 u62 62),Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z6829,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2944 121),Z6836,(R u1 Z8 1)⟩,⟨(R u65 Z854 65),Z3881,(R Z7553 u104 104),(R u65 Z854 65)⟩,⟨Z1500,Z5103,Z1500,Z1500⟩,⟨Z2206,Z5679,Z2206,Z2206⟩⟩,⟨⟨(R u68 Z173 68),(R Z3261 u128 128),(R Z7062 u104 104),(R u68 Z173 68)⟩,⟨(R u53 Z1030 53),(R Z4302 u124 124),Z7801,(R u53 Z1030 53)⟩,⟨Z1623,(R (R Z5244 u87 87) u124 124),Z1623,Z1623⟩,⟨(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R Z5866 u62 62) u124 124),(R (R (R Z2374 u14 14) u48 48) u62 62),(R (R (R Z2374 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R u1 Z395 1),Z3534,Z7205,(R u1 Z395 1)⟩,⟨Z1235,Z4673,Z1235,Z1235⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨Z2581,(R Z6304 u80 80),Z2581,Z2581⟩⟩,⟨⟨Z599,Z3712,(R Z7423 u80 80),Z599⟩,⟨Z1373,(R Z4967 u15 15),Z1373,Z1373⟩,⟨(R Z2026 u104 104),(R Z5549 u62 62),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2747 117),(R Z6546 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2999,(R Z6895 u104 104),(R u65 Z28 65)⟩,⟨Z903,(R Z4080 u15 15),Z7636,Z903⟩,⟨Z1539,Z5126,Z1539,Z1539⟩,⟨Z2233,(R Z5729 u124 124),Z2233,Z2233⟩⟩,⟨⟨Z225,Z3353,Z7091,Z225⟩,⟨Z1090,(R Z4410 u124 124),Z1090,Z1090⟩,⟨(R u65 Z1692 65),(R (R Z5282 u87 87) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2391,(R Z6006 u104 104),Z2391,Z2391⟩⟩,⟨⟨Z450,Z3570,Z7248,Z450⟩,⟨Z1290,(R Z4726 u124 124),Z1290,Z1290⟩,⟨(R u68 Z1864 68),Z5431,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩⟩,⟨⟨Z641,Z3738,(R Z7442 u80 80),Z641⟩,⟨Z1394,(R (R Z4988 u15 15) u124 124),Z1394,Z1394⟩,⟨(R u57 Z2100 57),(R Z5586 u62 62),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2786 117),Z6618,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z3041 121),(R (R Z6940 u80 80) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,Z4166,Z7692,Z942⟩,⟨Z1566,Z5171,Z1566,Z1566⟩,⟨(R Z2267 u48 48),Z5767,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨Z281,Z3418,Z7120,Z281⟩,⟨Z1124,(R Z4460 u124 124),Z1124,Z1124⟩,⟨Z1743,Z5326,Z1743,Z1743⟩,⟨(R u112 Z2434 112),Z6129,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z517,Z3596,(R Z7296 u80 80),Z517⟩,⟨Z1317,(R Z4920 u15 15),Z1317,Z1317⟩,⟨Z1924,(R Z5471 u62 62),Z1924,Z1924⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z703 78),Z3787,(R (R Z7476 u80 80) u104 104),(R u78 Z703 78)⟩,⟨Z1423,(R Z5016 u15 15),Z1423,Z1423⟩,⟨Z2149,Z5609,Z2149,Z2149⟩,⟨(R u117 Z2846 117),Z6739,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3205 u128 128),Z6984,(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R Z4233 u87 87),Z7715,(R u4 Z986 4)⟩,⟨(R Z1603 u87 87),(R Z5208 u87 87),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2318,Z5810,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z339 4),Z3477,(R Z7161 u104 104),(R u4 Z339 4)⟩,⟨Z1183,(R Z4547 u62 62),Z1183,Z1183⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6214,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z3649,Z7350,(R u4 Z551 4)⟩,⟨Z1341,(R Z4943 u15 15),Z1341,Z1341⟩,⟨Z1975,Z5510,Z1975,Z1975⟩,⟨(R u53 Z2728 53),Z6505,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z756 u80 80),Z3835,Z7513,(R Z756 u80 80)⟩,⟨Z1464,(R Z5050 u15 15),Z1464,Z1464⟩,⟨Z2177,Z5646,Z2177,Z2177⟩,⟨(R u57 Z2927 57),(R Z6789 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2949 57),Z6859,(R u1 Z13 1)⟩,⟨Z873,Z3885,Z7570,Z873⟩,⟨Z1511,Z5107,Z1511,Z1511⟩,⟨Z2215,(R Z5696 u62 62),Z2215,Z2215⟩⟩,⟨⟨(R u1 Z180 1),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R Z7072 u80 80),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),Z4309,(R Z7819 u104 104),(R u53 Z1043 53)⟩,⟨Z1627,(R Z5249 u87 87),Z1627,Z1627⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5914,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u1 Z404 1),Z3540,Z7227,(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),Z4692,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u4 Z1828 4),Z5403,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,(R Z6310 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3718,(R Z7427 u80 80),(R (R Z621 u14 14) u15 15)⟩,⟨Z1377,(R Z4971 u15 15),Z1377,Z1377⟩,⟨Z2031,Z5558,Z2031,Z2031⟩,⟨(R u117 Z2751 117),Z6557,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3003 57),Z6907,(R u65 Z32 65)⟩,⟨Z913,(R (R Z4114 u15 15) u62 62),Z7643,Z913⟩,⟨Z1544,(R Z5136 u62 62),Z1544,Z1544⟩,⟨Z2237,Z5742,Z2237,Z2237⟩⟩,⟨⟨(R Z250 u14 14),Z3372,(R Z7101 u104 104),(R Z250 u14 14)⟩,⟨Z1100,Z4420,Z1100,Z1100⟩,⟨(R u65 Z1703 65),(R Z5291 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,(R Z6042 u80 80),Z2401,Z2401⟩⟩,⟨⟨Z464,Z3577,Z7252,Z464⟩,⟨Z1300,(R Z4731 u62 62),Z1300,Z1300⟩,⟨(R u53 Z1885 53),(R Z5440 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2647,Z6370,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z685 78),Z3750,(R Z7450 u80 80),(R u78 Z685 78)⟩,⟨Z1401,(R Z4993 u15 15),Z1401,Z1401⟩,⟨(R u121 Z2117 121),Z5590,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2806,(R Z6654 u104 104),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3069 64),Z6948,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z964 u87 87),(R Z4182 u62 62),Z7698,(R Z964 u87 87)⟩,⟨Z1582,(R Z5185 u62 62),Z1582,Z1582⟩,⟨Z2272,(R Z5781 u62 62),Z2272,Z2272⟩⟩,⟨⟨Z304,Z3425,Z7126,Z304⟩,⟨Z1128,(R Z4464 u62 62),Z1128,Z1128⟩,⟨Z1750,(R Z5338 u62 62),Z1750,Z1750⟩,⟨Z2438,(R Z6145 u104 104),Z2438,Z2438⟩⟩,⟨⟨Z529,Z3621,Z7328,Z529⟩,⟨Z1326,(R (R Z4924 u15 15) u87 87),Z1326,Z1326⟩,⟨Z1938,Z5482,Z1938,Z1938⟩,⟨Z2695,Z6453,Z2695,Z2695⟩⟩,⟨⟨Z744,Z3794,Z7492,Z744⟩,⟨Z1432,(R Z5023 u15 15),Z1432,Z1432⟩,⟨Z2159,Z5616,Z2159,Z2159⟩,⟨(R (R u120 Z2907 120) u128 128),Z6752,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3209,Z6993,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z4248 u62 62) u87 87),Z7733,(R u68 Z999 68)⟩,⟨Z1609,(R (R Z5220 u62 62) u87 87),Z1609,Z1609⟩,⟨Z2323,(R Z5825 u124 124),Z2323,Z2323⟩⟩,⟨⟨(R u4 Z346 4),Z3491,Z7180,(R u4 Z346 4)⟩,⟨Z1190,Z4569,Z1190,Z1190⟩,⟨Z1796,Z5365,Z1796,Z1796⟩,⟨Z2507,Z6242,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z560 4),Z3675,(R Z7402 u80 80),(R u4 Z560 4)⟩,⟨Z1348,(R (R Z4950 u15 15) u62 62),Z1348,Z1348⟩,⟨Z1982,(R Z5519 u62 62),Z1982,Z1982⟩,⟨(R u53 Z2734 53),Z6514,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z3841,Z7518,(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1472,(R Z5059 u87 87),Z1472,Z1472⟩,⟨Z2184,Z5653,Z2184,Z2184⟩,⟨(R u121 Z2931 121),(R Z6812 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2956 57),(R Z6886 u80 80),(R u65 Z20 65)⟩,⟨Z882,Z3890,Z7579,Z882⟩,⟨Z1530,Z5114,Z1530,Z1530⟩,⟨Z2220,(R (R Z5705 u62 62) u124 124),Z2220,Z2220⟩⟩,⟨⟨(R u65 Z206 65),Z3323,(R (R Z7076 u80 80) u104 104),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z4320,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5259 u87 87),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u78 Z2383 78),Z5974,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z422 65),Z3547,Z7231,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z4702 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u4 Z1836 4),(R Z5410 u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,(R Z6322 u80 80),Z2607,Z2607⟩⟩,⟨⟨(R u78 Z629 78),Z3725,(R Z7434 u80 80),(R u78 Z629 78)⟩,⟨Z1386,(R (R Z4977 u15 15) u62 62),Z1386,Z1386⟩,⟨(R (R Z2055 u48 48) u56 56),Z5565,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u53 Z2760 53),(R Z6578 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z3013 57),Z6928,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z4122 u87 87),(R Z7667 u104 104),Z917⟩,⟨Z1553,Z5148,Z1553,Z1553⟩,⟨Z2241,(R Z5751 u124 124),Z2241,Z2241⟩⟩,⟨⟨Z258,Z3380,Z7109,Z258⟩,⟨Z1108,Z4428,Z1108,Z1108⟩,⟨Z1720,(R Z5306 u87 87),Z1720,Z1720⟩,⟨Z2418,Z6066,Z2418,Z2418⟩⟩,⟨⟨(R u78 Z478 78),Z3585,Z7257,(R u78 Z478 78)⟩,⟨Z1308,(R Z4907 u15 15),Z1308,Z1308⟩,⟨(R u117 Z1905 117),Z5445,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6402,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z695 78),Z3775,(R Z7461 u80 80),(R u78 Z695 78)⟩,⟨Z1409,(R (R Z5000 u15 15) u62 62),Z1409,Z1409⟩,⟨(R u121 Z2125 121),Z5597,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6682,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3076,Z6962,(R u4 Z144 4)⟩,⟨(R Z969 u87 87),Z4187,Z7703,(R Z969 u87 87)⟩,⟨Z1589,(R Z5192 u62 62),Z1589,Z1589⟩,⟨(R u112 Z2281 112),(R Z5788 u62 62),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨Z322,Z3441,Z7138,Z322⟩,⟨Z1139,(R Z4502 u124 124),Z1139,Z1139⟩,⟨Z1761,Z5342,Z1761,Z1761⟩,⟨Z2444,(R Z6174 u80 80),Z2444,Z2444⟩⟩,⟨⟨Z538,Z3635,(R Z7337 u104 104),Z538⟩,⟨Z1330,(R (R (R Z4934 u15 15) u87 87) u124 124),Z1330,Z1330⟩,⟨Z1949,(R Z5496 u124 124),Z1949,Z1949⟩,⟨(R u120 Z2704 120),Z6481,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z748,Z3803,Z7501,Z748⟩,⟨(R Z1444 u124 124),(R (R Z5033 u15 15) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2164,Z5626,Z2164,Z2164⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z6760,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3221 64),(R Z7023 u104 104),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z4263,Z7745,(R u68 Z1008 68)⟩,⟨Z1614,(R Z5225 u87 87),Z1614,Z1614⟩,⟨Z2342,Z5831,Z2342,Z2342⟩⟩,⟨⟨(R u4 Z353 4),Z3500,(R Z7189 u80 80),(R u4 Z353 4)⟩,⟨Z1219,(R Z4584 u62 62),Z1219,Z1219⟩,⟨Z1803,Z5373,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6254,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z3684,(R Z7407 u80 80),(R u4 Z566 4)⟩,⟨Z1359,(R Z4954 u15 15),Z1359,Z1359⟩,⟨Z1995,(R Z5529 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2738 117),Z6533,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3860,(R Z7533 u104 104),(R u1 Z814 1)⟩,⟨Z1479,(R Z5072 u87 87),Z1479,Z1479⟩,⟨Z2188,Z5663,Z2188,Z2188⟩,⟨(R u121 Z2935 121),(R Z6823 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z2980 121),Z6891,(R u65 Z24 65)⟩,⟨Z895,(R Z3966 u62 62),(R Z7619 u104 104),Z895⟩,⟨(R u78 Z1534 78),Z5118,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2224,(R Z5715 u62 62),Z2224,Z2224⟩⟩,⟨⟨(R u65 Z213 65),Z3339,Z7086,(R u65 Z213 65)⟩,⟨Z1082,(R Z4362 u62 62),Z1082,Z1082⟩,⟨Z1659,(R (R Z5266 u62 62) u87 87),Z1659,Z1659⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5990,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3564,Z7239,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z4721 u62 62) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u68 Z1853 68),(R Z5417 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2621,(R Z6333 u80 80),Z2621,Z2621⟩⟩,⟨⟨(R u78 Z634 78),Z3730,(R (R Z7438 u80 80) u104 104),(R u78 Z634 78)⟩,⟨Z1390,(R Z4981 u15 15),Z1390,Z1390⟩,⟨(R u57 Z2089 57),(R Z5579 u62 62),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6606 u104 104),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z3037 121),(R Z6936 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,Z4140,Z7688,Z935⟩,⟨Z1558,Z5157,Z1558,Z1558⟩,⟨Z2246,Z5760,Z2246,Z2246⟩⟩,⟨⟨(R u78 Z268 78),Z3390,Z7114,(R u78 Z268 78)⟩,⟨Z1116,Z4446,Z1116,Z1116⟩,⟨Z1734,Z5314,Z1734,Z1734⟩,⟨(R u112 Z2430 112),(R Z6110 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z493,Z3591,Z7268,Z493⟩,⟨Z1312,(R Z4913 u15 15),Z1312,Z1312⟩,⟨(R u117 Z1913 117),(R Z5461 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2668,Z6414,Z2668,Z2668⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3782,(R (R Z7468 u80 80) u104 104),(R (R u78 Z699 78) u80 80)⟩,⟨Z1419,(R (R Z5010 u15 15) u62 62),Z1419,Z1419⟩,⟨Z2136,(R Z5605 u124 124),Z2136,Z2136⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6725 u104 104),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 (R u117 Z3136 117) 121),(R Z6976 u104 104),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R Z4202 u87 87),Z7710,(R u4 Z978 4)⟩,⟨Z1598,(R Z5200 u87 87),Z1598,Z1598⟩,⟨Z2302,Z5795,Z2302,Z2302⟩⟩,⟨⟨(R Z332 u87 87),Z3471,Z7150,(R Z332 u87 87)⟩,⟨Z1152,Z4509,Z1152,Z1152⟩,⟨Z1765,(R Z5349 u124 124),Z1765,Z1765⟩,⟨Z2453,Z6194,Z2453,Z2453⟩⟩,⟨⟨Z544,Z3642,Z7344,Z544⟩,⟨Z1337,(R Z4939 u15 15),Z1337,Z1337⟩,⟨(R Z1971 u104 104),(R (R Z5506 u62 62) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2723 53),Z6497,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z752 u80 80),Z3809,(R Z7506 u104 104),(R Z752 u80 80)⟩,⟨Z1450,(R (R Z5045 u15 15) u62 62),Z1450,Z1450⟩,⟨Z2173,(R Z5640 u124 124),Z2173,Z2173⟩,⟨(R u57 Z2921 57),(R Z6781 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3257,(R Z7047 u104 104),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z4276,(R Z7776 u104 104),(R u68 Z1015 68)⟩,⟨Z1618,(R (R Z5232 u87 87) u124 124),Z1618,Z1618⟩,⟨Z2347,(R Z5855 u62 62),Z2347,Z2347⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z3506,(R Z7193 u80 80),(R (R Z384 u80 80) u104 104)⟩,⟨(R u120 Z1224 120),(R Z4616 u62 62),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1814,Z5381,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6286,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z3692,(R Z7413 u80 80),(R u68 Z586 68)⟩,⟨Z1367,(R (R Z4963 u15 15) u124 124),Z1367,Z1367⟩,⟨Z2020,(R Z5539 u124 124),Z2020,Z2020⟩,⟨(R u117 Z2742 117),Z6539,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3866,Z7542,(R u65 Z843 65)⟩,⟨Z1496,(R Z5086 u62 62),Z1496,Z1496⟩,⟨Z2195,Z5671,Z2195,Z2195⟩,⟨(R u121 Z2939 121),Z6830,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2945 121),Z6839,(R u1 Z9 1)⟩,⟨Z859,Z3882,Z7561,Z859⟩,⟨Z1501,Z5104,Z1501,Z1501⟩,⟨Z2207,(R Z5684 u124 124),Z2207,Z2207⟩⟩,⟨⟨(R u68 Z174 68),Z3263,(R Z7068 u80 80),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4304 u124 124),(R Z7806 u104 104),(R u53 Z1032 53)⟩,⟨(R u64 Z1624 64),(R (R Z5245 u62 62) u87 87),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2375 112),(R Z5867 u124 124),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3536,(R Z7209 u104 104),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),(R Z4682 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u4 Z1822 4),(R Z5394 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,(R Z6305 u80 80),Z2582,Z2582⟩⟩,⟨⟨Z618,Z3713,(R Z7424 u80 80),Z618⟩,⟨Z1374,(R Z4968 u15 15),Z1374,Z1374⟩,⟨(R Z2027 u104 104),Z5550,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2748 117),Z6549,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3000 57),Z6897,(R u65 Z29 65)⟩,⟨Z905,(R Z4092 u15 15),(R Z7637 u104 104),Z905⟩,⟨(R u78 Z1540 78),Z5128,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2234,(R Z5730 u62 62),Z2234,Z2234⟩⟩,⟨⟨Z228,Z3355,Z7093,Z228⟩,⟨Z1091,(R Z4412 u124 124),Z1091,Z1091⟩,⟨(R u65 Z1694 65),(R (R Z5283 u62 62) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2392 78),Z6010,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z456,Z3572,Z7249,Z456⟩,⟨Z1291,(R Z4728 u124 124),Z1291,Z1291⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨Z2639,Z6361,Z2639,Z2639⟩⟩,⟨⟨Z651,Z3739,(R Z7444 u80 80),Z651⟩,⟨Z1395,(R (R Z4989 u15 15) u62 62),Z1395,Z1395⟩,⟨(R u57 Z2102 57),Z5587,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2787 117),Z6621,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3050 u124 124),(R Z6942 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z943,Z4169,Z7693,Z943⟩,⟨Z1568,(R Z5180 u124 124),Z1568,Z1568⟩,⟨(R Z2268 u48 48),(R Z5776 u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨Z291,Z3420,Z7121,Z291⟩,⟨Z1125,(R Z4461 u62 62),Z1125,Z1125⟩,⟨Z1744,Z5327,Z1744,Z1744⟩,⟨(R u112 Z2435 112),Z6130,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z518 u15 15),Z3613,(R (R Z7301 u80 80) u104 104),(R Z518 u15 15)⟩,⟨Z1319,(R (R Z4921 u15 15) u87 87),Z1319,Z1319⟩,⟨Z1931,Z5475,Z1931,Z1931⟩,⟨Z2690,Z6442,Z2690,Z2690⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3789,(R (R Z7477 u80 80) u104 104),(R (R u78 Z704 78) u80 80)⟩,⟨Z1425,(R (R Z5018 u15 15) u124 124),Z1425,Z1425⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨(R u120 Z2892 120),Z6740,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3206 u128 128),Z6985,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),(R (R Z4242 u87 87) u124 124),(R Z7719 u104 104),(R u4 Z987 4)⟩,⟨(R Z1604 u87 87),(R Z5209 u87 87),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2320,(R (R Z5814 u62 62) u124 124),Z2320,Z2320⟩⟩,⟨⟨(R u4 Z340 4),Z3481,Z7168,(R u4 Z340 4)⟩,⟨Z1184,(R Z4548 u62 62),Z1184,Z1184⟩,⟨Z1788,(R Z5360 u124 124),Z1788,Z1788⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),Z6226,(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z3651,(R Z7399 u80 80),(R u4 Z554 4)⟩,⟨Z1344,(R Z4944 u15 15),Z1344,Z1344⟩,⟨(R Z1976 u104 104),Z5511,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2729 53),Z6507,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z3837,Z7514,(R (R Z779 u14 14) u15 15)⟩,⟨Z1469,(R (R (R Z5054 u15 15) u62 62) u124 124),Z1469,Z1469⟩,⟨Z2178,(R (R Z5650 u62 62) u124 124),Z2178,Z2178⟩,⟨(R u57 Z2928 57),Z6794,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z2950 57),Z6861,(R u1 Z14 1)⟩,⟨Z875,Z3886,Z7571,Z875⟩,⟨Z1527,Z5109,Z1527,Z1527⟩,⟨Z2216,Z5697,Z2216,Z2216⟩⟩,⟨⟨(R u1 Z181 1),Z3317,(R Z7073 u80 80),(R u1 Z181 1)⟩,⟨(R u117 Z1056 117),Z4310,(R Z7821 u104 104),(R u117 Z1056 117)⟩,⟨Z1634,(R (R Z5255 u87 87) u124 124),Z1634,Z1634⟩,⟨Z2379,Z5958,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z415 65),Z3543,Z7228,(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z4697 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u4 Z1831 4),(R Z5405 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2600,(R Z6313 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u78 Z626 78),Z3719,(R (R Z7428 u80 80) u104 104),(R u78 Z626 78)⟩,⟨Z1379,(R Z4973 u15 15),Z1379,Z1379⟩,⟨(R (R Z2051 u48 48) u56 56),Z5560,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3010 57),Z6910,(R u65 Z33 65)⟩,⟨Z914,(R (R Z4116 u15 15) u62 62),(R Z7661 u104 104),Z914⟩,⟨(R u78 Z1545 78),Z5137,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2238,(R Z5745 u62 62),Z2238,Z2238⟩⟩,⟨⟨(R Z253 u14 14),Z3373,Z7103,(R Z253 u14 14)⟩,⟨Z1101,Z4421,Z1101,Z1101⟩,⟨Z1706,(R (R Z5301 u62 62) u87 87),Z1706,Z1706⟩,⟨Z2412,Z6050,Z2412,Z2412⟩⟩,⟨⟨(R Z466 u14 14),Z3579,Z7253,(R Z466 u14 14)⟩,⟨Z1302,(R Z4732 u62 62),Z1302,Z1302⟩,⟨(R u53 Z1891 53),(R Z5441 u62 62),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2648,(R Z6378 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z686 78),Z3753,(R Z7454 u80 80),(R u78 Z686 78)⟩,⟨Z1404,(R Z4994 u15 15),Z1404,Z1404⟩,⟨(R u121 Z2119 121),Z5592,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2817 53),(R Z6662 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3070 64),Z6951,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z966 u87 87),(R Z4183 u62 62),(R Z7699 u104 104),(R Z966 u87 87)⟩,⟨Z1583,Z5186,Z1583,Z1583⟩,⟨(R u112 Z2273 112),Z5782,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R Z306 u15 15),Z3427,Z7128,(R Z306 u15 15)⟩,⟨Z1134,Z4466,Z1134,Z1134⟩,⟨Z1752,Z5339,Z1752,Z1752⟩,⟨Z2440,(R Z6146 u104 104),Z2440,Z2440⟩⟩,⟨⟨Z531,Z3629,Z7332,Z531⟩,⟨Z1327,(R (R Z4925 u15 15) u87 87),Z1327,Z1327⟩,⟨Z1939,(R Z5485 u124 124),Z1939,Z1939⟩,⟨Z2696,Z6462,Z2696,Z2696⟩⟩,⟨⟨Z745,Z3799,Z7494,Z745⟩,⟨Z1441,(R (R Z5026 u15 15) u124 124),Z1441,Z1441⟩,⟨Z2160,Z5617,Z2160,Z2160⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6754,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3211,Z7017,(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z4250 u87 87),(R Z7735 u104 104),(R u68 Z1002 68)⟩,⟨Z1611,(R Z5221 u87 87),Z1611,Z1611⟩,⟨Z2325,(R Z5826 u62 62),Z2325,Z2325⟩⟩,⟨⟨(R u4 Z347 4),Z3493,Z7181,(R u4 Z347 4)⟩,⟨(R Z1205 u56 56),Z4572,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1797,(R Z5370 u124 124),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6245,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z3677,(R Z7403 u80 80),(R u4 Z561 4)⟩,⟨Z1349,(R Z4951 u15 15),Z1349,Z1349⟩,⟨Z1984,Z5520,Z1984,Z1984⟩,⟨(R u53 Z2735 53),Z6517,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z3854,Z7522,(R (R Z783 u15 15) u48 48)⟩,⟨Z1473,(R Z5065 u87 87),Z1473,Z1473⟩,⟨Z2185,(R Z5660 u124 124),Z2185,Z2185⟩,⟨(R u121 Z2932 121),Z6818,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2977 121),Z6887,(R u65 Z21 65)⟩,⟨Z885,Z3891,(R Z7582 u104 104),Z885⟩,⟨Z1531,Z5115,Z1531,Z1531⟩,⟨Z2221,(R Z5706 u124 124),Z2221,Z2221⟩⟩,⟨⟨(R u65 Z207 65),Z3325,(R Z7078 u80 80),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),Z4346,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5260 u87 87),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u78 Z2384 78),Z5978,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u65 Z424 65),Z3548,(R Z7232 u104 104),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z4704 u62 62),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u4 Z1837 4),Z5411,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,(R (R Z6326 u80 80) u104 104),Z2608,Z2608⟩⟩,⟨⟨(R u78 Z631 78),Z3726,(R Z7435 u80 80),(R u78 Z631 78)⟩,⟨Z1387,(R Z4978 u15 15),Z1387,Z1387⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5575 u62 62),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u53 Z2763 53),Z6582,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z3014 57),(R Z6932 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,Z4132,Z7670,Z922⟩,⟨Z1554,Z5151,Z1554,Z1554⟩,⟨Z2242,(R Z5752 u62 62),Z2242,Z2242⟩⟩,⟨⟨(R u78 Z262 78),Z3382,Z7110,(R u78 Z262 78)⟩,⟨Z1113,Z4430,Z1113,Z1113⟩,⟨Z1724,(R (R (R Z5310 u62 62) u87 87) u124 124),Z1724,Z1724⟩,⟨(R (R Z2426 u15 15) u48 48),Z6070,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u78 Z479 78),Z3586,Z7258,(R u78 Z479 78)⟩,⟨Z1309,(R Z4908 u15 15),Z1309,Z1309⟩,⟨(R u117 Z1907 117),(R Z5452 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z6406,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z696 78),Z3776,(R (R Z7462 u80 80) u104 104),(R u78 Z696 78)⟩,⟨Z1410,(R Z5001 u15 15),Z1410,Z1410⟩,⟨(R u121 Z2126 121),Z5598,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6694,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u57 (R u53 Z3116 53) 57),Z6968,(R u4 Z146 4)⟩,⟨Z970,Z4188,(R Z7706 u104 104),Z970⟩,⟨Z1591,(R Z5193 u87 87),Z1591,Z1591⟩,⟨(R Z2292 u124 124),Z5790,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z328 u87 87),Z3446,(R Z7139 u104 104),(R Z328 u87 87)⟩,⟨Z1140,(R Z4505 u62 62),Z1140,Z1140⟩,⟨Z1762,Z5344,Z1762,Z1762⟩,⟨Z2445,Z6182,Z2445,Z2445⟩⟩,⟨⟨Z540,Z3637,Z7339,Z540⟩,⟨Z1334,(R (R (R Z4935 u15 15) u62 62) u87 87),Z1334,Z1334⟩,⟨Z1957,(R Z5497 u62 62),Z1957,Z1957⟩,⟨(R u120 Z2705 120),Z6493,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z749,Z3805,Z7502,Z749⟩,⟨(R Z1445 u124 124),(R (R Z5034 u15 15) u62 62),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2166,(R Z5629 u124 124),Z2166,Z2166⟩,⟨(R u57 Z2917 57),Z6767,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3228,(R Z7038 u80 80),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z4264,Z7746,(R u68 Z1010 68)⟩,⟨(R u64 Z1615 64),(R Z5226 u87 87),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2344,(R (R Z5835 u62 62) u124 124),Z2344,Z2344⟩⟩,⟨⟨(R u68 Z361 68),Z3501,(R Z7190 u80 80),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),Z4587,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1805,Z5376,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6258,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z3689,(R Z7409 u80 80),(R u68 Z574 68)⟩,⟨Z1363,(R Z4957 u15 15),Z1363,Z1363⟩,⟨Z1998,(R Z5530 u62 62),Z1998,Z1998⟩,⟨(R u117 Z2739 117),Z6534,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z817 1),Z3861,Z7537,(R u1 Z817 1)⟩,⟨Z1485,Z5075,Z1485,Z1485⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z6825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2981 121),Z6892,(R u65 Z25 65)⟩,⟨Z897,(R Z4062 u15 15),Z7633,Z897⟩,⟨(R u78 Z1536 78),Z5119,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2225,Z5716,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z214 65),Z3341,Z7087,(R u65 Z214 65)⟩,⟨Z1087,(R Z4364 u62 62),Z1087,Z1087⟩,⟨(R u1 Z1663 1),(R Z5269 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2388 112),Z5993,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3566,(R Z7242 u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z4722 u62 62) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u68 Z1854 68),Z5418,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2622,(R Z6334 u80 80),Z2622,Z2622⟩⟩,⟨⟨(R u78 Z635 78),Z3733,(R Z7439 u80 80),(R u78 Z635 78)⟩,⟨Z1391,(R Z4982 u15 15),Z1391,Z1391⟩,⟨(R u57 Z2095 57),Z5580,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6610,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z3038 121),(R Z6937 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,Z4142,Z7689,Z938⟩,⟨Z1560,(R Z5163 u62 62),Z1560,Z1560⟩,⟨Z2258,Z5763,Z2258,Z2258⟩⟩,⟨⟨(R u78 Z269 78),Z3412,Z7115,(R u78 Z269 78)⟩,⟨Z1119,Z4447,Z1119,Z1119⟩,⟨Z1735,Z5316,Z1735,Z1735⟩,⟨(R u112 Z2431 112),Z6114,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z509,Z3593,(R Z7279 u104 104),Z509⟩,⟨Z1313,(R Z4915 u15 15),Z1313,Z1313⟩,⟨(R u117 Z1914 117),(R Z5462 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z6418,Z2674,Z2674⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3783,(R Z7470 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1420,(R Z5012 u15 15),Z1420,Z1420⟩,⟨Z2140,(R Z5606 u62 62),Z2140,Z2140⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6733 u80 80),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 (R u117 Z3142 117) 121),Z6979,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R Z4204 u87 87),(R Z7712 u104 104),(R u4 Z980 4)⟩,⟨(R Z1600 u87 87),(R Z5202 u87 87),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2308,Z5802,Z2308,Z2308⟩⟩,⟨⟨(R Z333 u87 87),Z3472,(R Z7152 u104 104),(R Z333 u87 87)⟩,⟨Z1153,Z4511,Z1153,Z1153⟩,⟨Z1766,(R Z5350 u62 62),Z1766,Z1766⟩,⟨(R u112 Z2481 112),Z6196,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z545,Z3644,Z7346,Z545⟩,⟨Z1338,(R Z4940 u15 15),Z1338,Z1338⟩,⟨(R Z1972 u104 104),(R Z5507 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2725 53),Z6498,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z753 u80 80),Z3823,Z7508,(R Z753 u80 80)⟩,⟨Z1453,(R Z5046 u15 15),Z1453,Z1453⟩,⟨Z2174,(R Z5641 u62 62),Z2174,Z2174⟩,⟨(R u57 Z2922 57),(R Z6782 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3258 u128 128),Z7056,(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z4282,(R Z7783 u104 104),(R u68 Z1016 68)⟩,⟨(R u64 Z1619 64),(R (R Z5233 u62 62) u87 87),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2348,Z5856,Z2348,Z2348⟩⟩,⟨⟨Z387,Z3527,(R Z7194 u80 80),Z387⟩,⟨(R u120 Z1226 120),Z4629,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1815,Z5382,Z1815,Z1815⟩,⟨Z2560,(R Z6294 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z587 68),Z3696,(R Z7414 u80 80),(R u68 Z587 68)⟩,⟨Z1368,(R (R Z4964 u15 15) u62 62),Z1368,Z1368⟩,⟨Z2021,(R Z5540 u62 62),Z2021,Z2021⟩,⟨(R u117 Z2743 117),Z6541,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3868,Z7544,(R u65 Z845 65)⟩,⟨Z1497,Z5087,Z1497,Z1497⟩,⟨Z2196,Z5675,Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z6831,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39160 ok39160)
