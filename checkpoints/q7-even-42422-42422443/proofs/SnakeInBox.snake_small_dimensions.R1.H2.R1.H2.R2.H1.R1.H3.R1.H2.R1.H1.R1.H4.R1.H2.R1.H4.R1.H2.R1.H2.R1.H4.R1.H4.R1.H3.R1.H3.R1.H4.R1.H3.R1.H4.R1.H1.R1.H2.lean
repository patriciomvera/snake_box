import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24678 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 7822338320538517733428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1022438072698765348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 8191237158922709663770) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 125356808634426) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966988943) (lf 5682272791614206427148) (lf 14966988943) (lf 14966988943)) (node (lf 16980484325) (lf 7674737344151785357360) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 13690830855) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 119860995244116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8559964868217642598414) (lf 48934106488855) (lf 48934106488855)) (lf 7852564565)) (node (node (lf 14832377997) (lf 116559775957036) (lf 14832377997) (lf 14832377997)) (node (lf 4228341807) (lf 1022399588314824718) (lf 4228341807) (lf 4228341807)) (node (lf 139103053717709) (lf 8191345242015231868948) (lf 139103053717709) (lf 139103053717709)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1022425978875985968) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 8560081971703559094304) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887652990688889487364) (lf 1026915279751708679) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 864788446778294416) (lf 8043735284817523802176) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712333) (lf 7674566187574735667212) (lf 1712333) (lf 1712333)) (node (lf 1958119) (lf 8560280143281303289912) (lf 1958119) (lf 1958119))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974313) (lf 125358687682646) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 8117288046444081840142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986667575)) (node (node (lf 6375858209) (lf 138550008840236) (lf 6375858209) (lf 6375858209)) (node (lf 139650796044470) (lf 1022401787740766228) (lf 139650796044470) (lf 139650796044470)) (node (lf 14967087313) (lf 7674566193072293806102) (lf 14967087313) (lf 14967087313)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 116560447045686) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022435875822960708) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 8191327234213792120864) (lf 614443) (lf 614443))) (node (node (lf 2214731789) (lf 864790088797028359) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 126456722931776) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 7674674273965792755724) (lf 14295916739) (lf 14295916739)) (lf 1085498367919390896)) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 8191237152325639897102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2072701)) (node (node (lf 4362346521) (lf 981890277923356718) (lf 4362346521) (lf 4362346521)) (node (lf 106115691323553) (lf 1022424877619511318) (lf 106115691323553) (lf 106115691323553)) (node (lf 843875) (lf 7231979443291280621590) (lf 843875) (lf 843875)) (lf 3522861))) (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 11879686309) (lf 9371810782835944980538) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947084) (lf 1022439175968505948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 8191291207615796346916) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 1080969471201902599) (lf 1204243) (lf 1204243)) (node (lf 65425170178103) (lf 8855419052257054507084) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311307530437) (lf 6124985643284297842702) (lf 119311307530437) (lf 119311307530437)) (lf 2007219)) (node (node (lf 14698373275) (lf 1135001672419229740) (lf 14698373275) (lf 14698373275)) (node (lf 2072757) (lf 1022398488668962828) (lf 2072757) (lf 2072757)) (node (lf 1567303803656110156) (lf 7231862348601457147924) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 8523849793)) (node (node (lf 88253503491431971867082756) (lf 1144034160575987758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 1022407286104293408) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 6789122479731647971354) (lf 130307497435301) (lf 130307497435301)) (lf 3211577)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 9371864822732938641460) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430036163) (lf 1022418281623388198) (lf 14430036163) (lf 14430036163)) (node (lf 9076870067985174806694) (lf 8117540254620284813338) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 131953878499386) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040648847) (lf 7305586270103599759372) (lf 16040648847) (lf 16040648847)) (node (lf 16980484269) (lf 8560280138883256778800) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 981901276059746388) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 9298185950421209350228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 7010456380421731205134) (lf 119311441748167) (lf 119311441748167)) (lf 16980549845)) (node (node (lf 1810581) (lf 9298122878036193493036) (lf 1810581) (lf 1810581)) (node (lf 69823216672815) (lf 1022408384407977998) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376087639) (lf 7010456384819777716246) (lf 6376087639) (lf 6376087639)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3178841) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 9372080995515052818484) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022439173015715888) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 7231979448788838760480) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11610988683) (lf 1144008872278605868) (lf 11610988683) (lf 11610988683)) (node (lf 1080969475564830864) (lf 8855401031261475225664) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1974481) (lf 7231862344203410636812) (lf 1974481) (lf 1974481)) (node (lf 7584161841) (lf 8191291225207982391364) (lf 7584161841) (lf 7584161841))) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1549287205854838808) (lf 8117360104038119899150) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 17114783927)) (node (node (lf 4228079631) (lf 12080021550) (lf 4228079631) (lf 4228079631)) (node (lf 35738356162593) (lf 1022413882368851988) (lf 35738356162593) (lf 35738356162593)) (node (lf 14966988961) (lf 8560009908611962896406) (lf 14966988961) (lf 14966988961)) (lf 3424547))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 9371909859828724056118) (lf 12550774955) (lf 12550774955)) (node (lf 1794251) (lf 1022431477910601798) (lf 1794251) (lf 1794251)) (node (lf 2056429) (lf 6789149506826970382372) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 1080963975053443126) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7674728317161321299980) (lf 14430134419) (lf 14430134419)) (lf 958515)) (node (node (lf 14563877013) (lf 1135039056553410672) (lf 14563877013) (lf 14563877013)) (node (lf 12953542837) (lf 9372026978707803340900) (lf 12953542837) (lf 12953542837)) (node (lf 122610245066907) (lf 8191345238716696985614) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 1319057) (lf 1144019866924613678) (lf 1319057) (lf 1319057)) (node (lf 869299194036617376) (lf 1022438071759241238) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892579) (lf 7674728322658879438870) (lf 1892579) (lf 1892579)) (lf 3506479))) (node (node (node (lf 1646727) (lf 3482023) (lf 1646727) (lf 1646727)) (node (lf 11611185293) (lf 9298077849736501100602) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 5682236762817187397644) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 7674638259462424887334) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 12885426183) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 126457528238156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 5682272792713718054926) (lf 134704738771141) (lf 134704738771141)) (lf 2023603)) (node (node (lf 10805797013) (lf 102266124582956) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 1022407284762116108) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 7674638249566820237332) (lf 1810651) (lf 1810651)) (lf 3162371)) (node (node (lf 125905424130211) (lf 16107044910) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289283) (lf 1022421579755667488) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 8117288053041151606810) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 1035927981128999046) (lf 117659824472116) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 8191093047033168429088) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 7822338327135587500096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071978771065159822) (lf 5903651734897633214476) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 8191210153817619808312) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295670933) (lf 1135023663390621780) (lf 14295670933) (lf 14295670933)) (node (lf 31339772813353) (lf 138552693194836) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 8191048001141289992206) (lf 119311441649815) (lf 119311441649815)) (lf 16443416757)) (node (node (lf 2214813711) (lf 9298140892434703007788) (lf 2214813711) (lf 2214813711)) (node (lf 140200686117051) (lf 1022424877082640398) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827035) (lf 8191048005539336503318) (lf 1827035) (lf 1827035)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3293529) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 9371783759039157452854) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1022431476971077688) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 7305793446681575456800) (lf 893003) (lf 893003))) (node (node (lf 7527046280383705464964) (lf 131948911902727) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8855419045659984740416) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 7010555458514021908492) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 8191345275000580702288) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 1035953267681312868) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495894168) (lf 125358956118106) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564384921) (lf 8117396132835138928654) (lf 14564384921) (lf 14564384921)) (lf 1024123)) (node (node (lf 6375530511) (lf 12214255662) (lf 6375530511) (lf 6375530511)) (node (lf 4362543137) (lf 1022431474555158548) (lf 4362543137) (lf 4362543137)) (node (lf 14564335777) (lf 7674638250666331865110) (lf 14564335777) (lf 14564335777)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 1044959921408114758) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056431) (lf 7305739405685070168100) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 1080966172666970119) (lf 11879456911) (lf 11879456911)) (node (lf 11363716796102272647188) (lf 9372081002112122585152) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 8117459182130410602508) (lf 1744981) (lf 1744981)) (lf 811091)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 1532077) (lf 131956831289446) (lf 1532077) (lf 1532077)) (node (lf 9224371956933029609626) (lf 6789077440436839301140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204310388927)) (node (node (lf 87650737709102135901454371) (lf 14227767342) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 1022405086678351898) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 8191246163922941165590) (lf 59930430971941) (lf 59930430971941)) (lf 3375413))) (node (node (node (lf 1646725) (lf 3473779) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 9298113878533520130106) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 7231763265011608305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 8191183122324250886182) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 1144019867529101376) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 6789077437138304417806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859795)) (node (node (lf 14832328853) (lf 8855301941074556616748) (lf 14832328853) (lf 14832328853)) (node (lf 4362592311) (lf 1022424876948422668) (lf 4362592311) (lf 4362592311)) (node (lf 14832853197) (lf 8560081965106489327636) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 1144052852273938478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 1022435873407041568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 8117360110635189665818) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 125356405981236) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1044959919260631078) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 8560036935707285307424) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 8191048000041778364428) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 8191237175415384080440) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 1035945571099918422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 119861129461846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571270) (lf 7010483402019495477262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800663)) (node (node (lf 4228128791) (lf 9371981911925203976236) (lf 4228128791) (lf 4228128791)) (node (lf 1144019871287689398) (lf 1022438071222370318) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2089183) (lf 6789122477532624715798) (lf 2089183) (lf 2089183)) (lf 3359007))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 9371810780636921724982) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 999903577525436478) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 8560172043696106668064) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 376839) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 8191147079233580695564) (lf 6107603027) (lf 6107603027)) (lf 132506789224625)) (node (node (lf 3825475609) (lf 1135032459483644004) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 9372026973210245202010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 8117423154432903200782) (lf 1794139) (lf 1794139)) (lf 2072827)) (node (node (lf 10551960982613844508686) (lf 981886979388424238) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12953575601) (lf 1022401787874983958) (lf 12953575601) (lf 12953575601)) (node (lf 122060556337312) (lf 8560081966206000955414) (lf 122060556337312) (lf 122060556337312)) (lf 3309863))) (node (node (node (lf 598033) (lf 3539303) (lf 598033) (lf 598033)) (node (lf 11068532859376786292772) (lf 7896071256936496496698) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 1044959922079203408) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 7674728330355460833316) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 1144016568389681159) (lf 14026940557) (lf 14026940557)) (node (lf 12148056213) (lf 9371900864724097204300) (lf 12148056213) (lf 12148056213)) (node (lf 51132995510293) (lf 8191345237617185357836) (lf 51132995510293) (lf 51132995510293)) (lf 2023669)) (node (node (lf 12550627475) (lf 17046757502) (lf 12550627475) (lf 12550627475)) (node (lf 1581229) (lf 139654083887216) (lf 1581229) (lf 1581229)) (node (lf 51133398294605) (lf 6789122476433113088020) (lf 51133398294605) (lf 51133398294605)) (lf 1148555360443547838)) (node (node (lf 8338730055520019054755) (lf 14362001454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1022424877887946778) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 8191327228716233981974) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 9371909862027747311674) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966989003) (lf 7231790286609372577804) (lf 14966989003) (lf 14966989003)) (node (lf 16175177957) (lf 7674728336952530599984) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 1026932871938015239) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 117661971955796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 7674521152677973508110) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 10805747853) (lf 8043699245025388494892) (lf 10805747853) (lf 10805747853)) (node (lf 8523358271) (lf 1022438071088152588) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 8117450179329202356244) (lf 1810645) (lf 1810645)) (lf 3227913)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167501956) (lf 1022408385884373028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563297027211302) (lf 8117396139432208695322) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 7896125296833490157620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858438) (lf 1022439172210409508) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394310) (lf 8117504225823265783834) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 9298185936127558189114) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966939847) (lf 5903633720499123699724) (lf 14966939847) (lf 14966939847)) (node (lf 15906676941) (lf 8117504237917893689392) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981044251920580612) (lf 13691314252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 9371927890719907987540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 5903651735997144842254) (lf 52232641372183) (lf 52232641372183)) (lf 7852564533)) (node (node (lf 1810593) (lf 9298113870836938735660) (lf 1810593) (lf 1810593)) (node (lf 69823216705583) (lf 1022401787338113038) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 5903651740395191353366) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 9372026952319524274228) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022431476434206768) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 7010591498306157215776) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797105876965343236) (lf 1080958476085460999) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564863656) (lf 116561118134336) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16174948557) (lf 8117288045344570212364) (lf 16174948557) (lf 16174948557)) (node (lf 2089199) (lf 7674737355146901635140) (lf 2089199) (lf 2089199))) (node (node (lf 7896026202252887867526) (lf 1135024762902249558) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 9298185951520720978006) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 8191075022739054264334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13798732086115580952630)) (node (node (lf 1812127759) (lf 139649520484396) (lf 1812127759) (lf 1812127759)) (node (lf 1581121) (lf 1022405086275698708) (lf 1581121) (lf 1581121)) (node (lf 14967087265) (lf 7969714098252183502870) (lf 14967087265) (lf 14967087265)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 3020251171) (lf 9371900852629469298742) (lf 3020251171) (lf 3020251171)) (node (lf 14698520779) (lf 1022438074846249028) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 8191345248612301635616) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 12080685108) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9298194946625347829824) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8117396131735627300876) (lf 14295916691) (lf 14295916691)) (lf 1085498367650955440)) (node (node (lf 12416393367) (lf 1144040758115811430) (lf 12416393367) (lf 12416393367)) (node (lf 12819325083) (lf 9298194966416557129828) (lf 12819325083) (lf 12819325083)) (node (lf 104576584816600607743361050) (lf 8117504219226196017166) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8389566557)) (node (node (lf 4362346513) (lf 1080969471201902638) (lf 4362346513) (lf 4362346513)) (node (lf 12953526449) (lf 1022425977131155478) (lf 12953526449) (lf 12953526449)) (node (lf 811075) (lf 7674701301061115166742) (lf 811075) (lf 811075)) (lf 3408175))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 7822338323837052616762) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 1044959922884509788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 8191345250811324891172) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 1080969472745799744) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 6493920524759159963662) (lf 121510599237829) (lf 121510599237829)) (lf 2056439)) (node (node (lf 120409073868947) (lf 98967589650476) (lf 120409073868947) (lf 120409073868947)) (node (lf 2072749) (lf 1022399588180606988) (lf 2072749) (lf 2072749)) (node (lf 14832853205) (lf 8560036929110215540756) (lf 14832853205) (lf 14832853205)) (lf 8523751489)) (node (node (lf 88255274378863047984037892) (lf 15301640238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 1022408385615937568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 7010483408616565243930) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227961)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 819747502366670982) (lf 8412670159695316156468) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503909063) (lf 1022421580158320678) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 8191345245313766752282) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 138550948364346) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978771065159878) (lf 7674521151578461880332) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906480301) (lf 7231979461982978293816) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 1080980467862077524) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 126458065109076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 7231817309306648477710) (lf 122610110881991) (lf 122610110881991)) (lf 16980549813)) (node (node (lf 1810573) (lf 9371909854331165917228) (lf 1810573) (lf 1810573)) (node (lf 8523341879) (lf 1022413881966198798) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 7231817313704694988822) (lf 8523604059) (lf 8523604059)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3211609) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 7084387493895012302902) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1044959919931719728) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 7674701306558673305632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758472331) (lf 1144008872412823596) (lf 13758472331) (lf 13758472331)) (node (lf 8855301943827363070096) (lf 117660629778496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1712273) (lf 8117306059743079727116) (lf 1712273) (lf 1712273)) (node (lf 62129454063665) (lf 8560226106682844512324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 14630838362) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992488) (lf 138552827412566) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549287205720621080) (lf 8191147080333092323342) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 16577781975)) (node (node (lf 6375563279) (lf 1144013269854748718) (lf 6375563279) (lf 6375563279)) (node (lf 4362592305) (lf 1022418280415428628) (lf 4362592305) (lf 4362592305)) (node (lf 14832836817) (lf 8191093041535610290198) (lf 14832836817) (lf 14832836817)) (lf 3195173))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 119858981978166) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 1022435875957178438) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 6789194542823244169252) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 12214902838) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579221) (lf 9372026958916594040896) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 7969876222341210996748) (lf 14698569923) (lf 14698569923)) (lf 974947)) (node (node (lf 12416458905) (lf 1144046255204073479) (lf 12416458905) (lf 12416458905)) (node (lf 1581243) (lf 138553766936676) (lf 1581243) (lf 1581243)) (node (lf 122610245001371) (lf 8560289127390813863950) (lf 122610245001371) (lf 122610245001371)) (lf 8523735135)) (node (node (lf 1581217) (lf 954875276826345518) (lf 1581217) (lf 1581217)) (node (lf 1597507) (lf 1022439171270885398) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8117450180428713984022) (lf 1859779) (lf 1859779)) (lf 3211569))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 15906218125) (lf 9371864826031473524794) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 5903597691702104670220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194605) (lf 8560081975002093977638) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 12886007872) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 131955086458956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 5903633721598635327502) (lf 119311307415701) (lf 119311307415701)) (lf 2056419)) (node (node (lf 10805797005) (lf 9297996777246626889772) (lf 10805797005) (lf 10805797005)) (node (lf 35738356244527) (lf 1022408384273760268) (lf 35738356244527) (lf 35738356244527)) (node (lf 139103053766869) (lf 7969786154746709934100) (lf 139103053766869) (lf 139103053766869)) (lf 3227907)) (node (node (lf 125906229436579) (lf 1135039055815114798) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1022424878290599968) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 8191075029336124031002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3490125) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 119858847760436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 6494001599448057430048) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491159056) (lf 7896125303430559924288) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1071978771065127054) (lf 7231817308207136849932) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 8560145035292481929272) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 1144030862645379156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 139652204838996) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976631447) (lf 6051252710184853962766) (lf 122609976631447) (lf 122609976631447)) (lf 1135041811574325428)) (node (node (lf 4228128795) (lf 9371927868729675431980) (lf 4228128795) (lf 4228128795)) (node (lf 140200686117047) (lf 1022425976594284558) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 8559982887014198624278) (lf 17114587355) (lf 17114587355)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 7527136373262611120182) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1044959920468590648) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 7674728328156437577760) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 131950455947310) (lf 1171471) (lf 1171471)) (node (lf 3557187619) (lf 119859653066816) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 7231916387398939181068) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 8560280156475442823248) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797333) (lf 1080989262411497479) (lf 2214797333) (lf 2214797333)) (node (lf 864792845361676440) (lf 9298185953719744233562) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368585) (lf 8191183109130111352846) (lf 14564368585) (lf 14564368585)) (lf 1040507)) (node (node (lf 6375858199) (lf 1144014369366392878) (lf 6375858199) (lf 6375858199)) (node (lf 4362477601) (lf 1022435872601735188) (lf 4362477601) (lf 4362477601)) (node (lf 122060556402896) (lf 7969786155846221561878) (lf 122060556402896) (lf 122060556402896)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1022435876628267088) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 8117396144929766834212) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 12483338298) (lf 14026940559) (lf 14026940559)) (node (lf 12416622771) (lf 7896161338824648720460) (lf 12416622771) (lf 12416622771)) (node (lf 51133264076869) (lf 7969930265536739541004) (lf 51133264076869) (lf 51133264076869)) (lf 811059)) (node (node (lf 6107389979) (lf 16912449543) (lf 6107389979) (lf 6107389979)) (node (lf 2072763) (lf 138553901154406) (lf 2072763) (lf 2072763)) (node (lf 9224362949183415074970) (lf 7010438369321756573716) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140204310257855)) (node (node (lf 11208532131) (lf 1135023662652096558) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1022407285701640218) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 8117504223624242528278) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3539315) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 9371900854828492554298) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 8560118003799113007142) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 954875280248963148) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 139651667968076) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 7010438366023221690382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1859763)) (node (node (lf 1269901) (lf 105564659515436) (lf 1269901) (lf 1269901)) (node (lf 69823350956087) (lf 1022425976460066828) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353243) (lf 7010591491709087449108) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 7527091336166825705524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1022438072430329888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 8191147086930162090010) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 9371972909123995729972) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022418282294476848) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 6789194540624220913696) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3309953) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 112163071557696) (lf 132503030833297) (lf 132503030833297)) (node (lf 1513254010118275088) (lf 6493974566855176880140) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114734831) (lf 8117504242315940200504) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782161559) (lf 1080981565829988359) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617518104) (lf 9298140915524447191126) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8191327264458147414166) (lf 7231844330904412749838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800631)) (node (node (lf 6375612439) (lf 131952938975276) (lf 6375612439) (lf 6375612439)) (node (lf 1144019871287689398) (lf 1022439170734014478) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14967070935) (lf 7010483406417541988374) (lf 14967070935) (lf 14967070935)) (lf 3490079))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 7822338321638029361206) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1044959920871243838) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 8560181050895361425440) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 1105966) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 9298185939426093072448) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 8560081960708442816524) (lf 6107619411) (lf 6107619411)) (lf 1085498367919587536)) (node (node (lf 5972959257) (lf 1144039658604183652) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 138553095848026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52233044189211) (lf 8191210130727875624974) (lf 52233044189211) (lf 52233044189211)) (lf 2089211)) (node (node (lf 10551960982613844475918) (lf 12482723886) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12953575585) (lf 1022405086409916438) (lf 12953575585) (lf 12953575585)) (node (lf 122060287901856) (lf 7010591492808599076886) (lf 122060287901856) (lf 122060287901856)) (lf 3375405))) (node (node (node (lf 598041) (lf 3309929) (lf 598041) (lf 598041)) (node (lf 11068532859376786292748) (lf 8855301948771138011194) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140365) (lf 1022438076188426328) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 8117450188125295378468) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 8486466156383682871372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 5534689832924518449166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056437)) (node (node (lf 14698111123) (lf 1144052852273938439) (lf 14698111123) (lf 14698111123)) (node (lf 2072769) (lf 9372081028500401651824) (lf 2072769) (lf 2072769)) (node (lf 68725718605909) (lf 7010483405318030360596) (lf 68725718605909) (lf 68725718605909)) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 1135024762163740718) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022431474957811738) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 8191345243114743496726) (lf 130307766132933) (lf 130307766132933)) (lf 3473719))) (node (node (node (lf 1646745) (lf 3187075) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 119859250413626) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966988999) (lf 7674512144379207122956) (lf 14966988999) (lf 14966988999)) (node (lf 16980517101) (lf 8117450194722365145136) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 1080976068271767559) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9298122900026426048596) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 7969669057857863204878) (lf 52232775721031) (lf 52232775721031)) (lf 8389566565)) (node (node (lf 1319061) (lf 112161729380396) (lf 1319061) (lf 1319061)) (node (lf 34638576148527) (lf 1022439170599796748) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 8117504222524730900500) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 30239724216359) (lf 9371783757939645825076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1022418281489170468) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8191183115727181119514) (lf 135805324288167) (lf 135805324288167)) (lf 3490115))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 88859811120685952419553286) (lf 112162266251316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1044959919126413348) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394278) (lf 8191291202118238208026) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (node (lf 35737416622121) (lf 9371972912422530613306) (lf 35737416622121) (lf 35737416622121)) (node (lf 13624729743) (lf 7010438364923710062604) (lf 13624729743) (lf 13624729743)) (node (lf 15906676909) (lf 8191291214212866113584) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 1135019265344110668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 8855464092651374805076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 6493947546356924235790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852433461)) (node (node (lf 1220749) (lf 9371900847131911159852) (lf 1220749) (lf 1220749)) (node (lf 8523341883) (lf 1022405085873045518) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 6493947550754970746902) (lf 1826911) (lf 1826911)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022435874480783408) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461608) (lf 8191183119025716002848) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 9298113881832055013440) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712329) (lf 8191075021639542636556) (lf 1712329) (lf 1712329)) (node (lf 1974385) (lf 8117459212916736180292) (lf 1974385) (lf 1974385))) (node (node (lf 963870386017198214) (lf 1144031962157006934) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719529) (lf 9371972927815693402198) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 8560009904213916385294) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 4228079639) (lf 9372080991117006307372) (lf 4228079639) (lf 4228079639)) (node (lf 35738356228145) (lf 1022407285298987028) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967054545) (lf 8117288050842128351254) (lf 14967054545) (lf 14967054545)) (lf 3326241))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 1022439174357893188) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 8560280130087163756576) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 12080701492) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9371981922920320254016) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 8191183108030599725068) (lf 14698602707) (lf 14698602707)) (lf 1085497268139327664)) (node (node (lf 14563877015) (lf 16107044869) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 9371981942711529554020) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 8117540248023215046670) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14020088513050675347548)) (node (node (lf 1297071879269580816) (lf 12885426222) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953526433) (lf 1022431474689376278) (lf 12953526433) (lf 12953526433)) (node (lf 811043) (lf 8117423158830949711894) (lf 811043) (lf 811043)) (lf 3440943))) (node (node (node (lf 1253511) (lf 3539307) (lf 1253511) (lf 1253511)) (node (lf 11879686285) (lf 7896125300132025040954) (lf 11879686285) (lf 11879686285)) (node (lf 121510062301381) (lf 1044959923018727518) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 8560280132286187012132) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 12885426181) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 9371927886321861476428) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007239381) (lf 7010429358823966933006) (lf 134705007239381) (lf 134705007239381)) (lf 2023651)) (node (node (lf 120409073868939) (lf 100067101294636) (lf 120409073868939) (lf 120409073868939)) (node (lf 1135012671697354924) (lf 1022401787203895308) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 14832853197) (lf 6789194534027151147028) (lf 14832853197) (lf 14832853197)) (lf 8389533761)) (node (node (lf 88255274414891845003001860) (lf 15435874350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1022413883174158368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 7231844337501482516506) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 116560312827956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 1022424878693253158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 8560289133987883630618) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 139650460008506) (lf 62126769446957) (lf 62126769446957)) (node (lf 999913480043151502) (lf 8117243009348296425484) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584211047) (lf 7674701319752812838968) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 14228168788) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 7674539167076483022862) (lf 122610110881943) (lf 122610110881943)) (lf 16443547861)) (node (node (lf 990879889287708812) (lf 8855419034664868462636) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341871) (lf 1022418280012775438) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 7674539171474529533974) (lf 8523604055) (lf 8523604055)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 7527109351664846848054) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1022421581366280248) (lf 14027399365) (lf 14027399365)) (node (lf 1080992018976014504) (lf 8117423164328507850784) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13758505101) (lf 126452897726510) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 9298122889031309770816) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 8191093036038052151308) (lf 16174948557) (lf 16174948557)) (node (lf 7583965233) (lf 8191345268403510935620) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214797335) (lf 1135026961925505114) (lf 2214797335) (lf 2214797335)) (node (lf 864792845495992472) (lf 139652339056726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564384981) (lf 8560081961807954444302) (lf 14564384981) (lf 14564384981)) (lf 16577781943)) (node (node (lf 6375858203) (lf 864791188308672558) (lf 6375858203) (lf 6375858203)) (node (lf 35737953509409) (lf 1022424877485293588) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832836769) (lf 7010510428015306260502) (lf 14832836769) (lf 14832836769)) (lf 3227941))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 9371927874227233570870) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1022438074980466758) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7231916400593078714404) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 12214919222) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 8117450174931155845132) (lf 14698569875) (lf 14698569875)) (lf 974899)) (node (node (lf 14563942553) (lf 1144046255808168048) (lf 14563942553) (lf 14563942553)) (node (lf 1532085) (lf 139653278580836) (lf 1532085) (lf 1532085)) (node (lf 9224371956933029675210) (lf 5903633724897170210836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523604031)) (node (node (lf 12953329817) (lf 13690830894) (lf 12953329817) (lf 12953329817)) (node (lf 4765294659) (lf 1130525562327777302) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 8191237156723686408214) (lf 1859747) (lf 1859747)) (lf 3260721))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 7896161328929044070458) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 6493893502061884063756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 7010591501604692099110) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161191059) (lf 1144019867394883648) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9298239989218691383372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 6124994650483552600078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056403)) (node (node (lf 1319067) (lf 9371783753541599313964) (lf 1319067) (lf 1319067)) (node (lf 4362592315) (lf 1022413881831981068) (lf 4362592315) (lf 4362592315)) (node (lf 14832853205) (lf 8117360107336654782484) (lf 14832853205) (lf 14832853205)) (lf 3416479)) (node (node (lf 125906229502117) (lf 16912449582) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 1022425977802244128) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 8560009910810986151962) (lf 1892455) (lf 1892455)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9298140896832749518900) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1022438072832983078) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960348811304) (lf 7305658338692754096160) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 91882494649641645356941328) (lf 8043699256020504772672) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1071978770662473870) (lf 7305604284502109274124) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 7674728341350577111096) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 981902375571374166) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 9372081013107238862932) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 6493974567954688507918) (lf 118211661586583) (lf 118211661586583)) (lf 2023543)) (node (node (lf 6375612443) (lf 125355869110316) (lf 6375612443) (lf 6375612443)) (node (lf 140200551866551) (lf 1022431474152505358) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827031) (lf 6051252714582900473878) (lf 1827031) (lf 1827031)) (lf 3162391))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 105565330604086) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1022424880303865918) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 8117450185926272122912) (lf 909411) (lf 909411))) (node (node (lf 79174434898054) (lf 376837) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959873587) (lf 9298140903429819285568) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7674638245168773726220) (lf 1728595) (lf 1728595)) (lf 132507057856689)) (node (node (lf 3825410069) (lf 15301910628) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7231979438893234110478) (lf 14564368537) (lf 14564368537)) (lf 1007707)) (node (node (lf 6375858191) (lf 864793387331960878) (lf 6375858191) (lf 6375858191)) (node (lf 11806208975238511067168) (lf 1022438071625023508) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 999920078052524192) (lf 8117360108436166410262) (lf 999920078052524192) (lf 999920078052524192)) (lf 3211559))) (node (node (node (lf 204817) (lf 3424615) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 138550679928886) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 1022438075651555408) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 8191183121224739258404) (lf 1958059) (lf 1958059))) (node (node (lf 10805715085) (lf 1135009369739460666) (lf 10805715085) (lf 10805715085)) (node (lf 12416622757) (lf 8855392030659290234956) (lf 12416622757) (lf 12416622757)) (node (lf 51133264076821) (lf 8191291194421656813580) (lf 51133264076821) (lf 51133264076821)) (lf 679987)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953493677) (lf 139653412798566) (lf 12953493677) (lf 12953493677)) (node (lf 9224371956382669815962) (lf 8191029990041315360788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1148555360443678942)) (node (node (lf 11476967587) (lf 1144030862041055278) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1022413882771505178) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 8191291199919214952470) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3252619) (lf 1384593) (lf 1384593)) (node (lf 91276186993368266130636814) (lf 117660227125306) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 8191183127821809025072) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 9372081008709192351820) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 7231799294908138962958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1728691)) (node (node (lf 14832328845) (lf 9298023798844391161900) (lf 14832328845) (lf 14832328845)) (node (lf 4362592303) (lf 1022431474018287628) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 8117423157731438084116) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 100067638165556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1022439171941974048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 8560081968405024210970) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1022421580829409328) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 7674638256163890004000) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 1089543) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 9298077853035035983936) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271052884049936) (lf 7010483400919983849484) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1974511) (lf 8191291218610912624696) (lf 1974511) (lf 1974511))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710483300376) (lf 9371927891819419615318) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571222) (lf 7674566188674247294990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986798679)) (node (node (lf 4228128783) (lf 9298239971626505338924) (lf 4228128783) (lf 4228128783)) (node (lf 139650863194298) (lf 1044959917650018318) (lf 139650863194298) (lf 139650863194298)) (node (lf 17114587355) (lf 7231844335302459260950) (lf 17114587355) (lf 17114587355)) (lf 3522847))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 112162400469046) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 1022425980218163268) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 8117504229121800667168) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 138547525812270) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 9371972915721065496640) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 7010591487311040937996) (lf 14430150867) (lf 14430150867)) (lf 1085498367919587504)) (node (node (lf 5973155865) (lf 1080990363332509798) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 139652607492186) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 7674728318260832927758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2056411)) (node (node (lf 10551960982613441822734) (lf 1144016568389681198) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 106115691389105) (lf 1022407285433204758) (lf 106115691389105) (lf 106115691389105)) (node (lf 120960776274080) (lf 8117396137233185439766) (lf 120960776274080) (lf 120960776274080)) (lf 3440941))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 11068532857727317475340) (lf 105565599039546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132458639373) (lf 1022439175700070488) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056363) (lf 8191237164420267802660) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 963875882433953856) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 5903624714399380570126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007267)) (node (node (lf 12550627467) (lf 981879282806931500) (lf 12550627467) (lf 12550627467)) (node (lf 1482925) (lf 139654889193596) (lf 1482925) (lf 1482925)) (node (lf 68725718605901) (lf 8191075026037589147668) (lf 68725718605901) (lf 68725718605901)) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 1080983764853276718) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 1022438072027676698) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 8560289131788860375062) (lf 130307766132901) (lf 130307766132901)) (lf 3506487))) (node (node (node (lf 1646761) (lf 3219847) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 9298140900131284402234) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040730823) (lf 8117234002149041668108) (lf 16040730823) (lf 16040730823)) (node (lf 16175177933) (lf 8191237171017337569328) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122323) (lf 1080976069815566412) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 9371909876321398472788) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317923927) (lf 8117243010447808053262) (lf 65427317923927) (lf 65427317923927)) (lf 8389566549)) (node (node (lf 14832378005) (lf 9298077842039919706156) (lf 14832378005) (lf 14832378005)) (node (lf 4228341815) (lf 1044959917515800588) (lf 4228341815) (lf 4228341815)) (node (lf 1810637) (lf 8191291198819703324692) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 1022424878559035428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 8117423161029972967450) (lf 128108608413863) (lf 128108608413863)) (lf 3195205))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 9298077846437966217268) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 1022413883576811558) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 8560226083593100328986) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966907023) (lf 7231799293808627335180) (lf 14966907023) (lf 14966907023)) (node (lf 16980484301) (lf 8560226095687728234544) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645284720644) (lf 963886877550231636) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 125358553464916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 6789095451536813932558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549861)) (node (node (lf 14832279693) (lf 117659287601196) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 1022407284896333838) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451415) (lf 6789095455934860443670) (lf 69825364451415) (lf 69825364451415)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022438073504071728) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 8560118000500578123808) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270329483268) (lf 11543830572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080969475564863632) (lf 9371900858127027437632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174948553) (lf 6493992581253686394892) (lf 16174948553) (lf 16174948553)) (node (lf 7584161873) (lf 8560181070686570725444) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870385950048390) (lf 1080983766396960858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719513) (lf 126458199326806) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691760790363645214744) (lf 7674638246268285353998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783959)) (node (node (lf 6375563287) (lf 819754091852234798) (lf 6375563287) (lf 6375563287)) (node (lf 4362592313) (lf 1022408384810631188) (lf 4362592313) (lf 4362592313)) (node (lf 14967054497) (lf 8191075027137100775446) (lf 14967054497) (lf 14967054497)) (lf 3359011))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 9298122883533751631926) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 1044959921273897028) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 8560289137286418513952) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 131954281152576) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 7305793435686459179020) (lf 14430134467) (lf 14430134467)) (lf 958547)) (node (node (lf 12416393365) (lf 16107044871) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 131956697071716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350171) (lf 8191327224318187470862) (lf 122610379350171) (lf 122610379350171)) (lf 1139548161054703836)) (node (node (lf 1319065) (lf 1135012667535654958) (lf 1319065) (lf 1319065)) (node (lf 106115288670369) (lf 1022435872735952918) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876195) (lf 8191210135125922136086) (lf 1876195) (lf 1876195)) (lf 3457327))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 15906250925) (lf 112162668904506) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323589) (lf 5460875833932270125068) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 6789194543922755797030) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 12885991488) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 125358016593996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 8191020979543525720078) (lf 121510599237781) (lf 121510599237781)) (lf 2023635)) (node (node (lf 981886983751221386) (lf 8043618180232095678508) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 1022405085738827788) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 7305703368091958116372) (lf 16980353243) (lf 16980353243)) (lf 211114689265728)) (node (node (lf 99517145063587) (lf 1135033558256893998) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115943859833552900) (lf 1022418281220735008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8707908163813707907236) (lf 7674566195271317061658) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309881)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 9298113875234985246772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 6493992592248802672672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 91880723694654925561987088) (lf 9372080998813587701818) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071971074081079438) (lf 8191029985643268849676) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 8117423177522647384120) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295441557) (lf 14228185172) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558581) (lf 9298239993616737894484) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 8117261024846317568014) (lf 135804250415303) (lf 135804250415303)) (lf 16443547829)) (node (node (lf 2214813719) (lf 119858310889516) (lf 2214813719) (lf 2214813719)) (node (lf 106115691405495) (lf 1022421578547707918) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070935) (lf 8117261029244364079126) (lf 14967070935) (lf 14967070935)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 102266795671606) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1022424879901212728) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 8191210140623480274976) (lf 893027) (lf 893027))) (node (node (lf 13758734477) (lf 131950321729582) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 9371909865326282195008) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 7231871351402665394188) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 8117504250012521594950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 1035953267547095140) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 9372081014206750490710) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384969) (lf 7010591488410552565774) (lf 14564384969) (lf 14564384969)) (lf 16577650871)) (node (node (lf 4228046863) (lf 981884780365135918) (lf 4228046863) (lf 4228046863)) (node (lf 4362543153) (lf 1022425976996937748) (lf 4362543153) (lf 4362543153)) (node (lf 14832771233) (lf 8191102048734865047574) (lf 14832771233) (lf 14832771233)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 125356540198966) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 1022439174492110918) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 8117360116132747804708) (lf 1958115) (lf 1958115))) (node (node (lf 10805715087) (lf 1080966174076698682) (lf 10805715087) (lf 10805715087)) (node (lf 11363716797751741530148) (lf 139650862661696) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8043744303020015894674) (lf 8191237151226128269324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1007667)) (node (node (lf 14564139161) (lf 16912449541) (lf 14564139161) (lf 14564139161)) (node (lf 16980074677) (lf 9372081021903331885156) (lf 16980074677) (lf 16980074677)) (node (lf 9224371956933029675162) (lf 6493929535256949604372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457101795695841518534718)) (node (node (lf 2617548835) (lf 1144026463994478638) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 1044959918186889238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 8117459187627968741398) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 116560715481146) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 7010402336126691033100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 7231952430489609371686) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 1144019866924613639) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 9372026965513663807564) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 6493929531958414721038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056371)) (node (node (lf 1269909) (lf 8043645201829859950636) (lf 1269909) (lf 1269909)) (node (lf 35738356211759) (lf 1022418279878557708) (lf 35738356211759) (lf 35738356211759)) (node (lf 139103053766861) (lf 8191147083631627206676) (lf 139103053766861) (lf 139103053766861)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 17046683694) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1022431475360464928) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127207) (lf 7674638252865355120666) (lf 65427989127207) (lf 65427989127207)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 9371927873127721943092) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022439172344627238) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960214593576) (lf 8191102054232423186464) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833321) (lf 8486421113790339317824) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 7674539165976971395084) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 8117450199120411656248) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 1026938371845161046) (lf 5838921751) (lf 5838921751)) (node (lf 94298575369917379513745432) (lf 8412697199984778100822) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804116066455) (lf 6789122473134578204686) (lf 135804116066455) (lf 135804116066455)) (lf 8523800679)) (node (node (lf 2214780943) (lf 126455380754476) (lf 2214780943) (lf 2214780943)) (node (lf 105565935583414) (lf 1022435872199081998) (lf 105565935583414) (lf 105565935583414)) (node (lf 17114587351) (lf 6493974572352735019030) (lf 17114587351) (lf 17114587351)) (lf 3211543))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 9298023804341949300790) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1022431477373730878) (lf 15638143177) (lf 15638143177)) (node (lf 1007727) (lf 8191237162221244547104) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 1089582) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 9371927879724791709760) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8117360102938608271372) (lf 5839167571) (lf 5839167571)) (lf 132507057660081)) (node (node (lf 5972893717) (lf 15301927012) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 131956025983066) (lf 32439015923739) (lf 32439015923739)) (node (lf 977398781112287384) (lf 7674701296663068655630) (lf 977398781112287384) (lf 977398781112287384)) (lf 1007675)) (node (node (lf 10551960982613844508694) (lf 918836583665713198) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12953575609) (lf 1044959918052671508) (lf 12953575609) (lf 12953575609)) (node (lf 122060556402848) (lf 8191147084731138834454) (lf 122060556402848) (lf 122060556402848)) (lf 3227943))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140421) (lf 1022439175163199568) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 8117423166527531106340) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 1144016568389681157) (lf 11879456909) (lf 11879456909)) (node (lf 12416622741) (lf 116561923440716) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 8560226075896518934540) (lf 48933972254741) (lf 48933972254741)) (lf 111830139851395718072385586)) (node (node (lf 50031738707979) (lf 17046741118) (lf 50031738707979) (lf 50031738707979)) (node (lf 1581237) (lf 138554572243056) (lf 1581237) (lf 1581237)) (node (lf 1810525) (lf 6493974571253223391252) (lf 1810525) (lf 1810525)) (lf 1148555360443678910)) (node (node (lf 11476983971) (lf 981902372551442478) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1022418280818081818) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 8117540252421261557782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183))) (node (node (node (lf 1646737) (lf 3309943) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 9298122885732774887482) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415751) (lf 6493920523659648335884) (lf 14027415751) (lf 14027415751)) (node (lf 7315497005) (lf 8560118009296671146032) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 981896878013235276) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 8043744303011894837332) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 7305586271203111387150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9224480056518695862450)) (node (node (lf 1810587) (lf 9371810775139363586092) (lf 1810587) (lf 1810587)) (node (lf 69823350956079) (lf 1022435872064864268) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 7674728321559367811092) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 7527109350565335220276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 1044959918857977888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108202919607636519910162470) (lf 7010591495007622332442) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 9371981916323250487348) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 8191147090228696973344) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217707533) (lf 918828887084204039) (lf 42334217707533) (lf 42334217707533)) (node (lf 132504104607889) (lf 9371864829330008408128) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716465226405969936) (lf 7231844329804901122060) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 8191345261806441168952) (lf 17114718439) (lf 17114718439))) (node (node (lf 819738705199775878) (lf 14362386518) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 8486529212276024311894) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 7969714093854136991758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798647)) (node (node (lf 6375612431) (lf 9372026947921477763116) (lf 6375612431) (lf 6375612431)) (node (lf 139650863194294) (lf 1022399588717477908) (lf 139650863194294) (lf 139650863194294)) (node (lf 14967087321) (lf 7305631311597431685142) (lf 14967087321) (lf 14967087321)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 9371864823832450269238) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1022431477776384068) (lf 1679563) (lf 1679563)) (node (lf 811051) (lf 8191291205416773091360) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 139646432821255) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 8855473088855513284672) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 7231952416195958210572) (lf 14698586323) (lf 14698586323)) (lf 8892402629997261095088)) (node (node (lf 10268893333) (lf 15436128358) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 9372081016405773746266) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 8117450176030667472910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056379)) (node (node (lf 1318945) (lf 918839882200645678) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 1022413882503069718) (lf 106115691389089) (lf 106115691389089)) (node (lf 827491) (lf 8191183113528157863958) (lf 827491) (lf 827491)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234445) (lf 9298023806540972556346) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114947140) (lf 1044959922616074328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 8117504231320823922724) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 1080969472611582016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 8412697194487219961932) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 6051198666989325418510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007251)) (node (node (lf 14698111115) (lf 11543101484) (lf 14698111115) (lf 14698111115)) (node (lf 16980025517) (lf 1022395190134030348) (lf 16980025517) (lf 16980025517)) (node (lf 68725718556749) (lf 8560009907512451268628) (lf 68725718556749) (lf 68725718556749)) (lf 8523849841)) (node (node (lf 55528894341157) (lf 14630469678) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1044959918455324698) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 6493974574551758274586) (lf 128108474179749) (lf 128108474179749)) (lf 3522871))) (node (node (node (lf 7379454317793767374980) (lf 3375485) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 9371927876426256826426) (lf 1450033) (lf 1450033)) (node (lf 14027382927) (lf 8191020978444014092300) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 8560172052492199690288) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801155093) (lf 13691297868) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 8412697198885266473044) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 8191029986742780477454) (lf 52232775720983) (lf 52232775720983)) (lf 8389566517)) (node (node (lf 1319053) (lf 9371864818334892130348) (lf 1319053) (lf 1319053)) (node (lf 69823216705591) (lf 1022398488803180558) (lf 69823216705591) (lf 69823216705591)) (node (lf 2072797) (lf 8117540251321749930004) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 9371810779537410097204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 1022431475628900388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 8191210137324945391642) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p24678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa7a0c4a90d753cfe25486c09e7b14ac3bdc05f0ef620ba79dcf3b0ef120b64168f3b90ea205a79cc29b00fd1eb643a87ac9e6f1cec39f839c9e5f034c03f4f17896601fa787c14f00fd3c0e14f829d00fd13de19e8ef50a8913be27786df09ed3bde39a82b502a63b3429f8ef58fe61fe441e4eb58e423cba2b5c73d0ad5218639c8ef4904b21e441242ed85da058c4fc4855897e3ad2176c2ed144a1a244b182450d0228642df8687140a19ec51087370cc619243228ef71e06289c3aa87150e4a1ca450e89f50d1a3c3c509843b0c86218443c88551e2e07f44d44f0f85da28947818a270c92191477b87550dce192c7874f3381ba01fa781c2ed144a19ec51087631e053bde1768a250cf628841ad89fd0ec63cca75dc7f90fe50bb675d89630cfe2884176875f1e650bb675d89630cfe288477b8ebb12c61a1450c85bf0cfe288432486450eb61d5478e83670e2a1c943948a11143a27d434682b51352045c0fe82ed1e2e3cd63ed885790d2215a75dc7371d76223c43f8f37144e3ce4510876513fa166412286490c8a1d6c3aa836707261c944fa89a9143a3cd40fe86950fde1f1c7844f398cc6192c324867d0cf2281450c86fb0e8a155c2af855d141a284c25f85930a993cde75d888f10fe1cdc331875f144219f433c8a0514321bec3a2855d0abe284c7698a0c9d77091439b864b0c921fa475d8a131e6e289c1c2833d02a215a42c885509e6f091432486451e6a27d4394859d0ea93cd639b82b506fa0ce275dc7e9048a1cdc324864502a63ae479a8ebb06ce289c4fa87290ead3cd61c28eb89e373b4443f4eff8e6e0da477f4edb8e6e0db40a98f1b0676190476d4f1b86da3ae20b1c1631e363cce2cc8a269e63195c37885529e5f045c1764f2d87d200ca795c23906653c9e39f82bf071e0d1a78fc4a3091d3c1e21f846a9dfb10c403f4ebf8ef6017a738c7a10fc721d43f14e17846e18aa3f3c8410fcd141625d850482c7058c39f834b1d7e3c6c5138f1d0eaa28444d489fd118a1c943948a1d13ea0cac08b81fd1dfa39c46d783b1024a050470b4efd9dbe084c01681271b6e0ebc6df4ebf869627f41a98a251dfa288434d8ebe9dfb0d2c4fe83531e0d3be62fe86288ee71dcc3dd486390c6190a775c69b0ea93afe3b08a2691031bf4506476d8eda22026d6c3ef08d520ce37086f509e1148644788328a371a6c3ad44cd822e371a1a2c0b303710b1e077812684971c2427841658982130c019416382ca0934125865f0b0a1cfc46288c302c6284c0b084cc82c7058c2c58a26854f08ec150416382ca19542c2873f02c6284c2c48f1e85470a9c03a82a282c705944d4824d0496197c32a85850e7e231446184cd068a058c3ae8eb70e4e1c944fa8127142228741098117070e07f46d6416582ca0b1c2248a12858f0b1c2c48a1082cb0b1c50881650b12284a0b2c5850e7e05940b0855482cb146c0b28a270b0a1cfc37387548a37059477c42c782ca289c39385850e7e1a8c3aa41659e4e1cfc0b283470b16058450942c58a421b9c28d41658dea163450882c7057e0b143748585118a230c75f858b1426059401984091dfa3baa794c69d0cc13c9e1a18ebe9e4b112c22380328bf317042fc4ebf8e7e16142c5858d14263afc5084f238b921a84205872b0c113c8621f8f129e3f284478ec7270ea9217e2e485cd041921763b9885d0c851f0e321827710be220c3e14f1b869627f43b08353144920ee11682a08edf1dbc41d46c98d920bb278cc88310693b3e76788349e2f18342fa4f158b961734019481190d22042789c68b1dc93c4625c85590a793c3e2b3854c9e1b21e442a4f0b848e09da784c241050609da783c76514490cb619686429e0b190c41c886910c53c0e1ad89fc9e031d844fe4eff856a0ce277ec5231df7051408f4ef98d46289a77bc75f144d15ae384856b0e8d3bd62bb87090e8d3bce419888f10fd1f1e43487c684fb1ccc123838304fa1d3c3e3886911293bc6073811284170144105431b8636017c3f2877b90ce1dea777c0410456074c0f940ed90fa1e7a075c0ed01d61bda776c2b706093bae37486f50a31389e7138e1b04523882713c225044e389a71dc1d303e138c67188e3b082238e2718c417083a38c2774c1d7049d3b9e2418ee7081a11ec1e8846a9dcf1094213846a9dcb1cfc12486609c3308641138e189dc70144117807e8a97152c33046cf8da61b3c36686430bea217c44188528f5721f43d54ee1845601440e9820e9dbf01441168210900f21ec4034edd8e621b1c2a0833b10661b243b9887f0e891b1e39887e90fe21dcc3b7887f107614fc2a086c70c621d1276dc6d50a853b66399871b07161d3a76bc43500fd18be317874510fe1dcc3f4886b067218fc36b462f8c5e18cc36b83391dab21bc43c87ec9da712fc2b18ecb8e7a16447654ed1911e1fa2767c76d1121133626685549d8716fc38186711d85178e2e385e28fef076c13f82588ee31dc43fb4ecd82a60d022cdc73d098a166c765c4490a993b262e383ef0bd53b1e44887eb91061faa762c2b106713b0e0ef85d89d8310c43154ebf889213142aa4ebd8c862244196c88310bd0cae196807906553aee15a833e9d731cd40a9833c911b223c44644cd899613340194eb78e521d7275ac56b0a991896123824512bd188e311807d0c49) (q (ReplayFast.packedGroup 6 0x1a0c38683ef0bc53ece340886090fb112443e45818d0e16043a34fb18d0e160c3a34faf897615747d2c43b0a793e562b2854c9f1f15a42a64f8d846607da7b8c23b0c4d3d8634087071ea715fc3a34f1189b6207c41b4f098e4e165c4474ef78eee1f3c14a4ee787c21752766c66d0e893b1611d862a924b1664447448d8ca6123244dc3d10819223e3518754865b0cb442948838b3e1d5243ec5670a99211e21d884690f700d47b844f78e6e13da317c7310c5d21e61228faa812701340494877803e3d4a43ac37d1ded09f634b827c90e7014c77348718e6e3b32435c7331f4921a639d8f8e90cf1cdc76248658b823d82431c67f1f29216e11c892490a31ccc7c648498d223c22423c7351e2117de2e085f6867b1cdc19e45d58b7e1752080c037020117ce2e085f283c700e40f141e5807207920f0c03903c10f9e01d83e687c700ec1f143e580760f92052c0350149028601a80a0814700d405140a7806a029a08cc0470231080602482008407012410141ff809207fa083c037020d08160248204820b00dc0824103806e040a1ffc04b07fd1006025840087fb012c1fe44038096100a421c883108d1dfe447877e8efb223c3be4819911e21423ccc88f0f31200643388008f5f219c3d7478590ce1e123e6c8670f99202e43388188fff219c405401590ea00523fcc8750ffd1ede43a87b68f1b21d43c647df8ff21f7a3e0c7f90f811e763fc879c879f210c1e748279086209a411c8431045204e42188128f37210c3cd484190d2218a0e8c87903a11f4e43c87d2903f21e440f483f90f221223fac7f5107d20163fa880490371fd440d472390821c8a3fec84110b51f3e42087ce8f7321043dc47b190821ec23fdc84111351ece43e87fc8ed321ec3b447a990f61eca391c8770e451b5e43986d68f4f21c436b477f90d61b5a321c8650c850f3e3fd83ce83a31ea40e8477d8f4e074202fc77f00bd1dde3be805e8eeb1ddc02f476b8eea017a00ac76b00291fce3f987f911321d3a41ac58b070a054c19d86d50e660cf432086cd0c761d3c4488883106a151219cc73706710d0639b834086771cdc19d433f8e6e0cfa3a2c7310e891d3e399874e8a831cd42a045458e6a151229ec7350a7914fe39a853e8a871cd42a145d78b7e175a2ecc5bf0bb13bee0278efa9edb1cec7b646058b9218127d0c4a31f413e6e33e8f9a9f2319f47c8451b8e76146a775c73b1dd53c7639d8f1c9f5b08ac1054ef1807e3bc2163c04f058d38ee1158e3a841b0144106420f80a2083a109c05104251036029840c8eb31cec3ac47578e761d5a3adc73b0eb51d5639d87548ebb1cec3ae4eb78e763ada108c051042107c602081f08aa31cf42a8454f8e7a153a1a3c73f068d155639e85548a9b1cf42a645538e7a154a42ac73d10a907662e681d887b3172c1ec46098b921822090c04f0241048e0278122824f013c0934125809e049205ac04d016902c601e80b0822700fc089411f809e047a2f2c5c70bc917a62e385e88c0f172430346038b92180a0f7c04103dd07de02081f683e701040f941f5808207d21f9c04307e50fc602183f087ef010c1fb43f580860fd21fcc04307f1179e2e385e68bd7171c2f547478e721d1a7cfc0411f3d3cc639e8f3090bf014442f4fab82a61b1c75c4ac98e762b223b4c76900292b262cc875493d737d471081911a59024e05a8093012a19824cec6a71b6125864ce8961138e0a0c4ba4961850e0a344b0499d959227ac140899c87af10342e583d70ded3d6637b80f90137196404d4e51826e3d6204dc65701363c52724c30f1f0a077c72885f11c913ea633881df04b13e9e02982c49f4b1a5438b874e9f470ebc1d98e2493cf1a5c34989e69ea700ac2258f529f431a7421f84909f3f019c01181f29a37346c6ce81a31bc93e766f48da5034634827cdc69d1f33128c36045f58b821a5438f81fd0be90c6e09a831a8fd309643b9c7730fd13e5e37d866d0b7e1cc442287d110fe176416884d90e893e5614c824904d93e4e3ea87bf90d21efa7c8c03d008612b423a4e6f8d3a12a4249485986de0abc18785bf0d2a1c7c0fe8e6f05ce182c3ef85f50ff22162762c2471d893cfe34e8f3e9f1f0e547b64f8d8976161c29f4f8b8b26059a284c5090ded3e2623d851c9f0b077c7c24f878e6e091c1bd83389efb3cd47be4f858ce216fc38182af061e175c7c1c2cf1097212c43487d49dff091477f4f8186ba0a827bfc84910f21ef27b2c2811ec93df6157830f05cd3dee3e387ee9ef315e42774ed59daa1b5a7bbc5950b753dd610b8c189eab3d5402f4f73895a15f423a4f7180be3d540534f6f89461aea7b6c69b0ead3dae01e80411ed31af432a826c9ac70b346b14e6f8082010c7248e730ba639ba302c6990c093d9e34e8f409ecb090413b456d897e15b427a4f6390d2212a515c385071628aa7b0c6930be51de643a877900bd3cee24e8f3b00bd3d7e424887911093d0e0a1807e8f2b21ec3ca492582963d0a436c88310da1b5a46ec9250ec223727aec0c703893d6601d84d71eb2040c7adc82b0f1721f43c54f59883614aa7abc05f01423d567a487768f031e840e240ed81da1e027a9c40d09291f6643c87d89ea31c0c437c87910de1b5a7a7c8570fdd3d360268053091d3d2e40a8f4990fa1e027a3c39d06053d160a68f4381b6) (ReplayFast.packedGroup 6 0x22405a51198182445e04280a0a0e3171c2e69070a1f343e450e5115844608745fc5113807600e45fe51118842107461f510f818203245ba50818f164202886c0d105510a463558290a2174424615821918314426113821d180d142e214850aa20f1ae47e84e5181ca3942882c6a51fa1440e03a80730665440603d807d066543fe2d78746a1fb171c2e48b0d16172c1c3068b0aa1f7183456050f98c1a288287bc0b91d7d43d62e385c9047a18a403d8332a1c3171c2e690e0a1e73b443e850f1986230bc22c8b6e97af2f5c5e982cd174143be0a783329f131b943788f890a3d43b6320854283e7171c2e6823703e53ee633783e11f7143ae5f584d717e11ff614d86c089c7171c2e584e307e91dde3fe87768a1717242e5850b08190a4613882909efb1c7c1b785f503fa3df2232c46521d310b41f950e78c1a43966028bb7059a30ca871cc590d5a30aa870c23503e52f9e5f38be1059a2e8a62ecc5d17ce0ebc5f24c5d87620ecc60d4c4f989e31742808bcaa1bf08b410650dd8dba1d1a0afc83d1d760cea0adc15f02b600ca0f6c70f03d93be62158ef88ef71dec29350db8d0a178a86cc1450a22435e21485369df308c477c480187a20fd228bc801105d145628a85170ded4356117820e9de304fc77850d383a607ba2c0c7090b013f7e3048fdf0c0543462f582370bc5433e0678fd2a19b1adc3588660a19712ec2a250c9872a3ada85ac3e12169403e7d7855d201d1b1678186c38d8a19143614f6f8cfa3dba863c1410241431620590332186148c3048efb046200b410550c388161cac28c47818ef21e022eac3db0ba93b263868ec89f2b08cc150458f8b1e3e52860c0dd054142fe1468258a17b186434c86baa17714c42dd4f1d8d363c723d3c8410f4d42e62cc8feea16f3d8c41c50b58baa117c859c813109942c62c98754a15f08dc0fb50ad88620fe2855c73b0e5242a615b86f6a14f091419c4f0789423c1a16cc2d909dd07b634281ec84e709cc0ff50a5859a0782078c0f301e21bda851c029019e02d223ac1450a220482236c4750c9611b2850c101062e1f9c3c842018be2080284fc0c9213b205c24d44678bb6119c1f9507ba0f61dd284dc4370c52426c2f55085886219f4842509b8c56426633c8628a12f16ac3604dd18e1e17aa249c0fb059a135c27982db1415123624684928f9f012c0238dd085231ddc3e78290a12b0ddc1b5836f146120161f188050f0d40fe03c903ea1271b6437384f0a12319143298470a11f105c3bc508d80fa0aa2184c7290eb10c0618486e90601422e09b80e30a020462844c05500ae1f9c18c44e989c213a437b508790ae1e9a842c5db07e50aee15d82c1065d41ae066906a81eb03d437b508381c6040a2efc5df0c59420608080090141410e02d80590016003c82142ef85f60bbc37b507f875e0c72821c0a12086040a83ec0e5020541ee3c58102a0f3016c02e81e5020e41de3d88790a0eb0b8c0e78202a0e71bcc3728306a0e308cc0f9506f846a07c277ec0431df941b60648f3aa0d7022405850698afa3fb2833c7010e062832832c7350e662cf2831c0bd01763872830c14705ae0cca82fc0c9017e34526b0c037007600e46b04c139896304c2f88c5ea0bb034479b8092a0b70bcc09246178eee1ff430b505985e6050c1985057944e1c14589505581f200ca44dc4251135414e13181f0a0a30344150504f82820492826c6a104121822825c38d20931a5c3a750478346346281dc3712075404e37e90129f871bf47e150458cde3ad2821c7850f1d4106158833aa07f01cc154503d8876118a81dc1170e4240da81cc0ef024140de18782af05d140d61238eb8a0671a84395840b0c0540c621b862ca05f077c38185d6a05b0e041238870a05718cc3a250298e1e1bda813c0c1014d40963518756a047054c19f502183be0b3a806c4b90a7d3ad61f085d88f3b0ad41be900c836f1e740db475b8d461d6a3efc1fd1d691b5e3ef86d6a03f128421f88558d42215280ec63d0a79406e37f8fc2a033022401950178e3e2d4280ac69713d1404e3398744a0231c84594500f8ce63bca806c83d0ede3aec44b88710c763b620f6c1ed0bc93cd679a82e6a017170438f886ea0131c4408884f2a00f1dfc43f5005856a3ad2282c1170a09400e08b87210a09400615a833a9fff051409241b983721e763ce883c90eb12ec12388749ffb1c4408884f09ff719042a24dd982960cc26a3cdd9032e351a7fcc141023d3fde0f686850bd53fd6122833c9fe70d0c1cd4ff1888615c42a94f9588863e522b2c4a10aca16e242ac40b091515ae42a864b0ad53fbe392869f0ea93fb634580af08e13fae382886e9fd315e42de4fe783f20fec3044f2d82220aec79684f4904320444104fe58d3e1c943048603046218b27f1c1c90b793f860a9833a9fbf08c41054fdd839616ea7edc57f0b653f661f1880500bd3f5e34087070e8d3f56049848e9e230f847884fd3812202d27e8c23d0c4d3f3e11e862a9f9b15e42784fcb904a20da7e4c21d0ef13f1e77985408fe70e143f988349f1f112444786e71f1d3b9e3378ee69e23156478888469f8b224478c88469de73bcc3a24fc38cea1d127e0c02b01693efe1ad8353072d36b6250843f0d0615d46d64fbd8c961d1a7ddc4a1087e122a7dcc5d51f6f136c411884c9f6b))) (q (ReplayFast.packedGroup 6 0x48660a18f2aa42f157c2ad8ae4a42b195c37b5207856a1bf4903521381f60632908c6a10c05483e37e8731096e1c7231fc63f0da60ce2903c4b7240d483601e803f0319482e2ad900ca37f156c8df520983463522903c7210c5d3b6e76885210ab63b6a902c05100a61822901c65f04d947fe4c791ff1669480627d85f8a3ff07f442451fda39e065442341d383a608328fdc0370076137a38ec5c10e3947e622485910aa10dae1b58247067942ce859903d8ab240f28fbc2c3006533062a18641067932fe6608457197d46568ca91ce9e0b1fb42a1863d10dd1c7638e886e8d974364246469189721a4412387370cd2473c78286cb0da647ca8fac6a3232d47ce39b8837107a21bc75d863f068147c621783f0a39f15648e744f782a613da84fc779213d47be39b81531e0b156421d8f04a3af391c69281b11b51465e21f91d69ba302b405580b48f3b12e40a985590876465c75c43d59ba247bc2f241ed9fee07b43ce83d523df10c41f851ed89424602017c02f02cd03d607a816699873a6c22c8cc2a3d7035c15051e980f201cc15051e781ae02c2782cf05239d479670f8ddf034e365a6d1c2390541347e6d181b11a3d047e077811ea3c72d5c14389eca33334846d281b11c8533c66788e251b3206c468b4cf1a33236fc0cf8cf0a3c3378471281a71b3133766a68d5d036233728efcca518d606c464151dd8336067c67751db80ea01cc19851d9944a0c3c52a51d7894212428eace751a56047c0cb8db6a3a71b9c2aa51d18b821c7c0fe82e6a39f12e421d8542a39b1dfc42251cb8ca611aa8e4c2390661471e21783f4a38b1a1c78351b983d600ca8dad1b523720fc21e9c3d307e1470e513830f14ad3f5632a86590cbe3f528e0c145024146fe25c8542a37b037415550d1a1a218ac2f151bb8a6e05140a78300a37346d403e843103de17928dbc33105b546d62f590d103dd46ce38c8af8a3630a648d7c67f0d8146b63af8b0ca3570df452151a98ec22c4a8d3c1430241469615a815309763b5480051a38e3629028d0c4cb089a15328cfc69d0b221242834c66520d21dcc853519d850242fe1208fa8a0d3077c12290be8b1f128421f9068898b13142c74fc7887615747e345d78cca18342eb912ea3371f04445513b8b621b0a78bc4b11e2d3cd638f81fd1e6a44be30685f4a14f0ac485347ad8b821eb2852c1332275145e20d85168003012c00050a1826a42821ebc05307ad426e11e909a8fe7162c3f94f118e023c42814c135225d029606180a487ff10741ff479d8b8e40a2100c21d04011df611090a48b8b162c3ce45658b2215920e8c5c503a1170e2e2877c879f170c1e74467886a119a8a1c13f2285177e11b85de865f08f419750bd8cf242f2826c72d2099414e1199052a0c702fc831505f8196417a82dc14320b521f62c8887c90cb1c5c43248698e5221a2400c4251001138e21784e29fef1c3c7fb4fad83a63eb271dc0411c7546660cb819b1a65465e3f8876f0a853d6e09b8f5aa32b3bd419f51939d9e1d3a8c8c72d0c113c3e11c8f0e85cf21b43eb82e6a31f10cc29b518d86a20a828c5c07d00ee0a828c4c1cf03c5461e34e82a887c7192c248400780761fe43bc800707c546160688fd2a307195432f849481db03b40e24fe59fca188a02ec3b10389016e02d805900b93b5e3e687a281ef036407b409984763b5a04bc099012e198223bc4770cc145963869164a30310fc238517f8d3a10fc33e8660a2fb19cc21d855d08bd45ee20c84d308ae145e28b83e282b305740ac8f14a2f319f47d0917781a2024a8bac67b10c145ce2e0868d10b945c67b185d8a2df172c2e383f49ddb0c7c776516d8dc20c128b5c67d04761ae477e846aa10704ac841411f82860bcc08f51699d7e20bc294514987e245241e9848aa2cf1a847ef51658cf2179207bc469016103d607b80f4a2c7116c8b0c08322c13b263418ec8a2c302e4051515f885201fa8aec57907e1456e04280c51eaa451a8acc027016942763bc909c81ab10dc06a5157900e0ff206ac14d01a9145e28b8526865f053c19751558b2a14728a9c43107e94546215840ca29f053c21b8536a29b13e4092514b90161272814c2b7205145261e8842507e1451e06284590145451604280a2a287039c0905141847a0cca847c04b211d44fe00c802100fd420600b801f00fd2016209849a80233d2484040098022002422e88050145410e22e80a290a70f4c1f947ad90da214c2fc405d80ba095c82181e30f5a1ebc3c1878f01420024081507d847a18a2047c13320f90236046808f0cc144f62869136a27700dc0e2879f0f421e2c89cc779000a040a869c22b21a541ee01b907a87ff0f342f883fe84cf0ee413382a28ffb19fc3fe5137828a40e206ac03d01aa01fa89ac411079a0ff41f187b3101144ce1b58866a26319e47b34485890a1224330512f81ca0b3408040a584ae02922efc4310bbd44b60a2850d02413d6e0818f5b0a4d144e28980f302411ffe0778efa83cb085c0e781e480031ffc75f800107f93b5e06e8ed6908714045e745d78bae210c429512b81223c52894c3e1188d449e027805120e5449605d8b94a2472e8c09b8bf0a243172487e83e115d61834574511f8b8e286288ac0f91e2944468888c47083231627bad1151eea301209dc13b02662eca88ec0cd2237) (q (ReplayFast.packedGroup 6 0x41123f9c70b048e0d4454547e58e161f943f98fe7a5b62cea3f2d2e50fe61b7c3af92d9166d1ebe3d787e4909315a40e585b88fe74b9438587f325e24b943b087f3a5ca464c37c87110e164b4497287f3202a1b7436c8b1116ae295454584b90d1e1c6c4f68389210e2bc42c58ed9112a224c3e38857104a44bc5a986a1203e3c8459589a1022e21247f38506a10f27b49238b10a02b1ccc2df9015210e2c445ab8a5509721a3c38d837f056a21bc3bf8893108a1d3c2c38b2b203e40cc95b8af0a02b4054843c75f161a294c25c855b0e360dfc15a862ea02b1ccc5888b5714aa2d4c25c871b056a183484389ec8fe74b94385901524622b341a48a8b235a2d4c38b87f2a35b48c43858acd06922a2c80a92e5235a2cac96fc7190fe548c697291938ebe464a8d6c6a10e1e1b7c36c85952186102c297904d25bd464e80a9193158e0d245445015a5ca1a3c80a5193a5a219b497286f9235a156c3af923115d6464c59485871de6054c9055193a03e2d4438b858b02a60e148c9920aa4634b9437c92f5165248c497952f58b0e403a979d2e525a21b7c2ca858b070a3c443a785250e2e430c5a851ada5ca1c448d652f18ec62d5a75ad2411d694bbe2c48faea5cb4b5c97252ed8eca2b3a975c34d15194b8e0a991cf10723d8c40892e2a5cb4b94974c357159d4b9e2af8ee71ebe1d12972c70b16ba1d945ac52e387c23b9c353917ca5c315f42dc52d18e1e4b4496b8b4d0ec20d5c55c52df8c12180c7ef82070c59431635090c4a5bb1ad43304f0b84fe3c2a96dc6df25b315a476552d78db2249296ac57d015e1a2c8a950b18d3642c2969c6c1086a18a2428c58723262142968c70f0e162d2a967c5950b714b363068b4aa59721fc446904a8eef19f4783425584aa118a30ac7770c294b2642390b720894b1e24592c588521032961c4490b3a153207ac09701e90aae06d82aaa58302440b352bf821e13ba1f6c3ed09dd4af636c8f528ac7158c2a652bb895216ea95cc2af0e0a21b295bc60b1dcd4ad6202848ca30f03448c39176a56710bc021804d01a23c3a958c0d705554abe77383e121654a9e2b492a6a55b128c23552ab83fa2b12954c39f068d4a9e0b091f8a4ab406c0ef925511093b262bc8ffc85b33b241f782d89eab3d5488c47f78cf248fc30c87f69f3319f47cc52a581c641ea951c43b10814a862c285b69d6b1c0475a519f8952467a932c59524c9489e33c9226a08b1c048224f738cfa3dca773c7011dcd40be338902e9f9f10dc7e74493861a124a796c6e11e593e0e338902f03be3e0a914c5930ace4a843a392290db2194c85852a18b26191432590b10dce153294fc14f06612b862ad855f15c13e3e2c98f8ea53b12e42ad8f04a2a712b4238846d212211048a98f6ea5370d644d2520786fa481a2b7c4430d0e15bc9145299885e14da8b5c67d0d7645ac36052978b2e1c9c3ac51cb895a15f492885b323963d123acc3970eb14a5625085b8a5272adc2ad836115a120864108462a5230df41a046818d0246e2947c6190bcd3c161be8f049f0f0ad47c34f1d8b2e3c727dec72b1f794a361e883f290e31fac78c8870a1b71c3486d528b8d3a123a913c699244d175635f846b0c161752944c4f109ea14cc1f95287895a42f2942c4490b221552941d2550fd94a0639b82450cd62102438c5450c8221c293fc42f09e915960e58564a39719f42568437085e472c7b74fc59f8a1d3a93ec559122149ee83591e70896124293cc57924cd49de1ed84f4a4eb14b4939c5950b6549c636f887ca4df163458d526b8af249aa936c3fb10c949ae25e852d1ff949a675d88990fe21dbc25d85870e9e18e42a252678a5a16da932c4bd0a5a430a931c569095216448fc816d0b713ef620585228aa31a747b7454f8a9e154436f8fbca4c3032c3ba525fa4ba053c2db525d8b6e463c2dc525b8ad2166a92cc2990cfe3cfa843c5c1210e17d292bc8570be949462be84ad0b71407e2ca901e888b02ac22284708493092415043d58cf21c3c1ea522b848e0ce2914d2510e8d43b634e922a9e0b0ad439a815323e63c1487651d38b3a11248e992289e3719fc35e433986723c6c3a2523f8d3248fa76ac5891da949563e982cea4a711ac21a90d0881310241ec52518dbe153280ec88510fe21bc290901c824f03c4093523f8cf248fa876d0ed0681493e11882109dab0df415a87370972054c8f985450c7b190431e8ed510e147ce1be82b502a647ca926c665050640bc7bfcf7f1f5148463969210a49709fc18683c8a1e70ac412281df067e43cc1685249870a429a923c58b1f8a412a922c8972095490e43788370a7949067688844a47f186435e523d82a6156c75c87f11d761dbc44587450c6246fa91dc6790bc548e67689022a46f08b415251f78e520e4c7b65035870240d2160c2c123ed48d633d874687ab46e41ea5233911a1eea8b3c40b0e56459a918c58b1f891f0e2e0869503fa1f0a31fc7370fd618fa917c72d0c0948b6251917f230211ac05688011fa948ae8bc8f9aa11b01dc84652298b3a223a31fc63f10d9489e30c86bea30319f42519180a44b34e46e281971c59476e8ed8da29fdb128c21f8feca44710b41fc522182a6473a90fc6a32191487621783f8a43709141b6879ca373010c02085ea87ab46e41ea4f1189723c423fbc7f70bc9) (ReplayFast.packedGroup 6 0x128424741bb8ade2cdc5ac81bb158e070c544815303f6294c1be82b51e1242e45948b5113d212ec2c481fd10e21f5c7b241fb872640120e1cb5903762b1c0e0c391037b16643ad41bb93d240045948b5907de2a240e08a53022e40442b78b370b1212ec39a8375037a2c340e181bb01661a8c2cc90b9232e2d4457585c1108e0b9c41b8a210fb21b241a741c396b20fbc54481c114a607f485c8b5083770dd40e08a53037609d41408351133506ee3e287c90fb21e6c17583b1037507061ca9004837b13441ba856f166e2ca42c484bb0746251c4a282dd2022045c1a68a2106560abc18782e90fb61f5c3ee87c71e321e6c41385050a0e10541fd81bd0a8a06ec0e081c30a5620bc75f81fb050a09d613d863b04e915162b78b37165216240c885991b7e413c71241bd8ade2cdc2c484bb0a8a06f421c80b30d46166424a434f83fa17b4594901105ba0dd42b78b370b121a8c2cc8c170bf22bac1a7900f16ad305e2e68213182d40067848b5885cf0abc382830f05cd0fbe5ac83ef14a62d1e394892487df2d642cc836d07462d649298b570ade2cdc0a990010fe21dbc3f682b505ba0cd439a8fef252e2d4480b8b290b82483c25d8589234a4bbc58685450df62bac21c8b470d060fba929c2dd06da15bc59b8153066a0e8c3ac92970db22ca47d884bb0b122bac21d8545107a3aec80042778d2a09da918c71924d13ad6563876116ad15be2b4859123f215bc5ab902516b23ad43b08ac70942212275acaeb0ade2d5c339902516b2058454483850ec22b1c1ac83571336288412286ff05620ce42af8ed3161915be8128b590ad63f5c2a7856f161a2d1c0a88aeb0cde0d8c0b0836113362a2451081df070a3ad482050258892164c2a686e7124940163a4872920493d961be90049e27064469d45f98d2a10fc78984a11336122c7b283fb0f8a3c342fc522d8d461252909c09d24250d062c384bb24d221c41a088910c761d3a1f7c70d0aea0fbc9298fb4a04b40945ac5215884e10328f7c2b10dfe0ce28dbc7190b1a1d3a2aac73d242a15528d6c7170e9d467e10491909fd712e47f5427f848e09fa8c9c5c90b8e18a2738ce71038945e6443912f9ec640ba7bdc66f0df615743a2427786f63e1c0fe8f7b04ed42ce15888670dfe4a0a7f8c23703e11f0e12082810f850fae1f584f49fab022c01943778d2e0ddc3a74fa184aa010401f82da9e1709540378041007e01b48db4ecb87260c226e8c4bb02a61512221c4430cfa12b4859495f81a220ea445c60b25cd1fce0fc8f0a8fcb162c2c68af68e971a74245471184ba030c12c470f8892467a385c55123023e6c7f680d7054d09fe1c0833c84ab4b5c12a888b25d109564458dd104aa1f9413f84ad0cfa1c3c38886dd0db645fc7cd829f0e963f5213fc7e50e1e1c443f9858504fe1c2c4e2474b8afa2004783470b8d2e1d3c43587191582407c555427f871a271212ac88b0e2209541ab8aa284ab222c12a888706ae09fa2b8c5550b46154a13fc57125a219b437c8a9b0abe1d1212ac88b1ba2095213cc9b106fe26ea12ac8111ec64b442b8866d0e163b2c1f090451fe2257c12a8f6325a23b9c305904500721f942548f670d86192c13f82790fca1a9496886f90dbe1a5c3a588b90c2a3e8213cc7c725a215c433687310fca16fc36f86d9108210ec13c8fa1a5b2277a13cc4a90d3a0e3413c8277016607e48cf84910c0a16144358b3492bf0d544af86971f420d244b44fa1a5a215c436f824725b23e827f8c8e91ec64b44773860b208a00e41f088110ae219b43f286a50df21b7c7b3867f12e6095496c8ab30b16185212ac64104a93e8633687310b7e210421d8ab306aa263a765c70b1d960d345334ecba5a215c433686f90dbe4b64571874510fe3b4441a470b8ae21b7c385855f25b22b8a6e8c88b11221db43f592d10ae219b437c86df0e8a155c3858dd11f42157c7658ae29f431c4436f8ecb160137463f287110e1e4b5436f835712e62acc1a68ff114ba0544122838506791c2e2ab85710fca1c44385867d1ba23c1a445c5710ec2222a7b9cfbd08162154826811d1e49222e44592d725d5222e96b92d10ae219b438886f911163dcc5898b3d0ab61d1476d887e9ee71d842b8488b8ae24b5c968866d0df21b7c3b089ef1ee605441b58ebb11161d142ab8eca9ee71b7c942470b8ab6157456b45718e1615c496b8b5c9dab1c8476a45718e1627b41c685709ba3128c21f869d0cfa1c3c38886dd0db6200424791771f351fce251843f0d3a3e842458dd110023dca2eac57d08d515c63858571069a2a2a2b8c70b0fe6175459d85710dbe3b2a2eac70b13da1754595858d0e32412c4488f190e222c4425b87e50fe619f438786dd0db6054c80685450aae10e491645d58fe61c2c4f6912f1676162c0a985d510d6407c5a945d58e161c4458884b90fca19f496886f90dba1b6c44a88911ec63c6480685450aae18c421c869d094617542ca9178a25f13143f9c70b0fe62bc27f3c6290d851fce38592d10b7e1fcc4f686970cde1c4458891ef1fcd137e25c83e10ab2137a859c57108d5421e59d925b1655185621d8559097219bc1f087330b7e4b244238f11107220dc7b188111082207c773846308be1a4c26f82230842031409b86148fe71c2c3f989a1048227b23f9c70b0fe627b280ac3e12166)))) (q (q (ReplayFast.packedGroup 6 0x209c2b88bf702fe05622b8c8270136064c0c78c3b05e62f3a23ac9ff03be0d444bb434f8c9e191c1e186bc815302a41d1809b02ba193c323834f0d7a035c1328da2869f026c11e80a90b8e1724314871d086e05fc0c585bc815302a404d83a302b20b5404d83a301520564190906108ea026c1d180a902b20c8c190815d0ae21b9432786f10b8e191c2e485cb0dba22a484d86bb0ee63dbc2d885ab0b4a4a241a7925c9153193c2e385c90b9610bc83e8f6f07e515c61d180a902b215c43788ec90b8e172c8b783f70afa25122b8c6f1074602a40ac900901360c8c190882702ba15c438e8bb718be311c26b89130ee7255c78b4571874602a40ac809b0642057432785c70c8e172436086bb0c5201dc6d14475874602a41ae815883f719b497341598136057437286590de6191c870836504da0c5c7958143073a0c2a054c09b01520e8c1a6910281530e8c04d882702ba02a41288da302b20a044f741598c9e171c32385c9185608f496940a982b20e8c04d88270cb21bcc1a880a9068e0d3417990f5179e063c5ef415982b20e8c04d815d069a07ec1d182510bda43d44a141fb81360d3441381fa82b30e8c04d882702ba19643798351069a22ac45480a9068e0bcc0ac81fba1ea2fda0acc6e50de21bcc37586470dba05ec7ac80cf1b463cfa054c8ab1152056204dc571013631743b98eb50136449c37986dd11da02a416d835d022206240c28977154e28849498c0082132ee45c1819717a102be118820c81533ad44ff88ed0b8e2af43b985710136449c05780a906ca25dc0ac81df17c22ef40c78bd281531bc432c86f30c8e17342e5826d030a02a40b99054815f3ad44ff8ad10e62171c55e86fb11da172456287730136449c32c86470b9a172c084826d015e0d440c580a9153e2984510803305622adc08e8f7b155e07ec44241099d6a27fc47685c7157a1dcc2b8809b224e0574327864706ca25dc0ac81df17c22f4c0c88195170e300c24086c08137026c1a8815d01363ad44cd409b9d6a1dcc89386e50de61b7423a83651f420b6c0b78109030a026c4af8f46984f08b442f44759d6a01ac3cd85710ee6449c413815d0c9e195c2e485cb069a309c23a82a120a2035c06e809b01ce047478f9151091d11d637885c70b961b7403e823b1e3e3bc40c4818501ce450c2688c6316fa13e48c083f3188e13b422e8475226a314278fcbf7186643941d889fe80d701bc03582a0984f449c37286f306860564181806b107515c62e485cd184e437c6138eb50ee6449c413815d0dca1bcc181857101b646341ce45718cae1bc4037823b073a05642b8834d02f6060c8728c631452285c2ae870b1411309e613815c9d6b072c75a4c278c8e3cfa600cc271802095c5bc4c2d8b9217346164eb582ba1b9437985c90b9a3ad40ae864f0c8e0ee436084a902b93ad618183c9185b0a741064c178c9e191c360477382ba1b9437985c70b9a1dcc11981f10532217c1818c0586a20e723b9c15d0c9e191c4a182370ee50a5611280c705292fa606c807e88d311a41f94b298b8e173402082331e7207c2575c5c90b96144420649c189d627a24cdc6e50de60a5c42f8f469287193c32386bc918f15d41f948278c1605743f0c64f0c8e3d023cdc5c90b9a437c83943178cb2191c136829710bd05760dd89c115d60d6c0ae85c7169e0c5c57581bb13e21e6c94d431795d60d6c0ae8aeb06ae28a20aec1bb15d6057418f8a270b92171c31189c121c230141ac899b03be268a0aecaeb074606ec16e85c70b9a172c8938b2906ae209c4638b5118662edc09a894321ca301450d8221062e42843f080e101ca3d243c58f1517be041c0ad815d0116024450b89fb16fa2e7497191609287171c2e6835903e9231e2e385c90082231c49d90e712852ca6413803f224e2ca40858f1515d60e8c5a88c33039615e45fb8a2118c604e45f48b3d0aba2bca5f4c081089e02ac5be80c101da028a5acc03904421e025a8c9c103752ca65a88aeb037617242e68ef120e62ca41068079022603a44e08bcf17be072c0c78bf696a30d5c5754a218b9a172c5104b2994a641ca575c5c90b8e188c5754b0d8c8e1b747a94aeb837627042e386470b961b743648b4d10c23ec458983f722522bca563c9ff1513077c6024a538462217a4e0c5c9138128860ad8f3093d310bc8b749c1933618345aa499b8b8e2d32130c5c70b9a098411981f092df077c4cf494785621c0c12281df1f523e4c16749458cae1bc42e386470b961b74216842f08e213c41fb487197d62dc45ec80c102663d52435c589201d209e2e485c70c451f76077912a8fb730b460e83ad17d11f26350840b23211e6e120924c8ee71b0438ec43523251b265ae92ed16b117e63af81ba8bdb036c6d1456f88663cba2a2c9c1050625ba1f1c64507c514ae3b089508a0f10c48a4424b897a092a282c6d90dbe0d3a23ec449245911de34e8053009a10fc78f44158d3e1c9490243ef8d3a192c23c86ba872b10a4219848a869f013c029852285d7128423642e982c2474a173c47d08ed0a16029915e84f70e2c1c689b084eb44cc3b9919c83f712ec38e41bb84ea2a240dd856f166e20d43f88ebb0ede22644f481bb070a15bc59b858b10d6412c5a8871903f62ca213ac1bb06960d4c75a41fb8ade2cdc80f926515d6488458641c3887e) (q (ReplayFast.packedGroup 6 0x50c024829317d63d245b883c305e609444389027063302a40bb8c4285e703446d142e5809a08e40098f490b8e173402090e103e2414c164825116e2004488b812b17b21f745e0429382fe09ce5b8801304de3d240b6818317b2310c054914484df30fc101c0c501922dc40bf8bea8287103c0a14013802605ae117885e802700dc60680490406004c5e0812b0f5e09bc3ba816b052630fa0b5cc0d00262f0409587af006e0124137877504060b940b58b710186030413942e5901210cc2138435188230f462385010be2100a149c0cb019209ce60f8beb04720c620b5c03d181a004c5e0812b0f5e00dc024879704de1dd407d86e50de21bcc37585c90dba09cc6208f8907ae30f484582e5186a294460f80c7017a2fac5c8804d011205ac88a4273981a004c5e0812b0f5e00dc024879704de1dd41398b450b4a3112139c0e3025604641728c3514a2307c06385b117d509be5e0840f02860d3c6238417187a11ec23f8c4503622e420a1c5c70b9209ba009c013186a09cc0a18c1e84e709cc05b80c3017a287a139cc0d0432004c61a8203181a012401b85c70b9209cc3ba840f17f109ce0998beb077e0e5c1a6832a84df41f48884143877a09ba009c3670026050c1c6809a82871b943278756802730343e58273183e08640098c3f01960eac3568292802730341398c1f0432193c1b3814304061f2c37285c70b921d5c1d5809b0e9a311424080131722311c05e8435220a0a4a009cb8b0f6a202423d8c3d0be20804009914d080109ce1e1826f8472050c1988203981a1b943278abd05e630d43ae8203026604dc5f585a71881080e1798c3505ba1ed401b87af04de311c10181cf17fa0b54870420384e6080c5c885f1090e30f2137cb2905e630d40a1804f05ba01243da823d0e3a2ff40e7827303fe2e4413780b5183e005c044908116e2103c5fd87748e3b08f42e385cd008201fc38e840f187e1dd406280cb16e2414c60f47af80ae086410e8c1f188e23b43d74b298286013c2e385c900ee300c10b8219043a2ff460f8c4716523f42601c0b700ee01242e385c90eea2fe65c5907d188d2af616e8c0d00921e5c01b86e50de62f04185812b01c604645288c1f04322d146228bf9157a2e440cb8bea97f32af45f580c70eea120461f848717f12d1627c85c90b9613fc2818c41258a30f255ec5a70b52310461f841f24c1294611c83bd14a22e4406890511fa62f640d38c450b323012528c19703462fac0b68bd8949f012410e8774902b01240238c0d05ee2f023d7c815187e171c2e48623157a1a9424e431982960f1c19842df86320b7417182df178230d40a083c1072e04941cf83511e3a0a8a18cc21b061a07e437286f30c8e09845fe81cf18061ebc18183c1168a0c641288f6705451ebe62385c70c8e17245288a4f1ece1f6a18cc3190f5e0782601c23b180601ec8c94c0382ba300c130911301b6086c2e385c900e210d461f86230d4a301c5b88c09017e446c5c84c0980923cea603c04917f63cea601c23b081e464a5fdc0c5017230fc5c8804d01312fe62098c3c971f022405b80b49717103c586841716a32bac61e4b45859241c45fe82cd14a52af6207815d22212a2616e82e31ff22f02529c17b1759287e5c8911b16e126662e385c90c4605743528293183d1d76622875d0e9a026a4a2c0bb018e2e2a478c64f0c8e30b452986bc915717e45a547e18b92171c31181bb16a626849668a888fb718340dd4659832e2e0a23ac4750427063c0c88b808137084c32c809b06fa0e1c4de409b8696084c04d88ab0cb20e1c109c2130cb3026c52b420f8b921734116820e88eb2eec0d18b8481d300fc2e685cb012203a40194399856a0cd61228338864717242e68231041d084e4f785c901361734109833506460e646018c0a8647196413084750fb607f42e485c7168a0c8c1a68351143e266418781df17f51f6e23a85c90b9a026c109832318120d348e14475866a026c32c82610b92173410985c7157a23c45fc834d08e9196619a8323013617243f089450cb20e7c3ed8c1d219e09c45c746598136196437992a88fc317242e6809b0426301c3f085c90b9a026c1098323075e30223f0cacf066b0d2c19a85c90b9a026c10987e11816026c1d0433581361724601809b066a17242e682130742302a3f0ca8703fa26f2191c09b158e0c8c2e487e116a23064601cb5514ae07f44f74c0193660df44de4bd38b8e191c2e586dd10c23ec41fb4bbd80f601f41984ba397462fb2232c5c70b9611925d1cbe30be22fda586c41d08463102563c5c90b9a4352562cb7116ee135c5b047e186461f82557c2392379266e8758ba292df135c5db494591e227220fdc70103f5250e5a4896f1445244e32786571e9923c69558a3891db171c2e48435220d22ae4d98371139122a6530837b14710c8e2e485c70c4608f438e809b0c5201ec1918330904f1f0412e4773a05e49048534571886e05721a7c23d0e39057611d919282b32ffc5b4845917f902a65b8845b187d026e586809b01522b3a04dc09b02b208f40ae871d0647193c32383c30d81056604d815d069e0564054809b104e171c55e8977064643845634323815223c404d832302b9056604d815d069e0d44054809b02ba23c40ac832386420c8c32786470ee61aea0acc8270ae22f7c0b981588ae3) (ReplayFast.packedGroup 6 0x10bc27841438d82188a08fc64f0b8e191c2e4862302ba1b0208cc5c70b9610b42344101989e040427d84ff178504066258503178d03a60a090388117013c077808a81cf2fdc5f780a98c9e191c08c4005800a2eb40738bd9015205a45f540a981d23114054819f172103a60738bd901522e440b585a7227a2fac0cb8bc081cf02a45c8816b01ce169c0c88bea81cf02a45c881ab188902a60548bc1009a00145d680e9023d02a60a18c3f009a00145d6816b0202310c01f80e71e2a02040448b710152031405187871036201461e842915d5050e0268005175a03a45ec816b0b6216940a18bea823f2f6408f818f17d505ae08f8beb03c22f64147816a83c300140b78bac82d7047c08085bc823f001452941198d761a9c0dd4101800a06245d640fb8dca1bc402780530a3d038e02690188107195c32392ac8027191c86e4011809a03a2007c5c90b964852002c005002230bc1128221183e09845fe4005810600446178135000a2f04071801316e203ec080826f001d03ee0088c2f0b8e173416482cd17fa09a40fa4013800a2f040718047010630fc0088c2f026a00dc2e385cd018a003c08082c9059a2ff413081f303ea307c623911104a21aac1d78ef6801f038c0238c3f002230bc09a80370b92172c3c4878f0f2a3afc2079111082630f420684f902320b741718323181900160418c3f002230bc09a8037009e047c009878f040600145c880450eea3d240078bfd059a40a40808bd901c203ec045c5cd0b9600f47ea400f810630fc1018037023e00446178135000a2e4402287751e92004c3c7804f0b9a172c020800f0592040407080e500662f6404580fb96e20c648b0400f8022098460f8045185e04d401b85c70b9a3bbc0f981f5181a311c1288290800b020c61f820300261e3c08f804f002230bc09a80370b8e173407d8c1f000a2ff402087dd17b2039408082c91dde07cc0fa8c0d188e09441348a4f16e23d24139400580261e3c07d8c1f010630fc101811f009e00446178135006e0b34814810117b2001400787dd0eea00f43d58b7104ae078207dc011185e09845fe9029230a2f62009c08304de020c61f811f002230bc09a80371d7e0124606801300fa217a009c037010630fc08f8011185e04d475f804b187a00140018785101617242e5840d15d613e46208f5b093a1354621801301f602840c58b7081f70e8c0228b9100923034128828d12be307a009c049181a00140088c2f026a171c07d8eef17fa0b3400988c1038a072c5f540fb81f61bcc2e486dd05920b6c85082dd1dc1047e207841f08262d446204083802230bc09a80fb006e1bcc2e486dd023e020c5ec80e502d60b2416d810104c21e3c60f87cd05be2e4402280bd1d7e103c1d790a105ba3b8460681a304e22f044cc8b8b188d0b7e00880fb0de61b740b582db04c2307c61783af01a6020c5ec80e5002230bc0b582c901f61bcc36e82db023e172485082dd1dc2303416f8beb22b22a2216fc08317b203940088c2f02d60b2407d86f30dba0b6c09a81010f161e7c1308f5d183d05ae0418bd902d62fac147c195032231142408b9082d7004461781350b9217340b582df21be30320b5cc1f01062f640728011185e04d40b581010f221f9c08f8011185e04d483f4273810a030c050416b81062f640088c2f023e04d407d80370dca1bc437986eb0b8e173436e82cd17fa010413081f31f3e07d47778269183e311c1288c0d16e2030c02491170f061de48478b8b187a11fc7ac4083877e020c06080bb16e22e4401e804d09021f74622819b1781020e0088c2f0762020a08fc5c70b9208541148225188e307c35c84350c4d020e0088c2f026a07140088c2f026a1e843d187e30f9a004c5fe8261183e089404182c90639020e0088c2f04c2307c1128135006e171c2e681f303ea3bbc6238251181a423c1478c3d04e211fc5c840138f421f8c09a8221059a0c72008c0131e92047c0088c1f078a2fac063808305ca05aa041c0d901a62dc45c8827301060282172cbeb183e0b94063827307550f160b6816a802305ac00882e582e62dc2149c52b11cd00461e280131e9200445c8808301420944172811e80230f14149816b00261e2c026809102da2fac0998011020209440708f15078601aa1e2c293023e004c3c586e50de2015406080b902022fac5c880e101c6052c2408bc1024216c423f8518852705ac14980c1077f05b45f54293823e03740b580131e920a4c1d5c0a101063f4c5c84293859243845fe83c3023e23b46238223052600dc12881df155e1a941d58129029e2c3430b43ab85920f0c795416b82d60eac5f5801317b2039408f878b078e04020b5c0131e922f640b58b71078a0efc60f43c7826e16c462043c5818609cc88b43bf87562fac16483bd878a052c79543ab97b205ac5b8811f00263d2488c825104e6307c172c23901ba0f0c150416b82fe05aa149c049102a2b1c606416b97d62f640b58191172105ae5f58bd9023e12040a1c1951889047e08f8c1f02d6303401b804904de08641498beb026630fc0a186ad1e7509ce2e385cd04a2095c8378bfc823f0eac08f827317d5047e1728b91033a30d452881911782047c5ec43ab8472035c1e1826505410bce1e385ec85cb0b9432b864704ca062c235906a85cb00dc0b58c0d002609bc1728bfd042e))) (q (q (ReplayFast.packedGroup 6 0x46600285c70b92010449785d316d1022e060805716ca015c06080bb16be443c240819516f5015e02b8b8f0645015e5c7808b0c9e195c24a85a5007a2e3c2e6808f0b8e414c05d8b870116015c0278b93000a029c5ce85d300b202dc1ed86f10de61b745cb84a502322e2411681f300fe2e3409f849316fd046600283cd0ba60ffc40487ab0f6607941f282c909a2135c7788b7e80af02ec5c984a501762e0400283cd011e029c5ce85d300b202dc2e385c900ae2e5c7c4850107fa2c7c48b88090be21ecc5c483e5041e08b426b879b00fe051c5bf405781762e0400285d3011e015c05b85c70b9204645c483ff0be2203449887b91e1e41d45c6411980a2083c787879a811702ec5c7847b023202ec0478b8f000a029c5ce85cd0b8e414c5c385d3001e109c23d808b07b61bc436e8aeb02d6061c279416b972e2e74002816b09ae061c5bf416b8b8e17242548b0b1609022e5cd800507b61bc42e386dd1732166c08c808b15d62e0c5cb84ed0a76134c57f41199736066c5c040e78e360ad41a040a7886a07d2047c0c7128a0f1c0648c23011e066c2408c28811f2efc045848117aa0654614400585be023c002827309c627040b586570c8e11c413884650232029c62c8c2b0426089461940a78232023c07380a70452089c60d40e78232108420b82e518921e840298200814f04640478271000a09cc05389e909a2039c0df8c5d21490466323846504e2001413984e3138205ac32b8471023212bc24e82138426012c20983f6895f023c2e485cd042a083488543f781ce029c099800504e627a426883f704de2f7c0458bce893b04642578413009609cc0a78647011e1194138800509c627040b5865708e2039c0538133089e27a4268842f008602b4771846907ee09bc24e8bd501162efa257c11904e6053c323808f08ca09c400284e3138205ac32b847101ce029c099844f13d2134421780430b92084c0568ee322121274296889b1841084e0028273085e039c628850b15d6084a24ec03708421aac24f88170f1a44e208cc273029e191c0478465000a138c4e0816b0cae11c44f4842f008617246118c59044e02b47718c110092127420b811918911276073800504e6138c4e082710c8e05ac32b8471014e04cc4f484d107ee09bc5ed808b178911962e385c90c46023c60b42e584e2039c0538133011e308c2328c3084e3023c07380c9018e308a100c78d0c8e001413984e3138205ac32b847101ce029c09989e909a2010c327850b0922022478a80e10205029e002827313d2172405381198a5a226a053c00504e6138c4e0816b089e039c0478ba9018e2ebc0538bb10826046424f881b0f4a191c32b8471040207140968b9f01162e840c8911d16fd080600282731382039c04783b317510466047800504e627043568ba8814f039c047800504e627045d480c709c605ac22785c70b9a04645b08201176e0d3c5d58139075a07143cf8f49014e094412b8ff11749080600282731382138c0b58271175612bc1004271882e023c002827313822ea4113811916c200d4073804b018e04e41df4201882e023c002827313822ea4113811916c2039c271804b018e05ac22781bf0086053c1008b7f009a15bc11a8ba504ae21ec0c6812d0fba2e7a100c00504e62704217814f00863b8c5d385f116c2138c0478ba902d6113c2e4916104e21e0c45687b700fe080411a81cf1749023e323800504e6138c4e0816b0cae023c2508470842731940cd8bce811f05cc2e685c720a6001408c827309c627040b5844f13d2134407380430de21bcc10980c9064631545d88bff17b6013404492b3011e3c5461887910f2603e416687f5028a158429d8c570a1a422416e8124842705cc00282731382039c1098ba105ca06445bf42e58b9a171c829800504e627041098ba502322ec40b982e509c605ac227842f01ce010c37886f3009a022461392b31e2a2e9c5d580f90092085c09c8aeb175e104c84f421381ae446c0b980d70b9a171c8298005023209cc21780e700861274787821309f606445dc800504e610bc08c864f0cae2bac24744fb81ce04cc002827313d213442178b8d17062e545c38b8104422bac5c9804b08260fda109c0e7022a084a24ec0e7009e1274109c2130cb112760738b8103222ee224dc4171d7d11a62e385cd2216414c7ba43f781ca41ea139c273000a171c2e585790afa0fda232c3ad0389103e11e8efc87af107c24d882d0a4d0efe1d6878084e700141df842d0b96171c1f9811904e50f1e06380c116d90f16280877a877f039c0df85bc8757012c0248c0e83c30784626432381924492172c03700722e92147cc5f108631420bcc5c70fc22d2a073c00502f20a3c0738431023d080e35390e282f300140bc85b113d2193c32b85c90b4e14b444d848a82f300142e385cb05ca10c41f98203086205e2172c00505be0b945e986470c9e1aec0e58599013606ec3b1875f15990c662e490f9223d05e632b86f10b8e191c2e586dd02f10b9632786570b8e172c2d9848b084a231c40042df851e00120bcd16f07e615e4278817908e10a4637886dd1f990a3e2e385cb085a0fcc08c846504e7191c8f6426f82564a92134c5a916f5080e2e385c9095a188a0fac5c70b921ae47b841f385ee2b1a0f0cc5b0a022f220b5c6f10b8e172c36e83f707e6) (ReplayFast.packedGroup 6 0x1bf41aa867509120e642ad892889130d24469435586aa2292242c55b0dfa19cc779884688cb0f84200443587c2157c200439986fe0e62213c2b50671100680d8f5f1d850ffe380861487fb1bec807426f808e09ba1fbc6790bcd0f1e3b181ba83af0adc0eb43c1807e010c25e852d09e50ea601f80430ad90cd62ba8f9086470104021870d0cf217aa18fc5bf1ea10bc63398fc685cb06ac0d18da685bf348c0d38cea854b230c18788ca84fb1bd427a42738db21b9c27a42719bc6411c6cd415f82be14fa135c6fd201d09a633a833484271eec7d4420f8e023ee2100c57d1f2107d67bf902e83e70f8476141e59db648f443f902a83af0c7c7d041878e0e1a020b5c4a91fb90576028804f0dea1b9c1854147809201143e78daf19fe05ac0f98c8f0402051c33e86831c7607d46d58ddd02ba061c6db415d81a248da0a3c16b0f9e051c33c81d702ba37540248daf040205ac0a386791c7636ac0f98c8f08b2227c47c82570ba636dc35a8ddc82bb01246d7820102d6051c33c8e3b1b5607cc64787cf084e1adc359928d1b6e37746e682570ba622820a3c04519fe1f3c0a381f3191e1f3c1078ddd02ba23ec0f28212841f083c10081f3191e05ac0228cff009236bc11885db0bba37346d58459113e095c6db80d10549084e0f98c8f0f9e23ec22c845b1b9a376c1e8915c841f08040f98c8f009236bc3e78e3b03ea36ac6ee815d126623ec2e981e5251a3732100c1f3191e05ac0248daf0f9e1a2c33f868503ea377410081e502ba23ea100c16b0d0a1a2c0228cff0f9e4a346e681470f9e01246d7816b0cfe1a140fa8ddd0d1607cc647815d08b223ea0fac231085617f431341f3808a447467f41e5884e10946ea84591b99075e6e6817d884a4a320b5c04519fe05ac06980cd191e03446db8075009236bc3e7817d041608447d681d70bfe17f46d5826d1bba1afc0c3c25702ba228a0bec04519fe1f3c5e68bcb090a011467f816b019e369c0688db7009236bc0be82f11b7e0eb406980750f9e19540eb820d0bfa377435f815d116223841c7839311a2252c205827d0e32246a0bec16b00ea01246d787cf030e075c0be86010419061e0228cff0f9e2f345e5848482fb011467f816b019e369c0688db71b8e0ea406980cd191e01d40248daf0f9e2f2c32a865f03ae3adc10685fd1bba1afc0ae88b111c2252c1c18eed11a23b9445190d304ae36aa0b5c04519fe1f3c5e68bcb0912024a0aec04519fe1f3c353814788fe375209fc035008a43da08cc77d20ee40a2080c0e313920db44de40e3870a0de44da40bf831a09ac05840b78af214cc2dc818d241a2fa2047d1310d3a12a4305926d0915022e33790b480b33c04512401180220614008805902e605fc02b847517a1016600880b70de21bcc02a8fd301f1015601e85cd0b96038a008c08b018602e40628057000a0f6c32b86470b92004402a80590b62003c2d585a517762f945f68bf317ea029c613850308ba2e8c2398ada80b3030c05c80c500ae02dc372864f0cae2fbc5ca8c230b4e01346138c570eaa026c3a68c37078202d41cf8017072a3c3c8394055800a0f6c32b864700b211bc02a40598dca1bc42d885a5170a11fc29140558a5e14b400286e50c9e171c32386dd17de308c2d385ad02ba1d543a386bb18b2051c04d40118dca1bc48aa808b0186015c00283db0de21b74047813f094201540088bbb0b5216bc08081191791015600285c917e230942d485af014e309c0808c5b1826117456d4011818602e402b805500b200142e385c900222f945f680a7184e0f342808ba308022b6c58f880707c220a42934011800a0f6c372864f0cae1bc436e85a90b5e04043aa854d09da026c05f8c61173200143f2816b09ae00445da416b800a069c3f284d317b904fe047808b018a015c00283db0c9e195c323846f17de2f146248c530a0204fc2d1848a827f314c00283db0de21b7462a811989da02fe22e84d315a5023e04580b9018a00141ed86f10dba003c5e28b9518a6121c62b84ff034e2f6c00884f31762135c57c408b80ae2d9c0458b7302322dd405f808f16bd04662d88118811f022c5b9808f00ae2d9c00283db0dca193c32b85c70c8e17242e586dd08fe11bc5ba80cb16da04fc21485ad081a1d543a3852d013605745be86bb028f4484455413f800a0f6c5bd8b630dca1bc436e8b770a3a13fc0d38b6500222b142798af8811f015c5b385a916ea02fc04741199f12003a047c48716bd022e5b186e50de20fec045808f0b0a148c2c28b6100ae2d9c00283db0dca193c32b86f10dba04642d687550a9a13d45bc809b09b21f9208cc503000a0f3402a805907b62b145bb852722ae20a2047c08b000a0f345b1805716ce01541ed8b7b011e2dd42d185a716f22b145bb84570a02145a047cb7b00ae16a45b3408b96c6015c5b3808b0a0614040478b7a811700141e68b6301162dd405f8b5f00222d9408c81a716f5046602b8b6700aa00140be8b7922f6023e2d38b768117015c5b3808b04d20fec32786570b0a1252045c05716ce0fec37286f10de61b740088b650b522dec291855502fa00141ed86f10dba2de42d8853b16ee13b42698af680af030405d8057221e2d7c0458b630902066c5bd408b8182015c047910f014e2df405d8b5f184e2dac23f8b730be2046402687dd0115)) (q (ReplayFast.packedGroup 6 0x73485d85008ac300e401d87030bb1155625c91fa8a9b0b447c9825c8a773abc22c8cd0801300242b7452b80122882142c0090509149e0048f728a470024362451f8012472a160c009058114760048f168a2f0024787415b8012056a04cc0090131142e0048f2c8a07002442d450180123c0a1e2c0091e490596004816480670024019407f801201fa098c131078913fe34b8492803b13fc00e8e8308b239ea00ec45d003913fe65b8cb508ae32ca27dc459191909e613c8389070628ba279c6f124ee0012271c6fb1d99049e37886e70dda1b7c09344df801210cc79943d7826214041eb44c78e6a3faa257c3870fbd029611480a48017087c005406d818201b21ccc675073100f6158803c893b17e458843418e320d0202ec13900b9124e38c885089131bfc92a44838dfa4a72071c38d01c507d612281f4852b0eb414a4203892e080a23ec70109bd11ee33792ae88cb19bc80a44558b12400a229c0d101691026263840888a315ec8e244438b3a11f21fbc25521550f9612a8712828f011c0a343d58cfa454a1e6c72b21890c2e3818f8280831c0c879400da2420012003c009086e08ec7a2400388b2001c3c180a30006003402040f386160c0c07991a6878344bc44a43a99c1235140d18dd686730ce40c64393832233f219cc063003e0d8c05843358c8a192c2474323833a06bc6d042db994638f422c8e34854b321c22d8dc8852706740cc8cfe84ef12847dd848d223a424211fc847216e3b9a041c00507b615f4041420d8aa23e6c11d84a30cfa1a7421f918108d6035c1ed80051e420a8208cc1cf0231078e12a82da814b0ec418e400b84ae029400581e284170f3420883e4840301dc03a862a839b00240e68f0283af1bf458041878dfe2202076c41908423a9a048c09110ed01c6335824105060962037c703048a07d47c183a50ee501b6076911880d700240278f4280c31bf42ad8ef3237d010e30d86ba808300ec22c84191fb10026004835711ce0184020801903ad01065a3804107460e5c03083a300123db43748f0a80830d34004403f9902065c634403d8dfe48aa00dc867030e1fbc3549256802f0a0c85f4009802e255c45b800900360a0c01e8359114900f600d8009116e0a1c4734009801206ea00dc009007a06f400d88af11be0e4c1c888c9119e061c85c893c803724940de83671186075c37f8009007e006c020804300de01c436c87250e52083431585e9116e232c49f8935055e07f479a85d70fb6358a01ec03d12a2002400cc76503750026461801712ae00244738041008600641fb800900de01b419981d7003201ac49f801b041a22dc34d893510b2232c3948ac880d722dc37f869b003601bc2e484430e4a18143018935041608fc443887f0f7e3b448ce9133114a234c33f8ee50906432200cc00900de01b419981d7116e1bfc038860b003224d4314806b047e0a9443f8ed1226621a44694019916e01b400c801b0082010c0378679088617ac106893f0db21b847be8201119501ae45b86ff00de01c42e7806b0c52229411f887f1da244cc1a888d2847f19b43a285571fde3e442c988ff1ef624a2100c3071e3a04820ebc03d12a101ae02082510502077c0358e4a80130d2c00b801b00de00240eb91f7127619e422191b9041a1b8436c820106060f0c79f420187723cfa0ebc009119622dc46989351f0e3d3c2494009801201848fb88ca80c3005c4ab4009916e0b7446182af0e06173c01e801712ae22744a888d30cda075c1238f8706f647bc45287ef0fda3b4403081df1ec61efc3e98f970bb20b44859825d0e22107409a8311001241ea0ebc69b0b9e006c03780710cfe46c414c8f6b0c521c947ef847b1fdd061e1238276811f1c0c8104061926a234c3b988a4807b22dc0c3893506c2230c1ad88e706c6229413a835311a5005e03083a3002e061c047836106c601ac45b88c3126a229414081df0079023e03080170ec606ec47f857b1f2101860308017802e2542030c35b11cd00f602080431c9a00f4653845d0afe393a00ec45b1cf1005e3af85f9011e24340eb844f003a005c12a893507820ea437d891f25ea24a200ec1d700c20c8c100801d116d08061ac8292803b230c45286970e66090449a86730b7e0072030c08f121900760ef80611d86080480d88870f7e0074420420188a21174413864280c319cc422884f107e21743e0888504ba115480d401d88a6097200bc0610032005c00e832307a9075e04785f9121a0cd447f408f867217e414988cb03ae230c047820111fd023e45b86970e66157c3398465127e170424489350cf208fc45282411f86221c42b8841087210ec0478591125108fe45b803d00820a64431826d11a608fc1c191ee8913119401e804100de01c42e784350c52229433f82991ed1119633986fd0d32110c49a8435114a19fc14c888b0d79110e33c848886ab0e0c43343398bf21d844738355116e0e2437e804308ca234c15a8247088623fc2af8673067111961aa88b7007a010402188630692230c452844311fe157c80d888710ae124c23289348927010402186790bce122430585f5127d12260208043251d0d56494835509120abc461448986aa0a4c461855b09721bf4244901b03764964452448980360b7438d8733110a40748058587123e459c49f435586aa0a4e3a0829286ab) (ReplayFast.packedGroup 6 0x21da0aec2150e261a7c2ef8309031e0572091d26b02450c76352835705450c36743849b1d010c2670e8e211b2e108413741f1864638aa060c197033634aa05bccef033e36da004c111016e0d341b08357031a1094046850b24d614d40608009027f16e406fc5990a89030629a8533018203cc06f908100fe44fc2dc8f8b0bd903ce35282a2819b04e40968d50818314d412a84f30592134435285a5237a029418683310a8a0fdc18484c3226e0f5c20740bb9aae338c0cf8d6e814b03042a28fef014a345464d8e211c4e386c09a831d020e1d943c78b530c1e04fa052c133020e1e443c591370fce1e7c678805d014a02ec69640c19ae231dc6ab8d6501820ecc3a640b78d4a0d5c9588425011a095408884f30a1614cc29a80cd016e0cc415b836102e627ac35385450e7603cc20a85a503e1105628586c8816f10942998535019a1a941ab92b1011a142c0b989eb0d4e02dc0f8c7131c3a064469340b782e614d4299811104aa169420a80d9016e13d484080b100461bd47da81f103c5033602680cd00fd1b2617287968d3f418c82f8d268157013405545df9ae21a9c6b445dd8fc61f7466d40cb9ada35a463b845b019510c6119823903c510961b0811121260d5c4104415885a1f82207cd151b2e06c470f43d7a3ba4752065cd6b1ad2032c6a783d71acd0b6606080bb18d905766cb819119dd052e0e381c900fd02361ae86a5011a0d5c16c8361047a37640a585dd022207241a6841509de10c42078425073a057216cc08d06c21a942ee8357047a0b640a7833108cf2d1c2a242d9869a04442ef84c1047a13bc2de843108ce18b416c86c88bbf08f47e78ec109dd17761ab808d047a095408884f31ffa053c1b0833107ee15120f5c80912a9023612a811109e61a941ab8361102a1bb437a84c1098619640f185df09de10dc316862b0bba07ac0468415886e1a9429a81c9084a1512046c545082a1a7c0468032904f1d642a24821924a151240ac11104aa13d435285df03c61ba449286a506ae0d8415e45ed8d4a17b447545458d4a0af2143c545051a0a1c4ae480d894a007c0b347e181b21f82404c6a50bf22562364c111097e1bc437386ed04aa16f425586a101ea149c0c6408d811a025c0c6450b86c20d5c1ae86a5050725843b289730506271215ec5ed0d9217e456640aba0d60af437a80ab0a151096315841500fd0bee029842500fd0bde68682ef832e3632079d26b04aa049c82d82f705f603cc177460d8c1a265a061c04519ed02f605e80c318d5201626181208263011c098406b80d60c8409147f5833e065c6ee47e5833e065c6aa47e3832e06746a947d79a4a02f43eb47e1a10203da3efc06b06421f7a24dc04b09351f7e07781228fbb06646724127a4d615e40938fff1ff905063568cd6824b050493581248fb728ac4e4431d826a041c3c887e706391f5e6af826f1b51146637686e3086e10ac28c446f8832456a113c6470cae11ba10cc7d70fb6089c10c8e728fb71f5c733821d1ced1f5e10d8229044a39aa3e7c13916b11f360a282848f97292c0dd91ff13bd1f2615881f524960c2a3dac43b09ed1ebe6c48de3032e34223d2c7a50352064c0d28cea8f4b09c40c8818f19e50b9616f82e5031e065467f42df8f4a0b9416f47a59a06360c0d88dea87670ec41d98d648c73116c22c8d3e8a77125c31c853b1d4918e622d8457198d000e20c800287d30fa401945f582a614847688ffb1d7114f639084bb0aba3c12073c15301cd138e2c5855b090a1e9429e876f1112225c2718451158217e454d9287157114f62c587a5090a12e42ad86fd201a14f40a986310c721d1443f888d08a246dc3af87b50f5e17d454b856f150d1ed652c8aa90ade2a4a3d7d01f15351e962c5875f071a12144e1838d01c615bc4df4009809a00223d0c423045245a20eac1d503dd1e6e07890c68ac712fc224856285cb064417247979a0a377c0cb8d848f2b395c74782cd1ae9153e2b3854e822b04547ce818f032e343a3c9ce3308ba32823c6ccc508b23a723c4c0d100fd032e0658c7b018635a2065c0c5019631da3c3c7870f121e341668d7d08b636023c6ce9f08b63a723c4ce6108b6398a3c3cc7f198a0b34656477d80a208c403f44a58956129403f477b8c961914026805309291d76380870514351d3611481391ce20c7238ec08f10963b0a389c7130d5a1aa470347139bde1a9c6fa46d5807600e401a8ca88d8b0e041c68a308d7f36440cb8d108d6728b415789f68107020c87643bf844a0efa276c6f709da0f6c00246ab86e20abc39a84bb022e21b43eb903680df0ac4037468387c23edc8224681839612a42de4659846e08f40f1464386f600f231ad20512810c7e158831e8c4f49fc2784617a0ce28643828b068c2b1854550855d152118562ad855f1529180e06291448c03125c7ed45ff8c7218d4921433d848a4a043f7833c8beb1d843af8abe8bdb0e8c1e386c88bcf0e0c82445d7a57222422e6c9e5150e219c50e433b8daa0cea2ceca8113f240bc4b444518d2646b213bc451100209da0e9c22b03a5149e04680b0840f081c30e922e841340cc3e482310412102c39686a1240a149c28c8fbd023a05141e280090929164e39a92a28adf15f4106456d89663f8a2aac0350076156421d8669104215520e6c6790b2a12a47b38f3f0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9407883e9029a03c429b842f0d4a16647f784150b5a16c406083eb111e1a8c1ca86d90c9611242f1874709c205043b2861508ba2bc2078c599030604ac2d88fef0e761a9407882010c46223c35181cf04e6176c04940f1830605b409585b10b323fbc44786a3039e1b6437486e704e6013407880f90c4e226c0a5848b0c96214c1e281e90bc9185673f86ad1d550b8e70a82e31b3d02f667883b105bd02de05e80b68c1f16b42d89090881f10ec03040ab8156103a301ce31081e386435487d71c72391426c8d5e824f049c8f245e188b6115c64f45df885e15160be8853091d142e645819718e507560ea85e10cc113ce595811714a9033621b862b1fca1054155806704620764066447589d64a62220c02722590fd62d3818c872711b43438fd708e211041fa410988ea042205ec0c701790bbe1c984f303220bba279cd0d031e33e20a0c2710eca00b2060c0c10d520502270c615154a2a742ac8ab487d70fac285421d9a3608740c8818f19e90bde27082f687d71ab42a242f787260fac17b44e18d5a13821f5c4f307d515163538e888a173a0c3548eb285f7397c17d8d7a89e706440c786ad19f113863cb83eb87d606440c78cee87d734540d18d968727368468e81a31bcd04561f5811507263e72101d0e304061aa461144c39c16063c6ed44bf812602d4325802b258d12f66d281af1a41126e701818f1ba5126625f92c2882f1fd420b8d0088e7011c6e7446b8c8e195c23544298c8e195c23944259b52391c0d38dec8187011c06144178336352a1fbc07d07ed01ce03b80730a6d105621b862b07ef01e429b43eb822a363a1f4d08d207e14da1ebd1a1005d0c261848eb2824f049c0cd818f1be503c60a280f087671a148684323847602e20b2cda51c5a06946f440f18e7604847ff872901e103360b283228177033405d43318d1611c2191c70d07d600ca190d13f2102059a18ec15305e10c3632592028613107420b8ea285f70b3474d42d984ca0632016d2cd16a500a6014802c855710dc70b4285806e00ec01a8c7884fb06640cb8d368187012c06140bb817635340978d5884e343ec55c426f878a122a11ac037007200d463a402f805600ba117c22f031e06546ee422f9b26066c70641cf891a10a40e740ed882603b2110c6110c1e2d02072c0e5044208a4732412b8dba13ca046c08d025508ae370827c805b00b40b3413f827e063c0ca8dd4844738dc0d38de481e7011c079421d9a16065c6c541f1833e33a20f3ccf90646370a0e7c6a302bb12442468447081904fe702819b1b1903de01d80c901ed04ae13887a51a0606bc6c141279b0a06546db4125831e06640cd8dfe824736fc0ca8d86819b04cc0664107829e4502082c02b081903de20c878081e701240228cec81cb394c1118ea081bf0144116807e8197011467e40098af2002205dc135026604ac6cc40b9809a1e22052d081016102363d287af033a0664674400986ba0022035c76512a9002600481cb00d60024088808d21260d842d4834d0a8a2d1c3ac408d80d616c4004406b80d6072c004406b80d60d8406f85b280d7002405280cf009a0534035853300fd01ae0798009011a142c10a806b0b4e0304088850b011a03cc2ef8361001249ac12a82c909a20d340b6871301ca04143c785451fde2d1c3ac86e709ea226c09287850172451405d899d1b7102ee01b812b04de126418640b9818a36c40d38e84814b00240e58009014a04442d8909306c22082052c6a5001202ec155806b011a095408884f30a160b24268816d24d6071c0e480b91ffa13bc84986ed05f61e6c06581070f1e1e1406080f71a0a349c694845b014903de09381231bdd02e62688533050a01fc38985df0182013c02880e5020a03dc3c7812701723a1c10e8e68820f420c08381371b65049e3c7878522c636d40d18df08247068c6d840bb801202ec12a811109e60d841a6926b0b6216a47fe90930dda1bd43cd812303c608ac183882682470c8441340bb82220d8405d9093104102ee004816d069a0d8410a806b011a095408884f30a160b24268926b0b4e02ec38985df01ca04143c787850182029400e84e10a8a3fbc1fb889b01ee049c05c40f79a4e1a9c69640b98f0a00dc05c80f71b6204ac18640f78d4e458c74440c199761a9c65a40bb88621ba415b8826814b45843018d2680d705fc004c111001201d4035818d1fa60444035836106ae0634004807900ea01f4212808d0a160b2426880bb227a030493587df014903060778079022210c415b812281770444035836106ae06340048215084a023428582c909a204fc18e80b724d61694052822f046a02ec0558e211b2e384c707826f039e184483c40b785b2345405c8c9a8157030405b408983e23472035c00900f201d4033807d022209540ae808901560c2409f80f709ea130c25e816500d6079c0f1413f86c20d5c09f4309822200240ae80ab20d602240b9807500ce0954279830903ce078c11781d90c9a197432a80928613059427a80f907d10576004836106ae01e4212811104aa0574198926b0b4a15147f78309100a13d2198c36100f2095408884f324d616e42a28fff0a260fda0aec31d001205cc1a6836106ae1094046850b02220954268815d24d616942a28fef061213d437a86e70eb20c84183822b03c50c2603e80f70d46) (q (ReplayFast.packedGroup 6 0x77c338825c897b12f43b945e9859a31f22f3c2871561178e1918490854f0a9c35d45e1850e27721b7c28106de32c48ed8cbc8bb7170434a8592895712ac55944c38e32130a137c4a504dd13b659b8765156513ae4e38389146d0966140824104b1139e256867d08e1130e38d8a44818310ec06044bf818a427225ec3670f9112ae509830f149512665598763167911fe3b18aa288e71c642c38fc4805b00b45ab43eb8c360faa236c71914e9111e3b08ab2884b1d8452e441d8ec22a6a20ac761155510463b28aaa881312dc16d4407867633021f7d23323390d06158834087af1b941eb43eb880e484214bc2970d8108461c1821110cd003e327800f09290fa632586530d750c961f7928a834b06941928e2e87cf0cdc6f181b31b05089e00283db044d0f5e36e86f30de213b21e6c6210c3e01fa193c3271a2d0f2e50c8a13141a08fc50243b78d6e1ac48bb41a5864a06921d9c423083e3aca1c9c3870d890dee1bd81931e250dee6ff819d1a210c9619281251b2206846c44337834e06b46cd43279bc206a471143258326063c6e3431f8fca339a18dcd3b1b8e065c7174199833212f491243098d3a46c20d2cdeb034a369a17bc6e30dde0c12175c17d244e226a173c25521510b9637e86fb0dfe282a105c67504150b8e193832500fd0b7e2df87370562473476142db8e6e0c7a155c33710dd0aa606c8526835f348c0d78da6853719fc79442978d32099c7f34283800a117422b8b7484e7053c79542719bb64824705416584e205920ccc2730332065c69c42739b8a067467e427184e206640c78dfc84e3363c0c98dc481db03b41844267886e10cc3614265800a10742088c5084bf0134029848c845f0a5c14d807e845b3e8c73a83b11c3d088e32586530d81088634987171f89079637e855b06da079210cc3810079084676385e6841719b44ca41f1870600f208ccb6f16ca2d845b4811916d502f68cc80bd1bb6065c6a4417583563462095ca2b11521f6a081c0e705be1afc0cd81f0810302042364003818a000a00dc37b0035040610483cc81f30de451540f1845a0aa2073c15105c9034e1bf80e6819f16648fa40c3888e1022060c36f0f8502f60cd819f19f902ae08080e307020dd4530404b809611ca048c4b9041d02067eb842f0726487202dc05b1d62336422c8eac807f00fc16d405d997e116c22e8e9480b7016c667845719a9016e22d845d1d5100fe2f08792806700dc18d400b8b32002c02d81490a6e3fbc35183950896463c0e780730169002e2cc888f0e521b94351875b00b6450c27380cf00660614005403382223fbc352835b06c63f5c195862302de03c40958271051a049c11780bc8017016c2cc80d30216033c273849909d613443ad888f0e521ba436c86a3228605247f786a501820e8c1c88091076e0ee405584370c56080415586230efa030c2dc80670b9e19340ec8127006611fc05a8081001600fc26181950336363a01fcde91b4a069c721400b8016031c01f879f1e921ecc02e820b208632540c78c8880bb01740c7819b1c0101766c581951b9900fe0638f5d00ba04b4091400ba3c200fc005845d016f324464181a71949002e51e82e3041644d440187f9022e1ec43c18d950016320a01fc2231b3900ce05b82e5022a21dc67882df043a00cc02e83cb0f3e1ecc1f3845d007d02ae02d859901821d6c06784e71fde126408583910156024635192c102ce073c219809081a7139c27582ea8183016c0b780c0819b034c7e940c180b6166444780cf09d61b648a18fef0d4a030421b8623019a0ecc07c40c1819e016c2758599111e1b94351875b22863fbc3528103045e0a8c86d80c08207033c02d85990157450c05540f98506049a070caf10eca2a6a061c43721a2188a02dc59904ce030c02d85991fde16ac08140cd886e3b12061c0cf0b324a5402d80c301ae033c2cc8fef0d4616e4219826520d621dc05840c3819e016c06185ab223a05d417b40c381c2128402d911d00b605cc2cc805b019e030c3518fef01c210cc43b80b10e76223c37286e70dd21a9407c80bf04be0b9c06683ea820744740e740e18b3216e4067c5991fde033a061c0d90b7103060a083e880b7016c2be805b0182166494a40c180b616647f785b10b5a11b4307889b1f75016e2cc80c100b63b2c7ff405b8b3203043ad83b90b323fbc06784250b5612ac02d80bb9fa60632055c1270d5203c202dc6a5084a166444786e70b564b0c7f780c1019e1d6c1c887290db20e8c05b805b07ee105492e925f042204a410c80f3031a0d5c1ac83d700524b148f881ef050a180c2f4878104420fa202dc5991fde030406780b7084a10cc35188770d4a223c2d586e907461344139889b092a460c06188530b9e0fac31582ab1f9e08c4066821501760384055805b1eba1e7c3c587ab02061f9466f8ce118ce095c8c4405ba3be337483d805b1c22344c0d88d94884b16647f780cf111e1b94351873b039e105c03984be882f15e42dc40cf8d4616c40e780cf016a00ac22592c687d702ac35483e9882e475a133cfff0e52223a117c26720b904ae306899481e308bc21240c181e216642d580c1111e1ca43ad839706860632078c12b0b323fbc078807303d307a47e092c483d3223c37286a30e76122c3258092825716647f781ce81e315e42cc85b90183) (ReplayFast.packedGroup 6 0x2c4a0bcc0030d3a193432f81788353193432a86ba82f312042474169931e284c4ef92cb203504c609881688287050c59d4175870a0e344dd4169965e162459f4159906a299c53a83fd1501050e5458b2b14aa21d44f641418ebe2cf209dc31f19b904c62c5926e824b049468f819f033633ea092cd471c81047e4f78381151904662c684cc82170de42754055834a01541f381251b1104260d083e681f703ec08481ad034206d4681410981f60dec6f581a91a4503ee07d810902ea378a084c195033e342207dc37b1c5d02a654281fb14e5029e1c589ac81371834508406d864a123202bc70305bd01560ca833680770ad4948402d8b222032009c03708dd004639086aa801f15ec13b400d8c6e17fa002c7010d05000e001800d000a169c2d8825e800b000c00780548007003400186e50c9e191c0e580050b4e16c4054875500261aec15e40058022000c295800d03961bac1eb800501f600b40bd8712805b015c00680030dca193c36e8ad721fa0a0c91a85a909c21d5418c809a800b1bac00183d70022001401d8c5f09a603ec5be845d005900ee006817b0022015c001852b001a072c37583d70dba17242e38623246a138407d803b0e2600b201dc00508ba0a0c053834f16da0ebc5b7402d80ae2b5a008c011015200ea008c00300ae00340028c5b083601b435280fb16f200b40b48bdd010a004422c80c5228e3d2c24f40fb82fe0032036c00d02f604ea02bc00d000600141ed86e50c9e191c36e846b0b6216a487f84ad0eaa047c04d403b801a000c372864f0c8e169c2d8875500261aec08c809a805b000c62d86eb07ae00145da813b09ae2b5c22c801189523152006c00d005a003c2d2864f00a6195c0268494801f000c00286eb0b8e1b741eb8057001e12b4481890f0abe0f8491a8938801f015c375800307ae1ab40298051009e00141ed86e50c9e003c2148469002243f42698c130c6900461328011000a00ec62f8bcf0262314202bc0fb0d5a014c028804f000617246318c15189a07842f84055800600141ed846b0d5a014c132804f0022014401d86eb01f60f5c37781e112060a0c22b846918a631240988bc4805b244c006400f80061bac1eb806c801b000c0098141005a056400684a9000600141ed86471e0e193c37285a50eaa026c32b86f1000600142e385cb0dba015c296928900ee1174084800f02160152084c5c70b9204245be4057800a171c02b414182b202a62e386470b9215c479f8622805b193c0ac800d0dca16943aa809b09520462006c0030b7200b40548003000a0f6c23586f10b8e172c36e800d251205040c282828283193c32386bb000a0f6c001846b0dca01dc0a0400d805a193c32381590d7602a4001800507b611ac0a1800d18b2115c3a680770136165c0054143800614aa016c02d02b102a60ac8003005a318c0548c54805b193c2e386470b9215c40a1400d8b8e172401690fd001a157c2ad8ade82b3000c2de84a90dca047c0a0c925013504ee2e485c70c461bac00183d7000a316c6318bb509ae43f208fc5c90b8e188c375800307ae001408c849d09a6042462f41198b92171c31180030212318a06ec39d033101b602780530d5a03ec377828f0b8e003449b405f81ba10cc28b40038312000c03680a70c8e3d9c02f406d8312000c3238f3f00bf16ac32786e50b421d5404d857f0bf217242e386230522001424e802d0e19000e0c5800300da017a084c5f9005901de2fc8af080db193c32385710d76089c3728883013600142e3857f0af2015a02fc0030c8e193c2e385c9212e080a001c1830312000a02bc5f9115612741f08af08007062c2bc857d0ad215fc372864f0c8e1d64130806d07720d5c1ac83c30eae16ec04d858500061aec0e285f902f1000e1d1813b0dd200142e385c9023e188c21586a511e20eac02b8bef16ce1b2410b800280af00141ed805700be05643e790f080db1d640bb818b0af215f42b4857f04c204ec32786f30b8e191c2e485bb0b0a04240f1806d0d7607140dd814121c901b6130811f047601dc15085c90b8e188c1288317023201b43be809a80db1bcc0f1805906322f9c0368bd682131b94327864704720f2c35d82bd0eae41648868108879708e408f90f500ee3e0218cc0050b8e1d845788b4b07c22c420e2c5c706320f2a02fc05f042e07143d1880b093e1afa02fc0050076017c3c0881b093e2fba3bec6e512491d6632785c70c8e172436082038c46080c0dd413189a604c2389c7130009029606b80a48e9b2b545708aec8757309c1d5471389a613645d9470d92de317a377c0050b8e23d448383e1122d085e5f0821717c51ba600284190836314a09dc13b22451b8e46d876112211b2600283db13351b1616a826c8d7f304410b8bfe84c7098c7ca45f18be22462356c06900ce464a353c231060d1a6e34d86868d4742f434346958d361a5234fc2232515120634e84810d2b45dc36041d383a60c02345c6af25b9152e33c867d210a43a436142ef8e7a152a10ec115043a115c17744e589ca0f92343c6c321321b02329c72f060d18ae2bd868723d9183e3078ace8c4f15dc9334621a3b22b3230dc69d07c61b022fec6c10d861a6492740af8bfa02ba307c71b1469143e3078a0c8a13143c2844615a3862b3a140c2811319183e551830f148118361878a448c07))) (q (q (ReplayFast.packedGroup 6 0xe52116c14521b214dc3a5843707d107a6361914f045903ee1ce810901f645648e0409580aa02548fb801a812b025400d41d780e643648e09159091902562548095063a16ea04ac09500a9056634e8490812b05dc2bc85ab0b3e15a42be8557012a1b2c08140958d3a46c403981d70e8202d40158027012a0d5c8e084cf0e96061c08492c506ce0ee485e872d0d863cfc1f2820b0c1619241328745055a21fc76880a902b207c2054c0a91fc208620ebc38f1e4e03ec12680b480ab05a402a85790b3e3fbc03985ab03ad015602a8741057a15a40b4857d00aa15e4292814115e62cf4596846f14ad05063b08447146a2a8c1c583fe80ab0d2c02a81690b56167c2bc85690bf215f403981e915e606ec0a08433162501561a5805482330cbc1e440558af205a42b480550aae14942cf85ab00e615f408c81e99fde075e0f481ce82332cf41ac81d680ab05a42cf8fff0e9209e41d0811904f205a403985690b3e3ffc2ab86fd24b21d241d080551fa60e642c5831a82b3162c0ac441b84ce1a6a08cca4102322be2203c719248d075e203848103ae0df420d41d783ae162457e448194d629e4237c5891f5e3f2c22a441b8dfa0ad476a82691315101e5218a3f14921bf44354393872630021d5c177020506961d58aa682130694084805487cf054c20343ab956e121454f431d8ad215e41d58b0106960d5c2bc857d030e161456b831d14dd0eae2ca83570aae15f400d85a10b0a0eac34e91b1069611bc0ba83e708361a5c0a988790926261a237c217090a29ac2358a088837121453343e7890a27321d5c01b0afa15a42d0869d236207042ab834b03e1086650b821913c107c653d8b3d142607c44ef42f18cf20f3435d4169803605a425483e684f7403c178815314d905a62bf816904f62d72008c5bf0e06004213dc1690af215fc58881690afe29542bf857d02d209ec2c58af113da1c6c34b841a84f715fc2b48b3b02d315e40b483ab159e46a40b4827b003615f457984850b0a4aea1d5c57902d22c4c00d827b02d215f41d54469895216547ee442992da27ec21a81cd15090eae57984a91fba1614242427b88d205a60b4827b0716109a13dc1690af209ec1d58169003615f41ffc4270e361a943b0858b11ca23a454d8fc5095218ec34983ff158242f455c44278ec228d21d5c56902d2111a1a4c4250ec2162c43c897284f71d8455141698036109c92c857d0af215a42ab816923462c044c08ad713a219d42c5904b0d2e090444a88910b263c643688fa482d315f42bc801b0ad2155c0b4827b09523f742c2859509860d2434b874f1f8a22444bd876d20360d3450243498d4a22d41d588b9139a18ec34983ff13ca42f44f141698ad2155c2548fdd0b0a1654261834902d1109e00d9259003615a42bc8427160212a47ee8595148229bc0698af8884f006c2b4857d0aae109c13c842909523f742c2848510f225ea214c4a91fba165426189bb248e299a213c6fd073329ec5258399131d02a60548a6a882326cc1b489bc81c32b945818a4d14fe03844f041d794e646ac53988791309070633a867312f1050e31d83fe81c319cc37e8247084d006e070801b0afe15a459d401b88522d1c0dd80e1085215a478484ed0ad215e42ab8b0103ae199c398859921721d6c1b3839106ae050c58c84b7142600f400d4143935e275c90389b881c310a42088b4703763c242b4857d0afe155c0e080e10aae15fc2b4846f0382155c2bf8569028629545668b2b0b12211c41b87d920760d3451241c18382050a237c5790afe2c42208c42908de06ec2bc857d0afe3c2424080e1090a162420844818eca2a8a237c1bb08522d1c2148f09085215f42ab81c108de120c33386fd09721cd485c83570902299451686b3150e080c4db44838b32249485c875b0e2a0d9c1ab86fd0972199c39a801b08d6054c3488483134d006e54389bb003628bc4fc82af040511be21481c10af215f42ab866706ae11bc0c38a4114de14f457c44818dfa11ac4f98ed5140511be5318a011476190c4e544298afe15a42148b3b0bf210a4234c56916790f1635088552186102c8cf84c9078910a62bc857d0afe155c214846900ee17e423781bb0b16211c41e8ebb10721a3c3348a8b076e27b2237c43b14e22c3c0a9868f0cd2162c2a08839107a3aec1db89d288d315fc5ae84290af215f42348af288d7054c37e82b10e8a018443f8641247111a65898a8d0ce610ec0a9806088671bf452b8a8d02a60df434889ee885315fc1a582bc88370e247e242038e42080a143c6ff10d50a062f3828705021782006c70506e60abc25c800d1f890ff61e38b1287cf16642dd43d78d2e0f2e82582411d790ede123902d0da6164a1d5c27b139a277c7e289d08287050c2c48b2a803729145938a7513b2006c508437b888e2cf2177c1531db9000e00182ee869f000c34a433780061a2a192c0030a110c7e00183b68553000c154429b80060a6a173c00305cd075600181d48633000c29343178006461a07ac00301e9025e00180968607000c8bb42df800645fa148c00321990a3e00185148507000c27440938006024a075c00301d509de001866084cb000c37b42618d1e3b6452a4227870e28e210bc6750ce625fa06fc2bf071e0b8c39783c906060c1408d80de8407170436b84ae83c31d8427141c58dfa) (ReplayFast.packedGroup 6 0x1284190836b078a157c0f889151da6241a0f8c59b03e224221e2c8f706062b721b5c55d078a07c456e43218aae248c482859b03e249f4496427d82ce09f40f540638b2207ac0b3806500c6019c034832106a609f6254813b8ec61d844a44125824a07ac2d481670e9204ec0b0804d009e04942a380dc827704940328063009a013c0338069064204ec1a1819882e3059c3a481eb0bda12a4471413b8b4207aa092c04d009e05b405e8171009e013405e816700a60f9c162812506d6163409d81670b1a0094026804f00d215fc2be85790dc60fc426b827c87cf013c02680bd0b5607aa1b5c04f009a02f40b387490afe2374491430f81c20dac3bd874682cf25641dd816700d70c3c00cc8eb003201ac4a441678396014c010801f009a013c2cc81bd08860e440b343c58aba156c47943bb8b321d6c5a38fbe86d7019403485a506d50c3e25481ea84bf0eec0c641eb861e097c0f583c511d61d8c4ac43c5929a0f1c47141eb83d60c3c1ad894904be17e44a641eb84be0d6c0f5416782ce040a177c55d05dd0cd612085da84bf166412f430f878a0c3c12f859912b10c3e02680532516112423b869d04be0cd4036830f0b2a2554481892b12423ebc38c876f248a22ea187c05300a2019c0349175061e18a495e8608878b014c026858509190dae2828536861f0d8401180251fae1c1c1b1858323690c0e262890285db157c05e41f18a5a07c2137c41d15e508c63b08ab8841346a45514123a3c2048c0cd818f1bf5040639586a11e4640cc9028231086e14c408084a500fe39bc24580d10445040610490331e4608c439586a1240a49947dd85312062129424585070c9604047d686df0bd508268198f2304621cac3509205209a0824264853104dd046e8198f23046207c408d84a507890366187816281630364058409b81362aaa16fc697236d058e01d8a250afe033e0678a270076289417692d70e8d033e067816313f200ec51282ed0afe1d1c36f883510fa284a0bcc7390b061ddc16f84a3010620040bc40cf807628940678a130ae60bb49388746819f3aec44c87f10ede058c4fc8385007628941768861141a054c2c59221246211445028a11203e287201dc0cf0076284c39e82ed144e0c0c2fc40cf80763e3c509403b819e28443a0803b13fa01643b28a27069f3c740dd403b8076289c2fc80cf14220bb44628f3f0952165404a8fdc85bb15e418e40cf819e289c0b189f913521a5c96f40cf82c627e4176873b02a60b7401d89fd0eca06ec1b586c70aba2814256834f019d00ee16e816313f20d644b18245168e00ec4fa415f82a612ec15a837d02bd0dae0b189f906d626a216ec5891e12284201dc16313f2054c16e803b0fda1fc4412876f0396482c50683e70b3208621f3c5250a5a115450843038e1e1a741818f3e877f14d495f43a188b212fa1ccc12509a609f671b8d41032e37320f3c01b0b69031e06383be8113022413e81e6872b091421d815306da1ed4368833c872709e41c9438f8ce6103a077c0ef1ff10e2e1f4874a809301247e443879b360ec46dd436f8b3e05a21a4c55f20250d161a18114867719cc1728744863b12a4939426381ae098a171c5350a661402135cf090b32002c10c4221895216642dc421982d216da105c1690b6907c60278fa683af14b458941c183962aaa0c4c18903c50696768815306da0cec2fa418782a20d120a0c35b15360d4c5338361140a0de456e876302820d8c0c387ed214e25ea0c3c7190afe3f5c56b840915cd05068ba81ba82571a6430287f30d7904661c2858b044102a6095909501510386769835306b6046452e852d0aee45d4384835b06c6160408c81bb00161d1c33183611f661cdc567897305da2a6c5558ab315721a3c12282b108761c6425d85bf01c104662bb87090e8e0d4c1b08fb306c645d42968119037605041e38b4c828305041e38a8c82830db41769069078e268a08cc00b037503e654c83c715dd038638187a681bf1b6c37684f0815f17e44f740a981f210440954055895200a402a8f77012b14bc298850080ab015401485570afa15e42b48357015212cc25882e301be0d641e48367030e02bc070858b012902a60548f77005103860e081f0815f085c3a2887f0a423b440578a73085229aa057c3e7043102a62d5834b005214bc1ab85690afa1b0c30582230a5a167c3a085570d3a073479f874b10aa46c4272820b20fa19241fd832507920ab41b381870e8a21fc768888710ae02a443285cc80ab00a40b4859f0b5614b4297853100aa02bc117857d0d3a452493d91c9073e15a42be855701c20d340a08615159e27bc52b8af313460e1c1b78e8d08b23a2a070c0ab01c20d2422340e1959e2c4c0708af31346486c54640af805205a42cf85ab00aa088c1cf852f0a5a1a7442a861b0e961a1c86c80751fa6042202ac02902d214c429785ab0a02148c1a5835707420462014c055168e00a204ac0950c4a3eaa04aca67090a29ba014c0950e820af404a80290ad216142bc857d015e069422380fb89c62a8a057d1a90ec22cb4579826b167900a695d809500aa167c2d5857900520afc1fb80730d3a075c1268537029e463411186c30d3a1d2c35186871df21cb418340298af215a42d5859f012a01541ce80730d3a09348dd80fb00523f4c24683e3015e3d9a126c43707d2)) (q (ReplayFast.packedGroup 6 0x341a020c2951dae3d7200bcb4d1fae2d72002c5cf000a005c33e84ad0afa10fc8f68f0710024474945403389461a7433e82a71f35005e0208a2700662c4c0dd8a8d06a22d744d189ef0ab6406c8cd8016808300cc01ac353151900ce58980350066288c4ff835b0cca173c3ae8a290ab61d1443f8ed1206a26aa019c035010e2c4c25c85cf0eba16fc39a82b10082267c4a1894b0ce2091402b8b5b0ab61d140b88401091209a40518887110a0f7c114877f0f7e1f4c170871100660b4202bc041006a0d6c5654041806a021c020835b159d010600286650b9e2c4c3ae804101162692020c2b1089e091491c824503be199415888450f761f447cb8561205e1c44168895b0c22184c07f8056806b021c0dd8035051a268a01aca27010e268c0dd9069074e251a00ac06f04ea091415884b90b7e1cd4144828b013e1c7404783df07ba1f543e880570f7e3b443bf80ff0c063bfc19f8041006a05543c187b7010a005204fc28b051201bc33883a5062a429c02b87ef07be45c2043c58f000b2c4c000c00506a2000201cd2ef16590006002836315e600e4128800102c6235c46c81ad151d00e6002800102c61c0c29c80fd0ba2027c43f803915b20d8c57a92170e8900e604f887f103a203c00080fd0ba6058c0ee85d100720ac400282510e06173c21d8157162612e42ac903d026e136c22f80c50846056c3ba8f49222e0284043919482b70d8c4ad40fd813e00140b1884501fa411458941578aba0cea07ecad901460d8c57a40a385623e5a04fc163000a027c29092211625027e29c8ad906c62bd4336921708d5021604285c2800b00145794057848a0ac40ef867109721c0c3bc876b0f061ea402080fd00ae09743de87bb107e1f4c16d8ed1059e0cfc853815705c200cc13a80850bb207441ee8768810b17bc1024057806a028a020c2450562077c3388703008215340ab80a2806b021421e815a800b059c58984b90002058c381843b0cde0f842ac89a303be10d40f98465259200144268035013e161429288131046117c09b8601151e256c15880570e3a13f43d0416795e60d2c0b18167130a0d4c5538b150aba406c44387bf233a27520b3cacf02ce268a0d6c55907c219bc21d87030e8a0e3c44388851ec6204440f904508c645f409b81dd010a10840628f5682cf058c21a81f3109e1f048ce835313e100060008af28117156c23540718b123742000cb13047e16240b1816716261cd425c847b047e156410787030876022c062841f1dce211429091cf109a208c23e813707c207ec07e8085109e1f0424b85850aaa16fc2948831105220ac3fd88071e9202848fe81ad03be01c4000877f05660b2c0f38403079e22fc3b441e79dce213c3b888450cca45cc12983b50ecd00060ef8ee7109e1f04038852910621fec3dc882f108a206433286a50d9a0c2c0f387230d1a45cc1218767062600040ff85f683cf14947c2831122d223bc0e581e682cf2c4c0b38af282e345e480d4167897210ec23d823f02c61c0c2ac808b1dce2134107841f1046059c417813702e107362bf8b5c82e316242944167818a452a09bc4b90ab20f8423e813709b5056e25c82450562010419f87ef0fe23d8c3b78ec309b2150a0a5c419074104ee2d1836e824b08f4035403b8dfe00ec08dc0090375045636c916c820340342a0843b15ad03ae075811281cf3c2456e40438d3212c402140d588161654067811b0589033e2ca840b0201006600c82e280ab006402a40b180320bc204ac0190129017e00c805e813300641e6407f803208ba035c019029501a600c81cc80cf006426f40078032001a032c0190a3d018e00c916a80a70064160405180321472027c01901a9013600c815a805b006404c402580323bf2011c0190a05008600c807e803f066c68c401982ce007c3af80190042007c0f584a10952008c0b388b311fa0e342ae84fe8033008400f81eb094212a400c81cb02ce0134027815101ce16843af81150aba23f2010c01f02ce1d7c00f81eb094212a400c81cb009a013c47e89270ad2164476980bd0abe242a00fc02d02ce22f434b802100461c6400c838d0e9e224402888d50fd622540f584a91292128448286690396007c0328025009a013c03483b7125a15a42c88ed3017a0fc44888537073101461a580188047007c016892302ce07ac2548022805b0d6c00c40238ebe2472010c019003e059c0f580210b0e12a448e835b0ebe248a010c1670b1a161400c81cb003e013402789150ad202f41ad81f0803f007c029804f0b2a0b140f585ab061e255200fc053009e1654162801903d60134296801f121e072c2d582ed0605007e029804f0b2a0b14296801903d601340e585ab121e24ac2ad80bc8033007c01681eb003216bc031401983d6128400f8019005a0194010806b06c2044c19c81eb09520d843bd806500a60144027806700d243fc7eb83630db21b84199862d060e181c0114063809a013c081401f82ce07ac2d485a1095212840678019005a07ac0328021003e0d841b181130162063200cc1eb0952018c00c40cf827623aa031d17502ce0f1c47540238046019c0f780650652014c02888cd019e23ac45389411c9224da016c06302e207ac032802100ce04941a9802c824b04942ab832080c704942ab806304fa0c860f5830f02da16da0f8c55703d6) (ReplayFast.packedGroup 6 0x28e2b4857f0afa00d4007857909521a7430d8f3f0d86088c8d7906b0cf2141c3a58855080a1a1c83e8237014602bc0ab40a38d86182c2bf857d014602bc065858b1d0a32e422c8e7c815f072c7ee90d902ee049a051c5690afe15f405181cb06ae015408f40a381962b3c0518b11134a047c90d818905722a3a051c20903f62d3204cc57d0b5e071c0e481810d863a1465c809908b2067473e400f8af2003c01ac0090375003e00781cd23ee04ea007cf1d1fde3bac0078729030605a2007c5ab07ee106a004c00f006a002203bc38509ed01861c2803b82a60d0201cc35702c50026007835b00121d7c34780e915160e1401c835706b2058c14492491d76226413091b708a22cac06a8b5280730d6c2c5858d210d00260048591001e0024352856306b6159403b856906962a345ae80a3069221fc8fc8ed102a209fc0574009801e0d6c35280090516003c1ad8b5d0d4a0184051803b167a199c2ae843b0e8a21fc290834b151a00e42c281530a8100e6352800f06b601840518b5d167a199c2ae803b0e8a21fc29081cb24f200e2004c6a5001e0d6c03080a316ba00ec59e80c1039607c42dc852d0b0a2cb4004900f00ed0026352800f06b60184051800902c62d741ac828903962cf43338dad169a077c0748a8d0562091425e90230d521fa2074c34b001d018659e80c1001e0d6c0e58b5d0cce1a9437e84b90ab61d1443f852100c216e42c280e90a7d018624b84a100ee01842428525254103a60a9834b1519018621d855b09721bf4030874502a2221c4428811103e118490984dc81831a9400d407183964b8201ac1cb02a9003e078800f006a12642b3859b0b2201c45558763165901c627c803501e2159c2a78071018203a489b85b6818303c401a854f01820d0c1ce40c181e215ac2a7856710fa1bd4373830502da497a038c0f10ace3f5c1b0856b0a9e03bc7f98071146a1d8c52b40718656058c08b80710ec6470c1b88dba80e32b3c5518ab90d1e163425b85bf03e500d600780f10d4a48a42cc8b471e1224940aa90b90eb6413c525800b16321c5459a8367022e1a341b1803505020a8c6db4035a4522cd4525836305021f2c4ef82a30f8a07f46d98f0d2401003e038858b0b12003c5678f091555003e03885890b16161407880c1165a003c579803501e21a941b68153036e1fc43b791cf07fa075c2bb824a81833fbc06081ad06da054c784800f164e2b742e0868d08760d8c19e89868183487c1b18fef0e6a3c240078a45164e261c4ec8add0cd603020d6cf0914e901c615381ad0ec601c404e8a8c80e306b415380f100e202762cc8b47059501c60a9836d0ec61a940db87ef0fe21efc3b7836313460a34122866b04b602743158af3087648841ca807107fa1a34596926516a906de7fa904104d2268a0d6c2a701e229740a981ad001e2a6c21d81b7159e1a3c07182c115560b44910854108fe155c070824b849605ec31342d18ede171444b8a3508a20b1606a8ac0858301c476791b6836f003c54d843b02a62d1c784875b02aa28d45558367037e045c0db8070835b16642ca8acf035a2aaa153c35301e31a9415e80f10eca119c51a8f09217216640aa8aab1582413c08b89c5058a07f416085891b5e493c76f8ddd0d5236da0afc5890e421cc40af8743054d0b3e2cc82cb872e1d6a078cacd0d4a0af44f691e31e1242e42cc8b4702aa2cac5a984f314aa413c0fe82c5058216246db8daf01b603c2162c01b20490b0635284ed167508c61188b4c8567295c2138a5481df03bc3ff8218855704447bc42a7856a0df425d863d00e212ec8f94057864e015c6fb81911a5d06ae0d58d071bf6067c6f041ab8356345c0ca8d32835706440d58e24834f069c0d58cfc852b450c0c6428b894201da144c9a30ebe268213ec6550c8a1b12137c25505a60992113c38d044d029e05389c884d7265400289928337066c640426986be058a105cb070ee62602067c59501aa102c0679167091a428c105425d82d216f2129c4a904a316f40e685ba848708cc828422f80fe46ba0b0c161072d08a62e086930e2e0aac420420f9e6e4144886867f062d081659c80051691055e0ab8b3c827b343c0d88d8e826b04f409a8d7e83ff15742af8b0083a3074456841f1803616f203bc07715e5032e1378af0808f011c065406f811a07c40b784d900dd07ce399871b0bae3b620f8cdc11a6a065c71440898112116c6378c85032e32720f7c07f1e3507ae89d82bc801f16042bd8fd7001d079e1f5820700d5075601485b8837306e486541cd8b3207740ea81cc83bb168c2ca802883ab07542b4857f02ad07562d1857f0b2a00a40ea8719165507562ca85a3005215fc2bc81dd03aa2bec92389da83ab07740ea85570b0a12ec7d2876f112e0ddc2ca85a3005215fc4f641dd8b2a168c014857f0afa2bc20eac5a30afe15f42bc859503a300a45568a9d154a101c4e341ad8d1e4b7a0ced0ad24461b0a0c9c55f03f609a44ca41758b1a0842049c69d0125059e26583d882b719cc21d82ee800313440004157888e2cea0aacb4704d504de0ea81f6823f2d3c0028b3e81ff001c01685b281fb05d408f40a3893a2c4a050cb0914e2283c0fa8982813f0c94245408f829211d2043c5a70b624b1a042c42d21d245941f8402584760092037c5dd1ab5015e1938193033a)))) (q (q (ReplayFast.packedGroup 6 0x2a3207cc3a30139021607c89c4806300c404240ff84e2069c09e40cf8952033a066c52d05b901de08f8b2d04f21d8455585f9019a29d407f82450cea27641c1869706ae058c85387ef0f7e1f1c03b85bf0b822c8459386790c321fdc36c812a80ef033453a811f165a27641c180ff04f21d84555835702c6429c3f786970bf2091433a8731108210e403b8add0b26498c58c4077819a29d408f8b2d13b20e0c07f82790ec22aac1ab8163214e3aec44c87ef0f8e3d8c34b81c10bf219f492884ad0baa16141ed821108a23b0c38a8b2700ee2c8207fc11f165a03fc13c411f823e06f40668b47072d047e13c83a3001206ec0e0811e81ff261c3af81bb09520c2420a40cd80ea2cb413c876106962aaa043c58503a901d6492800b8e4e1ca40de8753010e086400581bb037a1ca43938753010e08647ff83910e4a0d3408f832b0596048c6789185019a3f4c03a841a810f00d40de87530ea21c9439381c903a2060c2d980ff039e3f0404341cf8952073c2d940db81b60d4415182a1047606a40b6834681071cfc2ca808285a315e40c642cd86f607a202ac1cb00a906c66e984fb1b95007e0d8801e84bb072c12e426f886e053c010408d82e60232040c73d05ae09bc2a4818c800b00140404157800a055a159c0050565032e00280ca83d700140f542cb800a1882085c005021504c60028130858300142724059800a016215ec00513cd0ae6002894e856b00144a942a7800a2aea14bc005169d0a560028974851b0014523428b800a271a144c00516950a0600289a084ff00145784279800a2caa13ac005151509a60028a7684c3001459d425b800a29f2129c0051635092e0028b14846f00145664231800a2b0a113c00516a5087e0028a54842700144f64209800a2d72102c00514bd080e00289f083fb001455641f7800a2a3a0fac00515a107c60028af483df00144d241e9800a2cfa0efc00506c9075e0028990835b00144c441a5800a25aa0cec0051665066e0028b22832b0014541418f800a2d0a0c3c005162106060028afa82f300145384161800a0f9205bc0b702c206540cd4161991e063c64c415b800a0af2078c225043e395201dc03b001206ec0b0815b02f21bf476a84f90b3212a40ea80f113bd05e615a800903761bf425b87311daa080c2cc90b90952212459a416187020df44d8415b807600240dd815b0b12498c525415b80121cec0dd84f90b3212a404181d5147a06fc0ad8349149621fc8e9870f0f32061a01dc6fd031205e40b08a57149609e401d803882c3062437e82b502c23b5459e4179800a0acc76a815682c309e438c800903761bf425b862f0c7e156c448926305be277a033c5b700ce16e20a8c345033105061ba8226823f00a411040f981b226c2057c005015d03c60e590b10a36474c394816081c719dc19a40e18bca17ac30f83d2814f089c05340a18d32008430e81ee810308c45a540778c3204aa00bc5c10d26164a002c3bb0009005683e86a70c51001603b801506b62a8c1ad811f000a005400b858b1536211c41e8ebb106a028202dc1450a1a006a00bcf6100ee05e401a401587460d842bf81d1002a16f404090ef1ec201dc02d921d0b72001400b80e101c5005e1d183610afe074400a85bd01020d8c03b811f0a723d8400b91eb0359038601f83b1024d02062bf81d1002a16f403b80810b71016e0e8857f002a16e42de807700b602062ca83f680b7074403b857f002a16f404080ad07460d8c150801503a201dc2bf85bd06c2047c29c8f61035a005a00ac57f00ee0d8408f85391ec205fc00a83d5002d00560bf857f00ee00140e8811f1ec203842d9921d002a162c02d401582fe05ec7b0807703a215fc07085b3243a0a141a9836306c2185c002811f15ae2b9c0b18a6712f624040ef82450b16069400a821281c3001407080e38b2a0502070c5a702f605fc0b681c706a60e8c2bf836300ee00140e88361023e3d840ce80f10746058c07180e101f2008c8a086c281f30e8c09383af003a3e340a8839d0f29038603e910103ee060203bc00522ea0f1c1a981d10aee03842d9858510c21a242de85810e1245d4002811f0012075c1ad817b01f2296c278843b048a12d403b41d786b625c2002c11f06c2075c2bf87410009075e8ba803483a300240dbc4a90375067629c8017878e00241024005800a005a080c1530b1620d477a8100823f0d4c0c48a7b1ec206241b1819d06c22cc40b1811f131d06760c4819c835b19ec14b419d86b62aca0c4d263006903fe2dc85b304460fa40a680fe8303049c0a882fb02d611646bc82cd1cb505ae2f48caa82a3054422b845b18f20b34654415182a2117472c82cd1aed054664b8cd318f63944664412780ba330c74b411f84ea277a078c3f923160672074c3790b163f12060c58d0b162c62050c35314b9006e81c8294801f15e40078585039a168c2d0801b0afa15fc2b483570d86182c1a581dd06123cfc33c80a114fa28544c884bd166502860508b4b047e29a450381f512f902be1048b10814708f494f4099a0d61a748d7400f806a15e400780a3018202640e580af02d502662b4857f0afa02642d685ab005204c40f481d0813302640c18028813315f42bf80cb0ad204c404c8252818315a42bf800f02ae15fc2b4800f006a072c02a8b3a815f16ac0bb822d024d) (q (ReplayFast.packedGroup 6 0xe5c00182670a6e15e41104103822a06f40928397069e045410c8fff02063fbc0de8003223a0b4412f83f70b560ac2092c1770441028608a82ce803f007c050411b831a0b648f3409382fa024a08ac72903d9026e94f8f2b05aa0aec17382f903b1007e04d801f19e6067c6cd40a181420c6a053c1bd024a029a072c0e51e760bea087c1b704a10366004817d03e50336067822681430a4c0d7404382fa010c050409b803e06840da8cea808b01146388cc90826121c29d4045999a026c66480c9008a06440cb8c9303de0b1c89b914320b60bf4665828518f2049c657841f09aa086c79e409b827204b4093905b03dd02162858085032e34f422e8d42810b07bc6e94019800607c2005c08500320024066800a8033026c00c811501b2185430781c100b2161c10889c481b3006408a82ce80330364087811a801700240f08019001616640f640198376143c1658163003202120f0c2cb0c2a143c0f080848377297406c8a2e810b02142554025804a06ea0a6c14d0375069e0d381ba819f033c0dd4003800606ea041c0830375033606681ba80ab01540dd42dfa2ca06ea095c12b0375028605081ba813302640dd41e783ce06ea117c22f03750b7692c81ba8127024c0dd41a9835206ea021c043037500ce01981ba85b70c740dd42d78d3e06ea169c38b0375088611081ba816302c40dd42b1883606ea152c74b037505660ac81ba81eb03d40dd42a389ce06ea14fc54b03750a7619b81ba85371a8c0dd42998c3606ea148c5fd03750a0e1f581ba80db01b40dd427d87d206ea13dc31f037509de17581ba8447088c0dd4271853606ea03fc07f0375099e13381ba84df1ddc0dd426d8ade06ea12bc56d037501a603481ba840f081c0dd424fa45e06ea126d23b0375092e73781ba848f1c2c0dd42438aa206ea11ecf990375019603281ba80c7018c0dd422da47e06ea10bd1810375083e7f681ba80a301440dd420da36206ea101d1310375080685e81ba83ef3d9c0dd41f39e7e06ea0f8cf9b037507b677581ba83d718640dd41e98d6e06ea0e1c6b5037506ce35881ba83631a740dd417d8cfe06ea0bac67d037505be33c81ba82cf12b40dd41418d8206ea09bc6bb0375027636181ba810b496c04d80851da61644287809d096e18541cf81410d2e163402c8c3903e60aca08ac11500ea00240dd809b0b120b2c37f900f153618540f080af0aea083208ac05900ea1852087c075059d009625481c703921a74058802502fa1a7a012c69d016200940be806c81fb15147e083f2806b000c01a403b875a00ea07ac69d0499007e0d9801e813b01d404e40e18772083a06fc3b9048502561dc883a81170e3416f408987723cda038c44d02cd01be242827a808319cc177400d8ab2003201dc139008100c61dc839c8033054c04582b10c6618c419f8ef5237d000e01880030cfa006414f81cb095a01c42be85bd088a02d433e869d0aa2070c783887307a218648e34039805204c2001c01905320ee40e58357069606f400180390062498c03785850112415c04a80df14ce07dc01d8a7e81bf091c06f81f1049607a41c0879c81bf085c06f8ad701162b9206fc03b07022c042af803c812b080c4f0803b139d02260e583b900320d2c0018039006201bc2c29263037a022437f8095012e084403b89cd25ea277a04bc71900ed02564dd8a670d2e03f40d84089803202244dd8a6702f2096c2369246811301dc1098719042101be25485bb045a042201dd00f090a2bf2018c09508d1000e01886b9039605dc2dc918506961a0404a83b900320a6400180df0112299c56b8add007609fa001c0310d72072c0bb85b906ae0d2c34084370d6a1abc1e1829d00de0ee400c829905ee0c0408a809721a63ba413b800301c218a42fd80f481bf0d2c1dc81bd072500c600c81770d0200c4898921c80df051489e806680630d5c1a581770d02025400c83b9039644dc8c281bd02c601dc018819901fa01ba018cb1314de27448d9817480330a6414e81cb00323fa425685790d721adc35880510b6e043c0b7835706960efc06f8479012e0a4409b8031049d043e14e81cb00323fa402886b10d6e12b414c8579021e0b4406f82a8836301dc53d847314dd056e38c828c80032bf458e8001164900b601685e2824b0de41ba8124829b12a49674125837a27ba08dc3a30565041e12b8e5c814707bc0d8404f8f1a3a62011c1cb00460534027835d1e55013e027811b03d5013e01185ad0b6210dc003823d020e028c027826f05aa0b4c186827d0ffa0cc4100862d0e5a3fdc342826d0cba0a0c0f6411b80460d745a3832a804716c408d852f004601ac11e86c31e12056a08dc125065605345de85370b624724138811a824b0a8c17a85a7111e056c17981eb04ce0492151c2f3037a0a8c11e81ea85470a8c133806a854706f40ad427181461b0a0f7c2a508ba115c64541cf81f207ba0e0c1c1023f047c13a41c1840a1094530408d801206ec9538b3d041202342ae856f15e502361a88009037627bc10489a30cea0d340b18acf254e2cf480d8887095215bc3df8af3233a0cd45a690bd16a9022602d91e70882023202dc05b011206620d3d1011e7e12a4011813d84e6094207cc0f90ec2268a07cc0f91e1224945a3800b12ca01dc0af896881f3263c17480f88257129c95a411f8ec2) (ReplayFast.packedGroup 6 0x1dc067802d06a203cc0548029007a01c2016c00900ee033c06382af0312037437f8099005a02ac00a80af158225cc25c85c1200e406a016c2af0312037437f87610e8a00ec44285c10e3e131c00a80ae80530abc0c480dd0dfe026400a8761015e271456084b907124742000c009031202640db81b10c160b240008003038608ec00a80770b2a033c39781a700ca01d428380c3005209442dc84370a62155c01680b900fe196c21c844b091a014c1fd90d9064a0c1c0fc80550df202bc06e84b90ce601bc07b803b00e2038c7e1406f8ec227144b98ac104821a5c38b86cf0f59015601c82bd044e084c14085c10e2e17cc1208677065900a600480030386165411d806b0a320c5c0954015801215e40db8014800300240db80010af2005693a80768003000400482bf069606240db81b10c1609b40f9822300ea05bc01480550b2a033c0b080150915015605f8078805300241a581b7005209440c182db00ed00a6004816f057e06dc0d880290b4e079c2458161002a003a014c0090e7e00a40a6800e805300240db81b103ba00a4160809e8003002406c81b7036208f40f98223001205bc03a81890c160b2402a8001018201e4172806f160207ec58b40798302066c11f825280ab00240b7864900ea06240db81b10c160b242ca80cf0e5e058406a83e3091610ac77c862920fa01e4075801505864b04094830100e6097c2ab80550072041c0808260820f00e40bc825b032a041c11f4129801206dc2ca85110b66060c2dd4015801210ac397816f0c920a3c00a4095812a02046d182bf0ca50496004857d042d043608681e2824700240d84121801215e4123411f8012081c11682010006430208cc71b02b504562c5818904c1041e2c5818904b503fe06e8559015d032e08a80ca81ef045409c40f5822a0492000c1150001023608a808c81e704540e040f1822a047a02ac11500a9039e08a82cc800b045400240dd822a055a069c11504d5031e08a82b2815f045405740bf822a04c205ec115144d02de08a81c4815704543074031822a00c2054c1150151028608a80aa813704548d44099822a4192042c11512d9020608a839e80f704541cd4073822a0e72038c11513dd017e08a8a8c808b0454567403b822a2d5201cc1150411008e08a89fe803b0454589401380260eac05e401382da060c07f400f8012008c03d805f07720d5c0388359031201cc1fb81b1036e028400c8267028214dc14d81290292051490e8d61003a167c01c800f02ee062c0a380f1024602dc01d8deb1c7e35740098e368077051c09f803b0296041a00ec1b703620ee41ab83590282358400c8075013a0e8c2dc8081043a0b5c0b98ef90146049c01f801d01e6065c0428225018e18e407b804481030ee404c8fd304bd01ee03d81cd010201d403d8585001202840c48157015e121400f408f8012028460240818012091a03dc009014206dc03d807187ee16c42d3806b001203d202fc3f7001206dc02f85a701ea01aa02fc08100be073403881bd031201cc0ab80af003e156c0cc8fd302c9020602f8009036e06f403dc1d5003e02ba038c05f001206dc03983f7028a44dc3e68121228614dc013842f086e0b4c00481cd04de02fc0fb405f8046072c01a401f80121494050818902ae01c403a801f0512032c788401f803e01c403a8189001202840ab81b700e60fdc0d8802302de080c0f984370196017c39f8351069a092418c800b053a0f4c093859f009d007e0388075031200240508157036e01cc1fb81b10a4a032c788828902de080c10080b103e610dc003814500f6167c0ae80e1003e042203dc009036206dc03980a10312055c292807100ea032c7888289016205bc0f9807b06a247a203dc189001202840ab852500e201d40658f110ab206dc03981b103820204047807b050602c40c78119052d023e00480a103820fdc011853700d605140478075024e00fc1d8810103e9023e88e80dc81030fdc217808f243a47c4035829b005600bc08d4071801201cc2be820f0065017e0e082b304f2034c10440238012453c01185ab013a000c039827306ba368a026c6490ca204da011c009029e008c1338536804700240a78023229e1494001805f035209f4073819100ea14dc13980a10b7210bc12a80af0b0a093402681571e220012026c14f0a6e10bc004800304e6435c11c80230e7a01c404086e7013601342a9406d84fa06a4138906b00d9039e004914f01ce05560be81f681cf035c0018da281ab06c4835927b0531032e0c4813080eb09fc06a80750746032a06ac0a10eca01d603a81cb01aa055405040d581aa2bca03ac0d5153e01d45a38a3280eb01d45338189152a035454f815f01cd01d606a834b00ea2a7a0b4c1b7013903560b4834b02d20d5c0b180d50312162c57140d58342273453383551d7622641c1821108a2025c06a8ae8834309fc3af81a114ce1d240b180cb147a06dc00182dd06fe07cc04e897b02de182c3b98ae683430d5c0b4419f87de022a0b4c749019505060a0809d02de42ba09dc16902763bec091419182ea11c20acc1b702b1038e0718886831b000c1e44035806a0f2209cc1cf12ed04b62188659013904961cf801fa30a007a08ac009014301d405041039b7a34c40d18df88143040c0e585990141040e2cc81150432040c0a4834f037a))) (q (q (ReplayFast.packedGroup 6 0x2c03a84850b1201da002c00b00ea02bc06e8009000600e400681b1036e007c0658251039202c404b82b5057203a40a18004801b003c2988535001a007c057400d8312000c3b08003000200341ae80f90cea003c0a782b7021a076c29a80b701ce00742ad8745110e1efc12c8070800300040b1400f8012071c087400d838e009c000800d00b202f2006c1c70a6205140a7834d000603c4063836900ee01ec08b8386801700240ba81f103ee004411d859500c9000e00480030afa091a001c003069a003c0058075046e19cc0018189008a2acc52e858725ea3ebc37d800510720d7408f8973001a2b02007c00b00ea08dc33981890132000c022807715662974935843b15461bf41a4838f0972221c44282290589003612280168017002c03b800303120d345598237018e057c52e400b8312000c5598045046e49ac07d40038002016401140018012000c0be800103ed000e004800d0592077c0c48009002a000c2ab800f0026002c15181b70012000c06e80750aba00e400582c923d23cac2ab80010b1600647f485330406006c02e803f076208da00dc009036203f406885de80330b248f48f2b03920064150807d02f6002400082df00ea000c2ab87870b4e13bc1f9802b08a60092005c00900161cfc00080d710760a84127807d02fe002400d80011fd214b4121806d020a479a00dc0090035004e00480010c9607da007c0090002003c1218074801f03fc001c009036e00240148009024606dc004800f0392071c0588003000209f4009818302fe06440c480dd001600cc15f80db05fe00240098031000600040078183005a072400582a1046605ec0bf807500fa0afc39f81c7011a162c3c385a70a2609940b080fd09dd00ce0048001005a000c16481de801f003c0048003004f0744128401b82ce07a40d982a8801f004c00582c9028a003c08e852d0226006c01380d1223a02ea013c0090026003c28685110495006e0048511000214342d582d2801f006c2bc800e8037002400991c1004e051481c914300060b6400d811b015a00ca018c00900060b2490c401380120b240098015000607441de813c8053000404e401380120034004800102d200240db80090016004c8c280d100520004026827d223a024c0c8895f00ea093c18080e100e6037c04a80b500fa08540d88203005603f42068127014603b436a804b025e00c40bd803f20da126a018c00900020bec018816a80530024000801302d200242bc82c9000607348c28183001203440018109011200dc13d81df012a003c1284013801200540018029039a004a014c0090052005400182c9033200dc0a881de805300d401440378012000c04740358b52004a014c009000209f40ac8009002a00a40008003039a169c023816d02f605fc08183a905f608d409a816b076600c606280e4805300240e481c7001600641a880430062074a00cc009038e072411980210006462a00ac009000205a2005c0150032029c01a8351003200a40e882c9002a002c19580011d1e3a3401d80091d1a3a4c210807502ea0494056818502fe35cc71180370266032424f8817009239b441d82908077113c22d8cbd20d605cc0bf8056806b0b2400a81df000200b600481548053060c00482c9002a0cac00581cd0002074404e8029027606ac0138452805300240e88001013a00540e680ef01e90066040801580120036000800302d1000600084f9001a01d4008c009024a02b400c843f0afa06dc0d8812100c6003c0e38250801b00340c480dd00020a1c00480010072003400a8587036e06c4305801100520de40308275005a0d441288281038e07240f380b1044e0a241e08450805b0024000800d002a00e427c87190b0e00a421d8189013206dc0d88437001e14d411782810cee00b4144819f042500b6004803903d6089c15e82130b820f2a014c0010072003400a802900c20812014c0090002003400a8029108a00e42c3843b0e32182c1a882950cee40bc15381eb046217043498189007202641e5828a805300e4446808b0425004600682370012000401c800d002a161c10f8373207600443ec8289112607ac2288226802b062406e400d801200040c481b70362182c001820d039607cc0b7834b001a00540ce81d7097a096a00ac0090002182c0db81890362083400181f30cc605bc0068099087600e42c38719069601840ca81a5137616fc1eb400d8696003459886ff039613e4043900e801b1bfc0e582c9001a12f44c792f5201e034c2c28416801b1bfc006896725ea0212006c1710aba29ea000c009036e06c430582c9000200a401c802d00ea00d408c828d001a000c12e820d039607cc19781ad02de06340cd836706961dcc134400d8312094c01c801503fa0604065800c806b0b240008029005a01d43058035001206240db825d039601a4292852d029a155c0c3826101220a2201ac0090b2a0b240008029005a01d401c81b703620cac00580150216141c01a804f1d22023c06a4035822a00e2016c02d04f100a6164802900ea01dc016c0090032163c04181de8053002400081b70362182c16480290006097410681cb03e6088c197864902de00d41b3834b00121bfc0c481b703620b2403b852d0b2a07fc0b0833b0916221c1928f63055a16740c9820a8053002433981890592002c06e80c70aba) (ReplayFast.packedGroup 3 0x1e004800d013a001408882550af2479c0528263005604b416f86f52511000e03a835d069a00142998579001a000c11d8323000e019c052800b800a15e4050807300b5000e00481f3001201d40c4800501ba10ec1a680f306ba14cc08885790006002c25a86f5025a01ac2dc858506da1ed402082450501002e004816f000a088c088926b04aa15e427a928904ee00240b7864506ba0d340028533022206242bc802f0a8a0a9483583f4800b06240028003000202bc06e8761069a079402f4005800a002c03a40058012000c01c8379000a02bc06e858b108e1dbc44b84510199001600180050136000c002876101ce)) (q (ReplayFast.packedGroup 2 0x1c2188051004209442d983ed037e161403a80dd004a10ec059834d01e602840a981b900ed001e00480050af2000c7fe84c105560a7c0f94003800a048400481b7001201d41ae834d000a14cc2bc800d00060274003800f00d6019c05c800a801f00240028533000602740888579025a08cc11582df0035) (ReplayFast.packedGroup 0 0xc1ab8000800700040048189000a15e4006926b0222000c12b82ab1066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24678 : (runProg 6 (evenMask 217) (s24678,get4 s24678 0) p24678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h60 h64 h78 h87 h94 h103 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24678 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,Z5353,Z940,Z940⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨Z2659,Z7374,Z2659,Z2659⟩⟩,⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z1184,(R (R Z5574 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u103 Z2012 103),Z6748,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2784 117),Z7667,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4503 u60 60) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,(R (R Z5765 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2198,Z6915,Z2198,Z2198⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z693 78),(R (R Z5154 u60 60) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1567 15),Z6034,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2391,Z7167,Z2391,Z2391⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5412 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z6466,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,Z7432,Z2705,Z2705⟩⟩,⟨⟨(R Z249 u14 14),Z4167,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1229 u87 87),Z5609,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6787,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7728,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4612 u60 60) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1422,(R (R Z5804 u60 60) u124 124),Z1422,Z1422⟩,⟨Z2240,Z6942,Z2240,Z2240⟩,(R u57 Z3015 57)⟩,⟨⟨(R u15 Z715 15),(R (R Z5190 u60 60) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6106,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 Z2482 112),Z7196,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5470 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6610,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z7480,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4263,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R (R Z5644 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z6833,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R Z4700 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R (R Z5854 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2319,Z7013,Z2319,Z2319⟩,Z3158⟩,⟨⟨(R u15 Z764 15),(R Z5239 u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1640,Z6202,Z1640,Z1640⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7257,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3805,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u94 Z1113 94),Z5520,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1948,Z6690,Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z7554,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,Z4455,Z387,Z387⟩,⟨Z1348,Z5683,Z1348,Z1348⟩,⟨Z2164,Z6888,Z2164,Z2164⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z635 78),(R Z5071 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u94 (R u78 Z1545 78) 94),Z5958,(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7087,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,(R u64 Z3268 64)⟩,⟨⟨Z885,(R Z5291 u87 87),Z885,Z885⟩,⟨Z1729,Z6294,Z1729,Z1729⟩,⟨Z2605,Z7296,Z2605,Z2605⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5362,Z958,Z958⟩,⟨(R u103 Z1802 103),Z6406,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2665,Z7388,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1193,(R (R Z5581 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6757,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2788 117),Z7683,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4560,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨Z2217,Z6923,Z2217,Z2217⟩,(R u121 Z2978 121)⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z5163,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1571,Z6050,Z1571,Z1571⟩,⟨(R u15 Z2414 15),Z7179,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),Z5417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6482,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u124 124),Z7453,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z4186,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1233 u87 87),Z5621,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6798,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u64 Z2877 64),Z7805,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z546,(R (R Z4638 u60 60) u124 124),Z546,Z546⟩,⟨Z1441,(R (R Z5811 u60 60) u124 124),Z1441,Z1441⟩,⟨(R (R Z2267 u48 48) u60 60),Z6978,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5205 u60 60) u87 87) u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1614,Z6122,Z1614,Z1614⟩,⟨(R u112 Z2489 112),Z7200,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3481⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),Z5480,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6630,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2739 117),Z7490,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4354,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,Z5648,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z587 68),Z4716,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u94 Z1527 94),Z5859,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2334,Z7031,Z2334,Z2334⟩,Z3211⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5246 u87 87),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1657 u128 128),Z6218,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u94 Z1119 94),Z5530,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1963,Z6715,Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z7572,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4459 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5699 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2176,Z6901,Z2176,Z2176⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z679 78),(R (R Z5112 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1554,Z5974,Z1554,Z1554⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7112,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3317⟩,⟨⟨Z894,(R (R (R Z5307 u60 60) u87 87) u124 124),Z894,Z894⟩,⟨Z1743,Z6314,Z1743,Z1743⟩,⟨Z2610,Z7303,Z2610,Z2610⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u87 87),(R (R Z5387 u60 60) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z7408,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,Z5588,Z1205,Z1205⟩,⟨(R u103 Z2027 103),Z6764,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),Z7702,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4584,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1396,(R (R Z5786 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2224,Z6929,Z2224,Z2224⟩,(R u121 Z2982 121)⟩,⟨⟨(R u15 Z707 15),Z5170,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1583,Z6070,Z1583,Z1583⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7185,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5430,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6510,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),Z7461,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z277,(R Z4239 u87 87),Z277,Z277⟩,⟨(R u57 Z1242 57),Z5628,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2073 112),Z6820,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2895,Z7837,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z555 4),Z4676,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1445 u124 124),(R (R Z5825 u60 60) u124 124),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u112 Z2275 112),Z6988,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5219 u60 60) u87 87) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u64 Z1625 64),Z6146,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 Z2498 112),Z7232,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R Z5500 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1929,Z6646,Z1929,Z1929⟩,⟨(R u117 Z2743 117),Z7515,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4407,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1313 u30 30),Z5652,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2136,Z6865,Z2136,Z2136⟩,(R u57 Z2926 57)⟩,⟨⟨Z599,(R (R Z4722 u60 60) u124 124),Z599,Z599⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z5863 u60 60) u124 124),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2345,Z7042,Z2345,Z2345⟩,Z3255⟩,⟨⟨Z833,(R (R (R Z5274 u60 60) u87 87) u124 124),Z833,Z833⟩,⟨(R u65 Z1689 65),Z6234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z7275,Z2573,Z2573⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,Z5549,Z1135,Z1135⟩,⟨Z1974,Z6723,Z1974,Z1974⟩,⟨(R u53 Z2760 53),Z7585,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4468,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5705 u60 60) u124 124),Z1372,Z1372⟩,⟨Z2185,Z6906,Z2185,Z2185⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z685 78),Z5123,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1559 15),Z5998,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u78 Z2383 78),Z7116,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3339⟩,⟨⟨Z913,(R Z5312 u87 87),Z913,Z913⟩,⟨Z1760,Z6330,Z1760,Z1760⟩,⟨Z2623,Z7339,Z2623,Z2623⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z5405 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6442,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,Z7421,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1223,Z5594,Z1223,Z1223⟩,⟨Z2042,Z6776,Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z7709,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,Z4604,Z517,Z517⟩,⟨(R Z1418 u60 60),(R (R Z5793 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2236,Z6937,Z2236,Z2236⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z711 15),Z5186,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1601 u87 87),Z6086,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7191,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5442,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6589,Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z7466,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4243 u60 60) u87 87) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z5640 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2904⟩,⟨⟨(R u4 Z563 4),Z4688,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),Z5834,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,Z7005,Z2295,Z2295⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z729 15),(R Z5227 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u94 Z1634 94),Z6170,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R u112 Z2504 112) u128 128),Z7236,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3792,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z5512,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z7540,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4419,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u94 Z1331 94),Z5671,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2154,Z6878,Z2154,Z2154⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z631 78),(R (R Z4728 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R (R Z5870 u60 60) u124 124),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2353,Z7071,Z2353,Z2353⟩,(R Z3260 u128 128)⟩,⟨⟨Z859,(R (R (R Z5282 u60 60) u87 87) u124 124),Z859,Z859⟩,⟨Z1706,Z6262,Z1706,Z1706⟩,⟨Z2585,Z7284,Z2585,Z2585⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,Z5558,Z1153,Z1153⟩,⟨(R u103 Z2005 103),Z6740,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2780 117),Z7661,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z436,Z4491,Z436,Z436⟩,⟨Z1376,(R (R Z5758 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2189,Z6911,Z2189,Z2189⟩,Z2946⟩,⟨⟨(R u78 Z689 78),Z5130,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1563 15),Z6014,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7148,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3353⟩,⟨⟨Z917,(R (R Z5337 u60 60) u124 124),Z917,Z917⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨Z2639,Z7349,Z2639,Z2639⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z5354,Z941,Z941⟩,⟨(R Z1790 u39 39),Z6390,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2660,Z7384,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,Z5575,Z1186,Z1186⟩,⟨(R u103 Z2014 103),Z6749,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2785 117),Z7674,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4504 u60 60) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,Z5767,Z1389,Z1389⟩,⟨Z2207,Z6917,Z2207,Z2207⟩,(R u57 Z2955 57)⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z5155,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1568,Z6038,Z1568,Z1568⟩,⟨(R u78 Z2394 78),Z7173,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z5414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6470,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u124 124),Z7435,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z4175,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1230 u87 87),(R (R Z5614 u60 60) u124 124),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u103 Z2059 103),Z6789,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7797,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z543,Z4616,Z543,Z543⟩,⟨Z1423,Z5805,Z1423,Z1423⟩,⟨Z2241,Z6943,Z2241,Z2241⟩,(R Z3024 u60 60)⟩,⟨⟨(R u15 Z716 15),(R (R Z5191 u60 60) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1606,Z6110,Z1606,Z1606⟩,⟨(R u112 Z2484 112),Z7197,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),Z5472,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1905 117),Z6614,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z7483,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4302 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),Z5645,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6835,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z580 68),Z4706,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u94 Z1476 94),Z5855,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2320,Z7023,Z2320,Z2320⟩,(R u64 Z3170 64)⟩,⟨⟨(R u15 Z766 15),(R Z5243 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u94 Z1643 94),Z6206,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7259,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,Z5522,Z1114,Z1114⟩,⟨Z1949,Z6694,Z1949,Z1949⟩,⟨Z2753,Z7561,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z4456,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R (R Z5684 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2173,Z6889,Z2173,Z2173⟩,(R u121 Z2935 121)⟩,⟨⟨Z644,(R (R Z5085 u60 60) u124 124),Z644,Z644⟩,⟨(R u94 (R u78 Z1546 78) 94),Z5962,(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R u112 Z2375 112),Z7105,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u64 Z3273 64)⟩,⟨⟨Z887,(R (R (R Z5300 u60 60) u87 87) u124 124),Z887,Z887⟩,⟨Z1734,Z6298,Z1734,Z1734⟩,⟨Z2607,Z7298,Z2607,Z2607⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u87 87),Z5376,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u103 Z1808 103),Z6414,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,Z7392,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1196,(R (R Z5584 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z6758,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2789 117),Z7697,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4576,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1393,(R (R Z5780 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2220,Z6924,Z2220,Z2220⟩,(R u121 Z2979 121)⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z5164,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u15 Z1572 15),Z6054,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2417 15),Z7180,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z5418,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6486,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2717 u124 124),Z7455,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z4188,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1234,(R (R Z5622 u60 60) u124 124),Z1234,Z1234⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6802,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2878,Z7806,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4640 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1442 u124 124),(R (R Z5814 u60 60) u124 124),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6979,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z720 15),(R Z5207 u87 87),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u64 Z1615 64),Z6126,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 Z2491 112),Z7212,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5485 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6634,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2740 117),Z7501,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4358 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1291,Z5649,Z1291,Z1291⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z589 68),Z4719,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R Z5860 u60 60) u124 124),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨Z2336,Z7034,Z2336,Z2336⟩,(R u64 Z3219 64)⟩,⟨⟨(R u112 (R u78 Z800 78) 112),(R Z5248 u87 87),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1659,Z6222,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7268,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u94 Z1122 94),Z5531,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z1971,Z6716,Z1971,Z1971⟩,⟨(R u53 Z2757 53),Z7576,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4460 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1366,(R (R Z5702 u60 60) u124 124),Z1366,Z1366⟩,⟨Z2177,Z6902,Z2177,Z2177⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z680 78),Z5113,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1555,Z5978,Z1555,Z1555⟩,⟨Z2380,Z7113,Z2380,Z2380⟩,Z3321⟩,⟨⟨Z899,(R Z5308 u87 87),Z899,Z899⟩,⟨Z1746,Z6318,Z1746,Z1746⟩,⟨Z2611,Z7304,Z2611,Z2611⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R (R Z5394 u60 60) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,Z7411,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1207,Z5589,Z1207,Z1207⟩,⟨(R u103 Z2028 103),Z6771,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),Z7703,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z490,Z4588,Z490,Z490⟩,⟨Z1405,(R (R Z5787 u60 60) u124 124),Z1405,Z1405⟩,⟨Z2228,Z6932,Z2228,Z2228⟩,(R Z2998 u124 124)⟩,⟨⟨(R u15 Z708 15),Z5171,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1586,Z6074,Z1586,Z1586⟩,⟨(R u112 Z2430 112),Z7186,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5431,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z7462,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,(R Z4240 u87 87),Z281,Z281⟩,⟨(R u57 Z1244 57),(R (R Z5629 u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2076 112),Z6821,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2897,Z7838,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z557 4),Z4679,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1446 u124 124),Z5826,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u112 Z2279 112),Z6989,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z724 15),(R Z5221 u87 87),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u64 Z1626 64),Z6150,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7233,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R (R Z5503 u60 60) u124 124),Z1079,Z1079⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z7518,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4410 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u94 Z1315 94),Z5663,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2147,Z6869,Z2147,Z2147⟩,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z615 15),(R (R Z4723 u60 60) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5866 u60 60) u124 124),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2346,Z7044,Z2346,Z2346⟩,Z3256⟩,⟨⟨(R u65 Z840 65),(R Z5275 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z7279,Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,Z5550,Z1146,Z1146⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z7586,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4476,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5706 u60 60) u124 124),Z1373,Z1373⟩,⟨Z2186,Z6908,Z2186,Z2186⟩,(R u121 Z2943 121)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5124 u60 60) u124 124),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1560,Z6002,Z1560,Z1560⟩,⟨(R u78 Z2384 78),Z7119,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3341⟩,⟨⟨Z914,Z5315,Z914,Z914⟩,⟨Z1761,Z6334,Z1761,Z1761⟩,⟨Z2634,Z7340,Z2634,Z2634⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z5407,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6450,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,Z7423,Z2698,Z2698⟩⟩,⟨⟨Z225,Z3891,Z225,Z225⟩,⟨Z1224,(R (R Z5595 u60 60) u124 124),Z1224,Z1224⟩,⟨(R (R Z2052 u39 39) u48 48),Z6781,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 Z2834 117),Z7719,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z529,Z4607,Z529,Z529⟩,⟨(R Z1419 u60 60),Z5794,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2237,Z6938,Z2237,Z2237⟩,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z712 15),(R (R Z5187 u60 60) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1602 u79 79),Z6090,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u103 Z2438 103),Z7193,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z5444,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6594,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z7472,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5641,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z564 4),Z4690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),(R (R Z5835 u60 60) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2299,Z7006,Z2299,Z2299⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 Z1635 94),Z6174,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R u112 Z2505 112) u128 128),Z7239,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),Z5517,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1939,Z6674,Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z7542,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4432,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z5675,Z1338,Z1338⟩,⟨Z2157,Z6884,Z2157,Z2157⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z632 78),Z4731,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u94 (R u78 Z1542 78) 94),Z5871,(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2354,Z7073,Z2354,Z2354⟩,(R Z3261 u128 128)⟩,⟨⟨Z864,(R Z5283 u87 87),Z864,Z864⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨Z2598,Z7287,Z2598,Z2598⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3866,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,(R (R Z5563 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u103 Z2008 103),Z6742,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2781 117),Z7663,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z440,Z4499,Z440,Z440⟩,⟨Z1377,Z5759,Z1377,Z1377⟩,⟨Z2194,Z6912,Z2194,Z2194⟩,(R u57 Z2951 57)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5135 u60 60) u124 124),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1564,Z6018,Z1564,Z1564⟩,⟨(R u112 Z2388 112),Z7159,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3355⟩,⟨⟨Z922,Z5339,Z922,Z922⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨Z2648,Z7350,Z2648,Z2648⟩,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,(R (R Z5360 u60 60) u124 124),Z942,Z942⟩,⟨(R u103 Z1796 103),Z6394,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2661,Z7385,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z180 1),Z3876,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1187,Z5576,Z1187,Z1187⟩,⟨(R u103 Z2016 103),Z6755,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2786 117),Z7675,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4508,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1390,Z5775,Z1390,Z1390⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,(R u57 Z2956 57)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z5156,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u15 Z1569 15),Z6042,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2401,Z7176,Z2401,Z2401⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z5415 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6474,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u124 124),Z7441,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z251,(R (R Z4178 u60 60) u124 124),Z251,Z251⟩,⟨(R Z1231 u87 87),Z5615,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6790,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2859,Z7799,Z2859,Z2859⟩⟩,⟨⟨(R Z544 u79 79),Z4620,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1425,Z5806,Z1425,Z1425⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,(R u121 Z3036 121)⟩,⟨⟨(R u15 Z717 15),Z5192,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1611,Z6114,Z1611,Z1611⟩,⟨(R u112 Z2485 112),Z7198,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5478 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6618,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z7484,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4304 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4709 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,Z5856,Z1487,Z1487⟩,⟨Z2321,Z7027,Z2321,Z2321⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R (R Z5244 u60 60) u87 87) u124 124),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u94 Z1644 94),Z6210,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7261,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u94 Z1116 94),Z5523,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1961,Z6702,Z1961,Z1961⟩,⟨(R u53 Z2754 53),Z7562,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4457 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5686,Z1358,Z1358⟩,⟨Z2174,Z6892,Z2174,Z2174⟩,(R u121 Z2936 121)⟩,⟨⟨Z645,(R (R Z5099 u60 60) u124 124),Z645,Z645⟩,⟨(R u94 Z1548 94),Z5966,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u112 Z2376 112),Z7107,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u64 Z3279 64)⟩,⟨⟨Z888,(R (R (R Z5304 u60 60) u87 87) u124 124),Z888,Z888⟩,⟨Z1736,Z6302,Z1736,Z1736⟩,⟨Z2608,Z7299,Z2608,Z2608⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u87 87),(R (R Z5379 u60 60) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1815,Z6418,Z1815,Z1815⟩,⟨Z2667,Z7395,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1197,(R (R Z5585 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u103 Z2025 103),Z6760,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2807 53),Z7699,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4578 u60 60) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,(R (R Z5783 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2222,Z6926,Z2222,Z2222⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z700 78),Z5168,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1573 15),Z6058,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2420 15),Z7182,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5419,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6498,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2718 u124 124),Z7457,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4236 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5623,Z1235,Z1235⟩,⟨(R u112 Z2070 112),Z6803,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u64 Z2879 64),Z7812,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4644,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1443 u124 124),(R (R Z5815 u60 60) u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u112 Z2269 112),Z6980,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u15 Z721 15),(R Z5209 u87 87),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1623,Z6138,Z1623,Z1623⟩,⟨(R u112 Z2493 112),Z7218,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z5487,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z6638,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7504,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4360 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R (R Z5650 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6859,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z590 68),Z4720,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R Z5861 u60 60) u124 124),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2342,Z7038,Z2342,Z2342⟩,(R u64 Z3221 64)⟩,⟨⟨(R u112 Z803 112),(R (R (R Z5255 u60 60) u87 87) u124 124),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u1 Z1663 1),Z6224,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7269,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5542,Z1125,Z1125⟩,⟨Z1972,Z6719,Z1972,Z1972⟩,⟨(R u53 Z2758 53),Z7579,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4466,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,Z5703,Z1367,Z1367⟩,⟨Z2183,Z6904,Z2183,Z2183⟩,(R u121 Z2940 121)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z5114,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u15 Z1556 15),Z5982,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u78 Z2381 78),Z7114,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3331⟩,⟨⟨Z908,(R (R (R Z5310 u60 60) u87 87) u124 124),Z908,Z908⟩,⟨Z1749,Z6322,Z1749,Z1749⟩,⟨Z2613,Z7305,Z2613,Z2613⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5395,Z970,Z970⟩,⟨(R u4 Z1827 4),Z6434,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u60 60),Z7416,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1208,Z5590,Z1208,Z1208⟩,⟨(R u103 Z2029 103),Z6772,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),Z7706,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨Z1406,Z5788,Z1406,Z1406⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,Z2999⟩,⟨⟨(R u15 Z709 15),(R (R Z5180 u60 60) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1592,Z6078,Z1592,Z1592⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7188,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5440 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z7464,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4241 u60 60) u87 87) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1248 57),Z5630,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6823,Z2083,Z2083⟩,Z2898⟩,⟨⟨(R u4 Z560 4),(R (R Z4682 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R (R Z5829 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u112 Z2281 112),Z7001,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z725 15),(R Z5222 u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1627 u30 30),Z6154,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u112 Z2502 112),Z7234,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,(R (R Z5506 u60 60) u124 124),Z1082,Z1082⟩,⟨Z1933,Z6658,Z1933,Z1933⟩,⟨(R u117 Z2745 117),Z7519,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4416,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u94 Z1325 94),Z5668,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2149,Z6871,Z2149,Z2149⟩,(R u57 Z2928 57)⟩,⟨⟨Z618,(R (R Z4724 u60 60) u124 124),Z618,Z618⟩,⟨(R u94 Z1537 94),(R (R Z5867 u60 60) u124 124),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2347,Z7050,Z2347,Z2347⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z843 65),(R Z5276 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z7280,Z2581,Z2581⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1150,(R (R Z5556 u60 60) u124 124),Z1150,Z1150⟩,⟨Z1976,Z6734,Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z7640,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4480,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z5707,Z1374,Z1374⟩,⟨Z2187,Z6909,Z2187,Z2187⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z687 78),Z5125,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1561 15),Z6006,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u112 Z2385 112),Z7141,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3351⟩,⟨⟨Z915,(R (R Z5324 u60 60) u124 124),Z915,Z915⟩,⟨Z1762,Z6338,Z1762,Z1762⟩,⟨Z2635,Z7341,Z2635,Z2635⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R Z5409 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6458,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z7428,Z2699,Z2699⟩⟩,⟨⟨Z228,(R (R Z3963 u60 60) u124 124),Z228,Z228⟩,⟨Z1226,Z5596,Z1226,Z1226⟩,⟨(R (R Z2055 u39 39) u48 48),Z6784,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7720,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z535,Z4608,Z535,Z535⟩,⟨(R Z1420 u60 60),Z5795,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2238,Z6940,Z2238,Z2238⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z713 15),Z5188,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1603 u79 79) u87 87),Z6094,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u103 Z2441 103),Z7194,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5451 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z6602,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),Z7475,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4248 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5642,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z6830,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z566 4),Z4694,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),(R (R Z5836 u60 60) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,Z7010,Z2316,Z2316⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z731 15),(R Z5234 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1637,Z6178,Z1637,Z1637⟩,⟨(R (R u112 Z2506 112) u128 128),Z7244,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),(R (R Z5518 u60 60) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1942,Z6678,Z1942,Z1942⟩,⟨(R u117 Z2750 117),Z7543,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4436,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R (R Z5677 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2159,Z6886,Z2159,Z2159⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z633 78),(R Z5065 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R Z5872 u60 60) u124 124),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2356,Z7079,Z2356,Z2356⟩,Z3263⟩,⟨⟨Z879,(R Z5288 u87 87),Z879,Z879⟩,⟨Z1720,Z6278,Z1720,Z1720⟩,⟨Z2599,Z7290,Z2599,Z2599⟩,Z3578⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3868,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5564,Z1155,Z1155⟩,⟨(R u103 Z2009 103),Z6744,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2782 117),Z7664,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z450,Z4500,Z450,Z450⟩,⟨Z1384,Z5760,Z1384,Z1384⟩,⟨Z2195,Z6913,Z2195,Z2195⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z691 78),Z5136,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u15 Z1565 15),Z6022,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7160,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3357⟩,⟨⟨Z935,(R (R Z5349 u60 60) u124 124),Z935,Z935⟩,⟨(R Z1787 u39 39),Z6370,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,Z7366,Z2649,Z2649⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z952,Z5361,Z952,Z952⟩,⟨(R u103 Z1797 103),Z6402,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2663,Z7386,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z181 1),Z3877,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1191,(R (R Z5578 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u103 Z2021 103),Z6756,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2787 117),Z7676,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4556,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1391,(R (R Z5776 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2215,Z6921,Z2215,Z2215⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z5162 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1570 15),Z6046,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2413,Z7177,Z2413,Z2413⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5416 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6478,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,Z7442,Z2715,Z2715⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4180 u60 60) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1232 u87 87),Z5616,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u103 Z2062 103),Z6794,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u64 Z2876 64),Z7801,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4636,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1426,(R (R Z5808 u60 60) u124 124),Z1426,Z1426⟩,⟨(R Z2264 u48 48),Z6976,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z718 15),(R Z5193 u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u64 Z1613 64),Z6118,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u112 Z2487 112),Z7199,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3477⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z5479,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6622,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2738 117),Z7486,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z5647 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6856,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4711 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,(R (R Z5857 u60 60) u124 124),Z1499,Z1499⟩,⟨Z2325,Z7028,Z2325,Z2325⟩,(R Z3205 u128 128)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5245 u87 87),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1649,Z6214,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u94 Z1117 94),(R (R Z5529 u60 60) u124 124),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z1962,Z6713,Z1962,Z1962⟩,⟨(R u53 Z2755 53),Z7567,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4458 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z5695 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2175,Z6898,Z2175,Z2175⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z651 u79 79),Z5107,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨(R u112 Z2377 112),Z7111,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u64 (R (R Z3287 u48 48) u60 60) 64)⟩,⟨⟨Z892,(R Z5305 u87 87),Z892,Z892⟩,⟨Z1737,Z6306,Z1737,Z1737⟩,⟨Z2609,Z7301,Z2609,Z2609⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z5380,Z967,Z967⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨Z2672,Z7399,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1203,Z5586,Z1203,Z1203⟩,⟨(R u103 Z2026 103),Z6761,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z7701,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4580 u60 60) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1395,Z5784,Z1395,Z1395⟩,⟨Z2223,Z6928,Z2223,Z2223⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z706 15),(R (R Z5169 u60 60) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1580,Z6066,Z1580,Z1580⟩,⟨(R u112 Z2428 112),Z7184,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z5428 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z7458,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4238 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1239 57),Z5624,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2071 112),Z6810,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2892,Z7819,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),Z4674,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u124 124),Z5816,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2273 112),Z6983,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u15 Z722 15),(R Z5214 u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u64 Z1624 64),Z6142,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2495 112),Z7224,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u87 87),(R (R Z5496 u60 60) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1924,Z6642,Z1924,Z1924⟩,⟨(R u117 Z2742 117),Z7508,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4406,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u30 30),(R (R Z5651 u60 60) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2131,Z6860,Z2131,Z2131⟩,(R u57 Z2925 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4721 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u94 Z1533 94),Z5862,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2344,Z7041,Z2344,Z2344⟩,Z3237⟩,⟨⟨(R u1 Z814 1),(R Z5257 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z6226,Z1680,Z1680⟩,⟨Z2560,Z7274,Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R (R Z5548 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1973,Z6722,Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z7580,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5704,Z1370,Z1370⟩,⟨Z2184,Z6905,Z2184,Z2184⟩,(R u121 Z2941 121)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z5119,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1558,Z5986,Z1558,Z1558⟩,⟨Z2382,Z7115,Z2382,Z2382⟩,Z3337⟩,⟨⟨Z911,(R (R (R Z5311 u60 60) u87 87) u124 124),Z911,Z911⟩,⟨Z1755,Z6326,Z1755,Z1755⟩,⟨Z2622,Z7337,Z2622,Z2622⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5396,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6438,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u60 60),Z7420,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3885,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1221,Z5593,Z1221,Z1221⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z7708,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4600,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1415,Z5790,Z1415,Z1415⟩,⟨Z2235,Z6935,Z2235,Z2235⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z710 15),(R (R Z5184 u60 60) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6082,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u112 Z2433 112),Z7190,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5441,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6578,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2727 53),Z7465,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z334,(R (R (R Z4242 u60 60) u87 87) u124 124),Z334,Z334⟩,⟨(R u121 Z1265 121),Z5631,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6825,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2901⟩,⟨⟨(R u4 Z561 4),(R (R Z4684 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,(R (R Z5832 u60 60) u124 124),Z1464,Z1464⟩,⟨(R Z2292 u124 124),Z7003,(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z728 15),(R Z5223 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 Z1633 94),Z6162,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R u112 Z2503 112) u128 128),Z7235,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5507 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1935,Z6662,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z7535,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4417,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u94 Z1326 94),(R (R Z5669 u60 60) u124 124),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2151,Z6872,Z2151,Z2151⟩,(R u57 Z2929 57)⟩,⟨⟨Z619,(R (R Z4726 u60 60) u124 124),Z619,Z619⟩,⟨(R u94 (R u78 Z1538 78) 94),(R (R Z5869 u60 60) u124 124),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2348,Z7070,Z2348,Z2348⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z5277 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z7283,Z2582,Z2582⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3856,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,Z5557,Z1151,Z1151⟩,⟨(R u103 Z2004 103),Z6736,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2763 53),Z7641,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4484,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5753,Z1375,Z1375⟩,⟨Z2188,Z6910,Z2188,Z2188⟩,(R u121 Z2945 121)⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z5126,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1562,Z6010,Z1562,Z1562⟩,⟨(R u112 Z2386 112),Z7146,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3352⟩,⟨⟨Z916,Z5328,Z916,Z916⟩,⟨Z1763,Z6342,Z1763,Z1763⟩,⟨Z2636,Z7344,Z2636,Z2636⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z5411,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z7431,Z2704,Z2704⟩⟩,⟨⟨Z244,Z4143,Z244,Z244⟩,⟨Z1228,Z5597,Z1228,Z1228⟩,⟨(R Z2056 u48 48),Z6785,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2843 117),Z7727,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4610 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1421,Z5802,Z1421,Z1421⟩,⟨Z2239,Z6941,Z2239,Z2239⟩,(R u57 Z3014 57)⟩,⟨⟨(R u15 Z714 15),Z5189,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1604 u79 79) u87 87),Z6102,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u112 Z2481 112),Z7195,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5453,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6606,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2732 53),Z7476,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4251 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z5643,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z6831,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2908⟩,⟨⟨(R u68 Z574 68),(R (R Z4698 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),Z5837,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z7012,Z2318,Z2318⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z758,(R Z5235 u87 87),Z758,Z758⟩,⟨Z1638,Z6186,Z1638,Z1638⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7245,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u94 Z1110 94),Z5519,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1945,Z6682,Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z7553,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,Z4454,Z384,Z384⟩,⟨Z1346,Z5681,Z1346,Z1346⟩,⟨Z2161,Z6887,Z2161,Z2161⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5070 u60 60) u87 87) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u94 Z1544 94),Z5954,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2365,Z7080,Z2365,Z2365⟩,(R u64 Z3266 64)⟩,⟨⟨Z882,(R (R (R Z5289 u60 60) u87 87) u124 124),Z882,Z882⟩,⟨Z1726,Z6286,Z1726,Z1726⟩,⟨Z2602,Z7295,Z2602,Z2602⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3873,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5565,Z1182,Z1182⟩,⟨(R u103 Z2010 103),Z6745,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2783 117),Z7665,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z456,(R (R Z4502 u60 60) u124 124),Z456,Z456⟩,⟨Z1386,Z5762,Z1386,Z1386⟩,⟨Z2196,Z6914,Z2196,Z2196⟩,(R u57 Z2953 57)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z5137,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1566,Z6030,Z1566,Z1566⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7163,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3359⟩,⟨⟨Z938,Z5351,Z938,Z938⟩,⟨(R Z1788 u39 39),Z6378,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2658,Z7367,Z2658,Z2658⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24678 ok24678)
