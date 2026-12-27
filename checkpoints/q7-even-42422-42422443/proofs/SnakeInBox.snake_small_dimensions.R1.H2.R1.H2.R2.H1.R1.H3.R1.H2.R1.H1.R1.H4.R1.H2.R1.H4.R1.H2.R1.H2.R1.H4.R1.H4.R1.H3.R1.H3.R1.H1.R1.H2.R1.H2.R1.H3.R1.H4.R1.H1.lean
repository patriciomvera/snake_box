import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s34004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 16912449590) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 1044959919931719728) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 101166076067876) (lf 1941675) (lf 1941675))) (node (node (lf 1646725) (lf 1105974) (lf 1646725) (lf 1646725)) (node (lf 16174686377) (lf 1144039658134208556) (lf 16174686377) (lf 16174686377)) (node (lf 134154915709076) (lf 7674566187574735667212) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023669) (lf 127555966140476) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 1135002772535476270) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 2072797) (lf 6124994653782087483412) (lf 2072797) (lf 2072797)) (lf 1007675)) (node (node (lf 4228079631) (lf 1035953267547095140) (lf 4228079631) (lf 4228079631)) (node (lf 5033746499) (lf 1022401787874983958) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 8117423158830949711894) (lf 128108474179749) (lf 128108474179749)) (lf 3195173))) (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966907023) (lf 1044959920737026108) (lf 14966907023) (lf 14966907023)) (node (lf 16980517101) (lf 7010591501604692099110) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 15301927012) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 8412634127599762243630) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 8191201122429109239820) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 118761215164496) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691175955) (lf 1144013270325116980) (lf 3691175955) (lf 3691175955)) (node (lf 855787295844155546) (lf 9372081028500401651824) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114603743) (lf 6789194534027151147028) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529086)) (node (node (lf 123156108083344) (lf 1135043454465704056) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736542807803314182) (lf 1022407285701640218) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 87971265249306) (lf 135805189808295) (lf 135805189808295)) (lf 3522869))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 126459138850916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 1022438075651555408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194287) (lf 101166881374256) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 17046741118) (lf 3154239499) (lf 3154239499)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882073) (lf 82472901722126) (lf 66526426882073) (lf 66526426882073)) (lf 8523800631)) (node (node (lf 5972959257) (lf 139646432886791) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 1044959917515800588) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517664) (lf 122055723565076) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3383707)) (node (node (lf 810740302977712260) (lf 17046683692) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 1022425977802244128) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 90170691190816) (lf 66527500738633) (lf 66527500738633)) (lf 3350935))) (node (node (node (lf 598023) (lf 3539327) (lf 598023) (lf 598023)) (node (lf 8781442908838841073806) (lf 1144009971319816236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 6124958620587021942796) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 114361557975096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 139646903238700) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 1135030259721961526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 6936804512115580141582) (lf 16711884953) (lf 16711884953)) (lf 113643491687329514818043960)) (node (node (lf 12550627475) (lf 1035940073541779532) (lf 12550627475) (lf 12550627475)) (node (lf 12819308721) (lf 1044959917650018318) (lf 12819308721) (lf 12819308721)) (node (lf 1013430876934635680) (lf 6936714444521079078934) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195157)) (node (node (lf 1035923583015338118) (lf 117659824472116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140427) (lf 15235055652) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835899561) (lf 118757993938976) (lf 136904835899561) (lf 136904835899561)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 123157785346106) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472298815684) (lf 1022421581366280248) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130857723248810) (lf 8191210142822503530532) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1384601) (lf 12483354682) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 1144050653250650156) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 7010501415318493364236) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 8117540274411494113342) (lf 2023603) (lf 2023603))) (node (node (lf 801725406134829203) (lf 837768495663366196) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 94905178124558541550665770) (lf 8855464099248444571744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218701) (lf 6789122476433113088020) (lf 139103322218701) (lf 139103322218701)) (lf 14020088513050675347516)) (node (node (lf 6375530511) (lf 1117018060839911524) (lf 6375530511) (lf 6375530511)) (node (lf 11953832472922519257092) (lf 1022418280549646358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 108861718052886) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 59927477755949) (lf 125358687682646) (lf 59927477755949) (lf 59927477755949)) (node (lf 130855843971214) (lf 1044959920871243838) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980484301) (lf 7010609516003201613862) (lf 16980484301) (lf 16980484301))) (node (node (lf 765696608578928779) (lf 16107217008) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 93091568025198314593337380) (lf 8855473078959908634670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 107761535320076) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072821) (lf 120960775323736) (lf 2072821) (lf 2072821))) (node (node (lf 83573018345606) (lf 112159112134710) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064504365) (lf 1022401787203895308) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 7010591491709087449108) (lf 17114587351) (lf 17114587351)) (lf 140204310257855)) (node (node (lf 11476967587) (lf 11677319212) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1022425977399590938) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 101165404979226) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473719))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 105015240155307) (lf 139653278580836) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 15235416144) (lf 14027432137) (lf 14027432137)) (node (lf 2089199) (lf 107763951239216) (lf 2089199) (lf 2089199))) (node (node (lf 783705509597364358) (lf 98964972404780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 9150611980239078457396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987383320) (lf 8191048001141289992206) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17114800375)) (node (node (lf 12416393367) (lf 1026922978548154426) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 1022401787338113038) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212065) (lf 7674539171474529533974) (lf 123710025212065) (lf 123710025212065)) (lf 3260681)) (node (node (lf 1026919682362613892) (lf 112161863598126) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 1022439171941974048) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 101165807632416) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741))) (node (node (node (lf 335897) (lf 1089580) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 1080962874132037676) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 6051198665889813790732) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587504) (lf 127555697705016) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 837765197128482862) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 1117019159478976566) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967087259) (lf 7674701296663068655630) (lf 14967087259) (lf 14967087259)) (lf 136905641238745)) (node (node (lf 2214813711) (lf 1144026464464650316) (lf 2214813711) (lf 2214813711)) (node (lf 12685090977) (lf 1022405086275698708) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 6789149499130388987926) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 3825541159) (lf 131953475846196) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688525) (lf 1022424878693253158) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 6789149506826970382372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211609)))) (node (node (node (node (lf 548875) (lf 3539303) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 136351925076026) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472097415308) (lf 1022438074040942648) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194637) (lf 118758262374436) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 14362001415) (lf 1138699) (lf 1138699)) (node (lf 3691405347) (lf 9150395804158429397038) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 6936723446222775697420) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 127556100358206) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 1026919680013271092) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 94905178124557991190806554) (lf 9371981942711529554020) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338135) (lf 6493992585651732906004) (lf 6510338135) (lf 6510338135)) (lf 139104127525053)) (node (node (lf 10551960982613844475918) (lf 1144039658738401380) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 13758963909) (lf 1022431474689376278) (lf 13758963909) (lf 13758963909)) (node (lf 57731273252903) (lf 118757322850326) (lf 57731273252903) (lf 57731273252903)) (lf 3457327))) (node (node (node (lf 1335443) (lf 3195253) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 138552827412566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 15235317828) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 8560145025396877279270) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797105876965343236) (lf 16644087928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 1144013269854765108) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101206) (lf 120955675049996) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007221) (lf 127558113624156) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 125353251864630) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1022413881831981068) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 8191210134026410508308) (lf 53332690018385) (lf 53332690018385)) (lf 140203706269886)) (node (node (lf 8338730055520019054755) (lf 13690830892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 1044959918455324698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045)) (lf 3227961))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 139653412798566) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 15235481688) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 120958090969136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 117656670355500) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 9371981916323250487348) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 7969714093854136991758) (lf 14564384921) (lf 14564384921)) (lf 17114783959)) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 1022413881966198798) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 7674566193072293806102) (lf 123709890961617) (lf 123709890961617)) (lf 3195149)) (node (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1022413883442593828) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 7674701306558673305632) (lf 136905372803303) (lf 136905372803303)) (lf 3227975))) (node (node (node (lf 1106053) (lf 11678031918) (lf 1106053) (lf 1106053)) (node (lf 62125695672337) (lf 1008908577555300396) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443449541) (lf 6493929530858903093260) (lf 16443449541) (lf 16443449541)) (node (lf 1085497268139327664) (lf 107764756545596) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027071633) (lf 1008901983103090734) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289750265880) (lf 1144052852273938486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1818778) (lf 107761669537806) (lf 1818778) (lf 1818778)) (lf 1121531563521933528)) (node (node (lf 4228128791) (lf 1035945570965700694) (lf 4228128791) (lf 4228128791)) (node (lf 104466222612656) (lf 1022420479438716948) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876069) (lf 91269531746326) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 7046766629) (lf 12482723894) (lf 7046766629) (lf 7046766629)) (node (lf 51132458639373) (lf 1022438072832983078) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052578913616040) (lf 8560036937906308562980) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 16040845521) (lf 1022424880169648188) (lf 16040845521) (lf 16040845521)) (node (lf 8389501005) (lf 7010555472807673069606) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 15033171975) (lf 5033271307) (lf 5033271307)) (node (lf 12550824099) (lf 1135002771930923054) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 96766418878476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 118760544075846) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 9372081021903331885156) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843423) (lf 6789149498030877360148) (lf 1843423) (lf 1843423)) (lf 139104060407996)) (node (node (lf 6509830161) (lf 1135033558861054054) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 1022439171270885398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 6936696432321592819738) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 131956428636256) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395921) (lf 1022439174492110918) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735087) (lf 122056931524646) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 16912523388) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447589) (lf 9371783757939645825076) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 6051207674188580175886) (lf 53332287348809) (lf 53332287348809)) (lf 8121147479)) (node (node (lf 2214797333) (lf 138546787041285) (lf 2214797333) (lf 2214797333)) (node (lf 138551150198964) (lf 1022431474018287628) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555800609) (lf 107762072190996) (lf 53332555800609) (lf 53332555800609)) (lf 3227907)) (node (node (lf 55528894308389) (lf 15435874348) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 1022413883174158368) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 122056126218266) (lf 62129454243881) (lf 62129454243881)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 105015105904783) (lf 138555109113976) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 1044959923018727518) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 7231970454783723536440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957261) (lf 126452897726508) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1008908577555300406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 6125057700878335901710) (lf 15101272265) (lf 15101272265)) (lf 66527500640313)) (node (node (lf 7969822190145161576596) (lf 1008918475643289676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139650796044462) (lf 1022431474152505358) (lf 139650796044462) (lf 139650796044462)) (node (lf 1013431976714764496) (lf 87970996813846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326221)) (node (node (lf 783718705347707014) (lf 139649654702126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1022425978070679588) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 104464342564896) (lf 136905372803301) (lf 136905372803301)) (lf 3375437))) (node (node (node (lf 1646727) (lf 12080685108) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 1135019264605519916) (lf 11879702697) (lf 11879702697)) (node (lf 16443285653) (lf 7674521151578461880332) (lf 16443285653) (lf 16443285653)) (node (lf 958515) (lf 8117540273311982485564) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1080959575597105157) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 9298167921729048674362) (lf 16711622837) (lf 16711622837)) (node (lf 1843421) (lf 118756785979406) (lf 1843421) (lf 1843421)) (lf 1121531562716496056)) (node (node (lf 6375858209) (lf 1026943869269082208) (lf 6375858209) (lf 6375858209)) (node (lf 103366442483872) (lf 1022438071625023508) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076771388835266596) (lf 7010609507207108591638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211553)) (node (node (lf 11342766245) (lf 15301640246) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1022420481317765168) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 7010555471708161441828) (lf 909355) (lf 909355)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 17046683702) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 15235153968) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 7010609514903689986084) (lf 1958115) (lf 1958115))) (node (node (lf 1253521) (lf 12482723845) (lf 1253521) (lf 1253521)) (node (lf 16174686353) (lf 1135033558256893996) (lf 16174686353) (lf 16174686353)) (node (lf 134155184144532) (lf 87970325725196) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007267) (lf 7969930293024530235454) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 10403111059) (lf 10403111059)) (node (lf 1116994424494424216) (lf 9372080998813587701818) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353229) (lf 82473304375316) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 6375563279) (lf 1035953267681312868) (lf 6375563279) (lf 6375563279)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 8191210135125922136086) (lf 130307497435301) (lf 130307497435301)) (lf 3309861))) (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 138552156323916) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845455) (lf 15235252284) (lf 16040845455) (lf 16040845455)) (node (lf 16175177933) (lf 7231952430489609371686) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403045515) (lf 15435874311) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 8486421103894734667822) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 103363488743436) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040053) (lf 120960238452816) (lf 2040053) (lf 2040053))) (node (node (lf 5838659603) (lf 1144013269854748679) (lf 5838659603) (lf 5838659603)) (node (lf 846779546229620890) (lf 1022395190134030348) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827031) (lf 6936768486617095995412) (lf 1827031) (lf 1827031)) (lf 14093884496544902398014)) (node (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1022413882771505178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 90170288537626) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 131956697071716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226405969936) (lf 1022439175163199568) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 8191201142220318539824) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 17046683655) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 9371954894725486215220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 5903651735997144842254) (lf 66526963769417) (lf 66526963769417)) (lf 7986798679)) (node (node (lf 5973155865) (lf 139647037456438) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 15234859020) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600452128) (lf 127553281785876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 1026913085091496068) (lf 98967723868206) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1022431475360464928) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 91270202834976) (lf 66527500738601) (lf 66527500738601)) (lf 3547567))) (node (node (node (lf 204817) (lf 123154228576263) (lf 204817) (lf 204817)) (node (lf 8781505959783715651726) (lf 918833285130780716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 6493893502061884063756) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 118759604551736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715087) (lf 139647037456428) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1144037459110920246) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 7010591488410552565774) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456473)) (node (node (lf 12550627467) (lf 1080976069681348684) (lf 12550627467) (lf 12550627467)) (node (lf 12819308705) (lf 15234875406) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 7010501420816051503126) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1022413883576811558) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803273) (lf 120957017227296) (lf 136905372803273) (lf 136905372803273)) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 125356808634426) (lf 15637881001) (lf 15637881001)) (node (lf 990906280989720716) (lf 1022425979412856888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1941613) (lf 104464611000356) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 13691297868) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 1144052852273938476) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7231862344203410636812) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 118760007204926) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 918833288956182580) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9371972933313251541088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 7969714097152671875092) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444)) (node (node (lf 6375858199) (lf 1117018059967332359) (lf 6375858199) (lf 6375858199)) (node (lf 11953940559313576148996) (lf 1022420479572934678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 8117504223624242528278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 126458199326806) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783577230) (lf 12751495230) (lf 130856783577230) (lf 130856783577230)) (node (lf 1135039063399366860) (lf 7231970444888118886438) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1155085) (lf 16107044871) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 9371981913024715604014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 108861046964236) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 122060286967896) (lf 16980549813) (lf 16980549813))) (node (node (lf 963853893275631750) (lf 117656670355510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 1022405085738827788) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 101165002326036) (lf 1843297) (lf 1843297)) (lf 140204243271902)) (node (node (lf 12013838499) (lf 12080021548) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 1022431474957811738) (lf 14430036163) (lf 14430036163)) (node (lf 9076870067985174806694) (lf 7010609509406131847194) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 131956831289446) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 1022438076188426328) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 108863462883376) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 8925921324) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9371972909123995729972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 84671925010446) (lf 15101272279) (lf 15101272279)) (lf 16712130791)) (node (node (lf 14563877015) (lf 1035930177802911802) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 1022405085873045518) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 8191048005539336503318) (lf 123710025179345) (lf 123710025179345)) (lf 3293449)) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1044959918857977888) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 7010609512704666730528) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342661))) (node (node (node (lf 598041) (lf 360455) (lf 598041) (lf 598041)) (node (lf 26941189365777) (lf 1144013269854748716) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832836805) (lf 81373255860236) (lf 14832836805) (lf 14832836805)) (node (lf 8892402629997261095088) (lf 7674701321951836094524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 1144040757645852726) (lf 66524279119913) (lf 66524279119913)) (node (lf 1818844) (lf 8117423154432903200782) (lf 1818844) (lf 1818844)) (lf 136905641238713)) (node (node (lf 4228128795) (lf 1008923973201428566) (lf 4228128795) (lf 4228128795)) (node (lf 12685025441) (lf 1022407285298987028) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 6936723451720333836310) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 7046766631) (lf 136351522422836) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 1022425978204897318) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 6936723459416915230756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 138550948364346) (lf 3959808043) (lf 3959808043)) (node (lf 14966988999) (lf 1044959920468590648) (lf 14966988999) (lf 14966988999)) (node (lf 7584194605) (lf 122056797306916) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 14362402902) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 9371756733043346669614) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 7010510422517748121612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 114362363281476) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268876947) (lf 1026919677798285319) (lf 10268876947) (lf 10268876947)) (node (lf 105016045559963) (lf 9298240002412830916708) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620447) (lf 6789140490831622602772) (lf 8523620447) (lf 8523620447)) (lf 139104597410012)) (node (node (lf 10551960982613441822734) (lf 1080990363332509798) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 125907840344261) (lf 1022435872735952918) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 120956346138646) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522863))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 139652339056726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 1022431477910601798) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 104464745218086) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270329483268) (lf 16643981319) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915996995749) (lf 7896044232040197341236) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270018969750) (lf 122055186694156) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 127558247841886) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 126452763508790) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 1022418279878557708) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018337) (lf 104463537258516) (lf 53332690018337) (lf 53332690018337)) (lf 1148553160883421374)) (node (node (lf 1351717) (lf 14362001452) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 15234973722) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 104463939911706) (lf 57731273498697) (lf 57731273498697)) (lf 3277113))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 131404458762415) (lf 136355548954736) (lf 131404458762415) (lf 131404458762415)) (node (lf 16175079633) (lf 1022439175968505948) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 122057602613296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 123154228576300) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 9150666023434607001652) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 8117288046444081840142) (lf 136904298930391) (lf 136904298930391)) (lf 16577781975)) (node (node (lf 12416458905) (lf 1144016568860000314) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1022418280012775438) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961569) (lf 7969714098252183502870) (lf 123709890961569) (lf 123709890961569)) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 131953073193006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1022418281489170468) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 7969849211738563002400) (lf 132506789404873) (lf 132506789404873)) (lf 3260743))) (node (node (node (lf 1187975) (lf 11677319175) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1144016568389681196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 6789077436038792790028) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 8117459208518689669180) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 14027202705) (lf 14027202705)) (node (lf 11511308765289616048152) (lf 8855401027962940342330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 6375612439) (lf 1035945571099918422) (lf 6375612439) (lf 6375612439)) (node (lf 104466222612640) (lf 1022425976996937748) (lf 104466222612640) (lf 104466222612640)) (node (lf 57731139018789) (lf 96767089967126) (lf 57731139018789) (lf 57731139018789)) (lf 3490079)) (node (node (lf 3825606697) (lf 13690830902) (lf 3825606697) (lf 3825606697)) (node (lf 59929625468941) (lf 1044959919260631078) (lf 59929625468941) (lf 59929625468941)) (node (lf 909421) (lf 91270471270436) (lf 909421) (lf 909421)) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 125358016593996) (lf 12550758539) (lf 12550758539)) (node (lf 14966988943) (lf 1022425979681292348) (lf 14966988943) (lf 14966988943)) (node (lf 8389500973) (lf 8560081975002093977638) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033287691) (lf 15033491552) (lf 5033287691) (lf 5033287691)) (node (lf 12550824083) (lf 1144009971319881774) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 6936804511016068513804) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 120959567364166) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1116991671687872519) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9372026979807314968678) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 7010510426915794632724) (lf 17114603743) (lf 17114603743)) (lf 1139544861982818492)) (node (node (lf 1297089471455625232) (lf 1144040758115811430) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 7010483408616565243930) (lf 135805324288199) (lf 135805324288199)) (lf 3375413))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 136354475212896) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1044959921408114758) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 127554489745446) (lf 16175194343) (lf 16175194343))) (node (node (lf 112159850864772) (lf 16912449543) (lf 112159850864772) (lf 112159850864772)) (node (lf 103916265447573) (lf 8855355988668131672116) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 7674521152677973508110) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447)) (node (node (lf 3825410069) (lf 138547391594550) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1022435872064864268) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 108861583835156) (lf 53332555735073) (lf 53332555735073)) (lf 3416479)) (node (node (lf 55528894341157) (lf 16107044908) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 1022418281220735008) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 127553684439066) (lf 66528037642341) (lf 66528037642341)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 139654620758136) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 15235530846) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 103366441533496) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 131950321729580) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 1144016568389681206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 90169483231246) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 1026932871938015237) (lf 1269787) (lf 1269787)) (node (lf 12819341497) (lf 1022435872199081998) (lf 12819341497) (lf 12819341497)) (node (lf 1013431976714764448) (lf 6125057705276382412822) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162383)) (node (node (lf 8486285992611741450374) (lf 12080037940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1022431475628900388) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 107762877497376) (lf 132506789388489) (lf 132506789388489)) (lf 3457357))) (node (node (node (lf 1187973) (lf 12080021511) (lf 1187973) (lf 1187973)) (node (lf 11879702673) (lf 1135030259721961516) (lf 11879702673) (lf 11879702673)) (node (lf 134155184308420) (lf 8117243009348296425484) (lf 134155184308420) (lf 134155184308420)) (node (lf 974899) (lf 118759872987196) (lf 974899) (lf 974899))) (node (node (lf 5570224147) (lf 1080959577006932014) (lf 5570224147) (lf 5570224147)) (node (lf 136901614280873) (lf 9371954898024021098554) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101305037) (lf 120955809267726) (lf 15101305037) (lf 15101305037)) (lf 1121530463204868280)) (node (node (lf 1812127759) (lf 1035951068523839584) (lf 1812127759) (lf 1812127759)) (node (lf 1597507) (lf 1022439171136667668) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 8117414151631694954518) (lf 130307766132933) (lf 130307766132933)) (lf 3244321)) (node (node (lf 11879653543) (lf 15435874358) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022431476434206768) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 96768029491236) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 112162668904506) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 846777891659677752) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 8191201135623248773156) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 12483338298) (lf 1384593) (lf 1384593)) (node (lf 1080961229026295952) (lf 1144040757645852716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 6125057699778824273932) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8117504245614475083838) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8486466156383682871372) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 84672327663636) (lf 15101305037) (lf 15101305037)) (lf 68727329235005)) (node (node (lf 6375858203) (lf 1080989263820882020) (lf 6375858203) (lf 6375858203)) (node (lf 124258103099587) (lf 1022407285433204758) (lf 124258103099587) (lf 124258103099587)) (node (lf 9003074085041039229124) (lf 104463671476246) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783577286) (lf 1022431477373730878) (lf 130856783577286) (lf 130856783577286)) (node (lf 16980484325) (lf 8560118003799113007142) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 15436144742) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 8412724199592309817390) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 8191210129628363997196) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 122059750096976) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838921751) (lf 1144013270459334708) (lf 5838921751) (lf 5838921751)) (node (lf 855786745484361882) (lf 1022398488668962828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114587351) (lf 96766955749396) (lf 17114587351) (lf 17114587351)) (lf 14093884496544365527102)) (node (node (lf 87650737709102135901454371) (lf 1144052852743716988) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736550504451858438) (lf 1022418280818081818) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266394278) (lf 91269800181786) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 136354743648356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078722576) (lf 1044959922079203408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958119) (lf 103365904662576) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 17046757502) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 8486529193584326639668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 7010456380421731205134) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 7986798647)) (node (node (lf 10268893333) (lf 918836587491065914) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 1022398488803180558) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 5903651740395191353366) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211529)) (node (node (lf 8412526037914533249156) (lf 11677384750) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1022435873407041568) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 96767761055776) (lf 66528037642313) (lf 66528037642313)) (lf 3195205))) (node (node (node (lf 335889) (lf 136348368306183) (lf 335889) (lf 335889)) (node (lf 8781505959783715618958) (lf 1008905279020367916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 7674485122781442850828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 120958627840056) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 11879456911) (lf 11879456911)) (node (lf 31339772813353) (lf 1117018059967332406) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 101164599672846) (lf 136904298930329) (lf 136904298930329)) (lf 136905775456441)) (node (node (lf 102264984453258) (lf 1117004866700378188) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819243169) (lf 1022399588717477908) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 8191093041535610290198) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 2751782949) (lf 125356405981236) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 1022418281623388198) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 122056528871456) (lf 136905372803241) (lf 136905372803241)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 1022431476971077688) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194661) (lf 107763145932836) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 13691314252) (lf 1646761) (lf 1646761)) (node (lf 3557187603) (lf 7527082325669036064814) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 7305649320498383061004) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306630834) (lf 120959030493246) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 1243006692703223812) (lf 963869285229969460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 8855473106447699329120) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 87970862596116) (lf 1826911) (lf 1826911)) (lf 14020088513050138345532)) (node (node (lf 6375858191) (lf 1135032459349426276) (lf 6375858191) (lf 6375858191)) (node (lf 13758931139) (lf 855766399216762902) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 114359276273686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 131955757547606) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978771065127054) (lf 15235268670) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 103365233573926) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 16107233392) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025196665124454420) (lf 9372026949020989390894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568621101254) (lf 114358605185036) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2007269) (lf 127557845188696) (lf 2007269) (lf 2007269))) (node (node (lf 117657945956486) (lf 123154228576310) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860077) (lf 1022407284762116108) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051161) (lf 7010609506107596963860) (lf 53332690051161) (lf 53332690051161)) (lf 140204243271870)) (node (node (lf 11476983971) (lf 442412) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 1022435873004388378) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 8191201130125690634266) (lf 1908841) (lf 1908841)) (lf 3178809))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 136354877866086) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948557) (lf 1022439175700070488) (lf 16174948557) (lf 16174948557)) (node (lf 1958063) (lf 114361021104176) (lf 1958063) (lf 1958063))) (node (node (lf 1140973581) (lf 102263507337260) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 8855473082258443518004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 7010483402019495477262) (lf 14564384969) (lf 14564384969)) (lf 16712130775)) (node (node (lf 10805780629) (lf 1080966174076698682) (lf 10805780629) (lf 10805780629)) (node (lf 8523341879) (lf 1022407284896333838) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179297) (lf 84672461881366) (lf 123710025179297) (lf 123710025179297)) (lf 3326217)) (node (node (lf 30239724216359) (lf 123156980039726) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 15235022880) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 8191201133424225517600) (lf 132506789404901) (lf 132506789404901)) (lf 3162439))) (node (node (node (lf 598057) (lf 1105964) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 112155286749228) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482329) (lf 6051207673089068548108) (lf 16443482329) (lf 16443482329)) (node (lf 1085498367919390896) (lf 8191210156016643063868) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 963865986695086126) (lf 14026940557) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 1144046255204073526) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14899970202) (lf 8191210130727875624974) (lf 14899970202) (lf 14899970202)) (lf 136905641107641)) (node (node (lf 6375612443) (lf 1008923973335646294) (lf 6375612443) (lf 6375612443)) (node (lf 12416589985) (lf 1022408384810631188) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 8191102048734865047574) (lf 1859779) (lf 1859779)) (lf 3277079)) (node (node (lf 3288670245) (lf 138550545711156) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1022431475763118118) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 7010510435711887654948) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 139650460008506) (lf 11745452195) (lf 11745452195)) (node (lf 16040730823) (lf 15235219512) (lf 16040730823) (lf 16040730823)) (node (lf 8389501029) (lf 127554355527716) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 15033171973) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 837765192095285294) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 7231871351402665394188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 120959433146436) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 1035926879268028468) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648923) (lf 9372026978707803340900) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523604055) (lf 7010501419716539875348) (lf 8523604055) (lf 8523604055)) (lf 139104597409980)) (node (node (lf 1318945) (lf 1117019159478976517) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 990874388038123542) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 122055857782806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1022435875957178438) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 118758396592166) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 16644104312) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995733) (lf 8264979113515059462196) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553853078) (lf 6124985643284297842702) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523817079)) (node (node (lf 3825410071) (lf 131950321729590) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021045) (lf 1022420478901846028) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (lf 3162371)) (node (node (lf 29140078338083) (lf 15033172012) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 1022407286104293408) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 114359544709146) (lf 57731273498665) (lf 57731273498665)) (lf 3309881))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 138554572243056) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 1044959922884509788) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 127555160834096) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 125353251864620) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 9372026952319524274228) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 8191075022739054264334) (lf 136903762043081) (lf 136903762043081)) (lf 1144050661371723990)) (node (node (lf 14563942553) (lf 1144016568994218042) (lf 14563942553) (lf 14563942553)) (node (lf 17114325167) (lf 1022420479036063758) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 8117288050842128351254) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1022420480512458788) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 8117423164328507850784) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 1253511) (lf 11678048302) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795094032) (lf 1008918473160097836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 6936651388628737638412) (lf 16443449493) (lf 16443449493)) (node (lf 958563) (lf 108864268189756) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1035923580733145134) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 8412724206189379584058) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057741) (lf 8117504219226196017166) (lf 68725987057741) (lf 68725987057741)) (lf 1121531563521802424)) (node (node (lf 4228128783) (lf 1080981567239487574) (lf 4228128783) (lf 4228128783)) (node (lf 104466222547104) (lf 1022431474555158548) (lf 104466222547104) (lf 104466222547104)) (node (lf 107598678076773038304280644) (lf 6936804516513626652694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522847)) (node (node (lf 7046832169) (lf 14362001462) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 15235072038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 6789194542823244169252) (lf 892971) (lf 892971)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 126457528238156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730767) (lf 1022431477239513148) (lf 16040730767) (lf 16040730767)) (node (lf 7315497005) (lf 96768163708966) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 15301910628) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 9371783754641110941742) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 101164465455116) (lf 135804653084887) (lf 135804653084887)) (node (lf 13724936103172250566708) (lf 122059079008326) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910035) (lf 1135006071070359604) (lf 1677910035) (lf 1677910035)) (node (lf 855787295844221098) (lf 9372063008604333998182) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321431) (lf 7231871355800711905300) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 15100813465) (lf 1144040758250029158) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 15234940950) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 7674566195271317061658) (lf 135805324288167) (lf 135805324288167)) (lf 3424565))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 15235334214) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 6936804530807277813808) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 16912539772) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 8855401024664405458996) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 7969669057857863204878) (lf 53332287348761) (lf 53332287348761)) (lf 8523800679)) (node (node (lf 5972893717) (lf 139646432886789) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 1022438071088152588) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 118757188632596) (lf 53332287299617) (lf 53332287299617)) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 16643981356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1022420480244023328) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 6125057710773940551712) (lf 62129454227529) (lf 62129454227529)) (lf 3473723))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 7010555477762724118670) (lf 139654889193596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 15571116136) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 104465953177656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 136348368306220) (lf 5436088337) (lf 5436088337)) (node (lf 93696104703966975552176150) (lf 1035945568885194806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 91268994875406) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164280)) (node (node (lf 3959644179) (lf 1026932874152804428) (lf 3959644179) (lf 3959644179)) (node (lf 12819341489) (lf 1022438071222370318) (lf 12819341489) (lf 12819341489)) (node (lf 1013431976714698912) (lf 6493992586751244533782) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244303)) (node (node (lf 1035920284480454790) (lf 102266661453876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1486229663507824650) (lf 1022435873675477028) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 132506789388457) (lf 108862389141536) (lf 132506789388457) (lf 132506789388457)) (lf 3211601))) (node (node (node (lf 1253509) (lf 12080701492) (lf 1253509) (lf 1253509)) (node (lf 16174686383) (lf 1144037459110920236) (lf 16174686383) (lf 16174686383)) (node (lf 120960776175764) (lf 82472767504396) (lf 120960776175764) (lf 120960776175764)) (node (lf 679987) (lf 120958896275516) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1080959575597105159) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280857) (lf 9371972912422530613306) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980386013) (lf 122055320911886) (lf 16980386013) (lf 16980386013)) (lf 1024123)) (node (node (lf 4228079639) (lf 1080987064797626464) (lf 4228079639) (lf 4228079639)) (node (lf 4765294659) (lf 1044959918052671508) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 103364159832086) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 12416524455) (lf 16107044918) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1022435874480783408) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 6936804524210208047140) (lf 1958125) (lf 1958125)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 117660227125306) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1022420481854636088) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 103365099356196) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 12482723847) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 1144046255204073516) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 6789140486433576091660) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 114361960628286) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 98964972421172) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 8486529217773582450784) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980386013) (lf 6125039689778361270292) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347548)) (node (node (lf 4228046863) (lf 1117018059967332357) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1022408384944848918) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 107762206408726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 123159664394326) (lf 33538393350157) (lf 33538393350157)) (node (lf 122059750949006) (lf 1022439173955239998) (lf 122059750949006) (lf 122059750949006)) (node (lf 15906676941) (lf 101166210285606) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 16107044869) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 9371972905825460846638) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 104463000387596) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 127557308317776) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 102263507337270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 1022399588180606988) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 6936804515414115024916) (lf 2089183) (lf 2089183)) (lf 115457101795695841518534718)) (node (node (lf 11208532131) (lf 1144052852877934716) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1022420479841370138) (lf 15503794375) (lf 15503794375)) (node (lf 8781695141208057757862) (lf 96767358402586) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 138553766936676) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461164236816) (lf 13959454800) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 104465416306736) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 95666437472300) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 8855464075059188760628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 7674539167076483022862) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 7986667575)) (node (node (lf 10805780631) (lf 1008908580038639674) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1022399588314824718) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212121) (lf 7010456384819777716246) (lf 123710025212121) (lf 123710025212121)) (lf 3227913)) (node (node (lf 1026919682161262724) (lf 102266258800686) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 1022438072430329888) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 6936804522011184791584) (lf 66528037642281) (lf 66528037642281)) (lf 3227973))) (node (node (node (lf 598033) (lf 360453) (lf 598033) (lf 598033)) (node (lf 8781505959233624260750) (lf 1026919677798285356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 78074720927756) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 122058139484216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940559) (lf 95666437537838) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 1144039658134208566) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 103363622961166) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905775325369)) (node (node (lf 2214813719) (lf 1135019265209892940) (lf 2214813719) (lf 2214813719)) (node (lf 12685090993) (lf 1022401787740766228) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 90170020102166) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 3288670247) (lf 126455917625396) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1022420480646676518) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 127554087092256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178841)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 131953878499386) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815628) (lf 1022435875017654328) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8389533805) (lf 114360215797796) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 14362001413) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 8412526041208705155118) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 90169349013516) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007157) (lf 122058542137406) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1008905281503756340) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 9372081019704308629600) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 6125057704176870785044) (lf 69825498701911) (lf 69825498701911)) (lf 114852565098911132447113276)) (node (node (lf 10551960982613844508694) (lf 1144039658604183652) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15369543875) (lf 1022425977131155478) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 8191327228716233981974) (lf 1892455) (lf 1892455)) (lf 3440943))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 136353804124246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130856783495310) (lf 1022425980218163268) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584211047) (lf 7231979452087373643814) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652990688889487364) (lf 16643981317) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740197) (lf 9372062977818008420398) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962077846) (lf 118756651761676) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829))) (node (node (lf 117657878806662) (lf 123154362794038) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810925) (lf 1022408384273760268) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 103364025614356) (lf 53332690051105) (lf 53332690051105)) (lf 140204243140798)) (node (node (lf 12013854883) (lf 12482723884) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 1022438072027676698) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 103364428267546) (lf 62129454243941) (lf 62129454243941)) (lf 3211577))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 138553901154406) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1044959922616074328) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 118759067680816) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 112159112134700) (lf 2214731791) (lf 2214731791)) (node (lf 31339772796967) (lf 9150620987438333214772) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 7674566188674247294990) (lf 16711885015) (lf 16711885015)) (lf 17114783975)) (node (node (lf 12416393365) (lf 1116994971095728186) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 1022408384407977998) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 7010483406417541988374) (lf 123710025113761) (lf 123710025113761)) (lf 3178765)) (node (node (lf 30239724199971) (lf 125356003328046) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012103) (lf 1022408385884373028) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 103364830920736) (lf 136904835916005) (lf 136904835916005)) (lf 3211591))) (node (node (node (lf 79791760605869320014184452) (lf 11677319173) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695672361) (lf 139646432886828) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832836757) (lf 6124994649384040972300) (lf 14832836757) (lf 14832836757)) (node (lf 1085498367650955440) (lf 104466221613116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587985) (lf 1008901982968873006) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289750364184) (lf 1144050653250650166) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1802394) (lf 104463134605326) (lf 1802394) (lf 1802394)) (lf 136904835801273)) (node (node (lf 2214780943) (lf 1026938371710943318) (lf 2214780943) (lf 2214780943)) (node (lf 855787295642878112) (lf 1022418280415428628) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859747) (lf 8560036930209727168534) (lf 1859747) (lf 1859747)) (lf 3359007)) (node (node (lf 3825541157) (lf 139650057355316) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 1022435873809694758) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579047833768) (lf 7305658340891777351716) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293529)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 12550791339) (lf 117661435084876) (lf 12550791339) (lf 12550791339)) (node (lf 14027382927) (lf 1022421581634715708) (lf 14027382927) (lf 14027382927)) (node (lf 7315693613) (lf 6789194543922755797030) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885787659) (lf 15033475168) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 1116988373153005614) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 8560036924712169029644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566565) (lf 114362497499206) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 1080962875541815348) (lf 12147957909) (lf 12147957909)) (node (lf 103916399583387) (lf 9372063007504822370404) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321431) (lf 90169885884436) (lf 15101321431) (lf 15101321431)) (lf 139104597278908)) (node (node (lf 6509830169) (lf 1117019159478976519) (lf 6509830169) (lf 6509830169)) (node (lf 15369609413) (lf 1022438071759241238) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563297027211302) (lf 127553416003606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994347) (lf 126458870415456) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 1022438074980466758) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 120957419880486) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 16912449541) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 8855274923874838855732) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 81373390077966) (lf 1777753) (lf 1777753)) (lf 8121147495)) (node (node (lf 5972893719) (lf 136348368306230) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 1022425976460066828) (lf 16980091061) (lf 16980091061)) (node (lf 53332555800657) (lf 8560172037099036901396) (lf 53332555800657) (lf 53332555800657)) (lf 3195139)) (node (node (lf 55528357437477) (lf 15301640236) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 1022408385615937568) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 118757591285786) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 105015105904807) (lf 139654083887216) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085556937) (lf 15235514460) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 7010609525898806263864) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 126452763508780) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 87970459942926) (lf 136903762043033) (lf 136903762043033)) (lf 2039929)) (node (node (lf 14564139161) (lf 963882479369502796) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1022425976594284558) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709622460577) (lf 8191075027137100775446) (lf 123709622460577) (lf 123709622460577)) (lf 3293453)) (node (node (lf 88859811120685952419553286) (lf 138550143057966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 1022424878559035428) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 8191210140623480274976) (lf 136904835915977) (lf 136904835915977)) (lf 3244363))) (node (node (node (lf 1384583) (lf 12080021509) (lf 1384583) (lf 1384583)) (node (lf 11216124826914660876304) (lf 1080976068271767596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832672917) (lf 7010438364923710062604) (lf 14832672917) (lf 14832672917)) (node (lf 958547) (lf 114361826410556) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1035923580867362862) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 8855446063959214129210) (lf 12416622745) (lf 12416622745)) (node (lf 191321466445900) (lf 114358739402766) (lf 191321466445900) (lf 191321466445900)) (lf 9187586568371679461560)) (node (node (lf 6375612431) (lf 1026943867054456837) (lf 6375612431) (lf 6375612431)) (node (lf 104465954111648) (lf 1022435872601735188) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280612) (lf 101165136543766) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785)) (node (node (lf 7046897705) (lf 15033172022) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 1022418282294476848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909387) (lf 6936768495413189017636) (lf 909387) (lf 909387)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845511) (lf 1022435875286089788) (lf 16040845511) (lf 16040845511)) (node (lf 16175177957) (lf 6936804525309719674918) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 15301640199) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 7896125293534955274286) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 7010609501709550452748) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 127556637229126) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 1144013269854748677) (lf 3691192343) (lf 3691192343)) (node (lf 855787295844221082) (lf 9372081023002843512934) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 91269397528596) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902529118)) (node (node (lf 15100813457) (lf 1135039056419192944) (lf 15100813457) (lf 15100813457)) (node (lf 12027664485213765386246) (lf 1022405086678351898) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608413863) (lf 8191075029336124031002) (lf 128108608413863) (lf 128108608413863)) (lf 3473717))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 1022435876628267088) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974511) (lf 8560118009296671146032) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 17046683653) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025317) (lf 8486511179185817124916) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 8117243010447808053262) (lf 66526426882121) (lf 66526426882121)) (lf 8523800663)) (node (node (lf 3825475609) (lf 139646903238710) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 1022439170599796748) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 120956211920916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 125906229436579) (lf 16912449580) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 1022424878290599968) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 6789140497428692369440) (lf 62129454227497) (lf 62129454227497)) (lf 3522875))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 8781505959783715651750) (lf 1135002771930857516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 5903597691702104670220) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 108863999754296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219409) (lf 138547391594540) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407757334) (lf 1117010363385823286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 96766553096206) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466033208)) (node (node (lf 3959644171) (lf 1035940073407561804) (lf 3959644171) (lf 3959644171)) (node (lf 12819341473) (lf 1022439170734014478) (lf 12819341473) (lf 12819341473)) (node (lf 1013431976446263456) (lf 6789140491931134230550) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178773)) (node (node (lf 1035923583082487942) (lf 112162266251316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 1044959919126413348) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 114359947362336) (lf 136904835899593) (lf 136904835899593)) (lf 3244369))) (node (node (node (lf 1384581) (lf 1089590) (lf 1384581) (lf 1384581)) (node (lf 132503030849681) (lf 1135032458745249836) (lf 132503030849681) (lf 132503030849681)) (node (lf 134155184308372) (lf 6493974566855176880140) (lf 134155184308372) (lf 134155184308372)) (node (lf 111830139851395718072385586) (lf 122058407919676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1116988374025961518) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 9372026955618059157562) (lf 16711622825) (lf 16711622825)) (node (lf 1810637) (lf 127552879132686) (lf 1810637) (lf 1810637)) (lf 1040507)) (node (node (lf 6375563287) (lf 1135030260326170720) (lf 6375563287) (lf 6375563287)) (node (lf 5570601027) (lf 15234924564) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644005) (lf 7674701301061115166742) (lf 134705812644005) (lf 134705812644005)) (lf 3424547)) (node (node (lf 15637749927) (lf 16643981366) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1022438073504071728) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 7010591500505180471332) (lf 1941731) (lf 1941731)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p34004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4142820c56b208141466f58d5b19b20d7c0b78dbca09f1b2469a504d824a20f43d382daa097158c3ff87870aee08bc824c5ad04d219a2823cdfd1ac20b546f5479f8f3e1e2e415878aa08b136c23e5043808a011c3528ee2885b18fc229842c8e171bf43854ec784263b1a820c5d10d96407a81dd03b039609a4120503f8376381a81ec63f08a619b281dc5d1207318ec3344fb9837637ea79cc7091e723ee23a0c7410f6d405e0228047202d40de2ab81a0a06b1c04109833d061140ce4308f6e900b0aa4402882b0f3d40c60e88df2a05f08bc401883d0f1140b62ca8ff5061140ae302866ca0533cdc3de50278786400a812c1bb17a9408e0f28bf2a007400c0374d3780de400c0594d358c7a1cb268ec0450092347469a85911a6d408642b87b70611388e0dd8dea9bd3011c0248de91c4a15cc711501f8c76169280ec0450092120424184b709e614fa80dc64104fa19a280cc5690d4217642c2501785f20b2280ac4cf0959404e4158804a023136c240500f8c6a164a3a3c8350e8e01ba222c4451fbf3f7c037500d900620f4426500b8292023a7f6cfef1fda1bd23b5c8430ed51396272808e9fdb054c7f650098fd21d864228760a00f0cac5384a7394d60cac5395005877e1322801cff10e891fae3f588351e5b1dec0cd47519e5a1d42800c4e51fff118c0474ffd90b63fee41e87a6905b20f4416867e9ff320d43f5475b90861d6a7fbc6bd0c6a12cc258850d07361c9c7af85929feb3efc3de4ff38fba3fc642287509fdf05547f6c0ef011d3fae196832b11913fa610382f903813f9e1eb86f09fcb03c404747a59d961e927f1c4c90e9301bc3a487ec9fbf3f7c3a34fe18fd63f7e41a87de9fbb0d9c3344991931e26440474fdb86ce1bca7ecc0e7011d3f5e0ab808e9fab09f41bb4fd389a612c27e8c2830502023a7e7c211065a0c327e6c64104c53f2e1c1847a9ed3192c7b44fc98d9e190c3964fc78e020d043fd4fb18d8e3ec27cdcf9b0e591f9641e87e49f8b055c1038fc381e6023a7e0c7c30f7d3efe415880e9e8f1c041a08f469f7b1c04147833f06111f662b187ff0fb215e411683f69f770ebc2d14fb990aa1edc390c6ff0e4219ec1844fb79dd6211a7dacf5d0c113ece35e86350e3d3ec609282e09f5f1a1414c847b071a00da7d6c6210e293eae35487169f5311342144fa787aa023a7d2c50109dd3e8e27f84ee9f431d240374f9f8ef61ec641a87b08fdf1fbc3dac7f50f693e7631186669f371a2418e4f998c621c7a40ec81d0bf53e5e31e872a9f2b13e42754f93824a3652424c6d10e551cee39d88488e831d0442387089f23085c1a883209f1f085c3044f8d872e10227bacf750fc93e2e342847e9f1312dc23f4f8782c613c2392c6ff0e493e1610d816306453e0e043808b03413e0631e87308ff71b04391473d8e7a1fea798c06f1e620bca7bfc103025d3df63188ef29ef71aa423f4f798c721bfc360834b0e413dde31f86089eeb20f442d4f738dfe1c1c7b8c7931edf1bfc35e86350e413db62b285969ed715ac32283af0da616aa7b4c3570e593d9e0ff81f90b0d3d962b5856f03b53af675e871e90331d0440c85fa9ec717ec423885710313d862d785949ebf203442d4f5d8ada15bc01b47db90561f6a7adc6551eb3212442588249eaf3adc4114f558c623d4e37f87209ea315a435386250b0d3d3e05e84289e9b09b432b47939e72215239fc73f0f251e3e3c7880d907a20327a5c20f04da09027a4c7271e6a09027a3c28f06113d16109828f06213d0e0a581289e8313f42754f3f8d523cf628087128e3f1bfc38f4f3b8a0e1aa43894f3990ae211a79bc82b0f213cd63c8882b10b93cce0ec864703b90bc6178806f1e631ecc3a4c8210e910b3602381f9034e0712161c2c30d0a0b32797c05903f609340ec4f2d908a1de2795c1010d193ca6149831c9e4f1a242564f25893a1a32791c045029e023a790c59f079e3c3278fc1a703853c761968ec29e37189c31185ea9e3319143044001802200041c44f0d80b23c3278bc05903fa023a78ac0ff02313c4e007800103de06f2788c16506361822787c0ff029e0462786c1dd006a0ec2785c05b079e023a784cde70ca2377a783c3611b893c1607f82bd023102d602180b49e070d8c1b68e468f0321143c04efd80b23bf2780c1f900b2069c0ee4eff849a3bea77ec1dd003e023a77dc05903f6077a3e6c8430f991ee63648ef88ee30c440c987b910961dc277cc64b06aa1cb277bc6250d4e1c5277ac2ff0602023a779c6ff0d820d343934ef187b2023a777c4f91ddb14642754eeb90ae1eda774c6ff051e1b041888ecd0e413b9e76d853e9dcb1bfc1a2863904261c94766830c9d8b158c34d86171d893b8e14982ca9dc315a42c24edf85f20b1a76ec3d30de13b6e75b87f69db304940c74ed78a4613aa76ac52309e13b4e2b483970b193b4627984ee9d9f1a6430d832f0e113b2637f8ece9d871bfc7648741108e3b0c3dc873b10b23b3e39187250ce617cc3844ec3861619e47614ecd90b23b2e42587b89d931bfc3db8855061619ec3914ec785160c22762c1bb0af115160ca85449d870c342fa87089d830b9c36f4ebf8dfe18e410787211d7b17ec42c884b10353aee34886190e113ae6147830e9d6f215c42a4eb58d521c6a2f4c50109d5179e2f3808d0bd1) (ReplayFast.packedGroup 6 0x1a5c3a0c6fd0e8132d637e893f12961c3c3dbc84710ae1edc7de494b808a012464a481b810201fc03d807d0b2e2212384c0492032235c46688d511c2232c34b8708901f020403f807b00fa01c480d85d10b2e1ee445c80492032203c30d881b129224444988981131e084434c83411a01206e03d807f00fa406c2e880811dfa09f4320866d0b2e16b43dc8cb504be08344a58d191a0e241c1a0881a9a0f1a5c2b1861b0dfa06ec14585772096200c42b883d0f6e2134683830e9a331a5c2b1861b0dfa24fc49081bb0aee412c4018857107a1edc4268eb91a0f1c3c0ad8ed0996b1a5c30d901b0ba216b413e86410cda1ee437e833b196a252e22986970ac6186c484894b12a6251c0dd85130aee3ecc75b87fe9037186c37e8697103632d61088cb512422454680c635170932d610881bb05164084825481b808e32d4484480f810201fc03d807d00e2406c2e885970f7222e446488d7119a238434c88cb0e130d047b880492032416446a459784fa190410b83511dfa097a038c8b9009240640228071003e011c03f85970e121a9417c901705860a1c34481d9064e1bcc82085ad101e0cec8278cb9103633644738341120533661a2833d127d32e646588c7067a2332407c6fd008a01243c8861b1036084418487b70f7a215c4158847101e336465c88f299b33364498898118c315946304cd98dfa01140248cb98d2e1c3c64ac4f30905318631b86c51929206e30d86fd008601244a488e9124e252c2b18697041e074431b86c50b2a2024405885710961ffc423881b1a0215d23c8c8d71196231c46685650c6e1b140e8821320591c2645c8597009240646378791209e1c2447289111212248430a878f8d2e084c4bd47098f22413c45c859718de012480c86990f1e186c38488f31292263c107897b868a3182384c8b90b2e31bc3c8878f209e06ec4bd8cb911d2240c1a08708997332e466c497b9172165c63787910f1e239c827897b19b1340638785fb09e60f94208894499b3011c65ac1bb1c151e3e8278cb5118e165c3c78cb9867a0d2c4a94cb591ce413c2cb878f12f7249c1a2893e8f2322e42cb8c6f0dfa012480c8071003e01fc19d887f03b241044bd88e51222242448a856304260a3c3c8830892f701c403f801f1172165c637887f03b2410419d86fd0092406465a897b11e625244c0820f1d8e15943c8c1d10d8a18dc3de882b0f22203c31f8241209216524bdc8b90b2e31bc43f8cb50c360a2434c833b0dfa01140248cb911d2084418487b710ae211c4bd4cb99172165c637887f196a06ec00f861b0d3201c403f81d906761bf41078cb91d8e1edc42b863f209532e60dd9041008e40c44a54cb586761e3e2cb878e8f4f13cc3d34c9583a21652649c6c90a4e3e5a637cfeb12120cbc4664c618c722e1637e8f3890ab04ec17847a7808a0124822478f8d321bf40249019118e233446a8ec70c2a1d022cbc5970d4a0a4c80b459780e201fc00f81d92082011c02180492032165c82787a70f1e215419788e5124224541a581d11bda08b46494855808a011c46388e11192235c1a581d11bda0a9c68d478f80e201fc00f81d90086011c024886910aa1b045c288e51222245431c820f0696158c0e88e2f1bda324c2b982250b2a1e3c1204b8580e201fc00f81d9008a010c0238b8511e626041a581d11bda38a46498d1b044a0a9470c83671c412e1630d81bb05121a64038807f003e07640238709170a0aa41688df2970b1bf402280490f421f0c429897b8e1e13cc4b8c6a30905215602389031242263c4cd81bb03a20d246f647a79262241c47388cb0c2a06ec107832f0f4e08bc473807100fe007c0ec80470e1208e46f947a78dfa1e343e188531d9d1c260238e0a8b2f01c403f801f00fa0764820804700861bf4024901900f6007400d833b06a603240949053170a1b042cb8709065e239448a8639041e07443d38d5b19b232140c482271e911e9e1078639044608b47a48c6f03123182384c01b00f601c40648045008e231c46488d703a237cc15082a71a3232d4680836302de341a2cbc049203201fc00f807103b241041a9905306761bf42cb88f3122223544c0820f0512074476786390d82213c4268847105620f442b87910f4e2154122905705c1165e024901900fe007c038807d008e0764820835320a61b0400e8129003601ec064833b0dfa185434b859712e2239448a863903a241444bd882b109e1c224bdc20f0ac6010c0248791101e09042ca82250ae632524b8c6c1003601ec03880c90676011c14481bb20a2417c47a863912f61b344b881251ac232e41ae823b1ab925ee34b86150dfa1a8c82e885710aa1c9c28685150a2625c47e9897aa0bf0744438505d8ac61ffc3cd8577055216b468ec2e30de5165e34b86150d82006c03d807101920cec82086fd008e231c46488d70c72074482887090512158c427884d105620f440787a70b2e165416c839b0b5a15cc1528d1ca0b71a5c82cc61520ab1bf43844b8586a6414c00e807d00e204a400d807b01921bf4498890711ce232c49986150d2e18e4197820f03761af431f833b008e412c82a8857170a2d3442a905783121c9a82ac33b2096215c42a87270a1a182418d84f0a0a7007403e80710252006c03d80c900fe007c0ec8047120624844c7893f11c2266c19781bb03a2)) (q (ReplayFast.packedGroup 6 0x191c2d150c3835607022d4c6cb0b9e1bc437984b705fe124c1cd85a30b5217f479990c1834e161a85fc4ff21163fdc1cb83db09ce05442415065a0ca2142840c167092914262849080a17b059c6c250bb825212ca85cc1ff03b142de79582b1023142d61c487cb00dd42ce31286a70e2542c61e683cf0de120de3fe8836a15f0e4427f847a9bbb37846ee848d1ab116162ef8584a15b0b8c16250ab81460322854c0fd0251429e39d8838a14b040c851c1490251428610585eaa13f1a4c2d886dca13b098c132821503b91e163c28744a137053c08c5099842e0c727fbc6271fed425e7958118a12b379c6f086d91b91424e3a2878504e942462828560a11f07dc0f487a2a11b138437c508b89fe0e5c23d5089824e1dac39c50878d5a3b827e7c6cd0112135c37c8fcf0de93e3622586270a0a3e32842c4fd0e25420e3138f8ca10318a4389507f8206059283ec4db0df141e6361885d20f2216a83dc27b04f2023a83ccfbf0fca207c24985ad096e1be283bc4ff09d541d61aa864b0e613cf635386251e7941ce27a90718c321c1a800c627200141be3688ef8a0db0ccc77b506b8c4a3cea834c6290a161c4a833c0f10341419639e853ea0c71b2432485210e553ba636885251dd1418666b81711981417e0ca8376a0bb08040e45045841217aa819c1050251403e0818128a0031ab47fbc3971dc109de3a2878504ed3fa630c84f51ee53f3e35085ea9f5f18543874f4b89761b6a7a4c20103813d1610485ee9e0f1b247744f058d9234da774c6490e553b1e71a85911d3135861c183b09a6f192482248578b621b6a247c6bf091d212e34d905c8f2332e43c848458dfe3fda421c29b1f5d20f601d8d368fb3185c3ec483b8dfe3d223b8c7010ee1029602a80a4906b118480045858ad21612419c0471fd120c61a08ee890571bfc81947a38aca1e8a414c6ff1ac120863808ec6903f1594807481d8e023f3a40bc6331e95205619e8f448ff71bfc3fd4809829e3c12401c3631e0d0c36380830c8aeb158c2ba45938aca164a0dec03f03790e260208388871701041c540af807602ba058c03b016102ce01d80b2824f013c093410f807a043a061c04d0185075602881d483a701440e94111807a04420ebc05103ad043601e810c8743014c1d043a380a60e8a1cfc053073d0e9602983a48e471bfc39145958aca1652400c84b10011ff642b88088edf215c3b747c990421f223aac8210ea91f8641088148f2f20843cb47d390421f823e8c8210fa5006641a80188f8f20d43e34763906a1d8a3e1c8350fa11eae3e187aa8f431f0c3d0478d8f861e323bac7c30ee91dce3fe87728feb20ac40e47f3905620a20d2c83d03491fc641e883a8f3b20f43ce47e3907a200a3e0c7c10fe51f2e3e087ca8faf1f043f847d58f821f8a3e2c7c10fa91e663fa88168f0b1fd43cc47838fea1e0a3a5c8450e951cde42287368eff21143e2473590861cd23a6c8430f091a76419869c8e9720c434e45fb903e17ea1eec7d707b906963bf81a480df1d3403747458e9601ba3a1c74500dd1ce63a1806e80331ce400c47378e6e006282cc1b30af13d8631785651ec10c26380830886231c04188430b8e020c2a187c701061d1c1e37e87068e1f1bf4387470d8dfa1c3275dc6fd1d751c9e37f87268aef158c2bb45798ac615e265ac56d19693d0e02b8f42a02f1a9480b501f8ad6407a4c7c44d131d203e311880ea0af149c2754f3380b23cca829c0eb01693d9e2b48f669eff015c7bf4f1f83f23c7a787c0451e1d3c860ff8f209e2b011478a41d980b207620edc05903b5077602c81dc83c301640f043b180b60ec20efc05903bd070e02381c28173010c05c41b18ade06c21c2c56d0709046602281188b5715ac2d5412b80ae04aa097c057025d04b602b812c8193015406440b7808602da05dc043017504a602b81288b0f15a42c3458b8ad2162a2d4c56b0b51169e2b585a68b4b15ac2d245a38ad6168a0e0c0470381072602381c8838b011c0e241c7808e071a1ccc04907313b3e37e8ece8b1315a42c4458d8ad2163280cc61f20313d9602c8f64a0a3144425d85271d55412e1138223191d412626d8560a08b149c3955033869e14546b047358e6a0062818c6a30de540b6282840ea04339a416a8d96814b03240528608a02307442db8e3a9fa712ec6c84fbb876215b43464f718d1a04240544f398c0e1a32417cdcf1cee14f473d40a98c0e02a47ae47a38c6a16523cdc6830d0e1bc233fc05500b20982247c2890dfe1a6c0dd82a90f421e6c3e1885710c220bc3d187270cfe123c16d4edd8d4217643784eb98c2e06ec1174e2f8d9a18fc2b585d11f75386602d84ae9ac318dc35e87269abb1a8c27086f49a3733bc11d8e328b0b1a8476e85849a331b343518d07899e1bd2680c6cd09611bee35190108df31be434086fa996b0f341e9838489cb138c2724c6f8296052437a498f8c7e10aa40dc6a30d19157e271856109d2157a407c63f089a19b2384c6a309be1bc22cbc63f08aa19b2038c08100fe011c022807b00fa22e4038901b0ba2165c384832718de1efe17c82c28e13020403f807b00fa01c480d85d10b2e1ee445c80492032203c3529017050e1c2440d8949126226044c7821106823d1c3df87c32065206e30d87b90dfa1a5c40d8211196a34041a383089a03) (ReplayFast.packedGroup 6 0x18c490091fb0e4a21743f9860f0926416c546449389262a3e76789a88e0b3c547d1449389261c141938631099e48048fd872510ba1fcc7df901323e2137c27086a30a56183c54689c320860a4c547811510ea272c35f8f851eba04ac8ce868d0dd227443738f610b5e40844e24a8f89063b8c1c39058951b1a8c54691f909052a364e784730d463fdc31385ad0ca610c42044493896e133c90091fb0c621c9442f873d2406216c3f291f10a56183c38687070a7e0c9c33b86730d2e1a642188493151a11cc4e7862708112a3619386a309060e5c76f8a8e892712dc54f8a8d09252a862c88eb0951b2a341498aa10ad2137c27086a323fe467437484731546162c75885911e0238da901c43709ea14fa900d1f1099e183c31884f30e1a1c1c33986970d323d4c42f873d24013b7e35182931dbd4806193846f09e61a8c25b91fd086e47fc4e189cf052615a43748ff6a3ff2a84546856905261a3437382c6a3fb47f429f51f18c1e47c48fb870ca3fb143c4e551fb8a1a13aa8fcc397139d47c6307863109ea47c48fbc9c723eb0cb44d44545886215128f8d0550ce619e47a988591d9647c44e351f3872e120a8f8c30b02b63e8c4e451ef89e63b5a8f6cf570ca547ae63081d10f5720443d582e0a3d31794038808ea3cf1194073842ea06f03c481b46e98dd21b8c34641bd854a06f28f2c1490dda1b9c8f1c12b23c3041434651df813a038405a51dd82ca443c0645191829646428edc5fd0819449e2f591270be1476614c82190645475e08782ed23ab1ed43b351d3876a0df408691ad071147462c881d4a39f03743ef8440a39b05240fe830283a71d340e982350191472e2bd83fb0731472606a803b009e03dc8e3c743238b1d8408651c38c02103a8e0c15301c63e9a034c06d00d201943f5c7eb0989466e1ea8623233546fe30f85eca37b1abc2c64f1b879e167c78d8608a377190c39951b98a7a3aaa3e5c3890f961d628dbc08909cd46d60798464a367020c2734ec79d8e3ab2009c01303a546c6340847ea35f17f420751ad8f961da28d5c15509cd46a63288eb2a34f1bbc2f751a582063d0a7adc60f1eb5468e1dd8746a3430bd41b7519f83de00fc02781351f41467627386a30d961a32238c4710d19466e2bd8398a333041c346519781ee04328cac1ab03891e0e15b81188eaf07e40ec406b80d6019c03681bd0f061d9c3ab9193821e00340575191894604aa8c7d1650219463607c810ca317027c05b51898f061d9a8c3c6d10e59461604980c28e433adc7758720a3073d4c8c0cecd061145fe10081c49eb73d6c3834fa780923e9a8becfa100de1db43e28127002a0e7a8bdc3c30a7a037422251798fe21b728bbc6b1090145d680685748cf719ec1845153878631123cccc3517de164462745cb8e8a1e642e54f5f8d7a3dbc7af881e9ac30f246b051458fe2216a898c6c1226d3b6e3928abd9db6150a2d4c50109f216a255dc7930e1916a652a852322ea13a451c85a9064e454c27984ff228916a64fe834d0d82453442e885b10b23efc7fd87e50e7628b409284ff143e41cc33b8699092a3e444e984b713fa44c455e8abb097641cc569868f0cee19e434b8fb1158e07442d48a4aa26313cc53b91310e0e1a44529513185f2449437c91311495454e4238eb722a545d62938a56a2e703a405d5171828e04b28b7ce6f06c6396a8b6c0e1017545ae31c8726a2d31e741555167864a0a6c097435786ae085c7b48689064945963aa8764a2c33e848b051638d6a1c8a87ac35721e945863f684c6a2bf1864386515d820604aa8adc28905b5456609282daa2af1ad489b51558d621a328a9d14d13f920ee31c883aa2a3191436983af0b45453e0dd869b0aed45361a687faa2970d3c3915147869e451a8a4c32b1041451e31c8724a28b29dc38651438d561c5287dc353066643e487d8714a2831adc416513f81de068289ec6ab066e1c5253bc61914ed44ee1498f391e510c5618a868ca27307447d851378e0e1e4c3915033899e1a8c3668d1909621a341809032a1ef134c891472f8e5e1cc434490f6a26b1b4c34651338d5e3b8288cc6990c364462898c5ad18c144be364872ea25b027401b50e58c964392895c61b0e0d44a625d86dea24f1b2c2d54aa98c722aa2892c6cb0d49443e1a8910ea2471b3435251218d921a9635282f90de9447e30290d6a23b05140944a778c3629da414c82922373d7c6305119865e1c3a88bc293063d445619f8afea227086c19051118b5a1692887c21721ad3ef6108832d1f7944363f886dea2170b8c68c5109851e3ec2883c1d11c6544163489072a2071a9476f5101829604b287fc1fd03bd43f60428089034143ee2fe86011f3543e634086850e5a43de302831ca1eb192c10b8f9a9f6b058c0b0831b1f6943ce0438398a1e311fc23e90ef8d5a0e62876c38d08f543ae0418464a1d30a4c16350e7828e04a2872c3550e65438e3b08742a1c3193430448439f4613fc0b188429fbf0a4c3464443878a07dc7ef8442a1bf216439d8706a1bb185434b8706a1b7028405a50d9a19a150286bc3311e5143562e78ff6a1a71b3c321872aa1330d4484c50d1868e08441868ecd0e45433e17c86f29eeb3dd424a50cd8ff21fdc39d8eb70e0e17cc38f50c19ece43040ec50cb8a0211ea864c4b70db5431e3c99054a18b))) (q (q (ReplayFast.packedGroup 6 0x167c2d0923f19fe478436c812b10ca0ea4047524789561a32922c053075e33ca786c08b01123c32921c1fd03b9490607e8145025548fe2cf85a10de148f60298cf30a7a14cc67b841319f948ee0a28149196e0a946725239834e0702834c6a920d148de14c82190639489e2d590b90b45487e2c682051dc148467d184ff00420a4c3428843071a120c7c2c1511e292a463498a909c871b249084e0581e203cc1ba4ca1994238141128e42951b03ac079840c9393038c85549c38cc6197430444938926274c7c289c3139647fc4ec85151386272c7c289c9244e13b24e4c4f31386272c35f921f13ae430427f89c90c322a3489b5227938a3dfc7c9510da21a216a8ffc3531f014086337836d0df138be77a808f0bca1be24e1c9c323fd2a3e3608f529387489c4ec8f850926274c28989c3109a211c3f88eb71f6627448608e2f22a212b44ea85ad096e1ad436d49c3a042270c90f8a8f13ad408681089d50d9a0a4c91389d90a263e1462d9154a0430a4c91389d90a26487c4eb90c10d6a48e439d8331220a272491d85ad246e216c3f886db096e48ac35889d1245a408291bd22713b2144c1499236a47748e439d910513921ad4860922b0d6240044e889cf245a3eca91cc859246f3ecc91589d0a46b080c0e4513b8da644ea919c6b11fbd448e2679122a46318ec2e88666a45f0ccc910522d8c2a16c476f522b8ad61b4c8aa52298902100c23f52278da2124c4e992258c7a4842911c62122870cd48a152218c42484a90bd0c70e3d19c67e8866f8ce217f43374f858a32149c4ec850d243e275c7c288471d6e485a90fc49313a648763108f3e9f0b124c4e989cd218241cc4e4880f089a124c4e9862321820a0c4d4861b1d9e415438389c3064e13cc1498f85016a103a90bd14d1389429e3838f61a14e1b6a783c03103b1124e2498f61138a1b1c4e5484186a63f22249c49313b2149c24989d910823c1c4ea4841a42e27347b089cb0926276486084bb0c9213ac2798511243a274431785b70db620fc4208fbf0e7a164c29f839b0862109290ec6cf06a646ea90bc49313b2146c90b521b829204b290cc7fd108d485e24989d9242b0d4c906c6490e61482642787f30ca53d862498ee913b1124e24991fe895b0ebc36984ac9e5b1d1c79644fd8b761b6a249cf610a2618c438f885d10b2217c3f9873b0e7a124c4eb84fd13aa1a7c19987170e2a3bdc279860b0c52273c4e484370a7e194c25b85ad0b5e1bc436589d089fb18c4289871f10b21cec24989d7066613f490950fb8a163ad227ed0fb13b218c427e89cd2182180430586290c4a27244d489cf086e16ec8568653241a4822909c5011d693c662b58f18a4230d4c396520f9f8221847a94ed38d5a3b4a906c33b21ad42164eb84fd8d5213f23d0cf530bf20c22388c6dd0fe2209a27ec4fd13a6188484245098c7a212227ec50909fa1c5a284c509139218443d089d521820c9c84286250e2226a44e785bb0666271c108833713860a2c0dd85770ffe3bac187920b82b613ba904c9c3104e06ec3f18576a40f45147a95205840a07223d0c50709b63cec38b860b0c4a0c9c4d489cf23fa270c0dd87a108f5480e84d86f48f43273c86083870af211fc403810b0f420ab414489c4a4030f541cc50c1a18247fe77789cca3f7173c37b50c1a3f6275c86089d90d223c144ea51fb9e7e18948ff50c1a182275c8fd91ff939e1a6c4e1868f0a0247f619b8716a3f7430479e89d6a3f318c430891f7886e194a8f6c211061143068f6868f0d221a5c34c84f50c3227544e789c32182216439d84930e1a274c19390190bb247dc14982f90df211cc16350c18d2e273c34889d50ce61a3c2898fb31f3227444e985cf0c3e430482051ed8d1e27248f6885923f2275c348869713aa273c86a89d11f66143c4e584cf204147e64e4868f20d147b68f689c8a3e318a489e51ed8e761a3c8f6906913ad47b63488697092627544e789d322f30e5c80c50ad8c621ad42dd91ed1ea5410e1a68ed89dbf217442d90130fe215dc36e81b3215921ce34482c48e0b410c42e45e1872e189c2c682c10905124e249852b0c1e1784439870720e613cc4ea89c913861c142dd8ede9fef20044124edf8d6a13ac28689c5229a0b9c8bc885a8e0b273c3568397204242fc24184d10e09178630786310d623b7c35a86910e0e41cc27989c909d6143438f885d10b61fcc3f885e10b5a16ec7fb89cea3b716ec2bb886f0db93b7e24989d4952316ec2ba48738d221a64548486f900220e22f0c6530a6e1b6a249cedf20e619cc27a86990cf21a3c21b84930c1e18c44e18a8d1ea621743f986530b5a195c0fa885f0e7a216c7fd82f90dee1b344d489cb23fa09c428784b90a862a340a086d710de21cc0378fa10fae1ecc4e284c705e645622efc6270812104477080ed0bc2177c0474edf9dbe124c4e486a3204247dc82d4edf9dbe2a3c4e150598b5e15d2821c7f30ca93b7e35184931dbe416c4e49021a116273a76fc32713922a34249852b0c623b7c42e8f531ec31b044e24edf8fe61a8c14982f9058e045c162860f0c62193c89286f913a216b41028f5f0ca619541cd843104d20de40d080e901c6021c21485eb072e476a551c69906564152249ca8d09252a7e7ab871e951b0d344e24493896e18c490091fb0e4a217c39e92031392) (ReplayFast.packedGroup 6 0x1c923bac77520854c7e149833122051dd63ba88611de54c4e28a9312a63b0cb4504531b9eba1a8c1c1868d053200da98cc147201d4c5e3069058a62b14942755313a29a410c3b9885e9f9b09f47e65311805e00cc0b284eea61f03a4986c09f01694c2e3489216a613084c41851978262465a983c4a702554c1630f8586a6070fbc980c09326013b4e3138ed2a603033405852ff80820ef47d052fd879a023a97dc6470c114be60298f2ca5ef0ff405b527d81da49f297ac09525c14bce1ed8155254d4bc62cc81db0c8217ba977c5810bd94bb62c781dca5d7167c0ee52e9879e0ec2973c403016d4b9607480b6a5c703a405a52e181b20fb405852df812a02c2294c6d10a521cca96ec3b7073d4b6e105808ea5b301241e9808ea5af176430f86689e2f055c78b52d58ef2066a969c3eb07114b461028f0aa5973fc43bf92caa59f03f409552cd87ae155c27352cb87e20e2400880b0a593014c8d152c7803a009404752c583560a7215fc01b0046023a157c2bf055e1a328ead1d502214b0e1f880b0a58304643518f2aa57f1b3436583b0a57b014c1be90b4a577082c2f652b98c8a169295bc13923194ad615d8f0ea567028430452b1893e4aaa004c03d03361de43bd87610e8e002408647ef89921fbc17952af8b020e6291cc1f92471471e01e91c6a55b00f409e83c3238d141e2838faaa557052c8ae52a98da6139a953c04301d2023a399c6490e65095634890548497092c12a8608a54b03e4152810ea5470224045859f0bdd4a862a481a0859b15fc166529f8296127c095529d80a24a6e3a287b505d9402609e810d2012131294cc4cf252f1a8c24047d18fa23e84002839e9de303cc778529580820efc7d05293891a2e6a948c5771002202a059c0d501650bbe09f82eea51f028c7ae5191a32228d2946cbad0a7a2eaa945d27f17a6301c1538b6ea513033c5ac527b854604ec08750238ad215ac564cac5159216dc5634bdfa4f6408c5ef5287828204e45bb40e181c2027406452859f421b643d982f2a5070254057517f8ad215bc8bf528181be03445ac4ad38a160e62567cad3159d49fe93f8b7105422daa93fc2a3054a2f5293ec3ff016d49ee0f881eb179d49e6020803f17ad49ce9398742a4ef035406e8b38a4eb2c2451d51938e8e1d0c3a98761232549ce3b08110a4e328742d88a1aa4df008c03980b6a4db0af448d526b8d061c52934cc450a7a313a933c051009a2d3a5f1cbe31802079c5f94be383ea07ac5f15251879a4942932cc4d178a2f242988bc2989b313461f85331885313629e85351899498e5bb853d16e9498633290a0a4af48fc62e50ad8c1a42b291fc5690ad648fc92b925f8b6e16ec5204ad38b5e2b4a586cac70b622b321d4c1450751246e2b4856f12352c262b4856b146e16c451a4b0796122c1c2dd8b0c961316c42db8b08977f15cc5df525d80a6013c5c7525b8d0e12cc20984b0a4b3317462886d91829495e2b4856b149616c45215255a4aa14f429d8c4aa4ab310429c8c3ea4a715a42b78205038949462b5856d09360ec2927c87910fa023a926c87110ea023a925cc51189214f45e6524987f2491e1e88398a48b0b545c14749808a1d2291fc5690ad648f65228a530b5e293291dc5690ad601e403b85eaa3cb3c3c23f5191946e16bc51c47858f0a09ca7f3c6870d060f647f350b18d0e1a0c8584f0d8e9a1ce248dc2030389244e09c81eb2391219634d857305511f8661c8c4d091a2e623a4c0ff013e3d7238dc6a70e3512ae31886b51ea50176027805d198111e63a484c480c317f4300826280bf1f443f6405d96c6014c0288cf319ba12ac2cf85a108f2017437886f30946479202ecb6300a233740298cf30956168423c91e100ba464467c405d922615c402e805119ba47346728b6300a633cc25585a108f247842cf8cff0b1e018402f86d90b921f843f68865247a04aa489c05d00a233748e68ce516c6014c67984ab0b4211e48f0859f19fe0b3466d891319f21b6448d923b054a046465b491380a233745b1805319e612ac2d0847923c2464223cc05319e6014466e84ab0b3e33fc2d0805d16c61a1435186ad239a0b346728cdb08f233e4238847519e2244c65b44ab80a233740298cf316c612ac0ee8031035e48fc9238f0d025548fe0298cf300a2337425581dd0062464467c8f0119b6017435186ad239a339423c8cff079e17b223cc6ad0d46492436c8cf1123611e41528cb68957014466e8f0119b6014c679808d011212ac67c84a3076200cc09544ab80a233740fe8ce503fe33fc044805d096e1b6437c891b054a32dc1d4c0fd023101760298cf316c6017435884ab23c204a40288cdd16c6014c67986b100ba491c0d78089248a077202ec05119ba014c679805d075205240a58f0d19ca33e42cf86d919fd017614f800900ba0ea408b923d196e1fa43b0810e87530ea4358805119ba014c6798b63247d48f602e8061028e052c66b8cf9247a1322432c05319e6017403084850946131c67c43a98752014c67983cd079245da1d4c08b0d62014c6798b6301fa0ea467282b110c90ea60298cf3079a023404580870d620ea2924c6d90ae6262a489c2a50ae6244a91fc12b006647842d083b08753014466e805319e62d8c1d481dd006206bc432d24702550ea667c805119ba014c679805716c6)) (q (ReplayFast.packedGroup 6 0x1b3c9da54498b764e32a23c79d05515116311944494e329c47678ab4a88b012402193c8a887183c3835441840e3c8aa1fc083050950f61d58384a877054c0d054398092010c2085169a2d22132a1bc34b27b550761a0828f09d613bc286815b283a1c8aa1ac211241d50ce0e887bb1ff60b62a18c03102c950be2db86bb101a1fc414882d10db912b629184ad1da950b630f901aa857213c4268fbf0fe250a27cec44d1f3950a69dd82d10521509e40a8ff518c1509680d825d03fe4272a11c32f218d500630f9400a84318c486f541f8a4e41d28a1c3351e5218048a1541d9d9a0c42256c6d3075e12b48d284b4a83717e4188541983fe077aa0bc1d1052150561738e5ca8271ad47cc54118ad6179c62e52e5813e4b92a07c34f1ea550361a391eca1031454840540b85161ad48c1c3450c72084c8c15409a67a0592a03c26d0ca9501613687048fa71f4c22047198c421c62a01ceeb0ffd50062e68668a7ff18e49854ee18c3e3b829fec8590e763b3a3d1c5b10f454fee2d8914ea7f318d47b6497b865a084430d897aa7ef186c9b653f586864db29f9c1fb05094fc673d8e810db2396a9f7d39509dd4fb6368868ca7d708449bf53e985661a329f3c50d226d4f9602380450595461e32591868e67149c39953e382b63b529f0c3af0da6191491353df83a23db29eec63f089a19aa9edc6391ea54f66318860f218d4f5e3dd885b0f414f5667381771b9d3e3e3208f8ea64f4c9c40753b9a67a4ee2424ccf902de3642292c52510914f4e73f8ce727a306246be4317862e18229e7c5cd0cd54f36311844d081d4f2e6758d8102de37529e4c44d08194f1e02480470b1940b622d8623205945062b29140a78b1d8c3ef53c38d424e5a9e0c3c50e8d4efe326842a8d8f1b1c8ac4a81950216bc54253bd8d96168a9d7c6850d121bda7f9c05900b616aa7efc62f275d1abe3578fde9e1b074440b45f79fe611022cac1a703b50a4631785b70d6e16520eac2db05be0a440288f0d03a90fd621d80d50cae17dc1fa53bb8b6e1adc36e53b9a33205927fbca911fee194a888cf370fe6090432a81cb22214ede32186cf0b49473e3a391cea76b072c2d253b3805e00cc0b253b18896103a41bc1d1106d4ebe2db8654a3b718348ed53ada56602da9d5c0eb01754ea63198654a74f173c9d2c6cb0b494e8e03787d508814e86076930c963f16bc58f47fd8ffa208a9cfc64d04bd4e762db8b109e4f3c9c7a184b4a737487c2f78ee0906f1adc31785b70b2a20dc36e53998c2608c29cbc58d243e07029cac09f01714e4e40c8822a723084c14787a983a20b641208f370f514e3e705822d194d21ce3408872a71b404c3f98577044619529c5c5ad0ca94e2610b8f28a70f486c0968145058d4e160d99380a707188c7da53818c2a1a5c2bb537f8f6e41529bec63f0a3210aa9bdc20b0be11c16318860d095616ec38253798b62318281dd03b20814dde82a879322994dd67678793228d1c463888654a6e7185c34d85bb26d221bc8a752918c1a16bc948936aa6e30cbc107826d1d9e3ae49b7c78d10a5431e8638f529fff11847ff536d95463edc8a4536b8b5e31828f6c28b065247b29b4c2e70d761b72247c563091d002609c80088fdf050c3f751e98bc647a22efc6a10bbd3c6e0ff8f1aa33b15ac8ce4003809e000a422c5651089437e30790dea6c3183c9b0476d810e1db295ec3b525791f4602987d0a3af04ec8eb517b828245ea7ddc05b1f75483e360920ea69f0f1c9a7530b8d6a4c2a965c0d525951dd628a8774a39304cc8e4511d81fa44722f0c6af0bc147ae36291eaa17f1ab485f4fcf81163f3a9b1c28f26c52a3e3188a8ea6a708249a9534b878e4d2a9a0c13b26813f9602b8fe4a54b04ec95252f183fe4bc29b3c139021940de0a69036a383082c8e051d183d647420dec1ef0379469e10591a68b5314342d4509f8a2645322b3c6b7213d06962b381a4a6b7052c9ad517d840a45f28e5c3d923954cd61e89334a59b055496652af87aa4aba975c1ff25d52a463068a90a30b03348c253658402070a847c6bd211d29de3078a76a1ab1a8486a4f418a323d02845c6ad21151e8e35e87a2903f1af440f48158e022052404c0451011271e24989c680bb013402e51bb8d9e46ea87dc62921f53c7e0238f1ea41f0d049078f46a6c708441a08308a1bf437c5475337852e4cda9b0d0c7151d3e5e3648f969f370d4c7cd45f38be617d48c14fd7840e3f5a9afc6470b4d4d7610485f0a6b71294095535981da02ea977c6ad0b1545f61ea92ee8edb1a0495f847b0942099202fc05f0989000e8be87d100061db40935357809e04dc3a35133838244cc0e153558d42161a9a9c66105094d463268428a69f07dc9a6c1430e8d4d2e0a186d909914d2602087c70e8e002e0058388a68f03ac986534581ca42aa9a1c605085d4d0615281108ea31d440cd533f81da0ffc8c54ef184123bc299ec0a70c114cee07982090cca0a1299cc0f108c94bde07692f6a66f0a5401b533587f6160c1cc5333806a070a3abc1a70ead4cc631f932f8c461822996c4f12657058401b4fe5828e3f923d2c28f05c21e9418453298da234d2993c623131e092e125932581ca0292991cf590cad46ce23e847b0d623c52132c08723650976132860504b94c8631982428e37189438d504390c2) (q (ReplayFast.packedGroup 6 0x11c02282c89aa71ac489d4cd199a2061c6a954ed99ca35dc0b78dc8903b0cb440e94eb9f6e416a7a5c6b91e950286311866d081a028482954e9832e066494d54e7835208723d1c5b1103d159e427884d1f7e1fc43d182d10acd539675b8f78a81f18e4a0754e38c7e1092a70c23301ae08baa6fc3ab0849537609f819b1f3e0bb2a6dc0bd217d53660ae8a00a9af443c24951458d6a504c8a284fca9ab144c8a354d38d7e28baa68c7930e49533e1a1830ca18f0cb486354cd8422532e1a3830c8cf71c9439185f90cf553262f6866e87ef10ec1fb80d70cad3c761a38f1ca98f18c439254c5841e4c861369320a9870844a60c32d26fd1dc60928770a97f16bc7a654bd8d82431aa5dc6610c1152e63118f8ea96f1a04a5ac64b0e5952ce35b860f0b6e429a90cc60f0522486438354b189b61a8c37a45858d4218f43648584a95f504c21b8ee6a95b05d467d54ab8c92109283fc0a320fd52a631885150d7e1c7aa53c425294b0f341d854a3896e422aa50c34d226d3f1605181649dbb106430445858c3e176496b8edd0b0a199c7e286f2a93f45948cb549d824a364aa4dc4db22414b6e1ec92daa93333f40b78d94a92f143ca4ac6bf1f31161e3568586a9270f648505491899e12c2a47c1fb035a091c0ec548d825a04a436691e0a9170f4c024805501ca3f5aa44c14d1e29521e14d8324a90b1d940875483a0ee15a47c68f252115520601580830231325e2d881d1192d51ee19d9158a8ef213482a5447a2320cbc0dd9447109951c610b90e0a8234e0480690dc81f703ec8a053fb81ee471a9bec61727f548462b49410a17f114c9be4029805248427c6cf8d217d4f3e30f93ce8d5f15a435753f98d7a4fe29e4c6232791453e30b914ea38301548e051a787b6469aa36c621227948b634b922c9dbf1a4c76f531b80b64c6a94ec03f2539201630b914f03762012a25c6230cd121be30b85b1229e21bc2b354378272471aa19c5b1162950b614794330a3d507630d944aa8370ca454553e7824a36128fec6cf1a6d47de100837887eb036c1fa4ac78b6e16c456346ab8d5647f281ac33f06213e2631293c68b1317342c44f4d8c5e194a541c625227929fe2dd8a4894f3052c533d1e10251147e14790348a13147c284473784260c2221cd00d0e0d0aae1c18398841b1d8c8cb415f8c7e10a20aec2ab28e21aec106815d286e275a0aec341055651c410688591d9651b40ad8fa306820aaca38820d10b23b2ca36815b051e1aec42d8ffb2902217c39e87e514ce26fc10888b713ae288c76a8a310a1e12eca0e84f30a7e15040af815d1f6210cc21c9081032e07340e7874308ce1cda534c4371e99298e21b86110cad08365338f89055651c49f3828f10b6083435d869310b23b2c3f887e51ff60aac533947106820c440ad8ed509e228c428684bb1f62049436d81cb092e16b42d8839b14d108361068a79055651c4531820d28e2216476582ab0d76299c42d87f10fca0d04147831102b63b542788a310a1a12ec09286db0cee125253cd47105561aec42e87f314aa18c453c84ff283a17d4108865314fe10c48414a79a8e20aac52a863114ce21743f991f70bea084453c420d841a16b41559471285a291a106c8591d960aaca388341051e29542db941b28ee0c441068211150629faa3bd47b283751c415591f727cf08444df51f7851e0d0442c8ecb0622056ca3882ab14aa299c42f873d0d7650742798a23086e3b542788a310a1a519a53cd1f714f14bee3188652950715a431392fb1505298e106821114fe15a430f90e08557299c1a086bb051e1a44a3b82ab1362186427a941a85571a4435d82ab09fe4f9a155ca63065651dc4d5869105560d0435d84f320ee1ac4a0e850d041a084c7e389a910b61fc486489b7215a26ec320932f0ad61a2c91689b8a79f18ec9e753e786824f9aa0dd1370e0e143442384f11d6e3baca0d53e7a83a13ac2fa93e6a1931ab480083970b5a432423d541b9ea6056ca0d50ad8956216c3f890ad0a6e13f2a40c051009e0b82a35c6b108f611fc1c8946aa8ff0eec7964a6794ce3bbca3b89b4a8ab3dbc28a9455144d51f61cc848294cf51c4533547b82b63e8aa3cc51909e151de1968a62a8eb1aac38b54738d260a3c17381bb23da0ca4a2387baa6d31a549b44ec189763b02548ca9109fa0e1c25b847a89fb1a4c27e547185563eae2808faaa8931a4ca24546fa8023c02a36c28f062220541088a5ea8d7045c0475469870e120a534d35f149d0aae534832714c60aac4df5467897614fa534ca69064e4f5e9b18fc110c23e262898fc694d30aac1938a6314cf3bbc51e4a638d761a4486342ab85561a547a08a6285570c9c35d8341051e4f5c3f8879d1e8214043548a6305ce0aac36f810b1f11298e19b850106821aec8348f3f21661884a0e821114d229945338a63086e42b2a32c15b09d93e7631f8f9ca8c7188480d54598422518a863c28f068217cc82a9459218d518e318920ea8c302140418302a8bf0de47978372a8bb116c337545b8c76169a984c6392611456e173915aa18f17cc8635459908e17e47758f46a8af04946c851358ad644d2a2ac4ad146d514e1478310a8a318fc993544f8a4e13c2a26c105025d1c3e3878308a8970cb47de870f9f6e1c3aa00c63b28013fde2dd8ff6a6c318c49b053b58c86) (ReplayFast.packedGroup 6 0x1a0c2ff871515562a12540cb1d05f255742b486830bfe564c38a8a850c0e1a2c2b58a8106c20c74acb832b2a522bf2acbd59318452aae5398c2295032a04555832f17f1564e2228c5d185e564c1ad8367088a3f74553927997ea49e46165595950a2c82555c26d15012a9e2b4856b15562ab42d78aa6ab27180c303836706b6097aac8c6030c0e1a2c84c835106ce097aac7c4450d061a1c37885690ad654ec62e4b7b97922dec59f91c9173156362d78c20aabf49846194f3b9e762f02a19cb1d0ad215ac52994331635454e8a983c7078a30fa8a9d153189d524e1dd83b9189d49262b4856d24914986622859117d93cee5db859117952c465888c5c985f15ac2b79242963330bc2b98bd896232fd42c88c3c950b15a42b58b188abf3174618857317c1111622285690ad62c4485083d9150a49841b4835b05f2181c3458f3b0672157c1924f3b950a17fc79d5261888a0be492985690ad62c4485083d9150a17fc341871524c2524c611554f962a553c56a54938ad2557a930c6070d160c7419183630abd2a2e2b48ad715162c0a588c4450bfe1a0ca4992612b1a0c0414195851621563630180552a9b016c2145493950a17fc81e4a85aa9a0cec2b4949316162a1422285ad05f20d445618afb12aa29f2aa6c603150a181c2b5856f0416077412f949315c615a458584450b5a0b8c34585ff0d060be41b38ac30e2a0c7453e82890d362c3c5398804a4c315a42b59260a927524c542526187b24982a49c4450dde15ac2b7820b03ba180c30385690bfe1a0c180949306c20d6c1b1867f04c21c5492580e707b247a485054938ad615bc10581dd0c06181c2b4825f2b1a09f4a4952798472300a588c71523d12a1622282f924a62a1422282f924a615ac2b7820b03ba15a45888bf517c2074493c8aa6962315a4573844505f2494c5588be1037629ba542c5690ad62c44568954d15093fb610586870ad215ac34190a11fda5602ac6c44505f2494c37786070d1615a42ff868324960da438a831d1846557eaaf8be0a4f32a4c0dd8a60888b15ac2b485e7041655042f6808b2b0a0c0ca3683db0766193cabf856f03ba180c303868b0bfe19b4a7d836d06c2492c18e8445183b2704ac68a14888b49e45de8c1f183a2f545f3814101ba01440f28444ab1b0cb452e54038f1a08ca4aad14f280647b2492c9250f3e255215fc2bf0169562e1ed9586ab13082caa05587841246025ebcbdb165a0fb45eb55858c0617fc1b3866c9fbb180c2ff8fdcaabf29ccaaf8ad694e729ccac1c32f065a2ae2abfc5690ad6082cabf55818c0617fc3364c19966a30641f68c1caaff0f542f6557d96562ee41128bb4832308ec0c8557b97022d240b78b9eaaf307fc0ed4ba397422e8c1128b28aaef0f6c8c05575876e471aab9c087010a4602ab8cbf717a60894599556f83de07cc5e8556d8c0617fc334556b8d0e1a0c37a556987fa0e62ab3cc370a7630caab2c56b0ada128c1d84be9979e15cc5f455638c32558627a870ca04b0cbc81249a3896e12024cec99d0b62268a5dfc50507312c7e5df8bb496332c7c58c4a8baabe2a2c1948bd4aabf2c640dd8a8aaabb15a42b58acb0b5e2b4221cc4390ae9556e5f08c03044a2d0aaaccbe1182a0a945bf555783fe3d92aaac5690ad64e7604380850bd52c762b58b1c950315a42b58a80963b4e742dd85af16394e762b4856b273a2c5aaa9c651180555462b4856f26c9553e0dd8a86aa9b06ec5f0479f85161a6c10881bb1d721e7c154554b801a4d9aaa4c5b12421551e2b585690bce1a1c34183792a8b1bd41ed9044a51f040c947554387b617aaaa0c3d9230154fe27f953d9f46188c204841108be4c32a9dca5b149216c452855398c0218143344fd987ae3f62659ce131ca6089465955379bc63aa429e8ea2aa6b39347078225195954ce197924eaa6314ec29c8ea0aa5f133c378552d8c321a442db920920e154ae2f185e5011d52ce34894b29f5318fc02d80551f51215e35b8856aa5316bc5064ff38c861b3c7f943cd879a0f5c21255258ba24ef2968c04725a12bce5798eef2a49549e02b805b0969549652b851314713c9e3448f2695ef31845064af3aa4a3bbc57b85111dd22bcaa92c3530a1a48321f9c3f307d21fd2a91c4150c114bf602d92fca9c3038ca30836e952f0d341a78a968ee30a3c3b84f4782b6513a42ac14922b90ab642c8ecb10b61e7442e878b2026185c108828b06521a6c0dd914f1e8e08bc15494e1055a15e41e081f510a954867fc84c89edb3dfc6c147ab8f563db2814c6372051547e1968211068a547631c8b84aa37081c14255198a363e52884c33f2211444e06490ab2225545e0b48cecaa2b45c41bb55138c9210baa88c5270bd1543e1e583b09fab0d547ea550d8cf241523d2c1250f49542e35e8726aa13186ca6154e58d8a50b27b1c5630c2a3d8c82d4741908e1c32187c741061d533e10994cea30315ac2b485ec9f3f3e7c0cd4f53a9ca211a5c2cb851ea619e48c04f539ea619cc5c25507865a4d8aa82c341151d540e30790548f431b043d055018cf20c3a814c33d0a3e07448148240a9ff183c9b654fd8d621d5c0ec81fd058953ee10281c2a9f30a6410c8324a9ef148c83b54f59afa05bc67354f399c205bc6ba54f1866643ea9cbc38f272d3e6e31e8f9aa9df027c01b513b8d62))))) (q (q (q (ReplayFast.packedGroup 6 0x250e10586ef2a812506064802b025124f602881eb0e85249604e9052920b07fcaa048398b6216bc529479f82de2d223c4c9a70aeb059c0b48b46888b16b43794273888a30542ba827305a215ac2b787890f3d1e5632a8f592a051e26139833b088a241462e86030c0e15a42b5879504be09f448f85e68b670b5c5c445758ad22b9c2d98a6f0c2e24942ba82690bfe1a0c38a913d064e0ccc5428ab115b6453c108902e8b6715d4540878915620cc456d82730b660d0c54d47898b662a6c2ba8af114de083c540832704d215ac575856915ce1114343868303763ae43c487e327024df42d688388b6715d413e8575088a247c2d949258ad62bac2b48ae7088a1a1c34185ad0b6220e63798aee8aeb09cc19d856b0ade15d40f09279153515d6222827306761a1c30186070bfe1a0c12f87950de619a42d942738ad209cc57384450d0e1a0c49285750de616b441c893d066e0ccc5378ab112aa2b6a49ec273124a15d4578893d0d0e1a0c22286f3128617fc6ae859723d124f62b48273124a15d441c83270d0e1a0c22286f30dea0f6c36b856b127a250457685eb03c62a1c5448a9329622b8a549cc03182a2f3462480db027e10f41784a898ad62bac317856915ce18542d684312412416a543c273124a15d441c835f185920e63438683088a1bcc37a83db128615a4573868b0bfe15ac38a837915e2055454388390bd52a1e30185ff0cda03c48f44575924a15a41398ae7088a180c34585ff0d0615d438a8af10b6619a43369541107308141628a6f204a2ac22bac56b04e62bac2b48ae715de16c49088c2d06be09cc57789250c0617fc327956d0cda1e54aa081e3040a20e4193856915ce1a4c2b58aeb0b6224f44a08445180630545f08bf5179a314406d813f150a2bc430a905b109e404c2ba83bf253a06ec13b4a858ad22a145734839864e15ac1398aeb0d6e15a457386930b6212dc5f086db10721cec82d8af1150b0cdc53781bb156124961398925150324fc4a184450d0e1a2c2b4856f0d062a0437986f5123e08242f18283011e070c0a882c525162ac2540c6830bfe1c545788569088a1a2c2b78c230b660a0453781c3065e0b1455845b38ad62bac2b48ae72a922bba139c2730b6624961ae8c2c923f1a1c2b4856b0d06551437947b18ad615bc0fd81dc8cff2a145dd45b38c0e180c3d889250f62247c3d88a8706a22a0430386030f6219fc2d98273088a1a2c2b4868306720b244918a151492270434b8ed128392a1e48284450d0e180c2b485ff0ade1a0ca7d86f30cd24842540c5b314b9269e5c1817b169524961308795120a317248fc905123d248e022856f0ada028c07f8036923f180c303825f0f2a30a2482c4450d0e17fc34185ad20361bcca1948e384221c3a3d8c8e313b116ce13983370b66111460a45b3985a09cc19989ef05ce0d642d985ad138228542b4895514911e562b5856f03fe07722d9c4450d0e15a42ff86830de6406c5808b17151250cc4aa427391c624145438c17134e09cc34586070646111460385b305ce1a1c2b5856f0d0642640f08aaf0dea2f9c8d28a808b6711142d9868b21322a4a2d9c68b180e15ac34182c5058e3c044924273888a1a2c3418aab171609cc88e82c684e72a9c5558b8b15262b545fc827301b62ef40a391710252040c76a4273888a301c5538a9315562e2c56a8bf903e62b5c2b48acb0c2a1a5c55c85b30f2a4fac13945b3888a301c5498ad517f207cc88e8b710276248c48f85690f621d8c2d9874705e630841d986d72302043c04480f502512b562b48acb088a0d9413e95472b1a2b522d9c91f159616cc3a34aab954e1114603868b0ad215ac2b78683009e0b5409a8be703ba078412d8eff1e02078c0ff8b5517f20b1461080d1123e2b2caae85b321252a9e222856b0ade0a7c5538be703ba078412d8f0101122d5494590a9171605ec78a8ba6954f1114603829f0ad215bc16a8b8b154e04a40448145038a49fa553c29f088a301c2b4856b0ade15b407e810324fe494c0e28c21011a164460d8ed5076129ce5398b0328362b5a543c8e30d162a1c50a909913b12a2e5c38b9b0b222e3a543ca870d0617fc38a8a5c950f0cb44e04a85a48a2eda492d11d12492a0616a8b8a934f17fc935499d8e9201cc986492597160b545f348e391c60744482c56b14a1238e2b5856f046a1e7e0f08bf4888b111462e8c2f088a180c2b485ff0ad62a043cf88e30cd250cc58d8aed05f2074448d954f179d238e3cf8a812b260b8c303868b0ad609a41b0831d120a238c58d8aed15fe1b1431b833d2721238e103958f02ae0c0c34595930c0e0d8418e82690d0617fc38a844505c6180c2b48667050601c41eb8fd11322269c47195831249241610395932b1e055c22286030d1615a42ff856b0d060be49f294330cce0a0c1eb8fd1133a26423cfca812b26563c0ab84450c061a2c2ff8683150a081c3cf82f927ca50cc333901b05060f5c482808e8f3f1a2cac9860706c20c7410382690d0617fc38a958f02ae0b8c2b4917f15160c0c5538b1515fe2b54195879f150d2a9e34185ff2b261c54ac784450c06199c80d828300e20f5c4828ef4950b2a0434185ff2b261c5461784450c0615a42b786692866565455682ff05f256440e28ad515fe0cacaa78bd49503564c617864f163a0be45408aa72b22) (ReplayFast.packedGroup 6 0x11fc2b4856d07324d5c06186870b6a2cc44e793b100aa02f437b928b1e460bec1d445b597c6030c9ab92c724aa05042b4856d18622c241e8839907be1a0c23f80490ad615bc01d911d24b6358494e8beb0e8620f47f880b12602024404a85b51eba045407f81c7174516d62b4856f00ee01540e19288838b49549ab85690ad61ec40e2805700b62bfc45288a111262a2c5f2848d0b6a300459b41c58f6249543418c3116120f4423f85690ada0e649ab80c300921a1c0e28c012762510437b4c018f62030c92a81410ad215b46188b0907a20e641ef868308fe4d5c2b5803b01aa447492d8d61253a2fac3a18ff101624c04aa880952512248c5d78bb10a724d3a5ffcc01259e2ffa22ec5690ad603cc22f845d18022ffc29c9190838b15a42b781e317be51ac0e24ba1807615a441e8747044a1d4c78f92df17414ec65a08b3d259f14e491f845b24e9228e2b485ff0ad611349d89190913f15a42b683d1073215ac026889f11462d842d7844d1155274601d85690e8e20f43a9822526023c7c5a649cf8c0e180c13482610ad215ac5a08b3d16462cbc29c823b139e27444e685af08b6274a92ac68308fe030c9678b5b02de4952967c68308fe030c4918bad02ce495688e8b9296134d5c06181950bfe103c9f58b0918962cec1f7856115952c2606193eb186215a42b685ff26ae103c1cc83b324aa050458484c51ff21dec06180dd03352c2606193eb186215a42b685ff26ae103c1cc83c907aa0ecc046808b1eca1214584924117c92c262ff840f0d0e1a0c58481f703e249c496786f718220fbc56a8a20a59f15ac2b7926d03ba2f7a938cb2d24da2cca584c485259e49542b4856f161200ec938926d038a2ccc14f86d90fdd4b3e967925c9613050406e92551f421fb42649255032a158458453eb986215a42b685ff26ae103c1cc83c907aa0ecc7b280c324aa30fc59c8c451866050401d80d500a64fec9f58478a7f707dc0f88c0d24da2f6a9f5c485091a49045c853578d0611fc61887e10c0613bc491954d0e914d3e2b58bad17422e0401f81f1009e11e4242848d1ac22ea27f0c3c308823f84262534d8e9213ba945cb23164e248c94552c781b60354598529da92630d41e38c3aa52705040998b92a517059c5945289a4e249745b08b5b16ba2d345918b4716ae0f1c0a0853903e20354246847897d7014c0288beaa4ff050493cc13f181d49c601f803b1659408e06e9288981300f401f8b6a97cb313c9498c3a8b672f942d98c08959f27d40ae8a06959b15ac8118acf107216ec5664c07880645b2061c0c3180e2f32935c20b1e450b061609252977f15a42b683d5177d4096aa98c5c980f30c4603902523a3155c58d502588d611cc7b286030bfe15ac20790250a9a132c6b08424a04b03a458b4c07986240942b685690d06474492483d5073203c4343856b180e1bd422685e6980f15a42b683d50732082cabf82f9180d47462b4856d07aa0e6402486870ad61a0c5c586f521423ea47f65025a3a24092567c56b159e408a56bcad7147549161e48bbea3a32d8c20d8c3107a215a42b690770731409630185ff20493fde33392569e9f18347fb4c17983648fa5b4c889116a0574440478f8c2e0cb43c74b03a51621f2106c54f15cd030e61880c316062f0460b85690ada0f241cc856b1ac2016c05e86030d0610ac92884a71706083491487491e9e2e7a106c3df0bfe2cac207930108ee1d4c1068b68982f2f041e486832492104c5e481891706559488e847e960730c42b485ff0ada2c0c1e8924901e21f8460b8398960702f461880490c0615a42b591d107aa2c0c02d8d610856147487e85ed1fda34628e8c0bd0c06474421451e98eaa02ba8e8c6030bfe10ac92890258cce1e6c92b40c3986240940618c490ad215b41e883990fc203c492485ff182f4ec460b513d82624fea60bcc17034144b62f390a10de943ce3018428a05f15a42b590f28e9f0ee49a640c38ad215ac2b68bc307a249243f0839916560f7c01d8093019a02c43a9874f0eb6030c11a902f2aae2edc11d8bb921e71994822502f8ec61f0c0268bcb077640bc5e2847316d2465c5c190f3177604ec0fb8746a1e730bc5e583bb07363cec1d28485243540be1dd804d0d0612dc9a7847f177649b45da81f126ae44745c15025873602f4301843108513d962b4856d0d060e641e9847e9e9f02f4301856b1ac210ac25387889dff180c3964c2d98ba554c6244c21a4920124301868b0ad6016c6b080a9085611dc25381089837180c2ff8666982f01242b4856d0116022403a808302aa0e64a358c078d060e4423f814d258e04625e7c7e118912e2e30185690bfe15ac2f395870cd91f862b4856d07a255a221cc6970c2a10e2244c7e1171612242458b8e971730d42488b9296e3051c8ae4b558ad215b404f840321e64b9a544c05702062a2258ec54b163703c458bc15503412c562a4854d08fd2c1e07481a09607180c7a74b01829a068257fc68715fb015c02d84b295db01548964aeb82a20f5c2734ae7829a419a56bc5690ad62c1a56ac5690ad649c2565c53b14312ac617c8f1495570ffc9ac492380aa248a553c56b0ada543a549c0e303412a262b7856d008653ba543c1fb049e3d92542c09501ae02ba540c7790ec24d02537c1f52591269e12890aa802f47442c880170745)) (q (ReplayFast.packedGroup 6 0x42402881e5027e55945b983b7239d15d69a38c310fc200141e984730092180c345857500aa02747ae810902965594212849f025915d69a380eb0ade15a49b28c310fc200141e980c300921e7c7eb8575107a05a45c08c31000a0f4c3f086032aca10a241ec0c3027230c400283d316a62d245ac8b4d168e07bcab28b5700a60edc4cb45758186046c2ba479f8186015c41e85758aea1e7a41ec0c3168e05a45c04839876e3e823f6cbcf18611f9e1dd8fa080cb03ac61887e100ca030a2dac2510191019603280dd2046303404e8a8705da2fb416880c904a2309221cc1110ec24b520e2c16f1689001661881c5249200141ea856901860654925856d15a62efc2d684f3146a10e451e43a18ad215bc5f1936517bd0bee2b4856f03862f42002c00503c60bec2b4856f03860e82201c0e5134d0e866178bde800b30c40e28477000a2ddc061928705f6100c1d08c31038a492461f80dd22a6265c5d685b516aa2cea2dac005018630c40e2924922a64a1c5bb8c3f01ba0bec20183a1007a1d0c3b091c926ce2e4c22ec0f52145100e22e80c3186207149248005187e037417d82e322a615a42b683c9073211dc28283df08064a1c22087e70fbe22643a3445d9862071492480c3032a492a002cc31038a492406187ed0186001429e82fb18620714924915310720e840a085690ada117401e874300de1d843e287d70b6a0e640438987132e131c94686d7107a462c59c483d98664d9c8e48111002a2e4414f83a3239a557a2dacc31038a4924061853d189a050420185b516711176061800518620714924847724c5001617d8c31038a49248a9883908ba030c00283df107a25dc1d0814105c61f9c7f186d7182d25de0e28c312492454c17d88390ada15a400283df08ee20f41cc808b010e0e84061814116aa45b405b802b12ee00f44cb847917521214246812b170125de5b3895b82d22d1241ecc312492030c811916d24ed00160e28c312492454c17d845d107200123f3c03d007e00ec9388b24874330bc5f540058186050461892490ad21f9c41e898708821f7c7fc84c9187a1f0c9648005074216c44bb850512b5261e24280c3028230c49248c3300a612345c8814922ba2eac4cb847716e920f6618924901861fb6065902324ee027497347e7828213143f387cd0fda037406d902318662fec1d28a8724c11fb626287ed1fc21f4461948399862071492480c30ad215ac2b683c91ac20e6424283df0806141441e9277107120f60e28c310ad215b41e48399080611dc92480c3189a14f4931883d167120e60a084c51fc21f5c59c803b113201ba22ec0c3028230c40e292490ad215ac2b68c4524d2037422e83c91ac20e6424283df1fc11176061814118620714924926908ba2d0462280dd22a630ec029803b0e861d8417d847708f22df42428be526ce052407a812a88bb30ec02980c3186207149248c4501ba49a40a0915308ee2df401e883885f730c40e2924922a6030c2b4856d24fe261c22e82fb189e31145a0926901ba11dc2018b7d073200f41e48c3b00a620e623c874317ca1d8454492b717610bee61881c5130e1174061927f2492454c2b4856d08ee0bec6078c0d16662dbc29e80dd080600f41cc83c91816014c23c8743091a1d845c492b715122e9217dcc31038a492423b82fb130e117434386830dee030c93f91531072071461884772492030c4c58c3f16ee2cec06e8b55132a1d0c9468761256d262e0e28c3108ee492406186d9131614f49318b3908062d548b6928d2046265e07c91c69317071461884772492030c4ca8a3b01ba408c282916d16710bee34386830dee180c2b485ff0ad600f46048b772aa21b6433582fa907330c40e2898708ba1a1c34186f72492180c2b485ff0ad601344e786d91316265c3338838939f2cec6038b5a932b07140618c310e8601bc3b087d726962ddc59d92b716aa2eb24c3c5690ade078c4c381f703e2070c5e9498783c615ac2b78c1303d207745f9445d88ba030c06a8c31038a49248a9898708ee00245be498798620714924899508ba030c06a803b0d0e1a0c37b927f22a6261c97c8c0a932b117406186870d061bdc93f8c31038a49248a98995139e11dc5bb49cf8186035401d8c310ad215b436c8a3b248a11dc7f1805316e5265622e80c301aa00ec34386830dee49fc61881c52492454c4c389950db222cc7964995932a30d24c3c5690ada0f241cc850524e91176061927f1862071492491530ad63134934845d24c6261c60781f7132a30d46b084a723922e4a4cac1f70186035401d85690ade014c3a1876102224d0414f81c717b9261e0618c31038a4924934845d24c6313493f91530a7a30340fb85b589d216d241ec0c3186215ac6b084a723922e422dac0c3186207149248c4d01aa02ac94685b51866108461045b581f2014c8e3445d986211dc0e242fb932a20e44c341c5961230c41e881c50ad21a1c2b58683225a30c41e885690ada11341cc41c5a4aa15a42b68c3116120f441cc9357018615ac2b781c5010a03cc073845d03ba16d44e741c5818649540a085690ada30c458483d107320f7c341847f26ae1a1c2b5856f038a4b1c17d81dd185e078c37b93b117fe20f492d8d61253a49745d0892313a120f634182fb0ad615bc0ee8089215211fa17dc1c524aa1a0c6188b0907a2) (q (ReplayFast.packedGroup 6 0x7140618c31000a11cc23587511eca002427b806507be14bc3b181111686227c05981e303ea07c417d47638ea213dc618800508d611cc7b283df01861d8c44f8b3f24a22cda3b1c0c318620014239846b0ea217fc7b2840f0f8205bc618800507a61d8c61c956517311d8e9288b8f25622ea2088c0c3001214bc618800508e611ac3a881111eca13dc09c803d07be014c3a183bb1686227c059c0b30ea61d8c8cb8c5b173a4ac45d940b3818630c4002846b08e63d941ef85ff081e00245a1852f00ca15a42b7930101661e7ca7d955a8f3f2d8420d8c588ea330c4002846b18ae30c43f08009018615d629d8c48838b30c4002846b18ad0446618800509ee030c3b092b7001211ac2398f6507be15d48cb81110fc207145448b910a762e5a0e2c0091862001423580c3175614ec5d74111801230c4002846b01862cf45948b270a5e4ac459f4009818613dc09c803d00ca30c4002846b08e63d941ef80090fc24b1c0888751038a1de43bd8575166229bc59b41c5818630c400487e100ca4b1c0e2475182220024618800508d611cc7b2856b1ac2113422584cf15ad04460618c3100121f8403292c709ee04e43a8879f25aa030c618800508e611ac03292c709ee04e47b283df0ec215d40888b33053e0a949298b2c8f3f030c618800508e611ac00487e100ca4b1c27b81391eca0f7c5a0857525a91d460028009128631722bacff10ec2552c05840098bfe00240848c31000a11ac2398f65081e1e7c45187510aea014c1db883c914701942b5856f03c607745f1483d818613dc09c8997227a2ec45448b9a8ea31d4430185ff00ca0024335923e8aeb30c400283d3018630ec92895650ae91e7e3a886030bfe0194004866b247e31123a8cc49000a17fc26d860300ca00243359025147100260028c3100121bbcabf4009821230c400283d30ad215ac41e85e70bd6133c0f182051ac21d4406184f70272066c0048779076e1d843cf475189ee30345ed8a810ea120f603295808f3f13dc5ec934118151d4608480c3038b13dc09c819a8213019406180dd01b62fea032cc31000a11ac2398f6507a601242ff8065081e03cc817875116fa07145b9810903ee07ac5b78f1716d907160328c31000a11cc3a885ff08d63d9420780c3082e071441e410981861d44618800508e61e7c5b7813f00ca2c9406a803b07a617fc2358f65081e40bc5be810900a651fa3cfc0c300ca30c400284730ea22c9406a803b07a617fc2358f65081e40bc5be80f307be0124a458fd7168a015c025805b26022d945b987530266468a3a8c109186200141e985ff08d611cc7b28065081e40bc061868b0ad61a0c3a880d5019e2d045918417150e522c59b8b2f2aa20b245998591165a0a9455f845b09b62b323a8c79f018604e40848750907b0424618800507a617fc23584731eca0194207902f0ad63584ab2844d0896133c56b8b9a8f3f04242ff8c31000a11ac2398f6500ca103c451879e8f8300143e08b5724a22d7a3e0c417083630e23cfcc31000a0f4c2ff846b08e63d94032840f205e0f7c06180491682227c9808bb116c2015420d928f0aeb31640b98b9a82130194618800508d611cc7b283df018613dc0848b3d01aa1e7c61b8575107a2eba3cfcc31000a11ac03285ff08e63d9420783d3082e4944ab28b5d18a606245cb4575818630c4002846b00ca042459e80d507a617fc2398f65081e40bc62a84f7027200f41ef83bb0aea2d7498087531fe24b2449e81f717e230bc60845759862001423583d30bfe11cc7b28065081e40bc0848c55167a13dc061804900aa2a1c9478bf112262e5a084cc31000a0f4c2ff846b08e63d94032840f205e030c0ca80490a5e15d402a8417150e55445ef810908364a3c62c8c3907762dea084cc31000a0f4c2ff846b08e63d94032840f205e15d4543955117be105c5f584f7018604e4618800507a617fc23584731eca0194207902f18ba2d0c5d98c3d01aa04222bac0c309ee0194618800508d611cc7b283df0f8249443cf857516462d2444fc0d5107b4adc3f6d16525bd15d661885ff000a11ac2398f6500ca103c1e9902f0186227c27b813901e60f7c02480cf0aea015c0a580a9011e03d40f1810d238e1d943aa930116820eec59b47c1818614bc62d479f89ee30c400283d30bfe11ac2398f6500ca103c81780f30186012492892b10aea2c8c5b08b57168e0eec8e481f703d62d4c78b8b4e8aeb13dc618800507a617fc23584731eca0194207902f07be030c067857526021d4c3b19197173915d692e8b41166e2c9c1dd913d03d61ec459744f7986200142398b7e80cb30c4002846b08e6030c3f084f700ca2de429d8b7480cb13dc9a38c31000a11ac06180650fda14ec5ae8169175d04261dd899680cb030c09c84f7268e03ac61887e1000a11ac1e9847300921a2c02a809d150e3d7407a8109029655940478beb2ace078c1048065238e0edc1dd8c4480cb030c09c8c31000a0154024809d1eba03d408687670f6a522c2b7856926ca1f8406e806517b60a9460644f7a68e30c43f0800508d611cc7b283df018615d406e8c4116ea2eac95b87690f8213da2bad3471862001423980c30aea2d9c4ad856f0ad24d94618800508e615d45b587e116ea4d1c604846b1eca0f7c1e980c300921a2c02a809d150e522c7ae8b6d16de) (ReplayFast.packedGroup 6 0x1e7c35a9105109a1e742d885ad0d2602b48a888d7126606ec197828d85ce0a2415440ad80fe01f41819105109a1fc4349801d025602b44658ec111a102b62e185c1015a0b9c43f40ad8376441442687f109ea1a4c02280430072011ca238c871a261b7c6af8289051a02b409884bb10df013c844456780fa0114024808111c6256c279856710de1ac424084ad09cd21be471895b09e6159c44b822110c61a4c45c879f0d6a44144ca884d0d0211b43f889671e961b7449582e71219159e11088630f3e1ad444b895910de25e42b38f6e90df1e7c35889951276057488789508acf25e42b3910511be1a9c437891c8acf213c2b390131196453c48349799332235c48a896f837650424acc96f11c6256446f496f8d260114024885b10b21fc439d86db21ba12dc279847c92cf01f400e8a8892b3217442d90130fe21a4c0228049229e1b6c25b84810d621aa448e486590ca3b12431c94312ca1e7c51d822111c6268427a90dd108e3adc289914d126d088654089430f3e1bfc03d8043008e01240408863147626244b286ad0b1a261c3058a5308ca088446e48639502250c3cf807b008600e402380810d6a259c431897912b21414356898712fe269c4be84650d2213cc46986311eb644ac134826f04e2213442395350fe23adc21a86db0dba504c0a1851508f1259e3cf86b51502250c03d8043008e0124040896f0a0a1ab42c68987134e182c23284f314de259c46789630d2244ac3188f5b109a211c13487f11d6e54d436d8531282529be37f8043008e01245378995133e08863188437195a383c7498c470ca60f9c1109392932b1ad402280490d22441442687f1132929be46f88db220a18c44c5c437241125be540894300fe02044ae898b14de17b44b788e3131925be3cf86b500fa00743489105109a1fc436d8f4b096e25bc3698a89875e42ea4c5c95d00f601fc04085f113162612540c9430f3e01f403d8047009201fc04085ad25de25744bc898914de26142328437126205744a4910f12220c0c1738e6094df012402392ef12f226244a1895d14de518c4c64a6fa20a211c75b879f0a261e7c8a6893093a316dc4c04943810201f4022804909fe250a4e7c50d20ed269e0228049090526564d186da9317119421b8ea6930f011c02486ad12ef187c2c648e3808a012435488e292b701f402280490102250e23e8ed709cd249619b87be8f3f1e7c460483d80fa011402480810d0220f2489c4bb0d721b7a471c5010905228e30586150c1e4f1c4c2479f86aa1ee43cf852b00fa01140248081230e139ca5b84808f3f1e7c44b489f8c1e1c323cfc04500923be483a86810a8f1e7c2a38480907b1b443f0c4e709011f0602280471a1236fc1538dc68f63011402486b109051e7e02280490d02120a3ccc9490a0a25423b1c9310a0a24ea3a8c6150c362352353c93b123a0b9c4d0467f8c36238a2fbc56310321e1c75c45b391a2238428788d28a0b1a9c7c444f78bee4c0225ac0e527e50aae1e482aa892319441e29092891311d434641f19dde28240f88a150a26124424481f1142a1a8c031ca110d6a018c39144898d62277442c873b091112463548a1289133b3c4d742fb8a4e41da0f8c6811a6d019e27c855a80c70d344f8405f80c6017c033854f0aaa13aa033c06301962c5c02f868300c600141c38ae70901017e02f8067019600141c385ff0812462c277406780ce018c0658005070e1a0c24081c582aa154c0d0406780c6017c0e285ff000a0e1c0658067005602dc204814d0a0a0682033c14d0d1615a42b7868300ce04640f8936506d60b120e2c06300be0714033836d03e34a045a880d317f5071602f80cb005602d2033c0430ade15b4576405f9686017c0e2806701ae00245dc80cb1602030e00283870d061202033c067038a496c55380090ad602cc06187b106da2e0c5e28f3b1782123451540c380ce071400481f10f621a1c05986830dee496c553955124b215a42b58ae515d22b7c0618be483e31ec433f81f1173a0b545fa41f18f620d942d9406780ce2d0a0e2c05f01962c5c03141098c0617fca95866880c700245e6405f9686035c06680d9001200141c385ff0ad6017c03180670aae2a9c2a8854b17062d2c5dc8bc1178e2f240598a8709220fc479d84111609019e06c8c4880c7312434385570a962d2c20b84b480bf1a1c02f851d0961017e5a180d7019a002400283870d0604240e2806300ce017c0f88b8280cf00142b58bc516b62ff42a7855501662a1c2448c4b0f320fc45824063800a0e1c2ff84110aaa2f3202fc52b01ae0334004806300ce001417d8b4b17722f040598a8706fa123479d805f07450bee00283870d0607c62aa847a838b04245a180d90012180c5e181110a921092088c005070e1a0c23d41099686033406c8005070e1a0c5538b9116b21084621817f1756248c240409d829a4a82004c0d5019e027493b8b2300122c9c20d8173167d002606a809d001249dc0598b41019e2c8c5438b2f082e2cdc2c8811100aa4a3c0844111800a15a42b58047130215cc596410981aa02740678b2324ee2ca420d816d167d027604e8009124a408a04ec0cf16c6027499f841b09d5030e0028387163216445f4409d813a49f427740b387b240ba032c37d073d002606d8c02800b30c40618065000a4b1c3f08108800b)))) (q (q (ReplayFast.packedGroup 6 0x382a2fbc0471c0d140e910848f0c720cd410785fb0a0a08dc199850312221e641a291ed05161ef48c18f370d6a1af412089890f4e2602281c6ff091e18e419a820f0bf60ccc02180470092185c281862110f206ec2fb8c8f07ce3832310c48f041e18e448589451d720d1439087868bf751b42478335041e18e411b8a6f1276483c4a84335846e0cd491088de866b08dc46f83350c420c9c247863911920ccc466834504260a2c41091830f7a1ad435e8f3711ba40ec46b4335864e123c31c8335119a084c90788ca891f02b411b88e312010b961a28962846f02b411b82e5108e3adc24788eb1ef224a2247c4ff0bf50b9611b85fb09e60b943078631008e4374247885d0fe61e34769889c8f1b02b4023804911d6257497785ad280e233a247c049008a08dc17285fb09e64374a218691091e4a643398f990a1a41dc3c6949712ad123e02389651da6262211bc5fb09e63bbc172860f0c9e01ec021804701020f7c23287ff086e123c7078cad046e213c882870d045a237211bc07b01023bbc172864f07be119402187ff086e123c65680491d260f9c0238e0f188e18c4403860f0dfe02b43f987f50ca6195c2d6857325de262447982370955123e3ff82e50c62201ca4b80ad008a012494c848e900f10dc30780ad008e012442e88590fe61cec329865711a216b497788f304da23523ffceef112d1e36777896b0d7e0b9428a8f988bf7011402489711dde256a247c8ed1ef224aa172c2e511510fa619786190ac606ec1f48ec5091e4464427878b12be1fd2247c3e507e2500c2fd43e9865e18643ff88070fc620643c6884d04660fa488c42e5930e0b94056887085cb21a424782e515123b3c4238eb71ef224c2172c07d00f601fc0409533041e18e417286ff00fa01ec03f808120b63d8c427901312f60f9c762924e92f7416c4238eb71ef2213c3c582e5041e186411981bb120d257e1f38232891f02b44c38a6f091e257c463448f85ca261c53786190c72123c46a8949041e0cb44e7448f930e29bc247869712f6221246dc6bf0a1e485a172c2e511b6511446749958c765492247c0ad14de123c193897f0ea2231c65c896384265472247c045008e0b0c24788ca91b70b9446d448f85f22652172c0ad008e0b9424788fb12c63b4c4c2869712f629bc4a649cf868a2e12247c987015a29bc247895f91e623a447386971115123e4c39445091d1e3e1968b84891f25743c7894485cb186c0568a810d820b9447d8917069618e434c942285cb01fc056801f03b21c0c03e8045008600740108047009202044e79041203201c431188eb121625744af9299069618e419781bb03a204ac4ab83b1190a356c6f68d0f1bd6123c6f7835f05ca0e748e48dbc939f02b4023804915162a9c4e78ecf05120b9c197884d108e1e743f88eb705524da47bc81bb0b5a4bbc4794aa7808601249e4896495032a0449a89cf1d9e211c75b80ad288a259447586b5281d273e30d80ad00fa01ec03f808111ca24644858639139e54cc9854a8b8d221a6448c4a89930e2442540c9350e0601c431189288b13187c2c447bf808a011c19387bf1fd529be02280470d620cc47714589808e01242c44975815a007c4ba93e11325269e0249019208226024cac6b1008a011c46e815d12fe3b8c466497f866223324becf9912f31e4ca21492d8c620d3486f4925a86a241a486ceeb1d6e144c1a3867a91a71ac4867488b8d82431a431c0470092189c2c6479f8c621952314d119201a3b122d9c045008e2492056c88b015a238c2d940ad815a1a8c024804525321e7c02389310ec624ac9778ed3203216b44948935114618c4314885d0fe6159c329843712591e9e0e590408b8301244c69019133d16ce03e801d009202b4022929902561a8c445879f00f60084023807f010216cc4c692ef203216342d685cf133e17f4300860b1dfa0ec431888df0b8225441a8825f04d225fa2e0c6312a0a50d442e87f312fa19522d9c88b0b821e9c46a879f015a1a8c024804525321c740238ed3119e159c43185b311a6217c21b873d20391e9e056804911aa406446d45c191161e9c2e08859009202b402292990df6218a2e0c0ad0f3e0124765873b2a0e3b3c48690190b811e9e30d807d003a01240568045253204ac351888b0f3e008402380810c6225e43d3832d0b824bbc2e785ad076225f44bfc65510463adc2b3886292fb01140218047009209bc1388223044e322c6368c69191a0ed44a3c04f22791e9e3cf86310c3602b4351807d00f6011c024807f010250d42e092ef1da6173c2c685ad1dfa17f430087a70ca61954134825f06a225144848437202e0be44a3868929611e9e02480ad008a4a6441288230e763adc38687a710c525e63cf832f0d320d349b049678d96250e2e886f09117222c05686a31286256647188b8928701140248c9521b924364a6899f221e3b3c48b48d18d2e41ca445c0ad0d46159c43f80ad0092011494c88471d6e218e3cf88630a2a144c4b54863a29a1e7a3f0c4b70de118a6a4b85671259170e46d904111ad1706488910f1291140e31485032871159e27c89a6815b3bbc056422189f211f2056c9431116238c11088630ace16c42d680ad0b821e7c887893302ba28322e0c6b100fa0114024808122a21f82056c07d00f601fc04088b9249e218c44b82210ace) (ReplayFast.packedGroup 6 0x187c4ac86790d221cdc52987bd0b9e3efc49a8c611325076e147893e825729bc010407191c601c201cc699288500862e180ad004204ac78288fe804304ac01c802103b6238c13682a91e0a2682154cf050c1e192415493f5129d0aa672188dc825700e4010812b11c602b428189008257159c0ed8021015a01f400e837f06a614a4463812b11da0cbc767884d0f3a076c34a86d7015a01f4021807f0606239c14482e7024a0aa41128c7286ff00e400d80ad00f603242b3802104da0d4c36b81db015a01f400f807f03b20c0c46582e706920dfa2b3c01d00360594a2745478c1e08de19e936c807308dc01c8f0514a6238c4cf80ad11f600840ed807d00f6006c00f807f0192076449a830305120b9c35d837f06a625341959149285a1eec826897486ff338c11d8e20846f00e405688fb069224d2010c1db007202b41bf8021046e23ec1a98935129a0cac2d991fd132508de782837f0c1e00840ed80ad00fa01ec03f8081046e4934307833b0d324db431980ad003e01fc1a981d9124e0b9c35d88370e2228342d693b6846f0cec05688ff26da0d4c4a74021808e012439986810d92020401c807f0d9e17bc2c580210a520ec41bf88a303b61a64324852720ae13cc21287070862213c42687f30fe2151c5298935130a08dc9b44547815a195c32c86330a0a23fa1bfc37f11c63c14353437f91c600e44cf852711c602b448086330c921cc419d8353127625441bf90d313310dfe362939083b7076c1158d371241076e01c8917015a23941158921003e01fc04086cf0d92076c48a89190bde404448341b5a3da06ec775884a8073151c47180710c4617f40249019036a00e411580ad00fa01ec00f807f0102076482083391c86240c4d288e1132225a41bf899a8a8f159c02280490b8647fc91286810a8e20f22e1c22b1181162611580ad120616b42d893b711e9159e01c88e3067106d6464807f00fa08ac49081b50606238c48e8a8b1232241c056801f03b2239401c8327003a186c10785f70ace24241a98fc92652245409581d10b12244430f93c68b1301fc04085710b6217b46b78de905a638c22b3c8e3123a02b4472804500920a3c19e8c950e1d06d61158921120e18f4471891d009240647cb8e4300e2244448486230d2e242c2b388c88073238c11580490072406403885fd0c4606d4490891d119224444858f971c861a5c48389090acf146ca0e84f5121d06d647180710bfa08ac0da8567134a237c721832912a1159e11587bf065e233472188e0836b238c038862300924064056801f00fe076482081b51276239c4658931125224cc1bfc6fd041e18dc1f441b580fe02b400f81d92082012480c804711c606d448088df131a26640e88e22836b0a2403f80ad003e076482088e300e217f40249019008e193c11586fd036a238446385c311aa390c0e887911bd615cc71541b580fe02b400f81d911c601c42fe8049203208ac03e807b0086011c04081b51322269c4798e4303a225246488deb044a16ca0dac047207d00e602388e3015a01f400e801f00fe00e448c88dd13420cbc0ec8303126e261c4c481bb0252411a01cc07d00fe00e418189071192238c48e807d00f601fc040953300fe02b400f81d900fa007472d8e2d05aa04a46be4039808e238c056807d003a007c03f869506fe07641818987036a20f49128039025225244a888cd124e0cbc0dd9046836b06d42b3437f84560dfa0dac22b0bee06d41bfc8e111c608ac4d2832f015a240c03e807b003e011c03f808103b224fc18182e71bfa387c0dd81d1132216244cd41b58bee1a3c34088e300fa01fc9128303007225444668927065e0b9c72d4039815a007c69a833b00fa0074094807f03b2238c01c893b11ce4fdc4654039803602b403d80c911c60b9c35d803911be231c19594f31c3e33843e0823b06ca38f201cc28b0e020cec02280430072011c024832923da411c64d8e591a4e301470f8ce11aea1eec0da8225105a014404980f71c7a0dfc39a83650ebe4d9c6e345f78d1e1a04471822b015a248448e88e51192489430d820f120e530448445c19c8a32641168dfa8b67084c8144505846e2742247c0ad0426084446342378b7616c44c9422b90d2123c11582370b6618842e08505041e185c0dd85f70bf5188648b826d119116ce11b887900f608ac056807f050a170402280470b6637ec69282a5054e3904722835b066632e472345b384561704282807b015a01fc14280471f711416282889c846f1704115848f0c7208dc0228047066e29bc16182e30b661ad431089350ec6232c349860d0b7609b438846218456123c11b834b02ba253446694050f3116ce2e085b31161140e13688de866b011c02493c70b16182c9c5422b8b82140c19a848f046e0114021946d0bee08ac1128ca318d60ccc31081bb054a1e6464e834506b6329a310c48f0c722494484422b866a140c2fb946d091e083c0218047191e08ac43c85fb808e381c1998505091e18e444e88850bf60d1414587210f0e1a7c359884a8bf7123c442940b116117de02180472095140e28183272442170611b88b88a07123c19a820f0c9e08dc2fd85030bee17044c685890c4226623c3c28b2305188611b89a10d6a247431c893b0d4e0d2c14487a88bef08dc28185fb123a123c19a8047037617dc6fd835d069e)) (q (ReplayFast.packedGroup 6 0xd7c051802d1172187c46088730d4a40dc35886f30ba200bc68c92e90d4d230646094fb0df122e601688b9118222c437c48c188e640dc80c94fb0cdd22e605382c50d163dda458c5d929f522a665182251c0d228ea348004913b1a5c7d7489789a61562442d4d12a0521fe00d83d71f8521e6830818702ea3562438c137091a3f823b8c33f0ee121a607294e08143181405048638c2e51221fac61107e91d8e07f87628ea3014c3a8484b869244e22e9c61b0ba5140e0aa850287d31bf41f4474f80a61d3a41ec3ef159520e628b8f94906f1ab4a4145d5814e1752416c147034120ae0a392a0904b1a4490c481d867a5392087c131021d206607c927a80cb0ed403245b581ca16d225ac24f0969201e2939512900b1ac487442c58d620b12165c6b105950b1e35882c68fff1ac491647c18d623b7a3dfc60d27191ede99e8f108f631ad485647a98d7e42023d3c6b1270d1a6e34d88048f331a4c8ed479180824af23c6c01b07b608247f7410f81ee043a003c3ed26921d4c0588007002200723b1c14d1e2a443c0b242cd8d620b323a8c0dd10711c4e3898dd91bca063466b47138e263a3c0ba8cfc8e2705e40bb8cee8e230cbc4f746218e763b2c1458aa30bea0c222f8cf5320e1103e02a805b085218fc456889b00aa016c35388c5084e1884207850d1f66217480988590e7617c4012802309de059438888bc8be341cc446860f08120e1c82c85f0881f231402d80551dae10a43228973292e21743f9935111ee18b4389840f12c11c4e21b86110cae09b446c462180b601542148645114a19e44628ed700b601549a8862112da23c4415834f10b63fec89c892e8c4319cc02d8055084e14344628f9910be1cf434786a7081e188438988bc8c43223421b84f50c4117c684188a0881f016c02a86a70be2103a398cd9319f605bc6f14721917a223488288b48e230ccc75a46e1899e02b2353c5fd085119660ba81871aa1188602a80571b1633d40b785428bf70d1c40e44b380b6015c26786cd096517de0a0813f0dbd17c603985eb804602d22eac01b04324caa2e9c211065a540482a45c39f3a113431f856d0ad6001497483870852477c9e444b180363e744078209089a18fc4c78425264e03941e78f0b0d061a1c8c084d718de12c2164c6b10591162e24f910082930524094812d095247822c4c5d52071159e00d8ef48a0b006c96d45039f06139a247c37d076a0e2a222c3bd0082037409f874286ff00ec0668738866b4bdc93e847c8553035406e8cac84571b3480a41db852648aa095c087010a17ba056c6a308fd020635c84bb09f901fe0a68eef034101f652e84f5147d01ee36686a32a5d01c600d86892a4e50f401b4049842e097a023c01b011e3f5c10486f2808b006c0798ef11fae1bca021c61f0bb24d52010c01b00ae402a00fc5d30ccd007602083ed077a42d200dc22b0256007400d81db12a5006e010801d050e44ec35893e506ce0d6c03f80ad003e076400d80710ae204ac021804701023f242f6887f051e23a44a7897f141a16c40e88c971be2089470d401d92b201c434b8615015a011403d801d11ce084c02483430e1d012600e804512b20cb4465401d808a2564434832d008a01c44ac905b108e3bac024884d0fe20074171807f015a007c0ec86970a3e1aec2c486dc8093006c05688ff0a3e24da022c07b008a256486e8070808b008409589270036253c35d80ad11d208ac4a9801d05c601fc00f81d912b201c434b86b1008a0124427884d1f7e1fc49bc8a0d276e16b44d186e0803b04ac00e888480f7140c010401d8042011c02282c3064e2564038848f003a008489d8689008e0114161832700fe02b400f81d90036256403886970ae208ac040833b0686240c47388ff1a6a23ec2f893b720b650ac47a401da9d60c2200dc07b0042256403886970c2a1ac411580ad008a011c17c901705860a1c193848f00360074481401b80f60084023804505f20b0c2478327202e1a24143801b0c9e256403886970c2a15c4358807f01021bcc2f58fc90676140c387401b80f608ac056807d120623ec247801a80fb01fc056801f0042076435882f9202e1a24379807d208222a203ec0710ae201fc040807d0bd509566308ff50a3d01f60238021008a0be41618327202e0a1c03d821312b201c434b86150d62006c00eccd912961c3a00dc0470042011417c82c3064e405c143807b12b201c434b86150256007400d904f06760594768870e80f704ac4424071825622142b389590042011c024837f00f646f446a832d1262147c3de8fc10fe6214c03e898900e22614319826d055101f612a895880f721a41bf856712b20cb403d807d0c6609b415488251d96147c43f42a98042405c34482f90d62111432a407d80422564196856700fa147c7e088530a061c3203dc959065a159c056801f00fe07642c5882500f601f419e851f1f82214c82a86910552262203ec9310c3e24d203dc0210d6208ac03e807b00fe0204327863304da195419a85ad132226249db85048b172564765873b0a3e415434889368acf008435880ad008e012447991bd10c6182c47588c7091e256419680ad11ce1edc4ac832d015a08ac48180210e1a3aec27a88ff293623ba281c4f30f610dfe4ac8021008e012430591bd0ea10aa6023804900421ac42c585ad237a) (q (ReplayFast.packedGroup 6 0xa4c04d8eef1411026e1498b05142a27c457286890d0a427c42e88590fe61cec0d28a0f0136281488284f523f210dc50885ad05f21bdc25b84cf1346143c503409b8526026c50589f1160a285484f81a5141e183c42e87f311121a2c34486852002189c76983970b5a0acc15b82af040a4bec3cf8481086209a420692f306f1026e1498ae513e22c1450a909f10b21cec0d28a0f0c62026c42d8ffb10ba1a2414386850d2e437482d87b114220be44d787bf0b5a16bc37b8a0d099e191c2d28a0703963ec20d2c09b05260a544f88b05142a427c42c873b10b61fc43608889052e1a2c32081a5141643744688b09140a188ca9f933d071a00da0d2c61f203616b42ec8a110d22441436d94a31409026e14989f1160a285484f885d0fe6271c4b98a0b14d2283c04d85ad0b9a03ee4778a0c81370a4c4b98a0b0d0a0a545828a1515ca27c484f885d0fe6271c5348a0f0c3e254431c885b1ff63efc79b86c10dfa220c4438689050e407c9828a0d135e06cc2b281d118c24fe430d820f034a3afc17082d9048209141dd8381211e04d4135809b0b961ce439a869101f529a631c860f163216b48008a0514d226ba58cc90f135d25ce4e3829313e22c1450a909f10b21cec14b90dd161225cc053816492e70a4c57289f1160a2854360909f10ba3efc42d8ffb1632283430a88590e76234450286390c8a25ca58cc689050e1a140e88c6126f20b642d68d1d142125ce7df868b0d124cbc507936b135e25cc5064b0989ea3e8c5024b058d1234da574c3d108c92b965728ae9068e2bb619f8a0295d32b94573833b0d1252d2573c343067e2712572c2930d1227c41a4834d138e3be450a4adf91120cb445e45218a4248324b1c32d0422186ca868308906b258c2308463106a159c140837695bb054c07885048f1f08443c747a19dd63adc14783410f412b6e35893e895a7186ca8f4acd84220cb490748efa2363de23efc05511dd1f761e891b480030fac1de80d908821f7c3ee87c71fe200049614abf8d0a11ea55ec37d25a52aee01e91929553160499992ae802f1d343e68016954f160478f41ff8eae07fc4994a898c8e4e9a4e8c089287d1c5e01689d08d3f06bc0ee45c3a0d21c5c19b83330d3e14047d285c321664c4454e8aa30df22a2423d4aa389c2137c78a947c953b3c3c373847e952b36541698e668e13023423245c39e7e17fc28090b320d21c5c19b83330d3e206c2e18a9515121c241cc4a9588f6120c27092c095171b0435e86bf15b92a2638b90691e7a4804199850126212a16072808e95033724731853d1cc129be2c0920494d7038c072837693a300ac14e49cf9d9a531a4d3c05903fe023a4d2c46f2405268e77394c6835706ac0e341b585160ca40da49a18422514a4cfc0e506e9263e94c82ab0455245e6988e6d1c12245c4c74865865221924cdd1b91d4926660fb813f1f3e0bca4c9c34b138d26061a3898093230d34535498f854e26aa2b9c22d0ae626da4c6c087011a0a124c4c6cd2921261e650904b1ca526166d38db50ca236ea4c0cae3067e2bea4bfc5350a663a824bdc343069e2b6a4bcca9d069a2a524bad239039209e412f497384da083c88849718d820b62432c28b12aa47b42d687bd0f761be4809879d05c621922e1c033006a0a7212cc2590c1112c625885c328a125b621b8abc92d71a6419594bc92d3144ca6349659c06395c1528d2c919f0a540e144e3833e067446788eb09c6155c33848cf833e067446788eb08c240824b1c46308c2159c37c866506ed25868b88d8492bf07cc796495d8b5e453a243c6b9101a1fc48a08593090e1b6a4adcc7102de318a4acc63727bd1b7634987e30fe215dc36e81b305c60b124abc2e70d761b7a4a9c1d903fa07fc37949519ece07624a7c3331f55253604590ea9297081410582c884ff115413f80c512931a9c33649458c2210dc7a6493f92f2525a49dc4cf099628ea49bc6350c622aa249ac2bb075124ce162829503b124c6356847e925f03dc93d462186561882221c0dd0dbe1b6c2fb84429257282c1968a468f974b841f687ca892307d424849298d1220dc80086e32115249e1a2916a924b0dc4490c2010589247610b835104c5246636585cf0d421bca48bcca5045a38222cac6352a1507e60fc8594922b0f6423249119ac210a2487c26d2751242e1c78115006d24261c28036920f0d4c88f8e429207192472149018c1e2aeca4b48ff98fa32bc2468caa91f7027c0b248f58a2a04947ba88f491ef03ac14248f58a2a3bca479c6ef06f11c5e34f85010e2d23c606b81e720062a12084c2a323ad006e00d810891df006c7ec48ed80363fb2475c01b2a5523a600d92fc8b0b006c2c24671803619c2473c01b28d5239600d938291c7006c7ff48e180363f9246fc01b266d237600d932c91b3006c7eb48d780364c6a46ac01b1de1233e00d8e2e8bbf006c2ef48438036210a466c01b20f5232e00d8fb49193006c7b840a9803602a2272c01b09c920d600d88349173006c7e848b180363c2a01bc01b006d023e00d808e804f1ac41af8363004e440c1618689052a22c4379402786c60d941af80ff1a3222e40b2910f0632272416287572082009c33785d90c7e10a4a7d803525d1231e34b8fe8918300ec1138276804f053481b86f900361764078952b004e53ea45cc36306ca) (ReplayFast.packedGroup 6 0x15a42b5864f1726484211ec4cf062a26143278b17095a04aa11ccd1b047208f466e446b88d611b40be8181198111b666581871a9911ae6778d8502f636ca18aced71daa26141ed84cf08de193c23684d108d6140418a91a7025617bc5b98377134e01dc2fe8601062614949d983391296237c0518261188d0c5676b8ed509d21b4c18a80a314ce0f324a9cadb258906be0d7895287471f341d1425784ae301218ad199062a05924c2c98509a2419c76b84cf130a193ca7b8bdf01ce29e48a88b930a46379c67f81771d6529e6235846d07ae421c9778b310bfa2b6c2918a7896632f7c04283d7210e4bbc2fe90c31e4a1a3453cc4a123cd261676b8985094a11b453c49859dae19445e48c5909d22614598817b02fa2c5c071835f19dd2f265e48b1701c60d7c62f4bc982e62f221e6c3cd1849317e0c4818b19dd0f361e6949896632f244c28b3102da127c62c400781b2001a442c631110913de1db84f683c343fc0f04b3d8c2a2cf213fc64104fd243e309890e973b2e7462f4ae982622ba2638c14d160d2aa61028aa898db18cc888404587ae01121fbc61107ed1ffe35b87fe803b036400e44f781b213da248c0df092131ae317952c98d30c4c1bb4c659b8635c40b78cdc86170d1c1854bff869e0d1c4bc49cf97fe3a1a46fc08f11be252a185c9cf0615318e4de89af02ba26b262fc60308551fb606c87ec98b33a948d48e5298a71ab48f94b6996d22312627d0c526be3c7c4394c4d9eaa312e7ab879e84bf17f4300825e83c31d5c0f082950589311e18c83589887080461a440188022dd695980b4875b016c95c83ad16e931063188a8b153f2a7c32b4c398c1a184c4db4c35919e0722618d0db064124468d7891108152f8e07390aa96e70f6c9cd85e68abb0be41bc43cd82ee05cc660402f85f63c14327802f17c6415a017c52721a63c1483a802f0c9e157413283cc805f19249668b7301c6032401794a68abb13e42ae4c259ab237940c48cd6984309640524c1781ae03647264be387ae15445f14c1383de07a46f94c11827204fc6954baba9ea373a5c0cbab17011f9e3f38de6981f320c6f183ef1bbd302e06780d518cd302614c8036980f37246ac82d51b8530160d681d8980704c409d8d7697572eac69082a11a212326341868b11911e263c4957a980304cc09f8d768ca3365c6b986511b192ffe3288e9097fb0b5c16a8e5c97f736146b882d11aed2f3e17c82c496532f3c5fd816916512fee663816719752cc65e4898502ce2cc44cd86511b2d2fd65f98da11ab205f46ec448988ea12225f9cbf31b6605c46a64bf382d642f25f4c07900ea139a5f1c94d09cd2f6e0b48cee97b31ac415d86f296a32d445ec8bda97bf0f5c2324bdb999605bc6a64bd982d2059c660404781ca011a5e8c9ad18c226a25e7cd51199e05ec6ce499b9336369a5e4cf091b892e8608c92c1005602d45d843cd8c922dcc064802f079a52945d04bc79aaa061c6694bc1974a2ea25dfc5ff08112ec62ff8410919f0b1c46782c2975f2b7c4364bad91be0b1a5d5cb81054e0a8c6fa4ba982ae0c0a5d2c08d236d122624482b517212e8e52c8a11065627aa5d0c64923ce52aa5ced25121e52e6609f8f308b1b1ab42b484730b1a1e0e0a88f2b0f0612225c9c64f24be48f25c8c151212d2e3e0d481c6970337dc71e82a51a452b1e6ba8e5705ae387a562c64f158e16ec56249978272265a5b5c1c1232a2daa5bec17102de33a24d1c1e303be268a5bdc3b129552de624d85aa91471a0c4514b77988214bc6214b75835e00da32cccbb0cb235fa5b9c64908552dbe06e83c51e592db60b3817102e636c2008c0410e8e1d4c1f892c3002242d20d5c1ab038e2dae2b7868c965f0a8c597437f86fe2d9e3ad918483a7074c3d64b6580b207ec0474b6199be369c0bd8d7296bf371466f816f1ae5266e6e281671ae521e643c8cef1bb205bc6c2497f92fe266a10ac601042a44ca5aec03d24e52c960fb8b24969b2d346ef4b4b81ba2d2a3e5c3bd0f95256e4ad8c7e96b7300c3464a8580aa2a1254dc33f15352d665ac8ea707763a5a5acc3c5076e3a7a5aac201040e0b0a5a9cb5316b22d525a7cb4f199d2d6606c80d318bd2d5664080cd199d2d4e06a80dd019e319200bc3bb002d2d466d08cd702f635625a7c6591ba12d3667b816f1b192d2e0678cf696933a3429d8e86887304e421c4b4787b6139a5a2c53b1c991e5630786910f292cfe2088464967b416c34b9174966f0b5494d4b3383e62cba598cdb51bbe059c6c6457b8af618aa597c13b23aa0bca596c05b0792023a594c16f1a911a7e34f8f0105952ba607b81268fcf365c0b78cfe8f67014c3f3477f81ce2ba2005c04105e61ebc3d9877f00163e82593c25b0ead2c961e39284964703b423244458ec2111258cc4a7025d2c260a584e6960b0db41629365005a4b8a492c2f5124929a61de837d0f95268e4d18a6903ea079c7124a699346385c0f58e3e934707a40fb81f31c3525ce71381e71c8125460d38f2e91eb0a8c1538dfe891f46b424748a983ee4f0239ac24f0d5707ec0ec45cb8d7e23d22e0cf5723f11596a4f80ae85b30b642b28cb107d632a22b2c3ed07de3a5216cce93195a0fc475142b783de07cc6fd4007877a001a159c5c1209622a2135c15d14ad026e149809b1426069628086aa8137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c9e6863f19ea17ec07f94090556334c23d8a3b0d6229ea552ca3d12634c744da45fb926228f451f89b5141217ec51a498193022bec1a68ad894fb0fec76e4a7194ca29f45328a7094fb35f40b88dce94e328ec5388a7c907b372c64f883d1cd519465858b3d15ea3b945524405824a19421c6c38d1582443c9ca86b1036211ec876908b080a17549988f19147e27dc8c889cd11de28da560c6b1013e11fc08a8164871b0e34560484393c60cbc4da438d82c24c340418085272a027c84588432366072484c838d080a175401b8f1918712b060d8930d010645748ef8ac094fb29f457d4ac194ca2eaa53dca7115c529965328a7b065e401a532cac1156a0cb45324a7b94f60ca457c4a718d6a29c2200c0ed0801325e4de84bb1365244657282c690ab05744e2440188024d62424cd9f02fa355a384c663195d14be50989ed065226fa10eca0f14aa0cb44dd41b189de14bc2e181b1043a32ac87d94750e1120261a6834713e114be65581b1197206c410e93a1192e2154297841b0826244488785ab19620d8465e8809056626cc39888491bb92446297841308323c3c297850d08fe11f48d886850d5a0f4484c937b0926168c4888b931bce3ac429c8eac992f14bc10e81b119724e846548c1d192e3c3c404814f23660bd41e88c631e4603cc1594c97992e32f6358847e992f32a4674850d183a2e8ca09885d0fe610c420c8c970826183c97d847f236216b435685a3172532e617c8f0f015916ae57385aa996332c47464c058e3643ec75a86a91ef632e423d41b1995606c44a78c04994b2b3c5174c05a7661c6c87d86a9248e11ea0d8c1b1195516ae4e3834f0b552b4e4d78341135924464dd8a5514ae4dd44f4462b8d7e1b044fa45a18c9a02b435180ff11f60594a0480a7014618ac35382611222168479086f6836306c41b94aa1994a32f23eec0ad19a603fc3ee83fb2811237e3078613137d112656989b28363087422483790a5e104c20c81b111be0924126862719c225348d945a794ba1c444e04583815a334c78a85830589112610e843106f209a429784130a1a10640d8835104f2237c126862b0892449c37c85a7154232a46028c1c836303cc38c828506b2311c10081fb02c6058418d88cb036200dc1fd838499d327a452a832b141d32f688a89fc994b0d344fe497b869225ea04ccd1119d214dc29c8dd0812f026404b87f49873077c0d848498a722122550ca4b14a62a8476385392129301661c8c40953705c40ba8cbc92f32a6c4bc4b2582862c92384c94d28c21c241814719931a46d22d5c3491405087610e8caa88bf42641a8827d221e1a148f2836e843b113410e852f08362a2c2098d0f08aa114431f850d08621c6468e845f0b552a2e10b83511f9916ae6528a251466296c25d90652209117e249850d09de4e540b086390b56187c331837906ea117c19d847f0e4a1a3c3588859246a1cec1599073136116ae249863909de14340b088cb0c120dcc171845f180a11fc8d885ab0d1e2a2c38f885b10b21fc439d9073144244a450b4d1d8e32343c2778a59146212ec5188f7f28ae280268dc6a50d12440a689c3d107960e1264bcc9714b9343e22a84511a1d2b6e30d8ada9a2333a4741853b1ba5343e2b386f90cca0de2602c1fd18090876655844d043934261968c62843b08746554cfd865a0cbc4ee4cf58c3e1ab4a0480ff08fd325e5098a59137e31fc4f6421d992e09f4277865d0cc64cf44e1821d0062502264bcc9709dd32565098c9514b1325e67a86b108f611fc1e8811708aa325c1bc4cf588a24ecc1bc8f0f21e133ae130835899d33a24742853d1ba9338e34891568f6f18fc3db4ce188361f741304cd9a73a2452185c28b061532e607f82ab85564c440b2924701461a9a654cca91cf932ae65595368a5f14bc65c4cd38d4611ea667ce73091a35ea666cecb0e76258a663d3af058932fe47586f088bf426c791926b246607f4a2d86d488b3117c22c808e997706a410091329973378c75485331d5d32c674585391bb132aea988de10a6e377a297c52f195532be07693ac995b1a5c90b4cab9bca14e4755452f8a5a14bc6f04ca99cf614e46e74ca580fa2892650cc7f141d326e56b9210885318fc2268429101d09ae1358a52992f0bd4047426b941e09ac4fe4c95a9b22972648ca3f191b27dc0ae8a08991732dc11d8d1e990f3094a644c85800a0fc41f58b389717180c2ff8b8b0ccd31fe289834723da3b348b14b0f9d3a3acc2c88e3895871904a124a7d961e2b0c63f8a7c94e31c8c42c8ecb0e7629c4642862112c62992642cac123da29ea538ca7115f12bd657c8b3d15e92c2e5878b3d161532061ed83d70cd52b8e57d8ac314fa2b8ca398b0a98ff1a4430d828b061f08441874c7398e605c40b78cea98e736040ba8cbe98bf330411d8d7098b318fc2174c2587b60f5c33743c1800a0f041da8c3a97bf1ad434a909f05ce44325e4c0470fbe19b2214c24b08512dce7e0904295433a6c5508e369663188c9ee49279d9a249a33fc67f0e1e2b6e30a89b694f300b4a1841b58c2e06d2023c055008d29ae1698d2a94cf094c12685aa847b08f41b3836b06ba13342688a670a461c4a533c05514d623348558ed4930b05ac74748df8492094c30445fd8c1e4c8c44f446d8306333218ac33f069625e211ec23d099e) (ReplayFast.packedGroup 6 0x141c385ff0ade080c89941e5aad6079434385690bfe15ac34186f11fce02cc81e90a083cb1a0c34381e50de91bee00280410e863cb47f88bc3173e4bd459546459a161b5c00280410e863f8c7f88c3f25c22cea0f2c6fb1a1614ac17c926d0dae0014020856b0ade0ea402f8b8324862e1c0f28bc5176a19145db41e58dae0014020819b1e5a1dec7fc900517ba07945f74bbd977a050460f4bbb99ea55bc0f68bd297074a4c5c14b57977649e45e2404d80a601345ab4d0b800a0ef41df8c3e97ef342c58d4277800a01043a287b505e62fdcab882769a4302cc3794d1d840a0b1268ac4e902210d6e1ad8325067134465528c229a1f053c68895852aaa343a688c3ff01da49bc28240b98bfe1a0c05c82bb0e29343e7d180b69a17136c27c81109777050c0a08bba99eb55bc5fb491f9172247a37dc005070e1bea5c1cbc5026e2e0a5c3c051009e2e1a676c55f2ab626da674d0670cd921be30185ff06d63e0c87e886e91cb180c2ff88e49587180c2ff8ac30cd1338603c807723012e265c48bbb026a2e0a5c4c133027e2e22164d11d0591334e30185ff0cd20ddc561d5890cd901860308ac299a33a1c29e8e8a999f196ca5d4bfb97f60b4c5634ccb826a04fc6ac4b098c3e4d924b9c2830c0a180445c85db0cce0f4477048e5893e2c2222fc8e512e505d622f817502d6332a657cd0302de32da605c0ef05092c266408b088cbf197c657486fa30219a2250c4a1181621ba664ce3317fa3612663ce7d1cf614dc73b4cbd811602341814cb98cde46fc3364cb18cda19bc31d85ec995f166c0af48fb81fe23ea11ec23d005d32a60778b00993f1b4477f93ec961b00ac84d8b0c99231ad490386de98f7097c7c74c7983d61eca63bc03d008234e2605ce5d158f0b5c71342d185a22b1c6bc82d51c51212660588491905128609a84a0848718e412142398472391c70e823f19bd31d6300902a98e714c472740b9a0d202e2168cac705a60b446b54c398b3e55e25c8c49d172130161d48988978f0fb47f04b0d81864aca250c2d310dd0abe250868c82570abc2cf812a89af04ec09f8d0a89ab135c26a808e91eb23d468a82a11a51101e5868a5281d703ac20342338376185c119496d8a1e25b4a4b47378e7a519a1a2c34516e61cda2fec26d0bf9255e34a8956972b1bfc31c820f1d792e3635a869112f91bde25b86f6817302e4a4080ba890f16dc2434b75806a0ec2322c1e51fc5175e348944284c7191c13143a78c8a0e9c2eb93bc89cb13943784b6f8d6a4f6a2c4c08f117216223fec1b32521121ea0b87fd121d0b3e9dd82cf090d2cf69db81cb05b92c2e6358a0c95f719149d24af9a00228d257ac6890de92b8e35490ca891739ec6be848b1cfd2b66320827d25ad2b0682d90550c3626da54dc5b70f2929f636586a123f529ee83493aa924f2ea41b94821868a249c41045df872e177a44fcfc110a6227a538ce2d0eae381a4e7c4e109be23324c2d077231613c21bfc04d06fd25fe35882c712b71a243794775939e391a203c40716e90f9e3ba83e71bad24c62bc8d9b0316351248ac03d21c62062472c1e903e63872424cc0b019a335a157c3cf2546269a0e4cc35055e0722421c203038115ee421897f0af5210e4bf8de08bbb081461a45db8bba176c047483d83524d923eec9851bc91f6662c85d11f751ede331865d04951dd61f388488e132a6c66846eb84a20d62328c65102d6545a328cdb102ea33221f3c3e70ca11b9613e93448ca32db46a581791a8d17ee07986651229168637586e50d19160e30086050cd515ee6f285311bbd15e60bf81851a9d117e6d08cd7030237621f9c65d0e110f9e0b581671b050f9674781711b290f8e31f827d050642ac21540a78222029a1f0c843147906c66768d8302de375a053c4eb014e253c0d884ee839b216c3f8885d20262a420d8cc05014f13bc7bf81b107c2029c21083e507c628f451f8a2713ee210c1a68125221e07346c043e587ca2a941f1ca27199e39e20e6c33b02c2056c2868a3d147e289c4fb89b5139a1bf40e686bf024a186c1078639229618fc47287b7172a217475b93951432187c3fa8c7b146a0f9c1f186970fb10f960ad92410bf50f867bf80a70e610e366398bc727950aae34b9136814f13bc0538f7f071a056c28681b1055628f41f08a3f144e27dc1a68125039a35e4887884287c30e34053850d1efe0aac0d8815b147a0cec1a881cd947e289c44c8895136a28e44fb84930c621afca4a861b024a09b4107877510ba20ec62687f3039a195c5b781411b210aae0d893cd0c7e117c51e8a3f144e26d44fb8a19092616ac37e86bf024a18e48a5820f10ba0aac5c683f318ed0aae51e89b50c3616ac0ad831b1196187c51e8a3f144e26d44fb8a19092628d437e86bf024a18e48a5820f0ac61a5c42e885f0fea404c1f9877307ca0f842bc8c75032631e411180bd1386256a053c1b102b60e347bf850d14f628f44c085fb01fe059401687dd0d62045c23d838714e20be4053835906de0aac8459365198e16b44988650855726d438c931d1079029e23d8165014e4384155908b14fa42bc46685a085570aac2bd93af0b0529c66488a3a8fbb03fc0b280a3014e00b49d9815b14e23c5478787170116022440d86cb257e07743ee835913a20dba3eec64d04c21f749a84a7b9302)) (q (ReplayFast.packedGroup 6 0x17fc34180070e2a02ccac584f90c0e1a2c92584e906461bec27f93aa800f02a400d80b30ad2562c27c8005070e0dacaa8924b146a001c53d850b136a28645eb81bb066e278a003c0a909f2006c1b5958b016615a4925836716ae28d419385ad04d21434279800509d228f430a889d109e404c3c59381136a06dc0f28231000e31220f2c569146a185400d8a3b0bf2083c108930b139a28241ab827281530ae405482c109f2006c2b4856b0d06179c7d68569003615ac2f3886f0036180c2b585690bce17fc3369541011251b478a8603003615ac2b485e70bfe19b4a3683a908361e22054c2c10152053427c906707fe0b0405484f908de17fc3018669003630b4529925924da31c40f243ff858202a427c801b029a180c2b485ff0ad633a42f3435b941a26e41968a4e815302a415c801b0ad20aee2b585e715860de2054c2c10576006c30185ff057219b4aa080850112334c2748aab06b6180c2ff866d08360454054435b87520ce408c8351005603243c442bb80360aea160c4f90036030c34386030bfe011c64088e517162aac20d84e91191011e00d8046857715a42b585e70573006c30185ff0cd2495a13bd26d0449024600d9256809b006c30185690bfe15ac33685e6808f15a42b585e724ad009630185ff1fed006e012801b17ee011c02a8b9d004b1a0c34386f5008e01d4012801b06d20be448d887d023202e2023c04700364744ab5801b008e03c402683d70acd013600d8153008e03c4282879a808f013400d86870d06024415c804d04ee024434386030bfe1a0c379866d2aaa011a13bc04d00361a1c341809104ee0ae63c686f284ef013400d85530122055434386030bfe1a0c379866d2aaa0682048c01b06da1bbc30185ff0cce00141c38569185a290c17c891b0abd013634186870dea044402686870d061bc400d88ed010e50ea026c01b0a92006c34386830de223b485886030849011e00d81550342006c022c54d09d5006e0268091008a1a2c00d95510589006e00d8075004a0464048917f008a006c0268b028037006c27080910d0e1a0c02286f300360f6c48f4045812215bc2b59243040e006c37781570d0e1a0c02380f3008a23a415c4047803602440ab86870d0609dc0238b9c857315ac58888a484ef137c00d4225800a15a46118c5d168615cc5f040b998462dfc1538be0812301341bc82f90036055c0488005070e02e45df8bb101da1a1c5d088a3017301341bc809101720ffc00d86ef0449024613b82b90d0e1a0c04886f324da07944ce84ee8573228c13bc09100361a1c34186f301720f5c2ff86030cd215445918225970e079205cc01b099e15ac2b6801b294a0244343868301721bca048c04d11e6006a026c01b000a0e1c34385ff0122013415d8151044a2efc54680b317b22e82112c04d2756006c0488005070e1a1c2ff8683081a08941eb80b301e62cfc7ee86f2844b013434386831fb615ac00d8091009a0aec9d581510ad20f6c8228c57190a223445c41b9800a0ed41de8c32809b02443438683044a006c26786ef057601341ef856b0ada52941608bbb187a2f34002804100124af409f8c14809b0aec160801b02a21bbc2ff81b907ae10342b5856d099e529400286870c0615a43418cd90c9e17945e4804d187a0ed404882b9173e2eec00d86d70ad215b434184ef09d62a8c958829f171209da15dc09111450ae6937934c837306e404886870d06089637988a3256a13ba0dcc091000a0e1c5df840d0ad6006c30185690bfe19b4aa1923b040a228c62b934d190a06e42ba8bcc8373556c53a4091803611bc34386830372024469086870d0606e4379801b012208942f284cf07ae180c34585ff057213845e487d8857306e434386830de6006c04882250bca133c1eb86030bfe13a42708bc922021e22112c6870d061bcc00d85690ad6550c1028224812306e434386830de6006c1ed82b901220d6c00d86870d0613a427080470575103626d801a86b7006c0dc82250573180c2b485ff0ad65544102866d2a8502460dc801b057215ac2b684cf294a02440028bcd18922f845bf8bb3182a07bc22292a485772f3462d817716c50ae60dc82258dae1a1c345868316b62dfc60a95591665079600283870ad233b20dcc56b0ada006c26794a50dde0ae400283870ad230bc588855f148102e600d86ef0c0617fc333856b185a292c6178b108037006cab54091809a2a1c5f5401b8186053c55884ef0186053c0488fe7185e49b434386830de202cc05c81e5037215a42b590a10bfe1c54303868b06462ebc17c801b0752039c3c441e58b860aec303868b06b506e60028041183e2e9c5de8b3517aa2fe45f383bf044a014447840b9a4fa00ac17c909a8123030c05c89230ad615bc921926701fe4ad493681e503722d4c9258005070e17fc20681e50ad215bc2b68a19146a226c4da8bd7183200dc0db822d01222cac59d81410c8906e63a48d1524ca226a05cc1e50172492c0dc86070d160c8c2ff86830e2a1bee00283870bfe103450c8aa5183106e69258005070e17fc05c840d1a16030c93681e50ad20aec49a89e3143228d444c805f17062f5c0dc86fa8173030c0f2924b09de181c34580b9161a0c8c6884b0d8d061a1c37886030bfe0aec5868d0e85731a1c2b4868304060ae45b54b9f80122ee406b8b2a970f) (q (ReplayFast.packedGroup 6 0x27344e58511024a20e488093e71b2a1ca469b4839892627344e58f0520a22752249d5190926271c43a89d9138a0d640ae89d51072274c271805f09f2412241cc9c713b220e44e58515068e421486091f51109215642a89d491db1d5c49948e58d323b3c197916891b3186c82a452f818628cc35c8a5a84e709cc29743fb87f61542464c691214d098663a82608fbb1f746dc48a383fa4e7a44ec37308060de2088c11101710f9e7478dd902e6361205cc97b12f1012e1f380b900952266a6f803690e31aec8ad45fd8c6617f2206c40d140921be8368a1a906b513c9068ee921a641d41a990ab104a0ec44034825a76613c240dceb705770aeca5489f48fb31fcc28547b786c20d9c18e479b98d20de2002c00518f51e460028cce862f001418b42af800a0aba075c00501d51e3e0028b90839300140e445a1800a16823c4c0050f6d0fce00283f2885300142144401800a10023c1c0052811122600284888e9300144a9472b800a308238ac00523c51bf600287828df700149dc4259800a09620a4c00502911ba600294708d6f0014a5c424b800a092a346c0052a451a2e002948c8d0f00147bb4683800a3e3a328c0052679191600293248c1300148704607800a4cc2301c005246517fe00292b28bcf00148cc4579800a270a2bac00522a915ce00291e08adf0014374456d800a3c6a238c00508e1029600280a48ad7001440d4569800a3caa2afc0051e49154600286088a6b0014346450b8c1e4bea282c0052065135e17a82f711c511b64e0911913dd1116315871e881b27cc0ae8a2087ff0d044c943f18d6a1b044ff43eb8ce6510a1e0c9ad075b04944d943a38c02181433343a195e63eca1a2c38f03850b3e144884a85830cc440242bb869a2a3a15cc61b0c3226c213bc27d0b5509ce67e89af065626aa118cf7f10f1089608b8158840b1a44a21884d0fe21bf431785b7059e20920a7c005029e42dc2d041b998963eca0dbcf690925063638e8809221e16aa0bac0a323b9044638e8bfe80970f9c025893116da351a061c6b529a502e60bc8930816f02dc05c818502f2063466140b9816e19446cf818119a902de05b80b908da366a05cc16d02ee331205bc6511bad01c67c3829900e102ce5768a1481531a1457a4091867605d2044c6390689017e2718834809b51343d3404b82da15e2023c28f206901060a184d6804b0dac5824023971e25d200dc0d310e1004634483ac8013186c3c74005804a002400281550112419a004c04718360224012800505822c5a003cc8d1475001600d8005070e15a42b5856f001201dc02c805b19c2001c79d8bcb1306070c58f40078012006c2b4856b000e228445a85b11149001e004805700be006c670805b00b200145cd8c3b0266001c1ef83a10f21001e004801b0112001c0888be9090a004467080730046001405b8b4107e22232008c01b19c2016c1e0805700be01640258007000a01045cb8bf1186e315409981eb06fa16441d187388013001c002838700122ec4008800711450026003804d0012228c008800501520fc45a14011800e4d32004c01b004a001c451808900123b5c5754009804a01340448009179600940598205003600140268bc307d6562c048957d136100260028009188a0fac56540098166078c2b4801b0ad60f6c95d80071146054416089a70012001404880b90a762ddc5f68c0d16724944028813f0372004205ccc85143102ce00d957681532b5400d8a208123001c0028387177e4fba044c0071dd901360038c56804b0444003c501000e13cc00d85690ad622f445a88a1114a009434890dd0d6e16c425b8f60804b2bfc00d8ce100b6015c2b4856b112622d445088a50b622f92003c04d004a13e465480b901220224012800709f2006c05481b704ee02ca054c6030bfe02a205cc04d06d601341b380910112001c27c801b016749642228a3a81230134003801b0c0602ccac383cf084902262378024809b0ae4012804d09f20b04580404d809a009400384f90036180c2ff8669179a11bc62d8c5d18a214cc56b404d8ad2013400d82ba809b006c2b585690bce334c02683310036180c2b585690bce17fc3368905000e1a1c3958607004a13c44918cea809b006c2b585690bce009430180070bfe19b4aa080891e2a13c2012c0b9004a0244026955106d60892012c091009a15a42b79365036e0dac05c86030bfe199c01240b98122013427c801b1f06561a026c00709f2013400d86870c0617fc395866904e6316c62e851315ad013604884f90036013487e9540812302e42068091018608c2048c0b909f2001c06186870c061cac1ae809104fa0ffa222cc5b179a14cc628440d89f2001c05c80c30c0617fc55580a98cce02a2061c01b2b16030a1ffc2730b56309c6148513003649d20dbc0ed036d0b0600d957281730ae400d84f9000e02e4aa082050d16252cac48aab2ab2556c4d541b7800e261205cc6030bfe19b4054c01b1936316c62485351799009662e801b000a0e1c34585690ad6157c16580b91591001e01280a9036e001c5558231aaa208920f2c0f303c906de0548007036e0d9c2379551003600141c3856924b2157c52241b789d206da0f2c3d711b106de003802501522aac34380910502030c43f814b08362322012c01b004a001e05484f90036561c7c180a90036) (ReplayFast.packedGroup 6 0x5b4733448f99a2376222fcdd917b636ca19acca113750c1e0718b00859b2f7c529411d8b86544451f80070b8641a450c89b50c3a544451f8a3b066648bc77b89f7147228d408e84ab13c50ade18b8782852f0d344fb41838ae61294880412386620a4c5e741218b0a3e3208ec5c326e628ea063c147013f44740948297058d020e340847a802b123c086400d8786050c3a24003810637140c18d731dde000c5b08da702fa391c1b18e41026a05fc72980e3009e0d7c5808b1723be106c7228d251c9e32647268c17054600f459283c31caa245422f82b704b6069c85c4003810637140c18d730006394c0c48cdf018e349407b818b1c8e0d8c72089c904b6387416a845f06be0c1c8eb4003810637140c18d73001a392c00184e91ca2005466f805501c6477c20d80a3139232647268c170ec60edc1f78d2502620b348e989470a6e39240f18e4f02aa4b6200ac4e91ca2003472580831b8a3bbc00a8d2518e2083464c8e4d076e0fbc98184f70ea614dc3e38e4f157a1f4a00ac0831b8a060c6b981871e06390409a8e4706be13a47288003001a392c777810b021a1d9400a92e5013e03a458b83df1c9a393c29b801a813f027c58e8334802b1d5401e80831b8a060c6b981351932024c06693010aca4b0c2cc83df056639245548e548007003472580831b8a060c6b98eef002a047407b8121024634946388b01041a326406580e31c9a337c1db92dd030e000c3e18f0308be1d74720918511c20ada006c0831b8a060c6b98eef0842337c27486f5001a005407b8d2518e2083464c8e4d0ada1f2c72446f5810637140c18d730842337c0c38e4700b63bbc72886f5193203a463892e5013e0d8c58b90fd06be34947208e4f1c8a0a8c19a88e71c9a14dc4f146f59ca2020c6e281831ae6108466f81871dde024c0668f031c8204d44768d2516020834a448e4d0d620fbc98187530ada39241de93490f960adc1bd847b0eda1bf22b6c03b010637140c18d73009e061c7778f031c8204d472680cd1ca24c0c3a988a91caa0fbc05584731c9e14dc37a8a1908be470c8d7856c91db39440418dc5030635cc098825708263932470c2350ead200e0ca855c8fa711cc72447b3879e30e42cf8b748307051c0c18e4d1dde419a183c2a31c89060e0a38eef0342060c1af8e472632369c071818119bd060e98c8da7223a34940a381951dde391418388031c8204ec40c875f0f9a04a48b88031090a060c253849f1c96393c02983b921fa06840658915074a4bb422f4183828e4c646d38eef1ca6060c5498cde860f0dc47238e452632369c0a38eef025245c4082831f060e14d464f8149094a26046398e52860f391c18381f08e93278c28989ee8deb033401d902726050bae3bd82eb2a4116660fb87b2888304f426242cd87de11049e2810c84af463c98140c7831205fc66f8da71392031c3b141c998c6270209cd35b0a69020e0ca808316be35cc0b98e53083639340e4890502720b347288b4504ae066c64c877d07de1f4a166c0831ae606544cd817309d2394a12bc083032a477c5af41c9876e108472540838106394c0bb816d19be369c08190a3014606543cd8164810723b472785991b4e020c29c84e91ca1020e4768e4f123612142538e4b223a349401e81c90772014c09c808308f1072606e80cf1c9a106c66f408391da246c25485991b4e447404181e311c2390422f81f7056e069c72a82cd025214d437a808b25e2417c18c82570aa21d242be81c891c3020c851459991da246c2538e4b09521214041816902d6337c72390a30b32238472783b900a6248c0cc89969247393c1dc891f81f240222ccce4103c6117c0fb82b7034e077412d8e550b32489a48dc12f010723b4727802b01ea03f40818da702d205ac66f8e47120a106c2108e4d1c9614f4029891b243604b46928e4f0106032412d845f2559246e72783c301fa349407a8485201123b62c588ec920b037420d8e4c91db052c729816d201e369a09cc133027235cc470d11d1a4902ee07683fd0175225e07b919f054a52122f5c4ff25c9179614491ea89f7083c1368c6c89a7067c0ce808e88b7134c366845b15fa1be427d866f08c2118c2b344fb89a6116c37c82070d9a2bf418084f911c623b222dc51709f2134c2f185e5112e156c4708d00829f13ec22d814f0dc642442f584e2901f188c31f880f0bff17fc82945eba05a03a42f5414f89b640b427d86a32962053c91444fba8ba116c27d84db11db1be41b68560906b337416a8cc089bb137426c88b88ae715cc7a1442f8a4e0d841ae83650c92513c44e842b085e03cc1e588348eff13cc98a4715a1a6190c5bc4607a23a2d420fdc1fb11d903ae07593aa8ad315a44d244b198de1c52117c61b11b24dbc117444d80ae3862214d0a3275d1096217877f0849028622686070c4648c425884290142148c6b048f3805e44823c3c3290f0d23c63668534910b13e42b047c18d221ad49ec47a18d921cca255c5bb0d6a450c149833b0f8212aa3a0c5f30f421d0242ac6cd0ad519b647188b90cd920e6a0f84928f4b20448f5873f02f60912361c2130d8607443d2472985ce280a249c49313b2271c41c89a9065a1ca241cc49313b2271c42a849313b2271c86085c313ae52f44e2472993ae170c42a458da116163462944939dd2271c57389c50926)))) (q (q (ReplayFast.packedGroup 6 0x1f8c3588a908a8b058c01b43eb909e21741f58f98883312dc57142a584da195c4118eb7281d043e8a88a4e81d7047451e406b883203aa007c04f03de0a9455d810f00d61d9400791e8845f31f4633816f19050486284822f137a28ec4ff861b0242211c7758fbc8243416c3868a4509ea0484510422f8d2208bc75d88d9158204844d8422f908e3bac11789f71f7a26d2117c8510e7a211c775884d0fe21a4435c863d09763d2c36f85ad05c61514249851f135a186c117866f289610c44f984f50a221db2117c5ad0d2209a4217822f1a6a3f240d9868113f64c142d889f88a8b09f483a8fd50cde14342a24509940e1f0c51889f50a1228bc3489509136514263e18a31140e142419689b28a13281c2248a330f72124c10987c314621f2c51685091452185434b904f06761b243e98a2713ea0a3c31e870f09ea285c3118fa30d461bea3e9c4492a3228ca3e5c7c314621f2c5178a070d22183c4fa94c313651f2e3e18a310c1e1124519802f140e1f2c249912113c208dc4fa47cb8f7228ca224c7cb1462281c2248a290d2e26cc44589f488931f4c5168a070892176465244498c3e112480d84928fa718c450387cb146226cc56689f48f8754443e944458f86170c5178acf13661f0c22294f1142d11163e1844510ba1fcc318871d14c609b43fb84928f8718c438e8a310f86285c4d982bb10ba216479b87f30e763b3c4f08009140e443c24989f50b56243c78688170b5a28ac0e5900115f628a42dd8a2e80130d1c00447f793ea1f4c2e1910f20da28bc4d989e126e628a23e9ca330f972b3c2e18a2e888b144c31884448f87144c44788911036184627a8b8d086e184431887f7104614fc2a186570ca60f1c0a080db03ea4582395c29b0a691a1e2db9417121e29b2336d40d068e2dca32cc65913b9123e04d88f084c3146c22a80c504fe3c84130447f82b606540b48bf302d633bc880841b091d04b69209101025e04b423f847d0066022c87741a989c6017c44240438c3e010c80c85d9072a4b5c34381a9047a20cc84644b382c612ca31dcac513d51626073872a803f007c31d8589010a19b200fc63b08c2007a117c32d042208ba353c947167919ae63a87212a710d2e7df8f370c7e1af431a820f069607444ac8c61048a09041cd85ad017a09a4353866a8f6352cc4fd47ab8c0a180407380a48f1b0a0c28d41658d6211ea014cfa302c600a40b241cd8d6207321d5c28f0611015602a83aa82cb01540b2461d80aa1872090c0550241137602a84dc89a7015426944d780aa135a336c0550cd9079602a81e48e4b01544b9472180aa2b7226ac05509a9139602a84e48e3f01544e7458980aa16222efc0550bbd176e02a85da8e130154a20467180aa32fa053c055014d116602a84588c9701545d6460d80aa242202fc05500bd138e02a84e28bab0154485458580aa17522b3c05510fd151e02a878c8a6f0154935451b80aa23aa28cc0550ce1142602a858489f7015447144b380aa2372226c055254d10b602a88d4881f01547d3433d80aa2332133c055119508f602a88b8806f015401b408f80aa023a093c0550acd01e630984fa80ef2d246ec40758daa180a039c631153d016e30694be80b33b9c38f40138ed61d34009812680af14dc384405580aa22f402b95110b862da202bc055129e22f202ac07500e6015402b805911020cf402c842d00ae016c7c9889280b7099c02cc23d089a22041a884930a3201dc46286c100b622b4318842d06761c9442c873b10b61fc430787031136016445a87210d22338c3d884f32192228202cc05b115a01dc4628631085a0cec392885d0fe6183c02c805500ae12cc449812500f213a4207843118be195a03cc07500e6068444d805b115a015402b80791f46223423284371651113611e833b00ee231402d88ad0c622224004886c847b08f4216c077118a143428985151136099c449423d847a01dc4628881069a3a3a11ec077118a01d4039805500ae08f40ca81a108d6056c28b88932626220211ec05500ae21e202dc05b047a01d4039805500ae0cf60d083cc84cf132c226405b80b60154216823d84ce01d4039823d0341099e02a805716a208f444d84e900aa015c7d4888d09ea1cc211ec055217d01de11e88ad1fe62294381807500e6016402a8057110201dc24981d104ce0cec1a9833d0342319219ec8891fe62294456850911262ebc36142679fe6229411e88ad110201dc24981d1209e3e04994851b112622d403a805900f2226c27384bb1c6901de31e8ff300aa01dc13e8355213908f611e88b51fe62294317870300b2015419e887506aa192c12e826710da09a410b8adf15350cf611e88b51fe622942db80770c9e01e42f780591102074471d423d847a240c444423d9fe622943dc849311020744831807500e6016419e85471c6621f42179121034208f42ae476da0ca1c32362c6c512b10eae76a816302c2148c31f861f0aa21ba42ea8219075622645f18c5882cb041c60481648ec74f5473f475d9bb236cc0b68e8e8b6716cc52644259ac2109237ac6370de91d56108832d113e0c223a2cf371e191bd636281d10f55196604d85748c3b029c056d489015915ce3de885d0cf515b609f80db12bd15965a78b7d0cb10ebe07180ef08aa18fc042808719720ebc4a444f78c9a2472255cdc91b52) (ReplayFast.packedGroup 6 0x4c6403442bf800e419c663418181d220aa09ec13d19ce01a41b18e6f0302050698c8dae827b01a407191df105620b488e8ca31cfa153c2a68d2f1cee39ec1f7813d05be14745b88dae815729a4738406980d23dfc6e780ab0b16117441740ab80d2486c0a08e750842050473a82bf1cf608ec6e780690b32017492080aa857f050473a92b11b5e373c0b4842119cd05062c58069248239ec1dc8dcf00a601a42cc921b015734bc0558e7a823b396c0f782be8157373c01e81411e5a396c6e7814103360bac21c40699b9e1664242849f094e39ec73a814100a60ee488e8d2f007a04742e28ca3015601a423c42bf8822381a055ce7b0772014c6e781410a5620bc29c8e7d0156106c2fb8ce707be0fe49808e710ea61f1c15f40ab905e106c05545f79cb634bc01e8e7b0bf63a049f881f722c1171624f8e7b094e39d46e785990b8a20bc29c841b1cfa339c99f81691b5d171673d83b91b9e050424287ea8adb13a46d7411d893e373c08e882f214a11766d781690ad90476242849f094e39d473d83b9223a0524358845d09f2047222ecd2f1b9e39ec73e853908ba40222ccc0dd019e15d673b856d8836339a11dc3c3040b104c73b40ab99ce373c72d800302d22eac3b18daf015638b411d8103253e39ec67381f31b9e04fc58c8e7507720dfa055c103253e39ec6e78003012602ac01d81f301b6403c58c8e750e9e08143a9852b105e4c0405783df05662534a378f1e8ad3106c282c17f1cfd10ee06791df19cd104672d81e903ee38b45538e8087c3014c02e8397884239d21c7c57d29f50e261dc83bf1cea0e0c738434587120d141b68e5a8713080407e80ff1e0e093c126846a868b0b8c01580330c9648e216fc7ed23190b7617a91f705890afe1be83b5071102d627f86270d5a0e5c90f900108221024a9e80ed016a0f6415f802d0bde13849e1811708f90a5e2528574840b014c1dc856c83ff00d41a241ad870610548e592eb035a15420b1c209081d03ae1279344800f058c50482dd0926084c0f0820501d6001c51c829713ee011c7e0885303fe28ec348877f288507fe14b816314120b74249821303c2047416f89f7008e1ef47df8327040a1b4435882f922421bcc0ff85ad0e2a318451b42df852e0b7424981631412533c7e08853040a078407580071472183c3bf870c85bb07848378205852e289c0f081631412001c51c80eb0a4e415c27989f705ba28ec3488205288628dc42386cf1dd6439440a849285bb04740f0800711e628e214bcf4703c327dc0038a39147e18c40b18a090bee03aa08ec9b502c628244f180eb0d32047453280071472183c108937f13ed058e0038a3901d627dc05f81e102c6278c34c892d120628fa0b1c0bf052e058c51381e1136a02fc4fb8007147203ac31894a9125a0d3442e86770d2e443c17c8f370b9628d42498f0d096e29f451b4297920e28fa0b1c0bf0d9a07844da80eb0d46215439586030532278c14b9299070e18a451a838f006e058c76a4297852e02fc36686030d4615a214bc0bf0d9a180c351872b0dc2046484d8d5c83c313cc76b8a2703c2415c51f41e189e626d40038a3901d61c74a5488590e763b3c4f1910f09de056c0f0421f8d4600a429a41e1817e0b7c4fb40bf936a27dc51d86bb01d61a440038a39017e124c88789e305ce3b3c144884d108e3fec3f88eb726d24eec2d68a3722a2289c09294a905ba4ed451f40bf93ee28ec35d80eb0d22001c51c860f04da121c51b80bf0692078451f8705284231342cc85ad0dbd07863678602817f03ac0038a391476121c51b826d0c661aec307811d13c60f841738ecf26e20a243ca884f109a211c47285ad0b8e17143f98ffb1d6e1b7c32b8f7908761a9c51f4007800e07842494007817e28240038a3f023a03ac3dc906f154a04820f0c007147e07848fe8a3683c302fc5048007147e27dc31e811d03c2149451341e1867e2a9436140bf800e28fc29391fe800f078414b8a3b000e278c05f945522c502fe07588590e763b3c4da4007800e2824198910f092627dc7bc88590e76087c0758a3b0d221c7405f84f309fe41c450c421f8e3a27dc7bc8293147603ac51b87ff146a1abc02a86d483c3001c0f08a08800f0c1400386d7068e03ac10f8a270a2a1afc39188591d961cec4b189b4843f28ec36686a31276346403d8967060216b451b868b108907860f0850d0a2a141451341e193ee0d3436086d7043e124c31c86db22961c3c42e885b0cfa0a1c1448fbf0fca21542b589e3144e1b2c17c8331024a172c24c8a3703c21e9c6b483b9211e1fba10fc0eb0c82443c13e8a8b0d062b641a889e323be188c51a8a19136a008c0dd8e091bf2322410f83e90c6a28dc21089948e1f0d3436086db2296216c7fd8fb112e2442c51346db839607448208a3687ff148c28242df947e124c7bc885f0ee60ffc36b829f2612282404d8855144e145409293130326033c16f8a370d96180a16fcf7910b63fec36088ef03a2266416f45998e0601f427989f7017e0be436585990c0628e450486310bef2b344da45998d96174481840bf93ee1b0444a8a3b000e1a44198910f03b613bc24983ff144e056c31c8f790a2a4c4c092885b10be06543f287f10ee6029c2fb8193096e02fc64884970db6066c2cc877c8df7285c98989f28dbf2be450c46818fe2)) (q (ReplayFast.packedGroup 6 0x39c47408e7523961dac20a8ae9035a38b416b82d51cde396c2c487211755014e0008e7b002a35f40058d2f01ee013c245848d1cea014c956820480a700546be800b1a5e03dc098810d0ed21f5c0008e7b091a39d4245848500da132436b80531b9e01fc72d93f103e607a47228e2d0f6604ac123879080ff078c03f8e8101eb07d41b68e4480ff054c00a8d7d001634bc07b81310e420f3c73b8421089a339c651817b04ae04f2029c195000239ec00a8d7d091a39d424584211755000604a80011b9e014c29580151afa002c6978131007a013c5d5816702e236bc7378403000603d479680011b9e00546be807f1cee05cc73f8bab076e0e5a07ac1e703da38b45938e068003025429580151afa002c6978131007a013c0aa85570a9a154c73b8e7f1cfa4f4c0bf818b01c636bc73789c923be100c12d8ca3000638b406c83ef0002079c9d18e71076e0f1473a8e8123824b4472d8e070566003a04ac0951cfe00546be80f502e6373a07ac0f5012a04de00a93d2812b025473b80151afa002c69780f7026205040a1817502aa27245838ce71946095c09b41758286050404a8e77002a35f40058d2f01ee04c401e8dcf17564d140018421021a39d43b2875103ce07b45384143802a35f46d7814302ce373a0a1cdaf0282025473b80151afa002c69780f70262013c0bd817d19ce39bc070836506c6328c21080031cb6036473a81f32ae9050600a8d7d028205540ba8daf02f6050a0bac14102aa2c1c65184e91cfa00546be800b1a5e03dc098810d0eca1f2404a8e7701b20554027825719ce038c2108e75076e2af48e38e7103c60f4c04741439526339a0a0c0951cee00545d580151afa002c6978dcf01ba08d407b8131009e04343b2876102e21e5c3bc8e6f0336094412d80031c5a079ca1b843d04e904f62b68e7c826f13a473e4133802a35f420d89c9083a39fc12c809d831639ba04acb1b00ff373c00a8d7d175605cc20d8e7e801704cc0058e7701e201fa00dce811e4238b2005c00b1b5e04cc00d80e319ce00540bd8d7c8037006c099814d08de02542a681a0812b002c276401b803600546be800b1b5e04cc04e8504803739ec1e180151afa04dc0058daf086204cc0a6804f1cfa331c00d8ca300760fbc06c92df0ea61d647fc87470faa078c223808f098a132424685c71cea0f3c740401b801636bc00a8d7d23be05ec673400b8266002c9878ca28017002c07f8133028252240ba8ce701a62c042a68e7b078600546be81370a56025473e86b1029a013c01d83ef003639d409e83c908f504f604781e32745002e0998141012a39f4a4486b1053e007400a8d7d010e032c07780e301d2000c6738ca300760fbc09e84730a9a39c428183bd0dae0be472d813503e6002a09ec431002a35f40278e7b198e04dc1e1801b1cea3f2c1d8813d274505060998e7f01fe522400a8d7d0312339c0718174812b11bc00a809509d2122a04ac1331dde11dc7388c7119460fb400e84ff142d0076099814d002a35f424281811ce2007473d8137012a5224358847b0bd6328c0a18e7701b205042958bc6828304cc0a6809503020074a4486b108f6050c73b85eb194600546be8e7b026e39c424281a101c6339c0a084e91cfd050e2aa9066828303342988bc6812b00546be8daf0a0a36bc0c08e71003a39ec1df80151afa04dc2428133028614ac26281410fd2328c7f880948287050c6d7401d830239c411d849b1cea0df423a855f093a132c00a8d7d0f1e1bf41588e071cb604d40f78133002a35f4027820d18e239dc00e8ca28477132c099823b01ea339a11dce7f002a4f420c0c4771dad050e09980151afa05ec58080e319cd025604a854f0a9239dc73e83ef01b202c20a0c13301d2145c5804133802a35f46e78133030104f60fa81e71d02167c7164133826613a409e41339cfa04f46e78015026614ec73b841b175504ce003813d002a35f46e781330a56014c27c8e7d0282328c0a184730a9639c473b83bd25964b520a1c5610836050a0c0c1671b5d050e00a8baa828300548ef8baa827b00546be8dcf02e639fa082c2dd011d014e06e80531ced03e606a843b194501a62c88e2c80a703540678ca319ce112c8b6401580a6373c00a8e7f27aa05b46d790a51139014e88e805322e2121473d80691cee0f0c00a8e7f0a6234bc98c891f1b5d01be20b8e7480d301a4078882c80d3050400a855528c9014e88084cb028e419c00a9101094639d473b83b72632014c25284851e8644740828d2f007a03e41b2800301be11c473880650f8a0d8c72d8069027601ba07cce7f1b5e061473740f581c62c5a00ac58b002901a672d81e903e607bc7168e45068a381a00ac01500d2328c06680d90ae902ae20d8e7680d30054034814703020afc8ef854f19ce034c73b40159cf602ac651911d05d636bc69780f9027a396c0a180f51cea014c1dc91c703e607bc08e8e451c0e39c46218571002903d61758daf01f201a4074813d1cb6050c0a38421047601748e381e303ee22c474040ab827a396c73d814305d636bc0348147015639d4253823b260e490407a8d2f082639dc16f83ed1ce20f8408e91c6815704f472d8e7b02860ee401d805301563e843b282eb1b5e463488e8d2e81570bac6d78095027a396c034814703e607dc08e8e451d0202ac2168e7685d7) (q (ReplayFast.packedGroup 6 0x48e41908cef1c164c3c653938f019a003a029d31901550096034827d0172027400d836b01de0db41b281a11f06051c0298083004a1b5c7a28fc90002397403282a30b3a01ac32c408386d63bdc2e1935c804b0dac01280d100fd0096029801b1f0601a413e83651e8a3f2406b802480a703bc00d81a1028e2c5c034827901720dac1b683650df2014c05d8ef701060b1c0128689296a035e0358a1081070dac1b6836513d609cc041923905a102ee62188cf017501a600d806901720db41b28e5d06d6002c24980b9013a006c1b5836d06ca036406b82a3156a0a8c07a8ab91f923bec8838a0c81eb1b0428980f51c6601940e891711ed6283207ac26903961d5c355883b1c1600c40d1820f21ce06f46c29189125d036604e82a30276124c05c836501b203d407c87570d56382c01881ef21ce361449787670f6a0bcc0ae8a7281f30a8c09d8e3300ca07a40e8931922e236cc40c87670f6a0bcc0ae8f6b15a103d67e48efb00ca14a48b840d981720dac1b6836501af07ec063806480d343f4354806881a30dac1b6897f0a8e346a05cc36b01de0db41b280d101ae02e406c90e7005603247138ce5047e124a06cc36506da0dac06880d701722b1c6bb40b98d563bec91b8fc9062a02e206bc36b001603441b5836d01b2031c06b40d981a202741b680d9054e380491c8f491c4e00c416b90e71aed03661b6836b01b2035e6bb82d71c4e093c0c38ce481a302741b5836d06ca0b4c06880250546036406b82c1246e3e4487a8f49261e26446b3822d18f9035e1b6836b01a2027401282a301b209f4169801b01ae41bc3dc8ef90d120b1c4f5833f156a2adc559802f1fa5035e012809d0546035c1b6836b1221036698c9171018e3e4483780d7869a0cfc55c40d18692124a04ec09d003603bc416409d86ca34cc681836d14d501be1a7834915dd01a61b58fad181501960348d8480a7397474586d91d21006e1b2806500a652240ce811901de006c01580c9075211aa029c05306d6141c032807e80a7014c26984d9033a03bc0378163044101be1b2836b0036014c26984d9033a302c27d83a300de0c72029c36b0a0e01940ce836500a6522408c8101063e01fa029c36d041241f4100836b0a0e0194077836500fe02740058053261e30c205dc08313d502ae18f829b21cd027639790f91629020e47a896480ff09cc005406589f201fc032816480ff03bc0e2804480df13e47c5406985aa38ca032c0ef033a058c032847300d244741b5836509a62494077819d16ca0db437c8ae51cba3a2c6c28e331d222ff436c89fe80d303bc0ce816306da019423986f906d6141c00d8365131a0e540348873058a180c69a809b001601ae64a8d09183901a600d80ef06ca20f49b290d7005a29e488e80c908d501961b5836d05862d5461a839509a5006e27c819d067a1364032806908ae01ac00d4069833a0cf426c8069089e1562034d17300d20d941b58065271209f403f806f0002087460e819d067a09e4077836d0a1a153c04182d90819020e46f826902c62cb41ca8c4f06b62e4c0dc407f86ca1482037c19d067a1364077836d29621be40b1808280370e4400d406b88ae189c1c9840880d30dac283406586d6141c01280650a8e0dac1b6836504e648dc84c8f9121ea3d24054930f00a5019613c836b01de0db41b2802504e648dc84c8f9121ea3d243428689261e1394029c5a700a601944d689ab137a0d34a0a4065865e4e3c1a689da80a726fc500834d271d00961b5800a8037102c55f8024802b1b34683400b8036000407c8dce8003006c000800b002a339c06980cd01a239dc6518e4500a601ac05d847c80a704dc00ad1df0036328c06b8e4501b239dc00a8d7d083639fc1b2809c803700546be800b1a5e03dc098810d000239ec00a8d7d00d2123473a805300ca39dc2988e7f0786002c6978131007a013c3b28fa10036396c44b81e903e607dc7038e2d1c8a3a040d38c39083e0e3c1238550803700546be804f001634bc01e8131000239ec0328e7707861d947d08069091a39d42428053105e0db400181f503ce006a034c0011cf6014c0328e77078620bc0348ce7002a35f40058d2f01ee04c402791c700de1d7c3b4876b0fae2ba4263818705d245ba037c0151afa002c8cb8d2e80cb01a400a80011cf635f40378e75091a002c69780f5175603c407b8131009e471c03f8e7101560192037c069002a01ba07ac069000239ec00a83b91cea01be20993d280d3014c0008e7b00d239fc2988e7701ea0ee403740f5800239ec02980691cfe14c473b852d1cfa14cc6e78015091614ac6be8417083a39d425780f5074a0e7c032858f06f639c41fc8425248e15a430f81331b5d03d600a8d7d001634bc07b8131015747143e7407f87a204f2034c0011cf601a41e180aa80d3014c00084211cea106c73b882f198e13a407180011cf600546be848d001634bc098803d009e36bc8ef8ca300fe050404683d502563a04064802d01ea1ce43e681d900d20e9207ac0f50239050603f800b1a5e00546be8947027b078c08e8153011d04ae11a80151afa002c69780f7026200f402783d51d021244722836d04a2093c08e84a11cdd01fe00a8d7d001634bc0988e7107da0b7a029c053000239ec00a8d7d001634bc07b8131201204341e183bf078e0ee41c4875f1cee) (ReplayFast.packedGroup 6 0x1c08380fb014a27bc27f89df220a211c75b80f4821b3bbc00380fb020e1a4405289ef0d6a043476b84ad09e6279c4be9443296616dc42785310fb10436777800701f6041c34886d7014a27bc4f084bb0a1e24fc8a284f513ca3e344ef410793da3d042808107243a27a2083c0a513de001c76b89e10a1e03ec25d9413228a21644f28ecb0e360c9c19989dd13560844277815b299503ee4f580fb0b8627b207dc0a513de03ec76b89e10d7e145408689e92952217442d885910be3adc3ed87f31ff61cec39e8eef000e043c4ef843709ea41cc29f86790972041a087c0fb13d61c0c08689e91dde001c27786a3014a27bc76b89e129522174809860f0c6203e407b88db13ca0c9c30e8f8509060e1c98b89e70d96087c139410d9dde27ac050800701f63b5c4f089df09ea276c096949c81f727ac05289ef09e6170c4f680fb0c7e13e400384ff13be186408489e10d7e143c00792d713b6279434b94a082131a8c29186cd1daa21542678c051312263c2f385d9085103ee77789eb0b8627b44f480a513de13cc00384ff13be10dc07d885d10b6216442f8eb70fb61fcc7fd873b0e7a47e483986730cf2144c08383c70a7d041e05289ef23f218c453181f5086e21dc43d85130c22150c1fa8b9913b60d348ac40fb800e02944f7949713c212b44f380f58e923eca052c9db23fa20e44f380fb13d21c74782834913d602942db80f513b903ee77489e11926276c4f581251dde001c25d8527289e14446ca92ab1d5503e634b869113ca27ac07bc5df09c2422a052c9eb13de02942db80f6814b27bc05280f79082279a052c9db13de27ac4a789ed014a121c4d540a58d22183c1a9862f10ee21ec0db84930da241d487a8357014a2784017850d064e056c4d58e8b0f2a540c13884bf0976130413788471e5a1dbc76c40a5a1ea276c193942f28ed01fe1e585e30cdd017e19c807e80a718fc052402785f2003c02983790176009c2718c93046a0d641608293029a0c8c8338c7480a708d417c8331001e014c33786f9001e324c1ac837700be2c6a029c331064e16b42ec85d11926170c029897b01f203dc56d82e481f32854501825514a1014e07d80f900a6324c0f080a1144a18e44f9810d10b21cec00785c31446065431f92d7143643742798ed709de056c37d4053992603ec0f080f9046a003c0838a1513e20d645028639021a0ddc42e82ff06023efc22c80530cdd041e649810701422892083c113192607842e185130142288c4ef9375136103ee07c8c9309c6116c0a78a17144a281428a86bf069e18e4089872713e6277c42d812505123fec170884b0396410450e40f9801e03e43378453001e03e43378431046a324c2d585c303c203ec083863902122804527810d0d96410442d88d303963fec4f68289021e3ec451841098c72144c007861909ea535476d885910be065439d873d2ac241c429f83270d1e1a6425b855d12ce279a083cc9314a21b2c82080d90ad503ee00780fb0c7e4b5a07dc6370b1e324c0f0800f01f219bca9c82350b56170c07d8107021a216c42c8ffb0e7618fc22884550aa2049c30586f9162e0ddc1bc8359064e0cc4267956114620b3c4f641078c6e324c07c8a151492170c6498a5d001e19bc2288455024e270437c820f162e0fa408989ee81f308d464985ab0b8616b42ec85d101f2041c0f080fb021218dc630880d10b62704086c5131de504265288a4f1482144c360861909ea0aaa083c5d1046a042408389b88213138c649800f06b20ddc37781a8820f116c27185ad046a324c2d58113135626b41d685e481f317642d68235192616ac2e1820f01f2138c0848639020e04344f88a0113f2044c1f489da820f17442ec800f0b86290452783e913ce041c5064113801e041a086c63903a23184408873f29b60912084c20f0ba21764649800f0b86294450a8a5d149218dc1f489ef020f0cc42ae40f98ba217642d68235192616ac2e181e101f603e4288851307fe28ca07dca03140227e446389fa81f3170c07c80fb14ba20a452740fb89ea03ec5288a410d2e17c207dc63718c2202c40688010e76216c88c8ef313de29249c2812281f303ec50a40f79402293c07ac28f042618dc0e88c610f4a509a029c5ad0ba22bda007c0a1001d00ce07b8108801f0a0c140800f0066014a03dc68512b500ce04580f500f600041418281001e027494b86f902b217641cc8033025d03d603d82830502003c13e9241013a1be4330878d0cb6044c05280f50f060adc13380ba81eb00045a84053813a014a06cc685035d035e211824a81a31a5414640cd8d26215a05dc37100020dca05cc6a3153902ae41a8ce4813b137c270808e801f0a0c09385e3013a0e8c180836106ce003c91b831d06421a1434481070ce232d42a2400f85f20d9c007409d85061144093407b8506346409385e300f5003e2e1807e80030dac7d580ab017202741b58001001e02ec066409d86da02740a682c0819b003c4ed40bb865e26b205cc00f140102ae1b58001001e020a04ec6b106d60db41b29237221e435c1498925058a302c3929364810727c4500832d135901a64f889db06562802032ca7f14b5014e3c686f880372a54747400f801e053400d913e804b2fec664400f813a0dac1b6836501720094160923700a6000472e8c031b0a3324a4786ab049e))))) (q (q (q (ReplayFast.packedGroup 6 0x344c2c24029852605f401b810501e2118c07680e701e6488c191900f079a13a4003800b0e6200a40a1410582fa0a4c08282dd08a6419a082c17d052600dc191900f0d62058c04783d1079612bc274847a806f05f414986b10436086408280f302a61c9404781c31a260b14165803706c203fc88b410585261814300817d02fe060408280f106c6023c68e9538820b1814149817d0c021ac479c81810da6061c0428104830f1814149860104320604358821b02ca058c22c953906f24aec0c382cb0baa25da0c3c6b1057a2aa4240418187b219a2082c29302fa04120bfc17d02fe13ec833837482ff05f404291a10342135c05d417d85ee02ec0be82170f560c6c17b82c1028a05345a8417d85260c8c17b82c1029a15e43cd417b85260c8c8528145100905960b282fd100a0534089416585f205940b1851b0df10596078811282c70a4c0b1910307ae0a4c0b182c702ae0b2c101808f01e21f7c27d86b109ce157c14b83cc82c70a4c358815102c611bc0b284fb15d6157c2754175843608643064165852640dc16e4163a06e044a0a9c207124104ee00c8a24820300041b4819f06c604042d580b302ca0d8c1b4800102a604ea080c36900160d8c0cf800102c648dc0b280a5020234cc15388431c15059691b93890526124c88994fd0471058e1b4800b0002000c1b1816305f207241138ca725c64c3c8ef802b214611aa0b1c50700bd057e69982a71c1502ce40480b282b3085c9cf414f84ba08e424940918122117a0a3c8550d92029a0a1c019137e13d44d841418002000a09dc217114600041b183030b8604ec9cf821700bd04ee18185c30276017a09ec1d91e66247209dc00106c648dc0ec81dd042e098c07183a7011d04de31d8406826742ac5f1808716f50406787909b02020c7a096c1510502159c14188e902bd04ae0ac8103056d045626884cd047903e6140828305ee103c33340f7801e0dda07ac80501830a8c052408189c622142318461024d006677790770a46006407a89bb000e0bec4e0863120d226fc27f811d136e1a5c56d8fa302b626cc49f949711b6217442d83271f7e1fcc3f88081137a03dc02f80c105f215ac35289ad0176311c38f8803262503de00c84ff023a26dca4b885b0fe202044de885d0fe63e8c0ad821f0d9626b44dc93130a76016a00cc01901eb13fc07a4029845e089c00140199dde006407b800b05f643ec7d1815b20ee143427f812b0052307413980f9021e020c7be885d10b23efc3f98ecb018215ac04d8ae51341030687d827301061b043188fa30d121b2c881835b022a16bc2c9936b00b63f141cd849308624d42014c12b05f643ec0038fa302b641dc2868029018221542b586b30d9604b452e85a71406294434b9099179e1ff4249412d888a3e6442e88591e6e1cec0968a01149e42641a68f0d092504b63188613065e1a5c86e80a50f7e16bc4fd910f2626124c29d82a4825743ec17d84ff023a29244958029018221542b590990b5627e415d86cb092621743a28a40823b24a4313858c821f28441968a5881f31ad40e69412818343ec17d800b01f2184c7d1815b20ee143427f80290c060304359811d1492296c03286dd104e4264087411d8c061acc0058613000e18c47cc885d10b23cdc39d811d0256426424985ab13f209b41528f0d000610c45208001131a27449548caa825718c435986130d2e218c86e87bf17264264369849313fe1114152853b2625047652c81cd148d03e617d90770a1a13fc05285a704e60cbc318802914b20304a098a4710c6217207bc01909fe0bec07c80f720d20bec27f80f9064e3e8c0ad90770a1a0ce42f08613192a04ac31883f10232047207bc3270c26001c17d8fa302b641dc28684ff01ee170c19c812b0c6206344b48859025a3b2c31594cd14260464505412d90aa0ad4370412b94ba29245018a150d2e0a3c18740f9866600a40608327000e41dc07c8a4914ba416c427884d20263efc3f8812b14b602042918a328257087c3658a0314a24dac4ae8493221e029207cc02901820c9c309800720ee1434318812b10aa087c22286b30d96525c42e885920261cec0968a4711b63b3c19880f8825b18c41938119149e0cc44ae80a4825718c401480c1064e184c00390770a1a04742918631088a030ca4b885b0fe204640408a58823b291c9858a44818303dc41b401985f641dc27f8a571dae28b435f8019064e03045078333023a290c07b8f8c823b295430d8a570a1a1a5c9bb89fc8183295c7d1815b20ee1434868401985f6295c7d1815b20ee143487d8a5500323c745074019800e43ec27f8ed70016295430d82fb14ae28b435f88ab114e3e8c0ad90770a1a0f7c19780a50c06443c49484930b5627f45218639228e4c4c09285630d2e216c42f8b95226e3fec3b985390326172c060867d08d2119c1ee8fb1039e006208cc6171959043e4878492821b0d0414786c10e81041e7d989fa81f7435405a40f5901e4f32052c0fb020e1a447778007021a27a431f80f51dae2784052885b10b21fc439d8f4b220a16b44ef8623279a17fc59840a5814a27bc777800701ea3b5c4f0850f023103d605289ef1dde001c08380f513c2143c43d887701f61ad408684bb09e61a44866853f0a82043c08cd14d13b5043e348885b10b21fc439d9105088503d625689e71dde) (ReplayFast.packedGroup 6 0x23bc0dc41eb82ba06e20c8c62110b20cac0c7c67b1f6e3b220a4c349024a14440c88fb082830494288818e80df0874037410f844a08e2037c221064e01bc0a08003021e02ea09ac1e90269043e327951b01ca518438988790d620522037c141021e0d64110800306c208c4193810f00de184c52d849313fe06fc45788b30c620fc47bc8c4d041e0cbc42e89eb1e6e1fcc0fd93210482195c60380bd019e07ac1e28b9929d908c6193911d100a27ac19781be8443088432781410462000c4e882398122403c43c42318c9e000c112c9d1268a03944a08bf480df2a5c0378aae8443002c1ae8002821f0894249826d04421b3c18289ff021e16ca110c2210e6508961028a10844310bc001821d84da124a10dd0a5290e428a10ccde3295a3a32106c2310121082672e921b1b09081e1ba89c9047108162939214833f41cc767817c82af0b8c17380bb06620292017c02f0976144475540f9804e535a077c5af128a3d64468408782ae021c0a680ef033e139a077c46f02ae03a40788473081611d407780f905b2122437e82b3136103e60ab86e30d1211d407c846f08e603bc07880e908160b6450b866f143e10144f94157960201162a9804480db01b41518b2f098610e20a1c3db02ae023a023c0470285017e023805e821f011c08741ff808e3072035c04700d5020e023808280d3011c03441f3808e32520f6c04704e5079e023835a83c7011c2d341e1808e08720eec04711bd07660238a6480fb011c03e41cf808e29ca0e6c04713ad071602388b68387011c49c41bf808e29620dec047137d06e60238a00836f011c51841af808e284a0d6c047149d06a60238a22834f011c52a41a5808e22ea0cec04715c1064e0238a5c8317011c54c4189808e2bc20c3c047162506160238b2082f3011c19c416d808e297a0b5c047148d02de3ae87dd02f206146d0404b82d602dc0258ed5009905ae0b5816d02f206146cc416d9b9605b46d540b7808e02dc0c48187225e21a48898272830f061c0c4c0471f2209ca0c3c0b70096046c0c3899f016e012c88980c900561c5c42a812e830f011c24985ab014a21a48898a7300d22e8c4388ffd16dd05ae7368dad02d6373200fc331003d047627f811c826b013c09a8b368303143c04c417f9e6a090a0bec019136104ce7458e8f0a66376207fcd370a4e1b3c07f407f8176003c17f8301132a17441ba866f00fe04ca0bdc4f5003227ca008c0110b4502661a093631d9a1fea02bc5650132015c1c6417582b64c4a0b2c5e709e1058e5928496827304e40a9c3e51bc904e60c581791ab1019e98c91a500cd04ce078808e82634294089c2930591041610088f707e615e433183fd197503f60ab86ef168d03e607e813881a3005c39c406582621242023c019020a124c03280f9008e1ad4068946d014a26c408987871409044e91780d181a2019450f811301f216ec437411381f2011c0328a1f020a124c35a89b104da184c1a78c4c820b019402385c30032103400c80f9020a029402380650d6a0ccc836909914361a144f98fad05ce26c450f81bb0f31041688791f101a3011c03285c308190196032906d00ca41ac90e80d1008e1c742e181c881a3001c023851300ca189407c8105014a31fc0688a0f1ea2504c2d685c0820b2a0c03240d18366001c023851301f231fc507941310b6484c3ce832701a227c2032c1a51dde001c0528065020a011c07c922f0bd2148c51684bb17be27f2082c06501f202947778007008e487419a406581f2011c77780070d6a18c421b80650b763d3c8fc8387104e1fc420c84fc80cb3bbc00380f9014a011c2f48523088a12ec5ef89f8808f3cf44a79511142a03e402380a5020a170c4e08a4900ca0a2c19487290d35041690e951114ad011ea88946d14ae0cdc77b85c32a22253c50a80f9149214042f48fa50a4627040ad852f04221a043dd8047140503fe7748649289e2094099842b2a1e201a07cc94f0b86544452d8a11243a17a47d28fab14a614340ad8327066e0c2c05240e79c02384436c8e14811b143c25d94ae803f00a400f808d006e31d40bd82f704490236014801f110a039c14980370cde023463a832301f203fc0ed80a709d200a414986b10a6a166ca7140ff8052007c0898293006e31d4191866f0d6217b41ea83cf08f645dc88e85350daa13a425740f9805200dc337861f0b2e176a073c029006e31d41a98f28811b023404280e71295007e1498029006e19bc00f815108de044c35884eb0abe3bbc5a340e7811e14dc68e401f806e30940898293005231d4191866f0d620b1c165894b02ae023c00f82650abe0abc9158c8722fa06fc1c284b2803f00a401b8c751f36132c149866f058e055c08984f90526252c16586b100ea120c00f81ff233500de073811701f2039c88e8293058a0a0c089910f00521ac401b8323215604b44428153195602fa07cc28301ce00a414987090f6e0d8430086050746445c07c83cf01fe05d2073c2930d620b1c16587b705ee00de392883c8053443c3588037005205940b18293009a039c16382cb05ee0bd426b8105014e05f419191d9038601d4392940082fb2f8c0a9c4e90799041600083630cd63ca2073c45508a611440738117011d039e14980e681db0bdc17a808e81cf43f416e403785260d4c7cd91170176249470282f7011e)) (q (ReplayFast.packedGroup 6 0x9c0038061038a06940c981a702d6143c3189497055a217442d88590fb61fcc7fd8ecb03720d040598019035210dc4b691f914c6016402d83f50b7a16fc1368125032e2c940ea40a1805e0234108802700c202840c981a70c62031c077800700c202840c98027034e525c0ee802f0e0219d404682110c6221743fa80b503da51640dc40b5a92e216c3f2885d0fe61f6c0ee86310a1e06940e285710ce619dc36b829f05f203c424a84990e961a7425b84bd09720e043e48a7d071606b405a81a923f20fdc2dc874281e30be414f949710ba3efc28781c50ae219dc36b84850e9603c425b84bd0972123453e81ad27f2207c49e8271087e3102078d49710be1cf442d87e50a1e1ea42a040ef804e02840d3802f011a08440308193000e525c42c8ecb0cf202ca063c831037102ce27984ef02b60d1c18840a18cf200bc0468027000e0cb4050850f013202cc27984f5018e525c42c8ecb0e76482c2e940c78032287a059c90113f90286017808d004e018403c8a5701661d52046c027000e01840de89bb10d6219c4e086310c1e525c35f850f02fa217442d8859008e10dc3ed87f31ff61cec5c6896d127e240402c80730ca602344de83f50cf207b425b84bd097207d417c8a7d0f0a26b442581e6804f04840508027037a26f4084869709262b644db4027814219dc090800700c212140178027064e07fc035808303da143c040800f06821fec17c80030aba1a2436582272206079c063808720f231c41cd88fe804f018401780ef00be009c06d8697032606040dc40ef93fe060452d4027804e2b6424940db949206044fc40a18242001c030802f01e2124c08480db014203bc30d8a5b01f6280a06dc49302120184017806b065a036a084c12100c200bc0de89ad137a042401381ec81e30484003806101e206f44d689bd13822b4c3608ad90a1e2b6c023913681e309f40038061005e04ec19381ff00d6020c0f6832d0a1e020456c8fc70aba000c344816b10ba08a41119103202615dc580814d1f0616b40788518827700bc1088121000e0184077819300f2296c5018ad9051e0cfc33f40ef8a1e02640dc80ef0f262362090c00700c200bc36b81f3039201ac34888d9108e243407fc079283a280a03ec019033d01e603e813a80c31214017806101fe01e43dc88f3092602941a194ff037101e603c9519000d01e607f81b901fe018403c835513fe12ec2939057237613cc3d8407980c203fc0178493068627fc0bd8691097652cca2189fb109e190c3678079135903fe07f83552a32001c2888125005e0cfc24285271eda513a030c02f0242069c07f81b906aa09f483a8fc9037a14340308211017a3d1c3b84121836a124ca8c87b9090a00bc0d781f1010604820f8c9fd035f06d424987b9090a00bc19f8125035e294c3489509137506be1aa95190f7200bc09081af1b0906d611a80fe835f0c9c195804d0149067e27a8a2082cb1a640cf410d800e043427a93d702f9042628f8fc110a6218482d8f79149245e4512807d22bd02860c981bd037218e4a1a40818102028406d802f0212142489180a515b205ac649819303720d0400781bd02f2255443281b50b5a1bb43378b1b06f10426649819303720d0400780070a1e042405286a511a616b42e881bd035a165442e88591f7e3b2c40f936307360c9c13f8b170ab9042656c816b1926064c0dc83410d4606d40de40db9926064c0dc86c10926009c0528007005e144c0f6882081430284284912300bd028664980a101b6292430a8a03005e03ec249805f05f2234c3208485001e357413040fb804e08dc05240db9926280c007802f0d422b642ec940109261bcc4698a5105c6073c40e40a199260204003802f0a1e028407788591d961cec06d89f915b21764249811111a6452405240ef8d7e0d1c39140db8106416a050c0071f8e25ac42c80a51d961cec46995070bb202364db88d102f9020626d80812961018e242812512c100be1188063142a00bc507808d19262842046c063142a0874046851109761ae40178a0f00c628540d78619220a13d442888c90e7a16b429384f10a7e10c41f1866e811b018c1108a14805f018c50a81f10a4e00bc28486d11daa14d40b28a7901360a72017c063142a149c0468a11090a00ba046c0631e0a2852031c08d142206bc00c8a05220a211c75b851300c60236050808d03e2036c284848f0211036e046863f01de211c75b80db0e3a143c059872281df06bc0508a05011a23440218a0a8143028404640db811a07c435986bf0d7a142450684cf12850236507808d01b62842046c239035e023421b84f51615036e0778a0b0476283435e8631035e183c0f880fb140a036c28484cf0d9a1bc432c85ad0d32089206dc1af09ea10dc318860f110e220c2879497127e25b448083eb00b201cc42d86790d32065406d83270fe609a47fd80a50a160be4592836f28f627c211dc0ef141618c40d781f121aa1b2c2e78a0522a210dc27a85090a1e1afc3f0805881df06bc34b80ef141a12b42848019127e13d450240ef835e03bc11cc019140908c67778006844b262c83942219dd21422046c08d095a1122046ceef000e13d4046421d85f628120f5c1ad0b6e087424981eb035e16dc88783510c9a1ba4052860b044220fc9b481b884433efc3f982911fbe072c1348048843b) (q (ReplayFast.packedGroup 6 0x1c50180250b1613a46554061817e296c0528a0305ce00942c58a8080b302442748218806b00d400a80a300c2285201ac05902f1005600a8035005d00561b3835d06620054007827d014a001c249834f29aa397442c873b02ca06fc0ab81b8802b0cc4022850d06ba00041348327002a02fc0528073069a27f431881dd037201de98589fe80e701cc52981a713764ff48b1407392d218c40ee885d10b21fcc39d8a630cae05940d4843109fe01da00ac331008a14341b3835d000209a405b8217014a001c00a834d0d821fec42c873b02ca069c0ee8c4d00e616b4218807b00ee13a41924015864e27f40dc86310c1e1a6400a88db088900d6022803502ba0d1c286836706ba000413483271cba37642b991630fe621647658097011218c43e08099012a0244745815b0db20c342fa879e8133193c72e813f04d212d406b8e330c1601440f486570caa3f7c06e83c503ae1d340e1873881130c9c134850d06ba00041a38dd9012e458c42c873b011219e404c8ec320aa056c30580d7012102660d3827d0399025e1a385731e6e084c7728169048502268b188591d961ad419380890be60c242fc82112616069c13e816c806b02d40df80b5037a00041ae836701ee01142868327068e15cc6158dd91cba02d405182690422026401a819d0332025a01ac211068e15cc3c5940d0cda3ae47e0863110c200d204bc7f30f161bfc19382ef0f5e3fc40d386310c26298c9cc8097016100d601a8919030d02d60628347008a143419380b51f8219ec42c873b018e28ecab1817c818f0114286834703220c1402c80a4818b0d1c022850d064e333442c818e802b183c19384cf002a1be434785ad2a063d643cf40b793a2043a051c35d0c921cb404ec6d1040a009a04ac87925620242022c35d241a0112042c001016e1b9438940659b9237845928de6808b01141ae8001018d0116278800706ba41dc00091a5008a09dc0994045a01e46944a6857a806b292c2ca81848023021c02280010022055401382c1014a019483381a11f0643f406580e301d24404042835106be124c01a813d03822e0415983c118bd00d624980270d46440401a82990ade14d48ce89a3257e077c5ac800318be251c6454085804e01140aa81a101c643f47c18001010a0a648ce814f018a077a042c04502aa0684071802721fa000409e8001029d0196022850280230044a8c810080232c6c042850306d201940088155227e0214043836305f20bfc04e80e3014a053c2d5875701dd01961b187a1010a140a008c085010e055489f80fd06c600447e494b50d121b248d58ba517820f4c1b4869f01b100461b480850a060be404a823502aa44fc0018085010e03f41b182e30022097407182ff011e05641e98c7700ca073c1a6806880231b9c0aa913f01fa0d8c02f81fd246e3e4484c829b24863ccc09e80a3002101961048e871d2234cc027806481b30434165408581b21ac4042836902aa44fc07e8363012a04240888ee912f6037a088cd53222e43fc10340df82aa44fc001866f1d0e3a443ba818301be0f140fa89fd1b0a013c89f8003023e2c1c4608ca68213000c358866f1dd204247438e910eea060c06f83c503ea27f447c88fd1b0a047c84941098d62044488b8f290526157c15789c9268503660428155227e0d8c58b80e328c21bb4373814f01b223c2042c10906d2055489f836302420214071825d00be48dc09e4121821241bc1b480fd02aa44fc3378363096e048410181fd05fe3dac12f81590016161c03481cf03b20d347488775059a04da090c4d51751043610a939e82130d8c1b48155227e41bc07e866f0016443c04181e103fe0d343ba40fd8416055437780fd06c604248d383690606002c7e481db00d600ba084c20b02861bbc1d780fc81ff1a24373814681f73dfc6c940f18c8a0242077c15f0015036e17c83310175031613d80c509ed031e09c83e6816b214c4308ec88167201405240a199f214f467b4027804e142202cc0270a121b3405980a100b2023452b4059804e142436680a121ee00bc17c8059016a26b41088347037227f43078631170902d617c80270a1243dc36680a1010601660038513005e0d1c01385090d9a1ac4360909f016a217442c81e10fe63b2c02c93e3134101660de805902f902d6003909f10b23b2c9b1810d037902ce2679120814303e4040408d805e280c14780270a12023452d90f703261ac44e080790eaa2b94478408d83261ac40138509005e1a444e081ff04222364427884d108e3efc3f88eeb14060eaca148ae5226a294202cc63123f210dc27a85ad0dee016203ec1eb037d009e777802680c32704501819300b7296c3489508804f0184017808d00b6009c0c98a5b0d2203fa013c05b011a009c003802f01660cb4050869114a601f448040b380c207cc02dc02f011a0844013800700c2016c05981c5034a064c0d386bf0a1e18c4a4b885d10b6216479b87f31ff61f9476581b9051e0d04a2c883123da056c05a8493024a442416d81cb1f46031c0d481ad23f2298c2c8827102c5031e32386cb151216940b585ad0f7d02d64878f0d102e16b40d681cb15f502ce02d808d004e018401780a12a12280a050c32d11b2211c75b8007297a525c4fe405b811a001c030802f0142016c196869701b5016e05086790ce61b5c017808d0422) (ReplayFast.packedGroup 6 0x35645a6853b09d2364a029c7190cc6197432885790636539a027c013085e0d640008b51079a00346ac809718fa03540098067199600ac100835d06c20c6c02c8ff10ef2066c0278b4d014214ec21e828300a5013e079804e80b300045a8831b001a330404b8c7d002600ac1ae83612602013c00083cd198203cc1418b4d260610d4029c5a91b25013e1008285014215e46c6403f81ca0a140648053005a2c22019c0130eae00aa006c01300561d5c033800d03d200046328067001a07a400981f71c7600ac10080e5050a4d4c029400d807e0004033802b00663c7c00682d502ce31942018da4801b00040338ccb005600cc82e829f05da1ed49b2802d06c20d74621803f009e004c04b820102de016414280c9025a01a4424822f19f2198c01d800d1699016600080cb01ca03cca6e8059169900ce01f804f0026025c0008067199600ac100835d0016020c4e8898d050a2a1406580f3011200cc0b7822f169a01fc01d80930336016602c853b08de33ea049cccb0ef61df445492ff0fce1604678408985aa1d5c632408380260004033802b0506187c03482d50eae014c6324069807e013c00980970002019c665835d001600cc0348849010653740b7822f00fe00ec096929b19f201641e3933b0fcd020e01f801306ba002c217833b04d226b4197818b031205bc0b99147041e05fa034c28300a500fe00980970002019c665802b04020d8401f806901ca0a1404180890c3e014a044c0e50002417478f9365053e370c01681a303a60bb2041c1e901123c7c6e14069800200ac033806903d21d5c6e140698002320c01d884900d2377c66b8093009e00ac033835d001600cc68680831bce028c1e183bd1bc211cc6ed40a380761d0c94d8ff1053e4b845378dda810700046ef8c8319ae212401d806706c216b41e288a905e21d4c84a930108de303a034c04f00560804033835d00160d8400080f326760a146f381f7006634340968de1212a0f1c1784013812e00040338ccb00560d740058361046a09ec13e835104a6092412682510106028c009803f1906370c66b806903d20a7c1768b670f59004e4248ccb02de319c0558cdd007601a40f4829f079a0bb409a87ad0e9a004c20981d7073a33ca051c84900ba332c6ac8cc118fa35c401d81e9079a0dfc051852b0a96066c6c8877b0efa1d3c94a8d891b0e1a341c1933481470ecc20984651b120fec1da8d868107000404b8251049a09ec11a8067199600ac100835d06c2020c6608c7d1ae236340f4837f01430ecc1e183c5077a023c6c887e71b0e05442c085dc8107000404b8251109209341a8827d00ce332c015835d00160d84050803f0105028602e816f18ce02ac66e8cf7007627f403481e9053e4a6c21e94dc81334cec082409780020264050408983ee07a46f38dc30b9a07e201fc951180d00ae01f836106ba000401582c3058a0a54a2f8089223a301a044c35d06c200fc16282930106002a01fc067000200ac6e0835d00160a84052402b80ce0d74005802b054202941ae8361058a0a4c217808906b20d741b082c505260b0c04b802b00ce002c000825101460cf488e88fb076600fa044c35d06c2045c161403f80ba07bc01f813f0e86022411740a384a20d741b080010c0e0b0a04bc09708060264154841b09e1025e00088491696019c015835d00160a842178091012e02869a38b50812f0d8408980a481230d64129840081131e047f882a1045a3c4c057402b80ce0d740058361000202246f98051005609f4128809119b605bc0548d67011605140a58d170142384401e82a302063dfc0bb8b251c2638542548b1914ce3f3c7a2402b811237cc0338c13085e0d6405882830056336c04b8001003e019c1ae800b223a028a050c0a119b500ae3278051080602643c480c91b46323c707802b02ce00ec6b3917b1e863842058c9d10152336c07284030192368c01581670252359a054c16f1ace403c050c1691b4502261ae824d0d5600c404491d90806336c05089d10252025a050c35d049a1aac04491d90806336c000809100620d840fd80670016003c05489eb0546028468b40a982de359c88e8f431a2e384407382a30cca383c29e8438811309340444091819e024404c8cda8147030468b40a1a23a025e0b78d668123370406a8c8e811310bc1ac406786c2019c64e80011b920244044809919ca05a46d492b1012d026612880e0812f0d8473180011b92025c04480910806339427480cf1cca14e40cd877b1ff2040c7bf911d163212146958e5f07721102033c3610002372403380910112162c5408e630a72399420d8ce502d213a46d440899b92399c25581770111019e1b0800100ce02466bb8dc929da059c2018da880cf0d841ae800b0002372406a809703361de47f88091045a380410087770eb61df401d842f223a30d404c880524723d248618e27006247640508067000d02860978b190952397c29a8c790afe39a204cc3590dd608d48c28ce4812f304488e8c0081234a0c0578da9012602262018ce480ff32bc6864073a83243fc8184061817600541bb40598142335a025d21b2a29011691b80bb00fe490a01ac34d06922982012c04b268a0dd200ac015014601141b3835d000200d4198802500f20162012c0d70c0200945fa94f9064a162c39a80a908360182012c0eb0836)))) (q (q (ReplayFast.packedGroup 6 0xbe4009404580c2086c022400980123ba40c983ff095a01f2004c3ff001201dc02f8ee9011901de7778007040a296c00c8079144a10dc63584ad14a100263078eef000e144c00480a5005a02244de832f26ee01da044c6310c1e2e34985832f0055002677780070a260fc47cc885d10b23efc3f9873b0012443c0ed8019092601bc8828687143901be03789bc801318c438e802f00120722041c95714050146289909f020d006e00d8002808301040288413006500f604e80830c0600f42928026810b00b43834083840a017a03bc6310c1e01da03fcd591b2a14cc6c8404f804e1b3403f40459bc6364c0b88e8c8037124c13681bc800b003c1a8801b000900a6014800f009e01d200dc0450035020607c801a80ff020400d401f803e006a038ccb1003501b6335801a804b009400d40298052006a035c0f7003501a61a5801a80ab015400d406795b2006a007c00f00350016002801a80cb197c00d40438086006a031c58300350176545801a80b3309400d40538d6e006a028c9950035013e9e7801a808f176400d40418ba2006a01fc63f003500f631e801a8077187c00d403788aa006a01ac451003500ce337801a805b1a4434c89ea8057011c0034025866200a200ec46d0325006e00c802d040a08c41828af3003a069c00d8a530d2227f452b8a1f09ea0d34898401d834e29dc0d3811d15b5006e777802d003a00b4019802b006e0094189801b0172018400880ac803700b4012831300563dfc2d4802d060a2bcc4fe815306d2006a012c0370d961a24016802b120600cc84c802500223e0ca4489c9252e18746b084ff0b524ce42134025804a003401680370d1242643658a4b02c200ac01986a3060a2bcc01a85a900761b9c84d85a121fe12046b08b0e80771e6c016403581fe1e6a012c02d006e1a2484c89fd00563dfc481830515e600d401285a901fe0182012c02503620d3452b4035806e1a240168033246e1a8c18e85850c024e5c0e3909912060c14579802b13fa00040089489261e18742d48987006a245a01bc02d0ad60c644fe802b1efe240c1828af3006e16a452b834d1b0604945164037805a087c4fe802b1efe069c5168007143e049427a8d92806700ac516802d040a295c016910f092600b430186cb221e24dc359830515e627f41a6872710b63fec42e8fbf024a292c091875700564c7c92082f9053e1b5c0e88c610d8a212c6b68d69077619f42d4908f0b9613bc6c987ef0a7205d2018c1250a22018c6c28e8f1bb23dfc23f8db2805b009c015c9fd0a463ba4015826b1dd200ac5508eef095a292c76a90770d9a1a8c2b584cf131208ac378868b050e046c83f839b0b5a253437a93bf1ebe2ab2015ced709e612b483b8ee900561b34016856a8057069c52986911496295c0d38a77005500b614d86cd0a463c9c7c388d700e1004e00983788057069c3838f73108e0d1c75b83a080430254389401d89de16a42784017836e04940dc400f850200040078367002a137444286630cba13ec00b812b022e0c5c0bc4017801e51e400a400f801e00341408283002e008405d4017802e00340008bf48027003405d400f8026003c0068cbd0175005e0068017265200041b9801304fa02942498f0f0016017c0f192371e920d3c0774017801a00040138205002e007401580a7110a156c20d820c805700342748084803b0034009800f050200044934017801a009c19086050c0209f400080f080271ac40078283001a000405d803701da004c0f283d1004e1204994802f004e01ac00e4013800200dc0098115004d004e00680bb0026000401b800f000e009c017882f0a5201aa009c00109ba135c442400d801a00ac217835d06c2004c2da802d0dd644744028f48802700ac006835d06c200cc000835d0016019c0068017085e0d84009911d06b203d4686401386ba002c03380170026042c151842f06ba0d840598358802700340188013223a34f2018c067001a00ac4a881e9223a347a009c03102ee05a40678067027e00340098d051a82040c7bf8b19090a34ec1dc803b03361f443be403b8a7213a469f4017805600341ae8361002e00ce0a58f43013e00fa00bc02b04020d841ae800d223a30d42b8827d046a00c44a88067000200cc6868d1f1a7a05a40bb81e91a0a35048078f7f094e12a404584851a76299c1dc8fcf0bde350c2c886d9002e204c2e440338002003488e806700820d74018827d04a6092401d802b04020d8461a823500ba254401e80331bc238d40b4817703d236dc755900f1efe129c254808b090a3a645338fcf0bde3ab41dd80d08067002c151803d223a010402e8b250066013c0f48e3b0afa1542027c2a300da2d72019c03d0082370c03281e90b0200cc6ed403b819e034c42484011bbd00c6015800d12a20804033835d001610bc1b0800119ae337409f81e900620d4488e8c35196e0a8c0278cf9007621240488b4a809f1ab40c1403180ce00ac006895119ba07a40008cd7027e08041ae800b085e0d84027911d06b230d465b880505463d2401d80311e8633e2027c84901322d2a01fc0311e9100ee01e805d164a33fc2c08cf100670efc5ae4013a23a00360158201002600fc033800d006635c40f480510002356404b8c7d01aa00ec0098ccb005633045a8804f0e863cb47f8852b26020f7c0298b51079a) (ReplayFast.packedGroup 5 0x26b2008c003000e1a44015870b108e3adc84f89ac801b0d4402440098462000c28980010e3a0024006804f005e20241f8872310b233340e4400d935a000c30d800d014a3b3c4238eb7095a0142006c3050006144c00086b10102026c887818d06620fc44ff913509264f6c67189fb09ea1ffc4f9811d13f1002600185130002453442e88591d960024017800d014a02048878025092600640ed8011137a01a452640118572000c289834d23de338a006c0030017144c8a688590e760592004c00300020c140ae9507009e26f2001c001007a00241ff80010012013c04080a5000613cc00585ad008e29244b789c08017002c2b58001001e00cc5198a03009e0204052828909e61b2c528800d0df200440358351003a124c4268ffb1095003601b8035024d002e000800f00661a14344807b0de20bfc1808059006e023a004c00309f2001c2798001001e230c45f8a5b0d2213fc5129105109a21443f8873d0016009c51984bb1e96244c28885ad03ee14fc2a084310866018c00482e30a220a7c1498331009a0b04a74832308de04942748d8e8017002c0e4800b005e016c501400b94b6000c27c800709fe2894882884d0c3213cc4e0800d002a002c524401592de029414983310c061acc36e400d801612b4a9d400b80020152004c0830149000e76b80031dde01e2001ca331406049407d84ee800300240138eef000e002c3188445292e217442c8f370fe61cec01c81dd00360054279802b1d9e02948878331009a0634249826d298a000c32b80bd001a0004218802100ad006e004800b1dde001c222801b03720d34018401b8012006c013403980163bbc0038009088a009c01c81b9069a00c400dc351001a006a01cc009004e002c7778007088a00e4022834d00620d440068493000609b401540459dde001c0bd80398012009c0058eef000e1114a4b885f0ee6216439d885b1ff621747df8901127e00e41938679014a443c17c931f01b6124c0098087001a065489286f9000605244fd85ad04da2f4200ac00b1dde001ca4b88590e76143c004802703ba2e34042910f00dd002e0048027040a3bbc03c80770012009c102819314663bbc0038a03024a183c00c8a25086e002c3fc873b0e1a007419382f9263e0134009811720ce3632005ceef000e00240138205032628cc00c8a25086e270403b85110a860654005832700be1c42005ceef000e00240138205146614440c98a030032289421b8543032a14fc25b89c1024a002c2fe80150926085c1a8804500c2012c274807e80ef00240138205032628cc77780070a22296c03c80190bae289442884370e6d01868b38bf480bf)) (q (ReplayFast.packedGroup 4 0xa241ff8017001e00240c981b70a2a1afc01f80110d9606b42ca885b1ff60b8442581cb001a124a008c0110002001404086a303560004001801102d60ffc0028009032606dc04080a503721a8c25881bd0376005c00785151ac635941a88041092601cc0d681d11ab50046000803f0085002e1a681b88013000401e40058002013c001803d03e5000e11880030a56002c1938009004e00040088081000a02942498699065e00ac4d685f102f9004629580111f0643f400481950002003c0058327004e000c38e8013002a009401482c1060e01d4301803300ca01c200ac0090006030c289852b014a00b4197802b192e4362009c00f00da0d8ca1d90d728c100460058001001e000c1938009004e007c0098375014a0b8c19d8351065e124c4d689b329aa0a247fe86c680170024001800b1dde001c00880c30a26186c013871d00020054052910f0662124c014863927fe046452240158012000c0618eef000e144c005861b004e000434c93751d9e485c9bb8493109e21442fc89ff13ea085c30480530f161cf425d803b13e627e427a862904660fb429f40118002003c00185130c3600240138081014a18ac34c9375242e4ddc249862d0c6a01741a88067004627ec8ef80411965002e7778009004e00444de8003000e000404080a50016) (q (ReplayFast.packedGroup 2 0x12b476a816b035a185c34987a30b6203349be839b0aee12dc05284af036604c2007c001000600340df8eef000e001400781950022007c05240118976000c004819317be06e2007c003001a06fc7778007097600240c9851322c6217c3b9873d0a8213cc277815b028206e2006c001000a020405280030372) (ReplayFast.packedGroup 1 0x600240c9800b000600340df80050012064c0de80011dde001c289916310ba216c8098fbf0fe2003c0db80550a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34004 : (runProg 6 (evenMask 217) (s34004,get4 s34004 0) p34004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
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
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  intro h14 h15 h64 h78 h79 h86 h91 h96 h103 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s34004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z167 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R Z5182 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6787,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2930 121),(R (R Z7768 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),Z5585,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z7040,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z719 15),Z4674,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1672 1),Z6170,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z7261,Z2602,Z2602⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z4846 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u103 Z2021 103),Z6562,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2781 117),Z7579,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4028 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z5252,Z1299,Z1299⟩,⟨Z2223,Z6845,Z2223,Z2223⟩,⟨(R u121 Z2974 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4310,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1497 u125 125),Z5871,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u103 Z2435 103),Z7107,(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4722,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1788 u39 39),Z6238,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2659,(R (R Z7306 u64 64) u128 128),Z2659,Z2659⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R (R Z4889 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z2052 u39 39),Z6658,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2836 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4046 u14 14) u78 78),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨Z2252,(R (R Z6916 u64 64) u128 128),Z2252,Z2252⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z564 4),(R Z4367 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,Z6022,Z1566,Z1566⟩,⟨(R Z2477 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3341⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4767 u14 14) u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z6322,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,(R (R Z7410 u64 64) u128 128),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1178,(R Z5072 u86 86),Z1178,Z1178⟩,⟨Z2073,Z6718,Z2073,Z2073⟩,⟨Z2898,(R (R Z7722 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),(R Z4186 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,(R Z5492 u91 91),Z1367,Z1367⟩,⟨(R u106 Z2284 106),Z6982,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3076⟩,⟨⟨(R u109 Z644 109),Z4496,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1637 96),Z6094,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2506 u128 128),Z7205,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3413⟩,⟨⟨(R Z969 u91 91),(R (R Z4790 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1926,(R (R Z6398 u64 64) u128 128),Z1926,Z1926⟩,⟨Z2707,(R (R Z7482 u64 64) u128 128),Z2707,Z2707⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u101 101),Z6498,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7536,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3996 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z5191 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6797,Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z7787,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4258,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1469,Z5839,Z1469,Z1469⟩,⟨Z2388,Z7071,Z2388,Z2388⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z723 15),Z4682,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1734 u42 42),Z6190,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,(R (R Z7277 u64 64) u128 128),Z2609,Z2609⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R (R Z4870 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6594,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u117 Z2787 117),Z7588,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z225 u101 101),(R (R Z4034 u14 14) u78 78),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1310,Z5303,Z1310,Z1310⟩,⟨Z2234,(R (R Z6862 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7845 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4322 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1505,Z5966,Z1505,Z1505⟩,⟨(R u103 Z2444 103),Z7119,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3256⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6266,Z1799,Z1799⟩,⟨Z2663,(R (R Z7352 u64 64) u128 128),Z2663,Z2663⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1157,(R (R Z4893 u14 14) u78 78),Z1157,Z1157⟩,⟨(R u103 Z2057 103),(R (R Z6670 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7666 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4126 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R Z2268 u42 42),Z6929,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z580 68),Z4398,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1570 15),Z6038,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2484,Z7182,Z2484,Z2484⟩,Z3355⟩,⟨⟨(R Z916 u86 86),(R (R Z4772 u14 14) u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),Z6338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R (R Z7443 u64 64) u128 128),Z2690,Z2690⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,(R Z5084 u86 86),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z6734,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2907 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4198,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1403,(R Z5500 u91 91),Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z7003,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3092⟩,⟨⟨(R u15 Z707 15),Z4510,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1644 96),Z6110,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7216,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨(R u4 Z978 4),(R (R Z4795 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1933,Z6418,Z1933,Z1933⟩,⟨Z2714,Z7490,Z2714,Z2714⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R (R Z4823 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u101 101),Z6518,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u53 Z2756 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,(R (R Z4015 u14 14) u78 78),Z175,Z175⟩,⟨(R u57 Z1250 57),Z5205,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z6808,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4290,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1473,Z5856,Z1473,Z1473⟩,⟨(R u15 Z2408 15),Z7083,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3204⟩,⟨⟨(R u15 Z730 15),Z4692,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1749 106),Z6210,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2623,(R (R Z7286 u64 64) u128 128),Z2623,Z2623⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R Z4874 u14 14) u78 78),Z1100,Z1100⟩,⟨Z2030,(R (R Z6626 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z7603,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4038 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1317,(R Z5326 u91 91),Z1317,Z1317⟩,⟨(R Z2238 u105 105),(R (R Z6880 u64 64) u128 128),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7851 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4346 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),Z5982,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2459,Z7142,Z2459,Z2459⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z859,(R (R (R Z4756 u14 14) u78 78) u86 86),Z859,Z859⟩,⟨Z1815,Z6286,Z1815,Z1815⟩,⟨Z2668,Z7367,Z2668,Z2668⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,(R (R Z4897 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u103 Z2062 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,(R (R Z7684 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R Z4154 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,Z5411,Z1346,Z1346⟩,⟨(R u106 Z2272 106),Z6941,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z587 68),Z4414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1581 96),Z6054,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2491,Z7196,Z2491,Z2491⟩,Z3373⟩,⟨⟨Z935,(R (R Z4779 u14 14) u78 78),Z935,Z935⟩,⟨(R u68 Z1857 68),Z6354,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2697,Z7455,Z2697,Z2697⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3982 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1198,(R Z5108 u86 86),Z1198,Z1198⟩,⟨(R u106 Z2176 106),Z6752,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2911 u128 128),(R (R Z7747 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4228,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1419 u32 32),(R Z5508 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),(R (R Z7015 u64 64) u128 128),(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u15 Z711 15),Z4602,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6130,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2560,(R (R Z7226 u64 64) u128 128),Z2560,Z2560⟩,Z3462⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1942,Z6434,Z1942,Z1942⟩,⟨Z2718,Z7499,Z2718,Z2718⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R Z4842 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2011 103),Z6538,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2761 53),Z7569,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4023 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R Z5220 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R (R Z6828 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u57 Z2953 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4302,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1485,Z5862,Z1485,Z1485⟩,⟨(R u109 (R u103 Z2429 103) 109),Z7096,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u15 Z767 15),Z4702,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1761,Z6222,Z1761,Z1761⟩,⟨Z2646,Z7297,Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1134,(R (R Z4885 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2045,Z6642,Z2045,Z2045⟩,⟨(R u53 Z2821 53),(R (R Z7631 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4042 u14 14) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1325,Z5339,Z1325,Z1325⟩,⟨Z2247,Z6903,Z2247,Z2247⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z557 4),(R Z4361 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6006,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2467,(R (R Z7151 u64 64) u128 128),Z2467,Z2467⟩,Z3321⟩,⟨⟨Z879,(R (R (R Z4763 u14 14) u78 78) u86 86),Z879,Z879⟩,⟨(R u4 Z1827 4),Z6302,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,(R (R Z7396 u64 64) u128 128),Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,(R (R Z4901 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2068,Z6702,Z2068,Z2068⟩,⟨(R Z2885 u64 64),Z7689,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4172 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z5424 u91 91),Z1363,Z1363⟩,⟨(R u106 Z2279 106),Z6946,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3072⟩,⟨⟨Z595,Z4486,Z595,Z595⟩,⟨(R (R Z1605 u79 79) u91 91),Z6078,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2501 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3380⟩,⟨⟨(R Z964 u91 91),(R (R Z4783 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6374,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2703,(R (R Z7460 u64 64) u128 128),Z2703,Z2703⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3986 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R Z5136 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2182 106),Z6758,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2918 57),Z7759,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1433 96),Z5570,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 (R u106 Z2375 106) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u15 Z715 15),Z4650,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6154,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2585,Z7248,Z2585,Z2585⟩,Z3470⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6454,Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z7503,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R (R Z6490 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u117 Z2742 117),Z7522,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z3993 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R Z5185 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z6792 u64 64) u128 128),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 Z2932 121),Z7782,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4250,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1444 u91 91),Z5586,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u109 Z2382 109),(R (R Z7052 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3158⟩,⟨⟨(R u15 Z720 15),Z4676,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z7262,Z2605,Z2605⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R (R Z4847 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u103 Z2023 103),(R (R Z6566 u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2782 117),Z7580,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4031 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,Z5253,Z1300,Z1300⟩,⟨Z2224,(R (R Z6847 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7839 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4311,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1498 u125 125),Z5954,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z7108,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z811,Z4728,Z811,Z811⟩,⟨Z1789,Z6246,Z1789,Z1789⟩,⟨Z2660,(R (R Z7319 u64 64) u128 128),Z2660,Z2660⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,(R (R Z4890 u14 14) u78 78),Z1153,Z1153⟩,⟨(R Z2053 u39 39),Z6662,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2843 117),Z7649,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4047 u14 14) u78 78),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1335,Z5402,Z1335,Z1335⟩,⟨Z2259,Z6917,Z2259,Z2259⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1567 15),(R (R Z6026 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2478 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3351⟩,⟨⟨(R Z913 u86 86),(R (R Z4768 u14 14) u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),Z6326,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,(R (R Z7422 u64 64) u128 128),Z2681,Z2681⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3947,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1179,(R Z5076 u86 86),Z1179,Z1179⟩,⟨Z2076,Z6719,Z2076,Z2076⟩,⟨Z2901,(R (R Z7726 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z365 68),(R Z4188 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z5493 u91 91),Z1394,Z1394⟩,⟨Z2285,Z6983,Z2285,Z2285⟩,Z3086⟩,⟨⟨(R u109 Z645 109),Z4498,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1638 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7206,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨Z970,(R (R Z4792 u14 14) u78 78),Z970,Z970⟩,⟨Z1928,Z6402,Z1928,Z1928⟩,⟨Z2709,(R (R Z7485 u64 64) u128 128),Z2709,Z2709⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u101 101),Z6506,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2753,(R (R Z7538 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4002 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z5192 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨Z1470,Z5842,Z1470,Z1470⟩,⟨(R u106 Z2391 106),Z7077,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 Z724 15),Z4683,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1736 u42 42),Z6194,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,Z7279,Z2610,Z2610⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1092,(R (R Z4871 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6597 u64 64) u128 128),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z2805 u86 86),Z7589,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z228,(R (R Z4035 u14 14) u78 78),Z228,Z228⟩,⟨Z1311,Z5306,Z1311,Z1311⟩,⟨Z2235,(R (R Z6868 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u121 Z2979 121),(R (R Z7847 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4334 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨Z2454,(R (R Z7127 u64 64) u128 128),Z2454,Z2454⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1802 103),Z6270,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2665,Z7353,Z2665,Z2665⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1158,(R (R Z4894 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u103 Z2058 103),Z6674,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2847 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R (R Z4130 u86 86) u91 91),Z334,Z334⟩,⟨Z1339,Z5407,Z1339,Z1339⟩,⟨(R u106 Z2269 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z581 68),Z4402,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,Z6042,Z1571,Z1571⟩,⟨Z2485,Z7185,Z2485,Z2485⟩,Z3357⟩,⟨⟨Z917,(R (R Z4775 u14 14) u78 78),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6342,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z7444,Z2692,Z2692⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z3979 u14 14) u78 78) u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1185,(R Z5087 u86 86),Z1185,Z1185⟩,⟨(R u106 Z2173 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2908,Z7735,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1409,(R Z5502 u91 91),Z1409,Z1409⟩,⟨(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),Z7005,(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125)⟩,Z3093⟩,⟨⟨(R u15 Z708 15),Z4594,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1646 96),Z6114,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7217,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨(R u4 Z980 4),(R (R Z4796 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,Z6422,Z1935,Z1935⟩,⟨Z2715,Z7491,Z2715,Z2715⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z4824 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2008 103),Z6526,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2757 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4016 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z5207,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6809,Z2210,Z2210⟩,⟨(R u57 Z2948 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4291,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1476,Z5858,Z1476,Z1476⟩,⟨(R u15 Z2411 15),Z7084,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1750,Z6214,Z1750,Z1750⟩,⟨Z2634,(R (R Z7289 u64 64) u128 128),Z2634,Z2634⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R Z4875 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2041,Z6630,Z2041,Z2041⟩,⟨(R u53 Z2810 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4039 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1319,Z5331,Z1319,Z1319⟩,⟨(R Z2239 u105 105),(R (R Z6882 u64 64) u128 128),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z2999,(R (R Z7852 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R Z4350 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),Z5986,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2461,(R (R Z7144 u64 64) u128 128),Z2461,Z2461⟩,(R Z3263 u125 125)⟩,⟨⟨Z864,(R (R (R Z4759 u14 14) u78 78) u86 86),Z864,Z864⟩,⟨Z1818,(R (R Z6290 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2669,(R (R Z7369 u64 64) u128 128),Z2669,Z2669⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1164,(R (R Z4898 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u103 Z2064 103),Z6690,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2880 u64 64),(R (R Z7686 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4162 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,Z5412,Z1347,Z1347⟩,⟨Z2274,Z6942,Z2274,Z2274⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z589 68),Z4418,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),Z6058,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2493,Z7197,Z2493,Z2493⟩,Z3375⟩,⟨⟨Z938,(R (R Z4780 u14 14) u78 78),Z938,Z938⟩,⟨(R u68 Z1859 68),Z6358,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z7456,Z2698,Z2698⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3983 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1203 u32 32),(R Z5114 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2177 106),Z6753,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),Z7750,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1420 u32 32),Z5555,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2348,(R (R Z7021 u64 64) u128 128),Z2348,Z2348⟩,(R Z3100 u128 128)⟩,⟨⟨(R u15 Z712 15),Z4604,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6142,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2576,(R (R Z7237 u64 64) u128 128),Z2576,Z2576⟩,Z3465⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1944,Z6442,Z1944,Z1944⟩,⟨(R u53 Z2721 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R Z4843 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2012 103),Z6542,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2762 53),Z7576,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4024 u14 14) u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1280 121),(R Z5221 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6829,Z2220,Z2220⟩,⟨(R u57 Z2955 57),(R (R Z7829 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4303,Z493,Z493⟩,⟨Z1487,Z5865,Z1487,Z1487⟩,⟨(R u109 Z2430 109),Z7098,(R u109 Z2430 109),(R u109 Z2430 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4706,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨Z2647,Z7298,Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R (R Z4886 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2046,Z6646,Z2046,Z2046⟩,⟨(R u117 Z2833 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4043 u14 14) u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1326,Z5359,Z1326,Z1326⟩,⟨Z2248,Z6911,Z2248,Z2248⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z560 4),(R Z4362 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨Z2469,(R (R Z7157 u64 64) u128 128),Z2469,Z2469⟩,Z3331⟩,⟨⟨Z882,(R (R (R Z4764 u14 14) u78 78) u86 86),Z882,Z882⟩,⟨(R u4 Z1828 4),Z6306,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R (R Z7397 u64 64) u128 128),Z2677,Z2677⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R (R Z4902 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2070,(R (R Z6706 u64 64) u128 128),Z2070,Z2070⟩,⟨Z2892,(R (R Z7696 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z351 4),(R Z4174 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,(R Z5430 u91 91),Z1364,Z1364⟩,⟨(R u106 Z2280 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z599,Z4489,Z599,Z599⟩,⟨(R u96 Z1633 96),Z6082,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2503 u128 128),Z7202,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3382⟩,⟨⟨Z966,(R (R (R Z4784 u14 14) u78 78) u91 91),Z966,Z966⟩,⟨(R u68 Z1864 68),Z6378,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,(R (R Z7467 u64 64) u128 128),Z2704,Z2704⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3987 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R Z5176 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6760,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z2922 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4238,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1435,Z5571,Z1435,Z1435⟩,⟨(R u109 Z2376 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z716 15),Z4654,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1659,Z6158,Z1659,Z1659⟩,⟨Z2598,Z7253,Z2598,Z2598⟩,Z3471⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6470,Z1962,Z1962⟩,⟨(R u53 Z2736 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R Z4814 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z6493,Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z7528,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z3994 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1231 u86 86),(R Z5186 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4252,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5675,Z1447,Z1447⟩,⟨(R u106 Z2385 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3177⟩,⟨⟨(R u15 Z721 15),Z4678,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1706 u101 101) u105 105),Z6178,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨Z2607,(R (R Z7264 u64 64) u128 128),Z2607,Z2607⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z4848 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6578,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u117 Z2784 117),Z7586,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4032 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,Z5292,Z1302,Z1302⟩,⟨Z2225,Z6853,Z2225,Z2225⟩,⟨(R u121 Z2976 121),(R (R Z7841 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4312,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1499 u125 125),Z5958,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2439 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z833,Z4730,Z833,Z833⟩,⟨(R Z1790 u39 39),Z6250,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2661,(R (R Z7331 u64 64) u128 128),Z2661,Z2661⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,(R (R Z4891 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z2055 u39 39),Z6666,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7651 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4048 u14 14) u78 78),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1336,Z5403,Z1336,Z1336⟩,⟨(R Z2264 u42 42),Z6923,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z574 68),Z4374,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,Z6030,Z1568,Z1568⟩,⟨(R Z2479 u64 64),Z7173,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3352⟩,⟨⟨Z914,(R (R (R Z4769 u14 14) u78 78) u91 91),Z914,Z914⟩,⟨(R u4 Z1837 4),Z6330,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,(R (R Z7433 u64 64) u128 128),Z2683,Z2683⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3963,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1180,(R Z5081 u86 86),Z1180,Z1180⟩,⟨Z2082,Z6725,Z2082,Z2082⟩,⟨Z2904,(R (R Z7729 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),Z4190,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1396,(R Z5496 u91 91),Z1396,Z1396⟩,⟨Z2287,(R (R Z6991 u64 64) u128 128),Z2287,Z2287⟩,Z3087⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4502,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1640 96),Z6102,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7212,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R u4 Z973 4),(R (R Z4793 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1929,Z6406,Z1929,Z1929⟩,⟨Z2710,(R (R Z7487 u64 64) u128 128),Z2710,Z2710⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4821 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1973 u101 101),Z6510,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u53 Z2754 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4004 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1245 57),Z5196,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6799,Z2198,Z2198⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7793 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4278,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1471,Z5843,Z1471,Z1471⟩,⟨Z2401,(R (R Z7081 u64 64) u128 128),Z2401,Z2401⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z725 15),Z4686,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u106 Z1743 106),Z6197,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2611,(R (R Z7282 u64 64) u128 128),Z2611,Z2611⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R (R Z4872 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u103 Z2028 103),(R (R Z6598 u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2806,(R (R Z7596 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z244,(R (R Z4036 u14 14) u78 78),Z244,Z244⟩,⟨Z1313,Z5309,Z1313,Z1313⟩,⟨(R Z2236 u105 105),(R (R Z6873 u64 64) u128 128),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7848 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4342 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1509,Z5974,Z1509,Z1509⟩,⟨Z2455,Z7128,Z2455,Z2455⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1803 103),Z6274,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2666,Z7359,Z2666,Z2666⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,(R (R Z4895 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u103 Z2059 103),Z6678,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7677 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4134 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5408,Z1340,Z1340⟩,⟨(R u106 Z2270 106),Z6937,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z583 68),Z4406,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1572 15),Z6046,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2487,(R (R Z7187 u64 64) u128 128),Z2487,Z2487⟩,Z3359⟩,⟨⟨Z922,(R (R Z4777 u14 14) u78 78),Z922,Z922⟩,⟨(R u68 Z1853 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z7450,Z2693,Z2693⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R (R Z5090 u86 86) u91 91),Z1186,Z1186⟩,⟨(R u106 Z2174 106),Z6750,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2909 u128 128),Z7738,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4218,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),(R Z5505 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7006,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3094⟩,⟨⟨(R u15 Z709 15),Z4596,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1649 96),Z6118,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7224,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3427⟩,⟨⟨(R u4 Z982 4),(R (R Z4797 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6426,Z1937,Z1937⟩,⟨Z2716,Z7492,Z2716,Z2716⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2009 103),(R (R Z6530 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2758 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4021 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R Z5208 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6810,Z2212,Z2212⟩,⟨(R u57 Z2950 57),(R (R Z7814 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4294,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1479,Z5859,Z1479,Z1479⟩,⟨(R u15 Z2420 15),Z7086,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z758,Z4697,Z758,Z758⟩,⟨(R u106 Z1752 106),Z6217,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2635,(R (R Z7291 u64 64) u128 128),Z2635,Z2635⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R Z4883 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2042,Z6634,Z2042,Z2042⟩,⟨(R u53 Z2817 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4040 u14 14) u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1320,Z5333,Z1320,Z1320⟩,⟨(R Z2241 u105 105),Z6888,(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z554 4),(R Z4354 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1533,Z5990,Z1533,Z1533⟩,⟨Z2463,Z7145,Z2463,Z2463⟩,Z3317⟩,⟨⟨Z869,(R (R (R Z4761 u14 14) u78 78) u86 86),Z869,Z869⟩,⟨(R u4 Z1822 4),Z6294,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,(R (R Z7387 u64 64) u128 128),Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,(R (R Z4899 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u103 Z2066 103),Z6694,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2881 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4166 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,Z5414,Z1349,Z1349⟩,⟨Z2276,Z6943,Z2276,Z2276⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z590 68),Z4420,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1588 96),Z6062,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2495,Z7198,Z2495,Z2495⟩,Z3376⟩,⟨⟨Z940,(R (R Z4781 u14 14) u78 78),Z940,Z940⟩,⟨(R u68 Z1860 68),Z6362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z7457,Z2699,Z2699⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3984 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R Z5131 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2178 106),Z6754,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2916 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,Z4234,Z387,Z387⟩,⟨(R u96 Z1431 96),Z5566,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2362,Z7023,Z2362,Z2362⟩,(R Z3101 u128 128)⟩,⟨⟨(R u15 Z713 15),Z4606,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6146,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2581,Z7238,Z2581,Z2581⟩,Z3467⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,(R (R Z6446 u64 64) u128 128),Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z7501,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R (R Z4844 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2013 103),Z6546,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2763 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4026 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),Z5234,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R (R Z6838 u64 64) u128 128),Z2221,Z2221⟩,⟨(R Z2972 u42 42),(R (R Z7831 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u15 Z494 15),Z4306,(R u15 Z494 15),(R u15 Z494 15)⟩,⟨(R Z1495 u125 125),Z5867,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u103 Z2432 103),Z7099,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3211⟩,⟨⟨(R u96 Z803 96),Z4708,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1773,(R (R Z6230 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2648,Z7301,Z2648,Z2648⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R (R Z4887 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2047,(R (R Z6650 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u117 Z2834 117),Z7633,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,(R (R Z4044 u14 14) u78 78),Z281,Z281⟩,⟨Z1328,Z5386,Z1328,Z1328⟩,⟨Z2249,Z6912,Z2249,Z2249⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z561 4),(R Z4365 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,Z6014,Z1564,Z1564⟩,⟨Z2472,(R (R Z7166 u64 64) u128 128),Z2472,Z2472⟩,Z3337⟩,⟨⟨Z885,(R (R (R Z4765 u14 14) u78 78) u86 86),Z885,Z885⟩,⟨(R u4 Z1831 4),Z6310,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z7398,Z2678,Z2678⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1176,(R (R Z4903 u14 14) u78 78),Z1176,Z1176⟩,⟨Z2071,(R (R Z6710 u64 64) u128 128),Z2071,Z2071⟩,⟨Z2895,(R (R Z7704 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),(R Z4178 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1365,(R Z5476 u91 91),Z1365,Z1365⟩,⟨(R u106 Z2281 106),(R (R Z6970 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z611 15),Z4490,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 Z1634 96),Z6086,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2504 u128 128),Z7203,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3385⟩,⟨⟨(R Z967 u91 91),(R (R Z4785 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z1893 u39 39) u45 45),Z6382,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨Z2705,(R (R Z7473 u64 64) u128 128),Z2705,Z2705⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3988 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1217 96),(R Z5177 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z6763 u64 64) u128 128),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2928 57),(R (R Z7765 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4239,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1436,Z5576,Z1436,Z1436⟩,⟨(R u109 Z2377 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z717 15),Z4658,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),Z6162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,(R (R Z7256 u64 64) u128 128),Z2599,Z2599⟩,Z3472⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6474,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z7512,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6494,Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z3995 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R Z5189 u86 86),Z1235,Z1235⟩,⟨Z2191,Z6795,Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4254 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,Z5838,Z1450,Z1450⟩,⟨(R u106 Z2386 106),Z7069,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z722 15),Z4681,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨Z2608,(R (R Z7271 u64 64) u128 128),Z2608,Z2608⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R (R Z4869 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6590,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u117 Z2785 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4033 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z5302,Z1305,Z1305⟩,⟨Z2233,(R (R Z6855 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z517,(R Z4314 u91 91),Z517,Z517⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2441 103) 109),Z7118,(R u109 (R u103 Z2441 103) 109),(R u109 (R u103 Z2441 103) 109)⟩,Z3237⟩,⟨⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1797 103),Z6254,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2662,(R (R Z7342 u64 64) u128 128),Z2662,Z2662⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1156,(R (R Z4892 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2056,(R (R Z6669 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u117 Z2845 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4122 u86 86),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1337,Z5404,Z1337,Z1337⟩,⟨(R Z2266 u42 42),Z6926,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z577 68),Z4394,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1569 15),Z6034,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2481,Z7179,Z2481,Z2481⟩,Z3353⟩,⟨⟨(R Z915 u86 86),(R (R Z4770 u14 14) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),Z6334,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z7434,Z2684,Z2684⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1181,(R Z5082 u86 86),Z1181,Z1181⟩,⟨(R u57 Z2097 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),(R (R Z7731 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4194 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,(R Z5498 u91 91),Z1398,Z1398⟩,⟨Z2293,(R (R Z7000 u64 64) u128 128),Z2293,Z2293⟩,Z3088⟩,⟨⟨(R u15 Z706 15),Z4506,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1643 96),Z6106,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7214 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u4 Z976 4),(R (R Z4794 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,⟨Z2713,(R (R Z7488 u64 64) u128 128),Z2713,Z2713⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R (R Z4822 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u101 101),Z6514,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u53 Z2755 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4013 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),Z5202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R (R Z6805 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2946,(R (R Z7795 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),Z4286,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1472,Z5852,Z1472,Z1472⟩,⟨Z2407,Z7082,Z2407,Z2407⟩,Z3183⟩,⟨⟨(R u15 Z728 15),Z4690,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1746 106),Z6206,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z7284,Z2613,Z2613⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R (R Z4873 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6602,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u53 Z2807 53),Z7597,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4037 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1316,Z5311,Z1316,Z1316⟩,⟨(R Z2237 u105 105),(R (R Z6877 u64 64) u128 128),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u121 Z2981 121),(R (R Z7850 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4344 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1518,Z5978,Z1518,Z1518⟩,⟨Z2458,(R (R Z7136 u64 64) u128 128),Z2458,Z2458⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1808 103),Z6278,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R (R Z7361 u64 64) u128 128),Z2667,Z2667⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R (R Z4896 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u103 Z2061 103),Z6682,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2859,(R (R Z7681 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R Z4142 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1343,Z5409,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6940,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z586 68),Z4410,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1573 15),Z6050,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2489,Z7193,Z2489,Z2489⟩,Z3372⟩,⟨⟨Z928,(R (R Z4778 u14 14) u78 78),Z928,Z928⟩,⟨(R u68 Z1854 68),Z6350,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,(R (R Z7452 u64 64) u128 128),Z2694,Z2694⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3981 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1195,(R (R Z5101 u86 86) u91 91),Z1195,Z1195⟩,⟨(R u106 Z2175 106),Z6751,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2910 u128 128),(R (R Z7740 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4226,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1417 u32 32),(R Z5507 u91 91),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),(R (R Z7008 u64 64) u128 128),(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125)⟩,Z3098⟩,⟨⟨(R u15 Z710 15),Z4598,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1653 96),Z6126,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7225,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3460⟩,⟨⟨(R u4 Z984 4),(R (R Z4798 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,Z6430,Z1939,Z1939⟩,⟨Z2717,Z7494,Z2717,Z2717⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1064 117),(R (R Z4840 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2010 103),Z6534,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2760 53),Z7567,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4022 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1271 121),(R Z5219 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,Z6816,Z2214,Z2214⟩,⟨(R u57 Z2951 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4298,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1481,Z5861,Z1481,Z1481⟩,⟨(R u109 Z2428 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u15 Z765 15),Z4699,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z1755 106),Z6218,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2639,(R (R Z7292 u64 64) u128 128),Z2639,Z2639⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,(R (R Z4884 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2044,Z6638,Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R (R Z7629 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4041 u14 14) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1322,Z5336,Z1322,Z1322⟩,⟨Z2242,(R (R Z6900 u64 64) u128 128),Z2242,Z2242⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z555 4),(R Z4358 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1539 96),Z6002,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2465,Z7150,Z2465,Z2465⟩,Z3319⟩,⟨⟨Z877,(R (R (R Z4762 u14 14) u78 78) u86 86),Z877,Z877⟩,⟨(R u4 Z1825 4),Z6298,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R (R Z7391 u64 64) u128 128),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1166,(R (R Z4900 u14 14) u78 78),Z1166,Z1166⟩,⟨Z2067,(R (R Z6698 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z7688,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4170 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,Z5417,Z1358,Z1358⟩,⟨Z2278,(R (R Z6945 u64 64) u128 128),Z2278,Z2278⟩,Z3052⟩,⟨⟨(R u68 Z592 68),Z4478,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z6074,Z1594,Z1594⟩,⟨Z2498,Z7199,Z2498,Z2498⟩,Z3378⟩,⟨⟨Z942,(R (R Z4782 u14 14) u78 78),Z942,Z942⟩,⟨(R u68 Z1862 68),Z6370,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z7458,Z2700,Z2700⟩,Z3665⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3985 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R Z5134 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2180 106),Z6755,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2917 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),Z5568,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R Z7026 u64 64) u128 128),(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,Z3102⟩,⟨⟨(R u15 Z714 15),Z4649,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6150,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2582,(R (R Z7247 u64 64) u128 128),Z2582,Z2582⟩,Z3469⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1950,Z6450,Z1950,Z1950⟩,⟨(R u53 Z2728 53),Z7502,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z4845 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u103 Z2020 103),Z6550,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2780 117),Z7578,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4027 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,Z5249,Z1288,Z1288⟩,⟨Z2222,Z6839,Z2222,Z2222⟩,⟨(R u121 Z2973 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4309,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1496 u125 125),Z5868,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2433,(R (R Z7106 u64 64) u128 128),Z2433,Z2433⟩,(R Z3232 u64 64)⟩,⟨⟨(R u96 Z804 96),Z4714,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1787 u39 39),Z6234,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,Z7304,Z2649,Z2649⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R (R Z4888 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2050,Z6654,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7641,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4045 u14 14) u78 78),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1329,Z5398,Z1329,Z1329⟩,⟨Z2250,Z6913,Z2250,Z2250⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z563 4),(R Z4366 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1565 15),Z6018,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2475 u64 64),(R (R Z7169 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3339⟩,⟨⟨Z899,(R (R (R Z4766 u14 14) u78 78) u86 86),Z899,Z899⟩,⟨(R u4 Z1833 4),Z6318,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,Z7400,Z2679,Z2679⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1177,(R Z5071 u86 86),Z1177,Z1177⟩,⟨Z2072,Z6716,Z2072,Z2072⟩,⟨Z2897,(R (R Z7717 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z353 4),(R Z4182 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1366,(R Z5478 u91 91),Z1366,Z1366⟩,⟨(R u106 Z2282 106),(R (R Z6981 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u15 Z613 15),Z4494,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1635 96),Z6090,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2505 u128 128),Z7204,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3412⟩,⟨⟨(R Z968 u91 91),(R (R Z4787 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨Z2706,(R (R Z7478 u64 64) u128 128),Z2706,Z2706⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1218,(R Z5181 u86 86),Z1218,Z1218⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6781,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z2929 57),(R (R Z7767 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4242,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),Z5583,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z718 15),Z4666,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u1 Z1668 1),(R (R Z6166 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2601,Z7259,Z2601,Z2601⟩,Z3481⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z6478,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z7513,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34004 ok34004)
